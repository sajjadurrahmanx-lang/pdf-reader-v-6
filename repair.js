/* PDF Recovery & Repair — a separate module of JS PDF Reader.
   Everything happens in this browser. The chosen file is only read, never changed; a repair is always a new copy.
   It uses the app's own helpers (h, toast, saveRow …), pdf.js to read and check, and pdf-lib to write. */
'use strict';
(() => {
const RP_MAX = 100 * 1024 * 1024;                 // bigger files would exhaust a phone's memory
const RP_MAX_OBJECTS = 200000, RP_MAX_INFLATE = 30 * 1024 * 1024;
const WS = '[\\x00\\t\\n\\f\\r ]';
let rpRun = 0;                                    // a newer job, or closing the window, stops the older one

class Stopped extends Error {}
const tick = () => new Promise(r => setTimeout(r));
const lat = u8 => { let s = ''; for (let i = 0; i < u8.length; i += 32768) s += String.fromCharCode.apply(null, u8.subarray(i, i + 32768)); return s; };
const unlat = s => { const u = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) u[i] = s.charCodeAt(i) & 255; return u; };
const join = parts => { let n = 0; parts.forEach(p => n += p.length); const o = new Uint8Array(n); let at = 0; parts.forEach(p => { o.set(p, at); at += p.length; }); return o; };

/* ---------------- reading the raw file ---------------- */
async function inflate(u8) {                      // returns what could be unpacked, and whether all of it was
  if (typeof DecompressionStream === 'undefined') return { data: null, ok: true };
  const ds = new DecompressionStream('deflate'), w = ds.writable.getWriter(), r = ds.readable.getReader();
  w.write(u8).catch(() => {}); w.close().catch(() => {});
  const got = []; let size = 0, ok = true;
  try {
    for (;;) {
      const { value, done } = await r.read(); if (done) break;
      got.push(value); size += value.length;
      if (size > RP_MAX_INFLATE) { ok = false; r.cancel().catch(() => {}); break; }   // decompression bomb guard
    }
  } catch (e) { ok = false; }
  return { data: size ? join(got) : null, ok };
}

function readValue(s, i) {                        // the value that starts at s[i]: dictionary, array, reference or simple token
  while (/[\x00\t\n\f\r ]/.test(s[i] || '')) i++;
  if (s.startsWith('<<', i) || s[i] === '[') {
    let depth = 0, j = i;
    for (; j < s.length; j++) {
      if (s[j] === '(') { for (j++; j < s.length && s[j] !== ')'; j++) if (s[j] === '\\') j++; continue; }
      if (s.startsWith('<<', j)) { depth++; j++; } else if (s.startsWith('>>', j)) { depth--; j++; }
      else if (s[j] === '[') depth++; else if (s[j] === ']') depth--;
      if (!depth) return s.slice(i, j + 1);
    }
    return null;
  }
  const ref = /^\d+[\x00\t\n\f\r ]+\d+[\x00\t\n\f\r ]+R/.exec(s.slice(i, i + 40));
  if (ref) return ref[0];
  const tok = /^\/?[^\x00\t\n\f\r \/<>\[\]()]+/.exec(s.slice(i, i + 200));
  return tok ? tok[0] : null;
}
function getKey(dict, key) {
  const m = new RegExp('/' + key + '(?![A-Za-z0-9])').exec(dict || '');
  return m ? readValue(dict, m.index + m[0].length) : null;
}
const refNum = v => { const m = /^(\d+)\s+\d+\s+R$/.exec(v || ''); return m ? +m[1] : null; };
const refsIn = text => Array.from(String(text).replace(/\((?:\\.|[^\\()])*\)/g, '()').matchAll(/(\d+)[\x00\t\n\f\r ]+\d+[\x00\t\n\f\r ]+R(?![A-Za-z])/g), m => +m[1]);
const isType = (dict, t) => new RegExp('/Type' + WS + '*/' + t + '(?![A-Za-z])').test(dict);
function setKey(dict, key, value) {               // replace or add a top-level key of a dictionary written as text
  const m = new RegExp('/' + key + '(?![A-Za-z0-9])').exec(dict);
  if (m) { const at = m.index + m[0].length, old = readValue(dict, at); if (old) { const p = dict.indexOf(old, at); return dict.slice(0, p) + value + dict.slice(p + old.length); } }
  const end = dict.lastIndexOf('>>');
  return end < 0 ? dict : dict.slice(0, end) + '/' + key + ' ' + value + ' ' + dict.slice(end);
}

/* every "n g obj … endobj" in the file, without trusting its index */
async function scan(u8, check) {
  const text = new TextDecoder('latin1').decode(u8);     // one character per byte, so positions match
  const objs = new Map(), info = { cut: 0, badStreams: 0, objStm: 0 };
  const re = new RegExp('(?<![0-9])(\\d{1,9})' + WS + '+(\\d{1,5})' + WS + '+obj(?![A-Za-z])', 'g');
  const stop = new RegExp('endobj|>>' + WS + '*stream(\\r\\n|\\n|\\r)?|(?<![0-9])\\d{1,9} \\d{1,5} obj(?![A-Za-z])', 'g');
  let m, count = 0;
  while ((m = re.exec(text))) {
    if (++count > RP_MAX_OBJECTS) break;
    if (!(count % 300)) { check(); await tick(); }
    const num = +m[1], start = m.index + m[0].length;
    stop.lastIndex = start;
    const e = stop.exec(text);
    let o;
    if (e && e[0] === 'endobj') { o = { num, body: lat(u8.subarray(start, e.index)).trim() }; re.lastIndex = e.index + 6; }
    else if (e && e[0].startsWith('>>')) {
      const dict = lat(u8.subarray(start, e.index + 2)).trim(), from = e.index + e[0].length;
      const lenV = getKey(dict, 'Length');
      let to = -1;
      if (/^\d+$/.test(lenV || '') && /^[\x00\t\n\f\r ]*endstream/.test(text.substr(from + +lenV, 20))) to = from + +lenV;
      let cut = false;
      if (to < 0) {
        const es = text.indexOf('endstream', from);
        if (es < 0) { to = u8.length; cut = true; }
        else { to = es; if (text[to - 1] === '\n') to--; if (text[to - 1] === '\r') to--; }
      }
      o = { num, body: dict, stream: u8.subarray(from, to), cut };
      if (cut) info.cut++;
      re.lastIndex = to;
    } else {                                     // no end before the next object or the end of the file
      const to = e ? e.index : u8.length;
      o = { num, body: lat(u8.subarray(start, Math.min(to, start + 200000))).trim(), cut: true }; info.cut++;
      re.lastIndex = to;
    }
    const prev = objs.get(num);
    if (!prev || !o.cut) objs.set(num, o);        // the later definition wins (updates), but a cut one does not replace a whole one
  }
  return { text, objs, info };
}

/* unpack what can be unpacked: finds damaged streams and the objects packed inside object streams */
async function examineStreams(objs, info, encrypted, check) {
  if (encrypted) return;
  let i = 0;
  for (const o of Array.from(objs.values())) {
    if (!o.stream) continue;
    if (!(++i % 20)) { check(); await tick(); }
    const filter = getKey(o.body, 'Filter');
    if (filter === null) { o.plain = o.stream; continue; }
    if (!/^(\/FlateDecode|\[\s*\/FlateDecode\s*\])$/.test(filter) || getKey(o.body, 'DecodeParms')) continue;
    let r = await inflate(o.stream);
    if (!r.ok) { let n = o.stream.length; while (n && (o.stream[n - 1] === 10 || o.stream[n - 1] === 13)) n--; if (n < o.stream.length) r = await inflate(o.stream.subarray(0, n)); }
    o.plain = r.data;
    if (!r.ok) { o.damaged = true; info.badStreams++; }
    if (isType(o.body, 'ObjStm') && r.data) {
      info.objStm++;
      const n = +getKey(o.body, 'N') || 0, first = +getKey(o.body, 'First') || 0;
      const head = lat(r.data.subarray(0, first)).trim().split(/\s+/).map(Number);
      for (let k = 0; k < n && k < 10000; k++) {
        const num = head[2 * k], off = first + head[2 * k + 1], next = k + 1 < n ? first + head[2 * k + 3] : r.data.length;
        if (!num || !(off >= first) || off >= r.data.length) continue;
        if (!objs.has(num) || objs.get(num).cut) objs.set(num, { num, body: lat(r.data.subarray(off, next)).trim(), packed: true });
      }
    }
  }
}

function trailerInfo(text, u8, objs) {
  const out = {};
  const dicts = [];
  for (let i = text.lastIndexOf('trailer'); i >= 0 && dicts.length < 5; i = i ? text.lastIndexOf('trailer', i - 1) : -1) {
    const d = readValue(lat(u8.subarray(i + 7, i + 7 + 4000)), 0); if (d) dicts.push(d);
  }
  objs.forEach(o => { if (o.stream && isType(o.body, 'XRef')) dicts.push(o.body); });
  for (const d of dicts) for (const k of ['Root', 'Info', 'Encrypt', 'ID']) if (!out[k]) { const v = getKey(d, k); if (v) out[k] = v; }
  return out;
}

async function diagnose(u8, check) {
  const d = { size: u8.length, issues: [], lost: [] };
  const text0 = new TextDecoder('latin1').decode(u8.subarray(0, Math.min(u8.length, 1 << 20)));
  d.headerAt = text0.indexOf('%PDF-');
  if (d.headerAt < 0) d.issues.push('The "%PDF" header at the start of the file is missing.');
  else if (d.headerAt > 0) d.issues.push('There are ' + d.headerAt + ' bytes of unwanted data before the PDF starts.');
  const s = await scan(u8, check);
  d.scan = s;
  d.trailer = trailerInfo(s.text, u8, s.objs);
  d.encrypted = !!d.trailer.Encrypt;
  await examineStreams(s.objs, s.info, d.encrypted, check);
  const tail = s.text.slice(-2048);
  d.eof = tail.includes('%%EOF');
  if (!d.eof) d.issues.push('The end-of-file mark is missing (the file may be cut short).');
  const sx = /startxref\s+(\d+)\s+%%EOF\s*$/.exec(tail);
  if (!sx) d.issues.push('The pointer to the object index (startxref) is missing or damaged.');
  else {
    const at = +sx[1] + Math.max(0, d.headerAt);
    if (!/^\s*(xref|\d+\s+\d+\s+obj)/.test(s.text.substr(at, 40))) d.issues.push('The object index (xref) is not where the file says it is.');
  }
  // long runs of zero bytes mean erased data — except inside a picture or font that is stored or unpacks correctly, where they are normal
  const plainStreams = Array.from(s.objs.values()).filter(o => o.stream && !o.cut && !o.damaged && !o.packed && (getKey(o.body, 'Filter') === null || o.plain))
    .map(o => [o.stream.byteOffset - u8.byteOffset, o.stream.byteOffset - u8.byteOffset + o.stream.length]);
  const lastEof = s.text.lastIndexOf('%%EOF'), end = lastEof < 0 ? u8.length : lastEof;
  let zero = 0, run = 0;
  for (let i = 0; i < end; i++) {
    if (u8[i]) run = 0;
    else if (++run === 512 && !plainStreams.some(([a, b]) => i - 511 >= a && i < b)) zero++;
  }
  d.zeroBlocks = zero;
  if (zero) d.lost.push(zero + ' blank (erased) block(s) of data inside the file.');
  if (s.info.cut) d.lost.push(s.info.cut + ' object(s) are cut off.');
  if (s.info.badStreams) d.lost.push(s.info.badStreams + ' compressed data stream(s) are damaged.');
  const missing = new Set();
  if (!d.encrypted || !s.info.objStm) s.objs.forEach(o => { if (!(o.stream && (isType(o.body, 'ObjStm') || isType(o.body, 'XRef')))) refsIn(o.body).forEach(n => { if (n && !s.objs.has(n)) missing.add(n); }); });
  if (d.encrypted && Array.from(s.objs.values()).some(o => isType(o.body, 'ObjStm'))) missing.clear();   // packed objects cannot be read without the password
  d.missing = missing;
  if (missing.size) d.lost.push(missing.size + ' object(s) that the file refers to are missing.');
  d.pageObjects = Array.from(s.objs.values()).filter(o => isType(o.body, 'Page')).length;
  if (d.encrypted) d.note = 'The file is encrypted (password protected). This is not damage.';
  return d;
}

/* ---------------- repair method: build a new index from the objects found ---------------- */
async function rebuild(u8, d, check) {
  const objs = new Map(), src = d.scan.objs;
  src.forEach((o, n) => { if (!(o.stream && (isType(o.body, 'XRef') || (!d.encrypted && isType(o.body, 'ObjStm'))))) objs.set(n, Object.assign({}, o)); });
  if (!objs.size) throw new Error('No PDF objects were found in this file');
  if (d.encrypted && Array.from(objs.values()).some(o => isType(o.body, 'ObjStm'))) throw new Error('Objects are packed and encrypted');
  const notes = [];
  let max = 0; objs.forEach((o, n) => { if (n > max) max = n; });
  if (max > 1000000) throw new Error('The object numbers are not believable');
  const add = (body, stream) => { objs.set(++max, { num: max, body, stream }); return max; };

  // damaged compressed streams: keep the part that still unpacks
  objs.forEach(o => {
    if (o.stream && (o.damaged || o.cut) && o.plain && getKey(o.body, 'Filter') !== null) {
      o.body = o.body.replace(/\/Filter\s*(\/FlateDecode|\[\s*\/FlateDecode\s*\])/, '');
      o.stream = o.plain; o.partial = true;
    }
  });
  const partial = Array.from(objs.values()).filter(o => o.partial).length;
  if (partial) notes.push('Kept the readable part of ' + partial + ' damaged stream(s).');

  const dictOf = v => { const n = refNum(v); return n === null ? v : (objs.get(n) || {}).body; };
  const pages = Array.from(objs.values()).filter(o => isType(o.body, 'Page')).map(o => o.num);
  let root = refNum(d.trailer.Root);
  if (!objs.has(root)) root = (Array.from(objs.values()).find(o => isType(o.body, 'Catalog')) || {}).num;
  const order = [], seen = new Set();
  const walk = (n, depth) => {
    const o = objs.get(n); if (!o || seen.has(n) || depth > 50) return;
    seen.add(n);
    if (isType(o.body, 'Page')) { order.push(n); return; }
    refsIn(getKey(o.body, 'Kids') && dictOf(getKey(o.body, 'Kids'))).forEach(k => walk(k, depth + 1));
  };
  const top = root ? refNum(getKey(objs.get(root).body, 'Pages')) : null;
  walk(top, 0);
  const intact = root && top && order.length === pages.length && pages.length > 0;

  const standIn = () => '<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>';
  let substituted = 0, fallback = 0;
  const fallbackFont = () => fallback || (fallback = add(standIn()));

  // pages whose dictionaries are gone, but whose drawing instructions survived
  let orphans = [];
  if (!d.encrypted && d.lost.length) {
    const used = new Set();
    pages.forEach(n => { const c = getKey(objs.get(n).body, 'Contents'); if (!c) return; refsIn(c).forEach(r => { used.add(r); const o = objs.get(r); if (o && !o.stream) refsIn(o.body).forEach(x => used.add(x)); }); });
    objs.forEach(o => {
      if (!o.stream || !o.plain || used.has(o.num) || /\/Subtype|\/Type\s*\/(Metadata|EmbeddedFile)/.test(o.body)) return;
      const t = lat(o.plain.subarray(0, 200000));
      if (!t.includes('begincmap') && /(^|\s)BT\s[\s\S]*?(Tj|TJ)/.test(t)) orphans.push(o.num);
    });
    orphans = orphans.slice(0, 2000);
  }

  if (!intact || orphans.length) {
    pages.filter(n => !order.includes(n)).sort((a, b) => a - b).forEach(n => order.push(n));
    const inherited = (n, key) => {
      for (let o = objs.get(n), i = 0; o && i < 50; o = objs.get(refNum(getKey(o.body, 'Parent'))), i++) { const v = getKey(o.body, key); if (v) return v; }
      return null;
    };
    const vals = order.map(n => ['MediaBox', 'Resources', 'Rotate', 'CropBox'].map(k => [k, inherited(n, k)]));
    const tree = ++max;
    order.forEach((n, i) => {
      let b = objs.get(n).body;
      vals[i].forEach(([k, v]) => { if (v) b = setKey(b, k, v); else if (k === 'MediaBox') b = setKey(b, k, '[0 0 595 842]'); });
      objs.get(n).body = setKey(b, 'Parent', tree + ' 0 R');
    });
    for (const c of orphans) {
      const names = new Set(Array.from(lat(objs.get(c).plain.subarray(0, 200000)).matchAll(/\/([^\x00\t\n\f\r \/<>\[\]()]+)\s+[\d.]+\s+Tf/g), m => m[1]));
      const fonts = Array.from(names, nm => '/' + nm + ' ' + fallbackFont() + ' 0 R').join(' ');
      substituted += names.size;
      order.push(add('<< /Type /Page /Parent ' + tree + ' 0 R /MediaBox [0 0 595 842] /Contents ' + c + ' 0 R /Resources << /Font << ' + fonts + ' >> >> >>'));
    }
    if (!order.length) throw new Error('No pages could be found');
    objs.set(tree, { num: tree, body: '<< /Type /Pages /Count ' + order.length + ' /Kids [' + order.map(n => n + ' 0 R').join(' ') + '] >>' });
    if (root) objs.get(root).body = setKey(objs.get(root).body, 'Pages', tree + ' 0 R');
    else root = add('<< /Type /Catalog /Pages ' + tree + ' 0 R >>');
    notes.push('Built a new page list with ' + order.length + ' page(s).');
    if (orphans.length) notes.push(orphans.length + ' page(s) were recreated from surviving page content; their size and order are guesses.');
  }

  // fonts that pages refer to but that are lost: a standard font stands in, so letters may be wrong
  if (!d.encrypted) {
    for (const n of order) {
      const page = objs.get(n); if (!page) continue;
      const resV = getKey(page.body, 'Resources'), res = dictOf(resV);
      const content = refsIn(getKey(page.body, 'Contents') || '').map(r => objs.get(r)).filter(o => o && o.plain).map(o => lat(o.plain.subarray(0, 200000))).join(' ');
      const names = Array.from(new Set(Array.from(content.matchAll(/\/([^\x00\t\n\f\r \/<>\[\]()]+)\s+[\d.]+\s+Tf/g), m => m[1])));
      if (!names.length) continue;
      if (!res) {
        substituted += names.length;
        page.body = setKey(page.body, 'Resources', '<< /Font << ' + names.map(x => '/' + x + ' ' + fallbackFont() + ' 0 R').join(' ') + ' >> >>');
        continue;
      }
      refsIn(dictOf(getKey(res, 'Font')) || '').forEach(f => { if (!objs.has(f)) { objs.set(f, { num: f, body: standIn() }); if (f > max) max = f; substituted++; } });
    }
  }
  if (substituted) notes.push('Stand-in fonts were used for ' + substituted + ' lost font(s): check the letters, they may be wrong.');

  // write the new file
  const parts = [unlat('%PDF-1.7\n%\xe2\xe3\xcf\xd3\n')], offs = new Map();
  let at = parts[0].length, i = 0;
  const put = b => { parts.push(b); at += b.length; };
  for (const n of Array.from(objs.keys()).sort((a, b) => a - b)) {
    if (!(++i % 500)) { check(); await tick(); }
    const o = objs.get(n), gen = 0;
    offs.set(n, at);
    if (o.stream) { put(unlat(n + ' ' + gen + ' obj\n' + setKey(o.body, 'Length', String(o.stream.length)) + '\nstream\n')); put(o.stream); put(unlat('\nendstream\nendobj\n')); }
    else put(unlat(n + ' ' + gen + ' obj\n' + o.body + '\nendobj\n'));
  }
  if (!root) throw new Error('The document catalog is lost');
  const xrefAt = at;
  let x = 'xref\n0 ' + (max + 1) + '\n0000000000 65535 f \n';
  for (let n = 1; n <= max; n++) x += offs.has(n) ? String(offs.get(n)).padStart(10, '0') + ' 00000 n \n' : '0000000000 00000 f \n';
  const extra = ['Info', 'Encrypt', 'ID'].map(k => { const v = d.trailer[k]; return v && (refNum(v) === null || objs.has(refNum(v))) ? ' /' + k + ' ' + v : ''; }).join('');
  put(unlat(x + 'trailer\n<< /Size ' + (max + 1) + ' /Root ' + root + ' 0 R' + extra + ' >>\nstartxref\n' + xrefAt + '\n%%EOF\n'));
  return { bytes: join(parts), notes, substituted };
}

/* ---------------- reading a candidate with pdf.js ---------------- */
function openPj(bytes, job) {
  const task = pdfjsLib.getDocument({ data: bytes.slice(), cMapUrl: CDN + '/cmaps/', cMapPacked: true, standardFontDataUrl: CDN + '/standard_fonts/', isEvalSupported: false, enableXfa: false, stopAtErrors: false, password: job.password || undefined });
  task.onPassword = async (update, reason) => {
    const wrong = reason === pdfjsLib.PasswordResponses.INCORRECT_PASSWORD;
    showLoading(false);
    const pw = await askPassword(wrong ? 'Wrong password. Try again.' : 'This PDF is password protected. Enter the password.');
    if (pw === null) { job.refused = true; task.destroy(); } else { job.password = pw; update(pw); }
  };
  return { task, doc: task.promise };
}
const within = (p, ms) => Promise.race([p, new Promise((_, no) => setTimeout(() => no(new Error('took too long')), ms))]);
async function drawPage(page, width) {
  const base = page.getViewport({ scale: 1 });
  const vp = page.getViewport({ scale: Math.min(width / base.width, 4000 / base.height) });
  const c = h('canvas'); c.width = Math.max(1, Math.round(vp.width)); c.height = Math.max(1, Math.round(vp.height));
  const cx = c.getContext('2d', { willReadFrequently: true }); cx.fillStyle = '#fff'; cx.fillRect(0, 0, c.width, c.height);
  const t = page.render({ canvasContext: cx, viewport: vp });
  try { await within(t.promise, 20000); } catch (e) { t.cancel(); throw e; }
  return c;
}
async function read(bytes, job, label) {
  const r = { ok: false, pages: 0, chars: 0, visible: 0, blank: [], failed: [] };
  const { task, doc } = openPj(bytes, job);
  try {
    const pdf = await within(doc, job.encrypted ? 600000 : 60000);
    r.pages = pdf.numPages;
    for (let i = 1; i <= pdf.numPages; i++) {
      job.check(); showLoading(true, label + ': page ' + i + ' / ' + pdf.numPages);
      try {
        const page = await pdf.getPage(i);
        const chars = (await page.getTextContent()).items.reduce((n, t) => n + t.str.trim().length, 0);
        const c = await drawPage(page, 160);
        const px = c.getContext('2d').getImageData(0, 0, c.width, c.height).data;
        let ink = 0; for (let k = 0; k < px.length; k += 4) if (px[k] < 245 || px[k + 1] < 245 || px[k + 2] < 245) ink++;
        c.width = c.height = 0;
        r.chars += chars;
        if (chars || ink > 3) r.visible++; else r.blank.push(i);
        page.cleanup();
      } catch (e) { if (e instanceof Stopped) throw e; r.failed.push(i); }
    }
    r.ok = r.pages > 0;
  } catch (e) { if (e instanceof Stopped) throw e; r.error = e && e.message || 'cannot open'; }
  finally { try { await task.destroy(); } catch {} }
  return r;
}
const better = (a, b) => (a.r.visible - b.r.visible) || ((b.substituted ? 1 : 0) - (a.substituted ? 1 : 0)) || (a.r.chars - b.r.chars) || (b.r.failed.length - a.r.failed.length);

/* ---------------- a copy made of page pictures ---------------- */
async function pictureCopy(bytes, job) {
  await loadLib('pdflib');
  const { task, doc } = openPj(bytes, job);
  try {
    const pdf = await doc, out = await PDFLib.PDFDocument.create(), skipped = [];
    for (let i = 1; i <= pdf.numPages; i++) {
      job.check(); showLoading(true, 'Making page pictures: ' + i + ' / ' + pdf.numPages);
      try {
        const page = await pdf.getPage(i), vp = page.getViewport({ scale: 1 });
        const c = await drawPage(page, Math.min(2200, vp.width * 150 / 72));
        const blob = await new Promise(res => c.toBlob(res, 'image/jpeg', 0.88));
        c.width = c.height = 0;
        const img = await out.embedJpg(await blob.arrayBuffer());
        out.addPage([vp.width, vp.height]).drawImage(img, { x: 0, y: 0, width: vp.width, height: vp.height });
        page.cleanup();
      } catch (e) { if (e instanceof Stopped) throw e; skipped.push(i); }
    }
    if (!out.getPageCount()) throw new Error('No page could be drawn');
    return { bytes: await out.save(), skipped };
  } finally { try { await task.destroy(); } catch {} }
}

/* ---------------- the whole job ---------------- */
async function recover(raw, job) {
  const rep = { actions: [], ok: [], failed: [], verify: [] };
  const check = () => job.check();
  showLoading(true, 'Diagnostic scan…');
  await needPdfjs();
  const d = await diagnose(raw, check);
  job.encrypted = d.encrypted;
  rep.d = d;

  const cands = [];
  const tryOne = async (name, make) => {
    check(); showLoading(true, name + '…'); rep.actions.push(name);
    try {
      const m = await make();
      if (!m) { rep.actions.pop(); return null; }
      const r = await read(m.bytes, job, 'Checking');
      if (job.refused) throw new Error('A password is needed to read this file');
      if (!r.ok) throw new Error(r.error || 'no pages');
      const c = Object.assign({ name, r }, m);
      cands.push(c);
      rep.ok.push(name + ': ' + r.visible + ' of ' + r.pages + ' page(s) show content, ' + r.chars + ' letters of text.');
      return c;
    } catch (e) {
      if (e instanceof Stopped || job.refused) throw e;
      const msg = e && e.message || 'failed';
      rep.failed.push(name + ': ' + (e instanceof TypeError ? 'the structure is too damaged for this method' : msg.slice(0, 120)));
      return null;
    }
  };

  const original = await tryOne('Reading the file as it is', async () => ({ bytes: raw, asIs: true }));
  let fixed = raw;
  if (d.headerAt !== 0) {
    fixed = d.headerAt > 0 ? raw.subarray(d.headerAt) : join([unlat('%PDF-1.7\n'), raw]);
    await tryOne('Repairing the file header', async () => ({ bytes: fixed }));
  }
  if (!d.encrypted) {
    await tryOne('Rewriting the structure (pdf-lib)', async () => {
      await loadLib('pdflib');
      const doc = await PDFLib.PDFDocument.load(fixed, { throwOnInvalidObject: false, updateMetadata: false });
      return { bytes: await doc.save() };
    });
  }
  const healthy = !d.issues.length && !d.lost.length && original && !original.r.failed.length && !original.r.blank.length;
  if (!healthy) await tryOne('Rebuilding the object index', async () => rebuild(raw, d, check));

  rep.expected = Math.max(d.pageObjects, ...cands.map(c => c.r.pages), 0);
  if (!cands.length) return Object.assign(rep, { status: 'failed' });
  cands.sort((a, b) => better(b, a));
  const best = cands[0];
  rep.preview = best.bytes;

  if (healthy) return Object.assign(rep, { status: 'healthy', out: d.encrypted ? null : (cands.find(c => !c.asIs) || {}).bytes });

  // a repaired copy must be a new file that shows as much as the best reading
  const repaired = cands.filter(c => !c.asIs).sort((a, b) => better(b, a));
  for (const c of repaired) {
    if (c.r.visible < best.r.visible || c.r.chars < best.r.chars * 0.98 || !c.r.visible) continue;
    check();
    const v = await read(c.bytes.slice(), job, 'Verifying');
    if (!v.ok || v.pages !== c.r.pages || v.visible < c.r.visible) { rep.verify.push('The copy made by "' + c.name + '" did not pass the second check.'); continue; }
    rep.out = c.bytes; rep.used = c; rep.v = v; rep.preview = c.bytes;
    break;
  }
  if (!rep.out && best.r.visible) {
    rep.actions.push('Making a copy from page pictures');
    try {
      const p = await pictureCopy(best.bytes, job);
      const v = await read(p.bytes, job, 'Verifying');
      if (!v.ok || !v.visible) throw new Error('the copy could not be verified');
      rep.out = p.bytes; rep.pictures = true; rep.used = best; rep.v = v; rep.preview = p.bytes;
      rep.ok.push('Made a copy from page pictures (the text cannot be selected or searched).');
    } catch (e) { if (e instanceof Stopped) throw e; rep.failed.push('Picture copy: ' + (e && e.message || 'failed')); }
  }
  if (!rep.out) return Object.assign(rep, { status: best.r.visible ? 'preview' : 'failed', preview: best.r.visible ? best.bytes : null });
  const v = rep.v, u = rep.used;
  rep.verify.push('The new file was opened again: ' + v.pages + ' page(s), ' + v.visible + ' with visible content, ' + v.failed.length + ' with errors.');
  const why = [];
  if (d.lost.length) why.push('parts of the original file are damaged or missing');
  if (v.pages < rep.expected) why.push((rep.expected - v.pages) + ' page(s) could not be brought back');
  if (v.blank.length) why.push('page ' + v.blank.slice(0, 10).join(', ') + ' came out blank (it may have been blank before)');
  if (v.failed.length) why.push('page ' + v.failed.slice(0, 10).join(', ') + ' has errors');
  if (u.substituted) why.push('stand-in fonts were used');
  if (rep.pictures) why.push('the pages are pictures now');
  rep.why = why;
  return Object.assign(rep, { status: why.length ? 'partial' : 'success' });
}

/* ---------------- screen ---------------- */
const STATUS = {
  success: ['✅', 'Successfully Recovered', 'The new copy passed all checks. Please still look through it.'],
  partial: ['⚠️', 'Partially Recovered', 'A new copy was made, but something is lost or changed. Check every page.'],
  preview: ['👁', 'Preview Only', 'Pages can be shown, but a checked copy could not be made.'],
  failed: ['❌', 'Recovery Failed', 'Nothing readable could be recovered from this file.'],
  healthy: ['✅', 'No damage found', 'This file opens normally; there was nothing to repair.']
};
function reportText(rep, name) {
  const list = (title, a) => title + '\n' + (a && a.length ? a.map(x => '  • ' + x).join('\n') : '  • none') + '\n\n';
  return 'RECOVERY REPORT\nFile: ' + name + ' (' + fmtSize(rep.d.size) + ')\nStatus: ' + STATUS[rep.status][1] + (rep.why && rep.why.length ? ' — ' + rep.why.join('; ') : '') + '\n\n' +
    list('Problems found', rep.d.issues.concat(rep.d.lost)) + (rep.d.note ? 'Note: ' + rep.d.note + '\n\n' : '') + list('Actions tried', rep.actions) + list('Successful', rep.ok) + list('Failed', rep.failed) + list('Verification', rep.verify) +
    'The original file was not changed.\n';
}
async function showPreview(box, bytes, job) {
  const { task, doc } = openPj(bytes, job);
  const holder = h('div'), more = h('button', { className: 'btn-block', type: 'button', textContent: 'Show more pages' });
  box.append(h('div', { className: 'tool-hint', textContent: '👁 Preview of the recovered pages' }), holder, more);
  more.hidden = true;
  const pdf = await doc;
  let next = 1, busy = false;
  const batch = async () => {
    if (busy) return; busy = true;
    for (const end = Math.min(pdf.numPages, next + 3); next <= end && job.alive(); next++) {
      try {
        const c = await drawPage(await pdf.getPage(next), 700);
        c.style.cssText = 'width:100%;height:auto;border:1px solid var(--border);display:block';
        c.setAttribute('role', 'img'); c.setAttribute('aria-label', 'Recovered page ' + next);
        holder.append(h('div', { className: 'tool-hint', textContent: 'Page ' + next + ' / ' + pdf.numPages }), c);
      } catch (e) { holder.append(h('div', { className: 'tool-hint', textContent: 'Page ' + next + ' cannot be shown.' })); }
    }
    more.hidden = next > pdf.numPages; busy = false;
  };
  more.onclick = batch;
  await batch();
}

function toolRepair(given) {
  releaseImgs(); const run = ++rpRun;
  toolTitle.textContent = 'PDF Recovery & Repair';
  const file = h('input', { type: 'file', accept: 'application/pdf,.pdf', hidden: true });
  const pick = h('button', { className: 'btn-primary', type: 'button', textContent: '📂 Select PDF' });
  const useOpen = h('button', { className: 'btn-block', type: 'button', textContent: 'Use the PDF that is open now' });
  useOpen.hidden = !S.pdf;
  const chosen = h('div', { className: 'tool-hint', role: 'status' });
  const goBtn = h('button', { className: 'btn-primary', type: 'button', textContent: '🩹 Scan and repair' });
  const stopBtn = h('button', { className: 'btn-block rp-stop', type: 'button', textContent: 'Cancel', style: 'position:absolute;bottom:18%;width:min(70%,260px)' });
  const result = h('div');
  goBtn.hidden = true;
  const unstop = () => stopBtn.remove();           // the button sits on the loading screen, which covers this window
  let raw = null, name = '', jobNo = 0;
  const set = (bytes, n) => {
    jobNo++; result.replaceChildren(); raw = null; goBtn.hidden = true;
    if (!bytes.length) { chosen.textContent = '❌ This file is empty.'; return; }
    if (bytes.length > RP_MAX) { chosen.textContent = '❌ This file is larger than ' + fmtSize(RP_MAX) + ', too large to repair here.'; return; }
    raw = bytes; name = n; chosen.textContent = 'Selected: ' + n + ' (' + fmtSize(bytes.length) + ')'; goBtn.hidden = false;
  };
  pick.onclick = () => file.click();
  file.onchange = async () => {
    const f = file.files[0]; file.value = ''; if (!f) return;
    if (f.size > RP_MAX) { chosen.textContent = '❌ This file is too large to repair here (limit ' + fmtSize(RP_MAX) + ').'; return; }
    try { set(new Uint8Array(await f.arrayBuffer()), safeFileName(f.name)); } catch (e) { chosen.textContent = '❌ The file could not be read.'; }
  };
  useOpen.onclick = () => set(S.rawData, S.fileName || 'document.pdf');
  stopBtn.onclick = () => { jobNo++; showLoading(false); unstop(); goBtn.hidden = !raw; pick.disabled = useOpen.disabled = false; result.replaceChildren(h('div', { className: 'tool-hint', textContent: 'Cancelled.' })); };
  goBtn.onclick = async () => {
    const my = ++jobNo;
    const alive = () => run === rpRun && my === jobNo && !toolModal.hidden && result.isConnected;
    const job = { alive, password: '', check: () => { if (!alive()) throw new Stopped(); } };
    result.replaceChildren(); goBtn.hidden = true; pick.disabled = useOpen.disabled = true; $('loading').append(stopBtn);
    try {
      const rep = await recover(raw, job);
      job.check(); showLoading(false); unstop();
      const [ic, title, text] = STATUS[rep.status];
      result.append(h('h3', { textContent: ic + ' ' + title, role: 'status' }), h('div', { className: 'tool-hint', textContent: text + (rep.why && rep.why.length ? ' Reason: ' + rep.why.join('; ') + '.' : '') }));
      if (rep.out) {
        const outName = name.replace(/\.pdf$/i, '') + '-repaired.pdf';
        result.append(saveRow(rep.out, outName));
        const open = h('button', { className: 'btn-block', type: 'button', textContent: '📖 Open it in the reader' });
        open.onclick = () => { const b = rep.out.slice(); closeTools(); openData(b, outName); };
        result.append(open);
        if (rep.pictures) {
          const ocr = h('button', { className: 'btn-block', type: 'button', textContent: '🔎 Open and make the text searchable (OCR)' });
          ocr.onclick = async () => { const b = rep.out.slice(); closeTools(); await openData(b, outName); openTools(); toolOcr(); };
          result.append(ocr);
        }
        if (job.password && rep.pictures) result.append(h('div', { className: 'tool-hint', textContent: '⚠️ This copy has no password. Use "Protect with password" if it must stay private.' }));
      }
      const txt = reportText(rep, name);
      const dl = h('button', { className: 'btn-block', type: 'button', textContent: '⬇ Download the report (.txt)' });
      dl.onclick = () => saveBlob(new Blob([txt], { type: 'text/plain' }), name.replace(/\.pdf$/i, '') + '-report.txt');
      result.append(h('details', { open: true }, h('summary', { textContent: 'Recovery report' }), h('pre', { textContent: txt, style: 'white-space:pre-wrap;font-size:12px' })), dl);
      if (rep.preview) await showPreview(result, rep.preview, job);
    } catch (e) {
      if (!(e instanceof Stopped) && alive()) {
        console.error(e);
        result.replaceChildren(h('h3', { textContent: '❌ Recovery Failed' }), h('div', { className: 'tool-hint', textContent: (e && e.message || 'Something went wrong').slice(0, 160) + '. The original file was not changed.' }));
      }
    } finally {
      if (my === jobNo) { showLoading(false); unstop(); goBtn.hidden = !raw; pick.disabled = useOpen.disabled = false; }
    }
  };
  toolBody.replaceChildren(backBtn(),
    h('div', { className: 'tool-hint', textContent: 'For PDFs that do not open, show blank pages or are damaged. The work stays on this device and your file is never changed. Not every damaged file can be recovered.' }),
    pick, file, useOpen, chosen, goBtn, result);
  if (given) set(given.bytes, given.name);
}

/* offered when a file cannot be opened */
function offerRepair(bytes, name) {
  if (document.querySelector('.rp-offer')) return;
  const yes = h('button', { className: 'btn-primary', type: 'button', textContent: '🩹 Run Recovery & Repair' });
  const no = h('button', { className: 'btn-block', type: 'button', textContent: 'Cancel' });
  const ov = h('div', { className: 'modal pwmodal rp-offer' }, h('div', { className: 'dlg', role: 'dialog', 'aria-modal': 'true' },
    h('div', { className: 'dlg-title', textContent: 'This PDF could not be opened' }),
    h('div', { className: 'tool-hint', textContent: name + ' may be damaged. Recovery can try to bring back its pages; your file is not changed.' }), yes, no));
  yes.onclick = () => { ov.remove(); openTools(); toolRepair({ bytes, name }); };
  no.onclick = () => ov.remove();
  ov.onkeydown = e => { if (e.key === 'Escape') { e.stopPropagation(); ov.remove(); } };
  document.body.append(ov); yes.focus();
}

window.toolRepair = toolRepair;
window.offerRepair = offerRepair;
window.rpRecover = recover;                       // used by the tests
$('btnRepair').onclick = () => { openTools(); toolRepair(); };
})();
