// 漫画批注本（网页版）。漫画、圈画、进度全部只在这台设备里；要交换时导出批注包。
import * as pdfjs from '../vendor/pdfjs/pdf.min.mjs';
pdfjs.GlobalWorkerOptions.workerSrc = new URL('../vendor/pdfjs/pdf.worker.min.mjs', import.meta.url).href;

const $ = id => document.getElementById(id);
const rd = $('rd'), stage = $('stage'), zoomer = $('zoomer');
const NS = 'http://www.w3.org/2000/svg';
const wait = ms => new Promise(r => setTimeout(r, ms));
const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
const el = (tag, cls, text) => { const e = document.createElement(tag); if (cls) e.className = cls; if (text != null) e.textContent = text; return e; };
const ls = { get(k) { try { return JSON.parse(localStorage.getItem('manga-notes:' + k)); } catch { return null; } }, set(k, v) { try { localStorage.setItem('manga-notes:' + k, JSON.stringify(v)); } catch {} } };
const newId = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 8);


/* ---------- 标签：漫画批注本和分镜数据库共用 ----------
   写的字里出现这些词，就自动带上对应的标签；不接 AI，只认字面 */
const TAGS = [
  ['分镜', /分镜|构图|跨页|破格|出血|[大小]格|格子|分格|版面|排版|节奏|留白|视线引导|翻页/],
  ['镜头', /镜头|特写|[远近中全]景|[俯仰平][视拍角]|视角|机位|景别|广角|鱼眼/],
  ['情绪', /情绪|气氛|氛围|渲染|感情|情感|压抑|紧张|温柔|悲|伤感|伤心|孤独|寂寞|愤怒|生气|开心|心动|恐怖|害怕|绝望|难过|震撼|张力|哭/],
  ['表情', /表情|神态|眼神|眼睛|嘴角|皱眉|笑|哭|泪|脸红|瞪/],
  ['手部', /手[指腕掌背势部]|拳|指[尖节甲]|握|抓|牵手|(^|[^对选歌高新老助凶帮水下上动着入出一二亲分拿杀])手(?![法机段感工续册稿抄写游办帐账臂])/],
  ['动作', /动作|姿势|姿态|打斗|奔跑|跑步|跳起|跳跃|踢|挥|扭|转身|动态|重心|坐姿|站姿|躺|拥抱|抱住/],
  ['人体', /人体|身体|肌肉|肩|锁骨|腰|后背|背肌|胸|腿|手臂|胳膊|脖子|颈|骨盆|膝|[手双光赤]脚|脚[踝掌尖背趾跟]|体块|体型/],
  ['光影', /光影|光线|阴影|打光|[逆背]光|高光|明暗|黑白灰|影子|涂黑|网点|灰度|剪影|[暗亮]部/],
  ['透视', /透视|纵深|空间感|消失点|近大远小/],
  ['背景', /背景|场景|建筑|房间|街道|天空|室内|室外|道具/],
  ['衣服', /衣|裙|裤|褶|布料|袖|领口|披风|斗篷|帽子|盔甲|服装|西装/],
  ['头发', /头发|发丝|刘海|发型|发尾|马尾|辫/],
  ['特效', /特效|效果线|速度线|集中线|拟声|音效|爆炸|烟雾|火焰|水花|冲击/],
  ['台词', /台词|对白|对话|气泡|独白|旁白/],
  ['线条', /线条|勾线|笔触|线稿|排线|粗细/],
];
const autoTags = t => TAGS.filter(([, re]) => re.test(t || '')).map(x => x[0]);
const cleanTag = s => String(s ?? '').replace(/[\s#＃、,，;；|<>"]+/g, '').slice(0, 12);
const cleanTags = a => Array.isArray(a) ? [...new Set(a.slice(0, 30).map(cleanTag).filter(Boolean))] : undefined;

/* 有的打开方式不给用浏览器自带的加密接口，这时自己算，结果一样，两台设备才认得出是同一本 */
async function sha256(buf) {
  if (globalThis.crypto?.subtle) return crypto.subtle.digest('SHA-256', buf);
  const root = (p, n) => { const x = Math.pow(p, 1 / n); return Math.floor((x - Math.floor(x)) * 4294967296) >>> 0; }, H = [], K = [];
  for (let p = 2; K.length < 64; p++) { let prime = true; for (let i = 2; i * i <= p; i++) if (p % i === 0) { prime = false; break; } if (prime) { if (H.length < 8) H.push(root(p, 2)); K.push(root(p, 3)); } }
  const n = buf.byteLength, u = new Uint8Array(Math.ceil((n + 9) / 64) * 64), v = new DataView(u.buffer), w = new Uint32Array(64), rr = (x, k) => x >>> k | x << 32 - k;
  u.set(new Uint8Array(buf)); u[n] = 128; v.setUint32(u.length - 8, Math.floor(n / 536870912)); v.setUint32(u.length - 4, n << 3 >>> 0);
  for (let o = 0; o < u.length; o += 64) {
    for (let i = 0; i < 64; i++) w[i] = i < 16 ? v.getUint32(o + i * 4) : (rr(w[i - 2], 17) ^ rr(w[i - 2], 19) ^ w[i - 2] >>> 10) + w[i - 7] + (rr(w[i - 15], 7) ^ rr(w[i - 15], 18) ^ w[i - 15] >>> 3) + w[i - 16];
    let [a, b, c, d, e, f, g, h] = H;
    for (let i = 0; i < 64; i++) { const x = h + (rr(e, 6) ^ rr(e, 11) ^ rr(e, 25)) + (e & f ^ ~e & g) + K[i] + w[i] | 0, y = (rr(a, 2) ^ rr(a, 13) ^ rr(a, 22)) + (a & b ^ a & c ^ b & c) | 0; h = g; g = f; f = e; e = d + x | 0; d = c; c = b; b = a; a = x + y | 0; }
    [a, b, c, d, e, f, g, h].forEach((x, i) => { H[i] = H[i] + x | 0; });
  }
  const out = new DataView(new ArrayBuffer(32)); H.forEach((x, i) => out.setInt32(i * 4, x)); return out.buffer;
}
/* ---------- 本机存储：全部只在这台设备里 ----------
   file: 最近打开的那本漫画    books: <书id> 进度    marks: <id> 自己圈的    pics: <id> 截图
   guests: <书id>:<对方编号> 朋友的批注包 */
let idb = null, idbErr = '';
const STORES = ['file', 'books', 'marks', 'pics', 'guests'];
const idbReady = new Promise(res => {
  try {
    const r = indexedDB.open('manga-notes', 1);
    r.onupgradeneeded = () => { for (const s of STORES) r.result.createObjectStore(s); };
    r.onsuccess = () => { idb = r.result; res(); };
    r.onerror = r.onblocked = () => { idbErr = 'open'; res(); };
  } catch { idbErr = 'open'; res(); }
});
const idbDo = (store, mode, fn) => new Promise((res, rej) => {
  if (!idb) return rej(new Error('no idb'));
  const t = idb.transaction(store, mode), q = fn(t.objectStore(store));
  t.oncomplete = () => res(q && q.result); t.onerror = t.onabort = () => rej(t.error);
});
const put = (store, id, v) => idbDo(store, 'readwrite', s => s.put(v, id)).then(() => { if (idbErr === 'full') { idbErr = ''; foot(); } }, e => { idbErr = 'full'; foot(); throw e; });
const del = (store, id) => idbDo(store, 'readwrite', s => s.delete(id)).catch(() => {});
async function readAll(store) {
  const [k, v] = await Promise.all([idbDo(store, 'readonly', s => s.getAllKeys()), idbDo(store, 'readonly', s => s.getAll())]);
  return k.map((x, i) => [x, v[i]]);
}
const books = new Map(), marks = new Map(), pics = new Map(), guests = new Map();
const blobUrls = new Map();
const allMarks = book => [...marks].filter(([, d]) => !book || d.book === book).map(([id, d]) => ({ id, ...d }));
const docOf = id => marks.get(id);
function setMark(id, doc) { doc = { ...doc, ed: Date.now() }; marks.set(id, doc); put('marks', id, doc).catch(() => {}); foot(); }
// 有的浏览器不肯直接存图片和文件，就换成原始数据再存一次
const keepPic = (id, blob) => idbDo('pics', 'readwrite', s => s.put(blob, id)).catch(async () => put('pics', id, { buf: await blob.arrayBuffer() }));
function setPic(id, blob) { pics.set(id, blob); keepPic(id, blob).catch(() => {}); }
const keepFile = f => idbDo('file', 'readwrite', s => s.put(f, 'last')).catch(async e => { if (f.blob.size > 2e8) throw e; const buf = await f.blob.arrayBuffer(); return idbDo('file', 'readwrite', s => s.put({ id: f.id, name: f.name, buf }, 'last')); });
const lastFile = () => idbDo('file', 'readonly', s => s.get('last')).then(f => f && { ...f, blob: f.blob || new Blob([f.buf], { type: 'application/pdf' }) });
function foot() {
  const f = $('foot'), last = ls.get('backupAt') || 0, n = [...marks.values()].filter(m => (m.ed || m.at) > last).length;
  f.className = idbErr ? 'warn' : '';
  f.textContent = idbErr === 'open' ? '这个浏览器存不了内容，圈的东西关掉就没了。换一个浏览器打开，不要用无痕模式。非要在这里用，关掉前先在「圈过的」里把批注复制出来。'
    : idbErr === 'full' ? '这台设备的空间满了，刚圈的可能没存上。清出一点空间，再导出备份。'
    : '进度和批注只存在这台设备的这个浏览器里，不会上传。清除浏览器数据会一起清掉，请常导出备份。';
  $('bkn').textContent = n ? `有 ${n} 条批注还没备份。` : marks.size ? '批注都备份过了。' : '圈过的内容多了以后，记得来这里备份一次。';
}
document.addEventListener('visibilitychange', () => { if (document.hidden) saveProgress(true); else if (cur) awake(); });
addEventListener('pagehide', () => saveProgress(true));
async function connect() {
  await idbReady;
  try {
    for (const [s, m] of [['books', books], ['marks', marks], ['pics', pics], ['guests', guests]]) for (const [k, v] of await readAll(s)) if (!m.has(k)) m.set(k, v?.buf ? new Blob([v.buf], { type: 'image/jpeg' }) : v);
  } catch { idbErr ||= 'open'; }
  foot(); drawHome();
}
const loaded = connect();

/* ---------- 首页 ---------- */
let cachedId = null;
idbReady.then(() => lastFile()).then(f => {
  cachedId = f?.id || null; drawHome();
  // 正看着时网页被刷新或被系统收掉：自动回到那本。连着两次没开成就不再自动开，免得反复闪退
  const o = ls.get('open'); if (!f || !o || o.id !== f.id || cur || openSeq || Date.now() - o.at > 432e5 || o.tries > 1) return;
  ls.set('open', { ...o, tries: (o.tries || 0) + 1 }); openFile(f.blob, f.name, f.id);
}).catch(() => {});

function drawHome() {
  const list = [...books].filter(([, b]) => !b.hid).sort((a, b) => b[1].at - a[1].at);
  $('shelfs').hidden = !list.length;
  $('shelf').replaceChildren(...list.map(([id, b]) => {
    const row = el('div', 'book'), go = el('button', 'go'), n = allMarks(id).length;
    go.append(el('b', '', b.name), el('small', '', `看到第 ${b.page} 页，共 ${b.pages} 页` + (id === cachedId ? '，点一下接着看' : '')));
    go.onclick = () => reopen(id, b);
    row.append(go); const gs = guestsOf(id); if (gs.length) go.append(el('small', 'from', ` ${gs.map(g => g.from).join('、')}也圈过`));
    const m = el('button', 'pill', n ? `圈过 ${n} 处` : '没圈过'); m.onclick = () => openSheet(id); row.append(m);
    return row;
  }));
  const rec = allMarks().sort((a, b) => b.at - a.at).slice(0, 8);
  $('recents').hidden = !rec.length;
  if (!$('recent').contains(document.activeElement)) patchGrid($('recent'), rec, true);
}
async function reopen(id, b) {
  if (id === cachedId) {
    try { const f = await lastFile(); if (f?.id === id) return openFile(f.blob, f.name, id); } catch {}
  }
  $('msg').textContent = `请在「文件」里选《${b.name}》，会自动接到第 ${b.page} 页。`;
  $('file').click();
}
$('pick').onclick = () => $('file').click();
$('file').onchange = e => { const f = e.target.files[0]; e.target.value = ''; if (f) openFile(f, f.name.replace(/\.pdf$/i, '')); };

/* ---------- 圈过的列表 ---------- */
let sheetBook = null;
function openSheet(id) { sheetBook = id; $('sheet').hidden = false; $('sheet').scrollTop = 0; drawSheet(); }
$('shx').onclick = () => { $('sheet').hidden = true; sheetBook = null; };
$('hide').onclick = () => { const b = books.get(sheetBook); if (b) { const d = { ...b, hid: true }; books.set(sheetBook, d); put('books', sheetBook, d).catch(() => {}); } $('shx').click(); drawHome(); };
function drawSheet() {
  if (!sheetBook) return;
  const list = allMarks(sheetBook).sort((a, b) => a.page - b.page || a.at - b.at);
  $('sht').textContent = books.get(sheetBook)?.name || cur?.name || '圈过的';
  $('empty').hidden = !!list.length; drawGuests(); $('hide').hidden = !!cur || !books.has(sheetBook);
  patchGrid($('marks'), list, false);
}
function patchGrid(box, list, brief) {        // 就地更新，正在写字的那格不动
  const old = new Map([...box.children].map(c => [c.dataset.id, c])), keep = new Set(list.map(m => m.id));
  for (const [id, c] of old) if (!keep.has(id)) c.remove();
  list.forEach((m, i) => {
    let c = old.get(m.id);
    if (!c) {
      c = el('div', 'mk'); c.dataset.id = m.id;
      const pic = el('button', 'pic'), meta = el('div', 'meta'), p = el('span');
      pic.append(el('div', 'ph')); meta.append(p);
      const t = el('textarea'); t.rows = 1; t.placeholder = '补一句'; t.id = box.id + '-' + m.id;
      t.oninput = () => { clearTimeout(t._t); t._t = setTimeout(() => setNote(m.id, t.value), 600); };
      t.onblur = () => { clearTimeout(t._t); setNote(m.id, t.value); };
      if (!brief) {
        const d = el('button', '', '删掉');
        d.onclick = () => { if (d.dataset.sure) removeMark(m.id); else { d.dataset.sure = 1; d.textContent = '确定删？'; setTimeout(() => { d.textContent = '删掉'; delete d.dataset.sure; }, 3000); } };
        meta.append(d);
        pic.onclick = () => { if (cur?.id === sheetBook) { $('shx').click(); go(m.page); } };
        pic.setAttribute('aria-label', `第 ${m.page} 页`);
      } else pic.onclick = () => openSheet(m.book);
      c.append(pic, meta, t);
    }
    c.querySelector('.meta span').textContent = brief ? `${m.bookName}，第 ${m.page} 页` : `第 ${m.page} 页`;
    const t = c.querySelector('textarea'); if (document.activeElement !== t && t.value !== (m.note || '')) t.value = m.note || '';
    const src = picUrl(m), pic = c.querySelector('.pic');
    if (src && c.dataset.src !== src) {
      c.dataset.src = src; const im = el('img'); im.alt = ''; im.loading = 'lazy';
      im.onerror = () => im.replaceWith(el('div', 'ph')); im.src = src; pic.replaceChildren(im);
    }
    if (!brief) gridTags(c, m.id);
    if (box.children[i] !== c) box.insertBefore(c, box.children[i] || null);
  });
}
function picUrl(m) {
  const b = pics.get(m.id); if (!b) return null;
  const u = blobUrls.get(m.id); if (u?.b === b) return u.url; if (u) URL.revokeObjectURL(u.url);
  const url = URL.createObjectURL(b); blobUrls.set(m.id, { b, url }); return url;
}
function setNote(id, note) { const d = docOf(id); if (!d || (d.note || '') === note) return; setMark(id, { ...d, note }); caption(); showTags(id); }
function removeMark(id) {
  if (!marks.delete(id)) return; pics.delete(id); del('marks', id); del('pics', id); foot();
  drawSheet(); drawHome(); caption(); if (cur) for (const p of cur.els.values()) drawMarks(p);
}

/* ---------- 打开 PDF：按需分块读，不整本装进内存 ---------- */
let cur = null, openSeq = 0;
class FileRange extends pdfjs.PDFDataRangeTransport {
  constructor(file) { super(file.size, null); this.file = file; this.read = 0; }
  requestDataRange(a, b) { this.read += b - a; this.file.slice(a, b).arrayBuffer().then(x => this.onDataRange(a, new Uint8Array(x)), e => fail(e)); }
}
function load(file) {
  const range = new FileRange(file);
  const task = pdfjs.getDocument({ range, length: file.size, rangeChunkSize: 1 << 19, disableAutoFetch: true, disableStream: true, isEvalSupported: false });
  return { range, task };
}
async function bookId(file) {                 // 文件名不同也认得出：看大小和头、中、尾三段内容
  const n = 1 << 17, mid = Math.floor(file.size / 2);
  const buf = await new Blob([String(file.size), file.slice(0, n), file.slice(mid, mid + n), file.slice(Math.max(0, file.size - n))]).arrayBuffer();
  return [...new Uint8Array(await sha256(buf))].slice(0, 12).map(b => b.toString(16).padStart(2, '0')).join('');
}
function fail(e) {
  console.error('open failed', e);
  const t = e?.name === 'PasswordException' ? '这个 PDF 有密码，暂时打不开。' : e?.name === 'InvalidPDFException' ? '这个文件不是完整的 PDF，打不开。如果在 iCloud 里，先等它下载完再试。' : '打不开这个文件：' + (e?.message || e);
  if (cur?.ready) return;
  $('load').hidden = false; $('loadt').textContent = t;
}
async function openFile(file, name, known) {
  const seq = ++openSeq;
  rd.hidden = false; $('load').hidden = false; $('loadt').textContent = '正在打开…'; bars(false); setDraw(false); closeNote();
  try {
    const id = known || await bookId(file);
    const { range, task } = load(file), pdf = await task.promise;
    if (seq !== openSeq) { task.destroy(); return; }
    const p1 = await pdf.getPage(1), v = p1.getViewport({ scale: 1 });
    await loaded;
    if (seq !== openSeq) { task.destroy(); return; }
    const last = books.get(id);
    cur = { id, name, file, pdf, range, task, pages: pdf.numPages, asp: v.height / v.width, els: new Map(), sizes: new Map([[1, v.height / v.width]]),
      page: clamp(last?.page || 1, 1, pdf.numPages), frac: last?.frac || 0, at: last?.at || 0,
      mode: last?.mode || (v.height / v.width > 2.2 ? 'scroll' : 'rtl'), ready: false, far: last?.far || last?.page || 1 };
    $('name').textContent = name; $('seek').max = cur.pages; $('mode').value = cur.mode;
    await layout();
    cur.ready = true; $('load').hidden = true; bars(!last);
    saveProgress(); caption(); awake();
    const c0 = cur; setTimeout(() => { if (cur === c0) ls.set('open', { id, at: Date.now(), tries: 0 }); }, 8000); ls.set('open', { id, at: Date.now(), tries: ls.get('open')?.id === id ? ls.get('open').tries || 0 : 0 });
    if (!known && file.size < 8e8) keepFile({ id, name, blob: file }).then(() => { cachedId = id; drawHome(); }).catch(() => {});
  } catch (e) { if (seq === openSeq) fail(e); }
}
function recycle() {                          // 读得太多时换一个新的解析器，把占用的内存还给手机；先关旧的再开新的，避免两份叠在一起
  const c = cur; if (!c || c.range.read < 8e7 || c.recycling) return;
  c.recycling = true; const old = c.task;
  c.pdf = (async () => { await old.destroy().catch(() => {}); const n = load(c.file); c.task = n.task; c.range = n.range; if (cur !== c) { n.task.destroy(); throw new Error('closed'); } return n.task.promise; })();
  c.pdf.catch(() => {}).finally(() => { c.recycling = false; });
}
function closeBook() {
  commit(); closeNote(); closeCard(); saveProgress(true); openSeq++; ls.set('open', null);
  if (cur) { for (const p of cur.els.values()) drop(p); cur.task.destroy(); cur = null; } wl?.release?.().catch(() => {}); wl = null;
  zoomer.replaceChildren(); rd.hidden = true; $('msg').textContent = '选一个 PDF 文件。漫画只留在这台设备上，不会上传。'; drawHome();
}
$('back').onclick = $('cancel').onclick = closeBook;

/* ---------- 进度 ---------- */
let progT = 0;
function saveProgress(now) {
  const c = cur; if (!c?.ready) return;
  const key = c.page + ':' + c.frac.toFixed(2) + c.mode;
  if (key !== c.key) {
    c.key = key; c.far = Math.max(c.far, c.page);
    c.doc = { name: c.name, pages: c.pages, page: c.page, far: c.far, frac: +c.frac.toFixed(3), mode: c.mode, at: Date.now() }; books.set(c.id, c.doc);
  }
  clearTimeout(progT);
  const write = () => { if (c.sent !== c.doc) { c.sent = c.doc; put('books', c.id, c.doc).catch(() => { c.sent = null; }); } };
  if (now) write(); else progT = setTimeout(write, 600);
}

/* ---------- 排版和渲染 ---------- */
const dpr = () => Math.min(3, devicePixelRatio || 1);
const paged = () => cur.mode !== 'scroll';
function makePage(i) {
  const e = el('div', 'pg'), svg = document.createElementNS(NS, 'svg');
  svg.setAttribute('viewBox', '0 0 1 1'); svg.setAttribute('preserveAspectRatio', 'none'); e.append(svg); e.dataset.p = i;
  const p = { i, e, svg, tiles: new Map(), gen: 0 };
  cur.els.set(i, p); drawMarks(p); return p;
}
async function getPage(i, c = cur) { for (let t = 0; ; t++) try { return await (await c.pdf).getPage(i); } catch (e) { if (t || cur !== c) throw e; await wait(50); } }
async function measure(i) { if (!cur.sizes.has(i)) { const c = cur, v = (await getPage(i)).getViewport({ scale: 1 }); c.sizes.set(i, v.height / v.width); } return cur?.sizes.get(i); }
const TILE = 1.7;                             // 很长的条漫切成几段画，避免超过手机画布上限
const tileCount = a => Math.max(1, Math.ceil(a / TILE));
async function paint(p, from = 0, to = 99, again = false) {
  const c = cur; if (!c) return;
  const gen = p.gen, a = await measure(p.i); if (cur !== c || gen !== p.gen) return;
  const n = tileCount(a), css = p.e.clientWidth; if (!css) return;
  for (let k = Math.max(0, from); k <= Math.min(n - 1, to); k++) {
    if (cur !== c || gen !== p.gen) return;
    if (p.tiles.has(k)) continue;
    let w = css * dpr() * (c.mode !== 'scroll' ? 1.5 : 1.15); w = Math.round(Math.min(w, Math.sqrt(5e6 / (a / n)), 2600));
    const cv = el('canvas'); cv.style.top = k / n * 100 + '%'; cv.style.height = 100 / n + '%';
    const t = { cv, task: null }; p.tiles.set(k, t);
    try {
      const pg = await getPage(p.i); if (cur !== c || p.tiles.get(k) !== t) return;
      const s = w / pg.getViewport({ scale: 1 }).width, H = w * a, h = Math.ceil(H / n);
      cv.width = w; cv.height = h;
      t.task = pg.render({ canvasContext: cv.getContext('2d', { alpha: false }), viewport: pg.getViewport({ scale: s, offsetY: -H * k / n }) });
      await t.task.promise; if (p.tiles.get(k) === t) p.e.insertBefore(cv, p.svg);
      t.task = null; pg.cleanup();
    } catch (e) { if (p.tiles.get(k) === t) p.tiles.delete(k); if (e?.name !== 'RenderingCancelledException') { console.warn('render', p.i, e); if (!again) setTimeout(() => cur === c && gen === p.gen && paint(p, k, k, true), 400); } cv.width = cv.height = 0; }
  }
}
function dropTile(p, k) { const t = p.tiles.get(k); p.tiles.delete(k); t.task?.cancel(); t.cv.remove(); if (!t.task) t.cv.width = t.cv.height = 0; }
function drop(p) { p.gen++; for (const k of [...p.tiles.keys()]) dropTile(p, k); }

let laySeq = 0;
async function layout() {
  const c = cur; if (!c) return; laySeq++;
  for (const p of c.els.values()) drop(p); c.els.clear(); zoomer.replaceChildren(); zoom(1, 0, 0);
  const z = paged() ? 1 : c.zs || 1, zs = zoomer.style; zs.width = z > 1 ? Math.min(900, stage.clientWidth) * z + 'px' : ''; zs.maxWidth = z > 1 ? 'none' : ''; stage.classList.toggle('wide', z > 1);
  stage.classList.toggle('scroll', !paged()); $('seek').dir = c.mode === 'rtl' ? 'rtl' : 'ltr';
  if (paged()) return showPaged();
  for (let i = 1; i <= c.pages; i++) { const p = makePage(i); p.e.style.aspectRatio = 1 / (c.sizes.get(i) || c.asp); zoomer.append(p.e); }
  await fixSize(c.els.get(c.page)); if (cur !== c) return;
  const e = c.els.get(c.page).e; stage.scrollTop = e.offsetTop + c.frac * e.offsetHeight; stage.scrollLeft = (stage.scrollWidth - stage.clientWidth) / 2; label(); await scrolled();
}
async function showPaged() {
  const c = cur, seq = laySeq, W = stage.clientWidth, H = stage.clientHeight, want = [c.page, ...(c.fwd === false ? [c.page - 1, c.page + 1] : [c.page + 1, c.page - 1])].filter(i => i >= 1 && i <= c.pages);
  label();
  for (const [i, p] of c.els) if (!want.includes(i)) { drop(p); p.e.remove(); c.els.delete(i); } else p.e.style.visibility = i === c.page ? '' : 'hidden';
  for (const i of want) {
    let a; try { a = await measure(i); } catch (e) { console.warn(e); continue; }
    if (cur !== c || seq !== laySeq || !paged()) return;
    if (Math.abs(i - c.page) > 1) continue;
    const p = c.els.get(i) || makePage(i), w = Math.min(W, H / a), s = p.e.style;
    s.width = w + 'px'; s.height = w * a + 'px'; s.left = (W - w) / 2 + 'px'; s.top = (H - w * a) / 2 + 'px'; s.visibility = i === c.page ? '' : 'hidden';
    if (i === c.page) { c.side = (W - w) / 2; caption(); }
    if (!p.e.parentNode) zoomer.append(p.e);
    await paint(p); if (cur !== c || seq !== laySeq) return;
  }
  recycle();
}
async function fixSize(p) {                   // 补上真实页高，同时保持眼前的画面不跳
  if (!p || p.fixed) return; const c = cur, a = await measure(p.i); if (cur !== c || p.fixed) return; p.fixed = true;
  const below = p.e.offsetTop + p.e.offsetHeight <= stage.scrollTop, h = p.e.offsetHeight;
  p.e.style.aspectRatio = 1 / a; if (below) stage.scrollTop += p.e.offsetHeight - h;
}
let scRaf = 0;
stage.addEventListener('scroll', () => { closeCard(); if (cur && !paged() && !scRaf) scRaf = requestAnimationFrame(() => { scRaf = 0; scrolled(); }); }, { passive: true });
async function scrolled() {
  const c = cur; if (!c || paged()) return;
  const y = stage.scrollTop, H = stage.clientHeight; let a = 1, b = c.pages;
  while (a < b) { const m = (a + b + 1) >> 1; c.els.get(m).e.offsetTop <= y + 2 ? a = m : b = m - 1; }
  const e = c.els.get(a).e; c.frac = clamp((y - e.offsetTop) / e.offsetHeight, 0, .999);
  if (c.page !== a) { if (c.ready) commit(); c.page = a; }
  label(); if (c.ready) saveProgress();
  const near = [];
  for (let i = Math.max(1, a - 2); i <= Math.min(c.pages, a + 6); i++) { const p = c.els.get(i); if (p.e.offsetTop > y + H * 2.2) break; near.push(p); }
  for (const p of c.els.values()) if (p.tiles.size) {
    const n = tileCount(c.sizes.get(p.i) || c.asp), h = p.e.offsetHeight / n;
    for (const k of [...p.tiles.keys()]) { const t = p.e.offsetTop + k * h; if (t + h < y - H * 1.6 || t > y + H * 2.8) dropTile(p, k); }
  }
  for (const p of near) {
    await fixSize(p).catch(() => {}); if (cur !== c || paged()) return;
    const n = tileCount(c.sizes.get(p.i) || c.asp), h = p.e.offsetHeight / n, top = stage.scrollTop - p.e.offsetTop;
    const k0 = Math.floor((top - H * .8) / h), k1 = Math.floor((top + H * 2) / h);
    if (k1 >= 0 && k0 < n) paint(p, k0, k1);
  }
  recycle();
}
function label() { $('num').textContent = `${cur.page} / ${cur.pages}`; $('seek').value = cur.page; caption(); }
function go(i, frac = 0) {
  const c = cur; if (!c || i < 1 || i > c.pages) return false;
  commit(); if (document.activeElement !== $('note')) closeNote();
  closeCard(); c.fwd = i >= c.page; c.page = i; c.frac = frac;
  if (paged()) { laySeq++; zoom(1, 0, 0); showPaged(); } else { const e = c.els.get(i).e; stage.scrollTop = e.offsetTop + frac * e.offsetHeight; scrolled(); }
  saveProgress(); return true;
}
$('seek').oninput = e => { $('num').textContent = `${e.target.value} / ${cur.pages}`; };
$('seek').onchange = e => go(+e.target.value);
$('mode').onchange = e => { commit(); cur.mode = e.target.value; cur.frac = 0; cur.zs = 1; layout(); saveProgress(); };
let rsT = 0, lastW = 0;
new ResizeObserver(() => {
  if (!cur?.ready) return; const key = stage.clientWidth + (paged() ? 'x' + stage.clientHeight : '');
  if (key === lastW) return; const first = !lastW; lastW = key; if (first || document.activeElement === $('note')) return;
  clearTimeout(rsT); rsT = setTimeout(() => cur && layout(), 200);
}).observe(stage);

/* ---------- 菜单、缩放 ---------- */
function bars(on) { $('top').hidden = $('bot').hidden = !on; rd.classList.toggle('bars', on); }
$('list').onclick = () => { commit(); closeNote(); openSheet(cur.id); };
let Z = { s: 1, x: 0, y: 0 };
function zoom(s, x, y) {
  s = clamp(s, 1, 5); const W = stage.clientWidth, H = stage.clientHeight;
  Z = { s, x: clamp(x, W - W * s, 0), y: clamp(y, H - H * s, 0) };
  zoomer.style.setProperty('--sw', 3.5 / s); zoomer.style.transform = s === 1 ? '' : `translate(${Z.x}px,${Z.y}px) scale(${s})`; caption();
}

/* ---------- 手势：单指翻页、双指缩放；点了「圈」或用笔就是画 ---------- */
let drawOn = false, penAt = 0, stroke = null, g = null, tapT = 0, lastTap = 0;
const pts = new Map();
function setDraw(on) { drawOn = on; rd.classList.toggle('draw', on); $('circ').setAttribute('aria-pressed', on); }
$('circ').onclick = () => { if (drawOn) commit(); else { bars(false); closeNote(); } setDraw(!drawOn); };
const isPen = e => e.pointerType === 'pen';

stage.addEventListener('touchstart', e => { if (cur && !paged() && (drawOn || [...e.changedTouches].some(t => t.touchType === 'stylus'))) e.preventDefault(); }, { passive: false });
stage.addEventListener('pointerdown', e => {
  if (!cur?.ready || (e.button > 0)) return;
  if (isPen(e)) penAt = Date.now(); else if (e.pointerType === 'touch' && (stroke?.pen || Date.now() - penAt < 700)) return;  // 画的时候手掌不算
  pts.set(e.pointerId, { x: e.clientX, y: e.clientY });
  if (isPen(e) || (drawOn && pts.size === 1)) return begin(e);
  if (stroke && pts.size === 2) { stroke.path.remove(); stroke = null; }
  if (!paged()) { g = { x: e.clientX, y: e.clientY, t: Date.now(), many: pts.size > 1 }; return; }
  try { stage.setPointerCapture(e.pointerId); } catch {}
  if (pts.size === 2) { const [a, b] = [...pts.values()]; g = { pinch: true, d: Math.hypot(a.x - b.x, a.y - b.y) || 1, cx: (a.x + b.x) / 2, cy: (a.y + b.y) / 2, z: { ...Z } }; zoomer.style.transition = ''; }
  else if (pts.size === 1) g = { x: e.clientX, y: e.clientY, t: Date.now(), z: { ...Z }, dx: 0 };
});
stage.addEventListener('pointermove', e => {
  if (stroke?.id === e.pointerId) return extend(e);
  const p = pts.get(e.pointerId); if (!p || !g) return; p.x = e.clientX; p.y = e.clientY;
  if (!paged()) return;
  if (g.pinch) {
    if (pts.size < 2) return; const [a, b] = [...pts.values()], cx = (a.x + b.x) / 2, cy = (a.y + b.y) / 2;
    const s = clamp(g.z.s * Math.hypot(a.x - b.x, a.y - b.y) / g.d, 1, 5), r = s / g.z.s, o = stage.getBoundingClientRect();
    zoom(s, cx - o.left - (g.cx - o.left - g.z.x) * r, cy - o.top - (g.cy - o.top - g.z.y) * r); return;
  }
  g.dx = p.x - g.x; g.dy = p.y - g.y;
  if (Z.s > 1) zoom(Z.s, g.z.x + g.dx, g.z.y + g.dy); else if (Math.abs(g.dx) > 8) zoomer.style.transform = `translateX(${g.dx}px)`;
});
function up(e) {
  if (stroke?.id === e.pointerId) { pts.delete(e.pointerId); return e.type === 'pointercancel' && !stroke.pen ? (stroke.path.remove(), stroke = null) : finish(); }
  if (!pts.delete(e.pointerId) || !g) return;
  const G = g; if (G.pinch) { if (!pts.size) g = null; return; }
  if (pts.size) return; g = null;
  if (paged() && Z.s === 1) zoomer.style.transform = '';
  if (e.type === 'pointercancel' || G.many) return;
  const dx = e.clientX - G.x, dy = e.clientY - G.y;
  if (Math.hypot(dx, dy) < 10 && Date.now() - G.t < 500) return tap(e.clientX, e.clientY);
  if (paged() && Z.s === 1 && Math.abs(dx) > 40 && Math.abs(dx) > Math.abs(dy)) turn((dx > 0) === (cur.mode === 'rtl') ? 1 : -1);
}
stage.addEventListener('pointerup', up); stage.addEventListener('pointercancel', up);
function turn(d) { if (!go(cur.page + d) && d > 0) bars(true); }
function tap(x, y) {
  if (!$('noteb').hidden) return closeNote();
  if (tapMark(x, y)) return;
  const r = (x - stage.getBoundingClientRect().left) / stage.clientWidth;
  if (paged() && Z.s === 1 && (r < .3 || r > .7)) { if (!$('top').hidden) return bars(false); return turn((r < .3) === (cur.mode === 'rtl') ? 1 : -1); }
  const now = Date.now();
  if (paged() && now - lastTap < 280) { clearTimeout(tapT); lastTap = 0; return Z.s > 1 ? zoom(1, 0, 0) : zoom(2.2, -x * 1.2, -y * 1.2); }
  lastTap = now; tapT = setTimeout(() => cur && bars($('top').hidden), paged() ? 290 : 0);
}
addEventListener('keydown', e => {
  if (!cur || !$('sheet').hidden || /TEXTAREA|INPUT|SELECT/.test(e.target.tagName)) return;
  const l = cur.mode === 'rtl' ? 1 : -1;
  if (e.key === 'ArrowLeft') go(cur.page + l); else if (e.key === 'ArrowRight') go(cur.page - l); else if (e.key === 'Escape') setDraw(false);
});

/* ---------- 圈画 ---------- */
let pend = null, pendT = 0;                   // 停笔一小会儿才算圈完，所以多笔会并成一条
const parse = s => s.split(';').filter(Boolean).map(k => k.split(' ').map(p => p.split(',').map(Number)));
const pathD = pts => 'M' + pts.map(p => p.join(' ')).join('L') + (pts.length === 1 ? 'l.0001 0' : '');
const addPath = (p, d) => { const e = document.createElementNS(NS, 'path'); e.setAttribute('d', d); p.svg.append(e); return e; };
function drawMarks(p) {
  p.svg.replaceChildren();
  for (const m of allMarks(cur.id)) if (m.page === p.i) for (const k of parse(m.strokes || '')) addPath(p, pathD(k));
  for (const m of guestMarks(cur.id, p.i)) for (const k of parse(m.strokes)) if (k.length && k.every(q => q.length === 2 && q.every(isFinite))) addPath(p, pathD(k)).style.stroke = m.color;
  if (pend?.p.i === p.i) { pend.p = p; for (const k of pend.strokes) addPath(p, pathD(k)); }
  if (stroke?.p === p) p.svg.append(stroke.path);
  caption();
}
function at(p, e) { const r = p.e.getBoundingClientRect(); return [+clamp((e.clientX - r.left) / r.width, 0, 1).toFixed(4), +clamp((e.clientY - r.top) / r.height, 0, 1).toFixed(4)]; }
function begin(e) {
  let p = paged() ? cur.els.get(cur.page) : null;
  if (!p) { const n = document.elementsFromPoint(e.clientX, e.clientY).find(n => n.classList?.contains('pg')); p = n && cur.els.get(+n.dataset.p); }
  if (!p) return; e.preventDefault(); clearTimeout(pendT);
  if (pend && pend.p !== p) commit();
  try { stage.setPointerCapture(e.pointerId); } catch {}
  const pen = isPen(e), a = at(p, e);
  stroke = { id: e.pointerId, p, pen, pts: [a], path: addPath(p, pathD([a])) };
}
function extend(e) {
  if (stroke.pen) penAt = Date.now();
  const co = e.getCoalescedEvents?.() || [];
  for (const c of co.length ? co : [e]) { const a = at(stroke.p, c), l = stroke.pts.at(-1); if (Math.hypot(a[0] - l[0], a[1] - l[1]) > .002) stroke.pts.push(a); }
  stroke.path.setAttribute('d', pathD(stroke.pts));
}
const bbox = ks => { const x = ks.flat().map(p => p[0]), y = ks.flat().map(p => p[1]); return [Math.min(...x), Math.min(...y), Math.max(...x), Math.max(...y)]; };
function finish() {
  const s = stroke; stroke = null; if (s.pen) penAt = Date.now();
  const b = bbox([s.pts]);
  if (!pend && Math.max(b[2] - b[0], b[3] - b[1]) < .02) { s.path.remove(); return; }   // 误点不算
  if (!pend) {
    // 用笔接着写：上一条的小框还在、同一页，就并进上一条
    const id = s.pen && !$('noteb').hidden && note.id, d = id && docOf(id);
    pend = d && d.page === s.p.i ? { p: s.p, strokes: parse(d.strokes), id } : { p: s.p, strokes: [] };
  }
  pend.strokes.push(s.pts); pend.pen = s.pen; pend.p = s.p;
  clearTimeout(pendT); pendT = setTimeout(commit, s.pen ? 1500 : 900);
}
async function commit() {
  clearTimeout(pendT); if (!pend || stroke) return;
  const { p, strokes, id: old } = pend, c = cur; pend = null; setDraw(false);
  const a = c.sizes.get(p.i) || c.asp, b = bbox(strokes);     // 留一圈边；太小的圈至少带上三分之一页宽
  const grow = (lo, hi, pad, min) => { let l = lo - pad, h = hi + pad; const m = (min - (h - l)) / 2; if (m > 0) { l -= m; h += m; } if (l < 0) { h -= l; l = 0; } if (h > 1) { l -= h - 1; h = 1; } return [Math.max(0, l), h]; };
  const [x0, x1] = grow(b[0], b[2], .09, .4), [y0, y1] = grow(b[1], b[3], .09 / a, Math.min(1, .3 / a));
  const id = old || newId(), was = old && docOf(old);
  const doc = { note: '', at: Date.now(), ...was, book: c.id, bookName: c.name, page: p.i,
    strokes: strokes.map(k => k.map(q => q.join(',')).join(' ')).join(';'), box: [x0, y0, x1 - x0, y1 - y0].map(n => n.toFixed(4)).join(',') };
  if ($('note').value && note.id === id) doc.note = $('note').value;
  setMark(id, doc);   // 先记下圈，再补截图
  openNote(id, p.i); if (cur === c) for (const q of c.els.values()) if (q.i === p.i) drawMarks(q);
  try {
    const shoot = () => crop(c, p.i, x0, y0, x1 - x0, y1 - y0, a), blob = await shoot().catch(() => wait(600).then(shoot)), o = docOf(id);
    if (blob && o && o.strokes === doc.strokes) { setPic(id, blob); drawHome(); }
  } catch (e) { console.warn('crop', e); }
}
async function crop(c, i, x, y, w, h, a) {
  const pg = await getPage(i, c), base = pg.getViewport({ scale: 1 }).width;
  const W = Math.min(1800, 1500 / Math.max(w, h * a)), cv = el('canvas');
  cv.width = Math.round(W * w); cv.height = Math.round(W * a * h);
  await pg.render({ canvasContext: cv.getContext('2d', { alpha: false }), viewport: pg.getViewport({ scale: W / base, offsetX: -W * x, offsetY: -W * a * y }) }).promise;
  const blob = await new Promise(r => cv.toBlob(r, 'image/jpeg', .85)); cv.width = cv.height = 0; return blob;
}

/* ---------- 留一句话：不理它 7 秒后自己收起 ---------- */
let note = {}, noteAnim = null;
function openNote(id, page) {
  if (note.id !== id || $('noteb').hidden) $('note').value = docOf(id)?.note || '';
  note = { id }; closeCard(); $('undo').hidden = false; $('saved').textContent = `第 ${page} 页记下了`; $('noteb').hidden = false; chipRow($('ntags'), id, $('note').value); $('ntags').scrollLeft = 0; $('note').style.height = ''; bars(false); fade();
}
function fade() {
  noteAnim?.cancel(); $('life').hidden = false;
  noteAnim = $('life').animate([{ transform: 'scaleX(1)' }, { transform: 'scaleX(0)' }], { duration: 7000, fill: 'forwards' });
  noteAnim.onfinish = () => { if (!$('noteb').contains(document.activeElement) || document.activeElement.tagName === 'BUTTON') closeNote(); };
}
function closeNote() {
  if ($('noteb').hidden) return; clearTimeout(note.t); noteAnim?.cancel();
  $('noteb').hidden = true; if (note.id) setNote(note.id, $('note').value.trim()); $('note').blur(); note = {};
}
$('note').onfocus = () => { noteAnim?.cancel(); $('life').hidden = true; };
$('note').onblur = () => { if (!$('noteb').hidden) fade(); };
$('note').oninput = e => { const t = e.target, id = note.id; t.style.height = 'auto'; t.style.height = t.scrollHeight + 'px'; if (id) chipRow($('ntags'), id, t.value); clearTimeout(note.t); note.t = setTimeout(() => setNote(id, t.value.trim()), 700); };
$('ok').onclick = closeNote;
$('undo').onclick = () => { const id = note.id; $('note').value = ''; note = {}; $('noteb').hidden = true; noteAnim?.cancel(); removeMark(id); };


/* ---------- 批注气泡：每句话放在自己的圈旁边 ---------- */
let marksOn = ls.get('marksOn') !== false, wl = null, capRaf = 0, cardOf = [];
function showMarks(on) { marksOn = on; ls.set('marksOn', on); rd.classList.toggle('nomarks', !on); $('eye').textContent = on ? '隐藏批注' : '显示批注'; $('eye').setAttribute('aria-pressed', on); if (!on) closeCard(); caption(); }
$('eye').onclick = () => showMarks(!marksOn);
function pageMarks(i) {                       // 这一页两个人的圈，带上名字、颜色和范围
  const gs = guestMarks(cur.id, i), mine = allMarks(cur.id).filter(m => m.page === i).sort((a, b) => a.at - b.at).map(m => ({ ...m, mine: true, who: gs.length ? '我' : '', color: '#ff3b2b' }));
  return [...mine, ...gs.map((m, k) => ({ ...m, id: `g${k}-${m.at}` }))].map(m => { const ks = parse(m.strokes || '').filter(k => k.every(q => q.length === 2 && q.every(isFinite))); return ks.length ? { ...m, ks, b: bbox(ks) } : null; }).filter(Boolean);
}
function caption() { if (!capRaf) capRaf = requestAnimationFrame(() => { capRaf = 0; if (cur?.ready) layNotes(); }); }
const over = (a, b) => Math.max(0, Math.min(a[2], b[2]) - Math.max(a[0], b[0])) * Math.max(0, Math.min(a[3], b[3]) - Math.max(a[1], b[1]));
function layNotes() {
  const c = cur, S = stage.getBoundingClientRect(), z = paged() ? Z.s : 1;
  for (const p of c.els.values()) {
    const near = paged() ? p.i === c.page : Math.abs(p.i - c.page) < 4; if (!near) continue;
    const list = marksOn ? pageMarks(p.i).filter(m => (m.note || '').trim()) : [], W = p.e.clientWidth, H = p.e.clientHeight, R = p.e.getBoundingClientRect(); if (!W || !H) continue;
    const pad = 8 / z, px = (v, o) => (v - o) / z, area = [px(S.left, R.left) + pad, paged() ? px(S.top, R.top) + pad : pad, px(S.right, R.left) - pad, paged() ? px(S.bottom, R.top) - pad : H - pad];
    const key = JSON.stringify([W, H, z, area.map(Math.round), list.map(m => [m.who, m.color, m.note, m.b])]); if (p.nkey === key) continue; p.nkey = key;
    if (!p.nb) { p.nb = el('div', 'nb'); p.e.append(p.nb); } p.nb.replaceChildren(); if (!list.length) continue;
    const ln = document.createElementNS(NS, 'svg'); ln.setAttribute('viewBox', `0 0 ${W} ${H}`); p.nb.append(ln);
    const box = m => [m.b[0] * W, m.b[1] * H, m.b[2] * W, m.b[3] * H], rings = pageMarks(p.i).map(m => [m, box(m)]), placed = [];
    if (paged()) { const r = $('circ').getBoundingClientRect(); placed.push([px(r.left, R.left), px(r.top, R.top), px(r.right, R.left), px(r.bottom, R.top)]); }   // 别压住「圈」按钮
    for (const m of list.sort((a, b) => a.b[1] - b.b[1])) {
      const t = el('p', 'nt'); if (m.who) { const n = el('b', '', m.who); n.style.color = m.color; t.append(n); } t.append(el('span', '', m.note.trim()));
      t.style.borderColor = m.color; t.style.maxWidth = clamp(S.width * .4, 140, 230) + 'px'; t.dataset.id = m.id; p.nb.append(t);
      const w = t.offsetWidth / z, h = t.offsetHeight / z, [x0, y0, x1, y1] = box(m), cx = (x0 + x1) / 2, cy = (y0 + y1) / 2, g = 10 / z, spots = [];
      for (const y of [cy - h / 2, y0, y1 - h, y0 - h - g, y1 + g, cy - h * 1.6, cy + h * .6]) for (const x of [x1 + g, x0 - w - g, W + g, -w - g, cx - w / 2]) spots.push([x, y]);
      let best = null, bc = Infinity;
      for (const [x, y] of spots) {
        const X = clamp(x, area[0], Math.max(area[0], area[2] - w)), Y = clamp(y, area[1], Math.max(area[1], area[3] - h)), q = [X, Y, X + w, Y + h];
        const dx = Math.max(x0 - q[2], q[0] - x1, 0), dy = Math.max(y0 - q[3], q[1] - y1, 0);
        const cost = placed.reduce((s, o) => s + over(q, o) * 12, 0) + rings.reduce((s, [r, o]) => s + over(q, o) * (r.id === m.id ? 5 : 4), 0) + over(q, [0, 0, W, H]) * .5 + Math.hypot(dx, dy) * w * .08;
        if (cost < bc) { bc = cost; best = q; }
      }
      placed.push(best); t.style.left = best[0] + 'px'; t.style.top = best[1] + 'px'; t.style.transform = `scale(${1 / z})`;
      const sx = clamp(cx, best[0], best[2]), sy = clamp(cy, best[1], best[3]), rx = (x1 - x0) / 2 || 1, ry = (y1 - y0) / 2 || 1, k = Math.hypot((sx - cx) / rx, (sy - cy) / ry);
      if (k > 1) { const e = document.createElementNS(NS, 'path'); e.setAttribute('d', `M${sx} ${sy}L${cx + (sx - cx) / k} ${cy + (sy - cy) / k}`); e.style.stroke = m.color; ln.append(e); }
    }
  }
}
function marksAt(x, y) {                      // 点到了哪几个圈（或气泡）；两个人圈同一处就一起给
  if (!marksOn) return [];
  const hit = (r, d = 0) => x >= r.left - d && x <= r.right + d && y >= r.top - d && y <= r.bottom + d;
  for (const p of cur.els.values()) {
    if (paged() ? p.i !== cur.page : Math.abs(p.i - cur.page) > 6) continue;
    const list = pageMarks(p.i), t = [...(p.nb?.querySelectorAll('.nt') || [])].find(n => hit(n.getBoundingClientRect())); if (t) return list.filter(m => m.id === t.dataset.id);
    const R = p.e.getBoundingClientRect(); if (!hit(R, 12)) continue;
    const got = list.filter(m => {
      const [x0, y0, x1, y1] = [m.b[0] * R.width + R.left, m.b[1] * R.height + R.top, m.b[2] * R.width + R.left, m.b[3] * R.height + R.top];
      if (!hit({ left: x0, top: y0, right: x1, bottom: y1 }, 16)) return false;
      if ((x1 - x0) * (y1 - y0) < stage.clientWidth * stage.clientHeight * .12) return true;     // 小圈点里面就算；大圈要点到线，免得挡住翻页
      return m.ks.some(k => k.some(q => Math.hypot(q[0] * R.width + R.left - x, q[1] * R.height + R.top - y) < 24));
    });
    if (got.length) return got;
  }
  return [];
}
function openCard(list) {
  closeNote(); bars(false); $('cardl').replaceChildren(...list.map(m => {
    const d = el('div', 'ci'), h = el('div', 'gh'), dot = el('i'); dot.style.background = m.color; h.append(dot, el('b', '', m.mine ? '我' : m.who));
    if (m.mine) { const e = el('button', 'pill', m.note ? '改字' : '写一句'); e.onclick = () => { closeCard(); openNote(m.id, m.page); $('undo').hidden = true; $('note').focus(); $('note').oninput({ target: $('note') }); }; h.append(e); }
    d.append(h, el('p', '', (m.note || '').trim() || '圈了这里，没写字。')); const tg = tagsOf(m); if (tg.length) d.append(el('p', 'ct', tg.join('、'))); return d;
  })); const c = cur.els.get(list[0].page)?.e.getBoundingClientRect(); $('card').classList.toggle('up', !!c && c.top + (list[0].b[1] + list[0].b[3]) / 2 * c.height > stage.clientHeight / 2); $('card').hidden = false;   // 卡片放在圈的另一头，不挡圈
}
function closeCard() { $('card').hidden = true; }
$('cx').onclick = closeCard;
function tapMark(x, y) { const m = marksAt(x, y); if (m.length) { openCard(m); return true; } if (!$('card').hidden) { closeCard(); return true; } return false; }

/* ---------- 标签：写字时自动带上，也可以自己点 ---------- */
const tagsOf = m => m.mine === undefined && m.who ? m.tags || autoTags(m.note) : [...new Set([...(m.tags || []), ...autoTags(m.note)])].filter(t => !(m.noTags || []).includes(t));
const myTags = () => cleanTags(ls.get('myTags')) || [];
function setTag(id, tag, on) {
  const d = docOf(id); if (!d) return; const drop = a => (a || []).filter(x => x !== tag);
  setMark(id, { ...d, tags: on ? [...drop(d.tags), tag] : drop(d.tags), noTags: on ? drop(d.noTags) : [...drop(d.noTags), tag] }); showTags(id);
}
const chipsOf = (id, note) => { const d = docOf(id) || {}, on = tagsOf({ ...d, mine: true, note: note ?? d.note }); return [on, [...new Set([...myTags(), ...TAGS.map(x => x[0]), ...on])]]; };
function chipRow(box, id, note) {             // 一排标签。按下时不抢走输入框，手机键盘就不会收起来
  const [on, all] = chipsOf(id, note), sig = id + all; box.dataset.id = id;
  if (box._sig !== sig) {
    box._sig = sig; box.replaceChildren(...all.map(t => { const b = el('button', 'chip', t); b.dataset.t = t; b.onmousedown = e => e.preventDefault(); b.onclick = () => { setTag(id, t, b.getAttribute('aria-pressed') !== 'true'); if (box.id === 'ntags') touchNote(); }; return b; }));
    const add = el('input', 'chip'); add.placeholder = '自己加'; add.maxLength = 12; add.setAttribute('aria-label', '自己加一个标签'); add.enterKeyHint = 'done';
    const done = () => { const v = cleanTag(add.value); add.value = ''; if (!v || !docOf(id)) return; ls.set('myTags', [...new Set([...myTags(), v])].slice(-30)); setTag(id, v, true); };
    add.onkeydown = e => { e.stopPropagation(); if (e.key === 'Enter' && !e.isComposing) { e.preventDefault(); done(); } }; add.onblur = done; add.onfocus = () => { if (box.id === 'ntags') { noteAnim?.cancel(); $('life').hidden = true; } }; box.append(add);
  }
  for (const b of box.querySelectorAll('button')) b.setAttribute('aria-pressed', on.includes(b.dataset.t));
  if (box.id === 'ntags') $('saved').textContent = `第 ${docOf(id)?.page} 页记下了` + (on.length ? '，标签：' + on.join('、') : '');
}
function touchNote() { if (document.activeElement !== $('note') && !$('noteb').hidden) fade(); }
function showTags(id) {
  if (note.id === id) chipRow($('ntags'), id, $('note').value);
  for (const c of document.querySelectorAll(`.mk[data-id="${CSS.escape(id)}"]`)) gridTags(c, id);
}
function gridTags(c, id) {                    // 「圈过的」里每一格下面的标签，点开能改
  let b = c.querySelector('.tg'), box = c.querySelector('.chips'); const on = chipsOf(id)[0];
  if (!b) { b = el('button', 'tg'); box = el('div', 'chips'); box.hidden = true; b.onclick = () => { box.hidden = !box.hidden; if (!box.hidden) chipRow(box, id); }; c.append(b, box); }
  b.textContent = on.length ? on.join('、') : '加标签'; b.setAttribute('aria-label', '标签：' + b.textContent); if (!box.hidden) chipRow(box, id);
}

/* ---------- 全屏、常亮 ---------- */
async function awake() { if (wl && !wl.released) return; try { wl = await navigator.wakeLock.request('screen'); } catch {} }
const root = document.documentElement, goFull = root.requestFullscreen || root.webkitRequestFullscreen, inFull = () => document.fullscreenElement || document.webkitFullscreenElement;
$('full').hidden = !goFull || !(document.fullscreenEnabled || document.webkitFullscreenEnabled);
$('full').onclick = () => { try { const p = inFull() ? (document.exitFullscreen || document.webkitExitFullscreen).call(document) : goFull.call(root); p?.catch?.(() => { $('full').hidden = true; }); bars(false); } catch { $('full').hidden = true; } };
for (const t of ['fullscreenchange', 'webkitfullscreenchange']) document.addEventListener(t, () => { $('full').textContent = inFull() ? '退出全屏' : '全屏'; });

/* ---------- 朋友的批注 ---------- */
const COLORS = ['#2f8cff', '#19a974', '#b45cff', '#f08c00'];
const guestsOf = book => [...guests].filter(([, g]) => g.book === book).sort((a, b) => a[1].got - b[1].got).map(([key, g], i) => ({ key, ...g, color: COLORS[i % COLORS.length] }));
const guestMarks = (book, page) => guestsOf(book).filter(g => !g.off).flatMap(g => g.marks.filter(m => !page || m.page === page).map(m => ({ ...m, who: g.from, color: g.color })));
function saveGuest(key, g) { guests.set(key, g); put('guests', key, g).catch(() => {}); }
function redraw() { drawHome(); drawSheet(); if (cur) { for (const p of cur.els.values()) drawMarks(p); caption(); } }
function drawGuests() {                       // 「圈过的」里朋友那一段。没看到的页只报条数，不剧透
  const box = $('guests'), list = sheetBook ? guestsOf(sheetBook) : []; box.replaceChildren();
  const at = cur?.id === sheetBook ? cur.page : books.get(sheetBook)?.page || 1, reach = Math.max(at, books.get(sheetBook)?.far || 0);
  for (const g of list) {
    const sec = el('section', 'guest'), h = el('div', 'gh'), dot = el('i'), t = el('b', '', `${g.from}的批注`), eye = el('button', 'pill', g.off ? '显示' : '隐藏'), rm = el('button', '', '移除');
    dot.style.background = g.color; h.append(dot, t, eye, rm); sec.append(h);
    eye.onclick = () => { const { key, color, ...x } = g; saveGuest(key, { ...x, off: !g.off }); redraw(); };
    rm.onclick = () => { if (!rm.dataset.sure) { rm.dataset.sure = 1; rm.textContent = '确定移除？'; setTimeout(() => { rm.textContent = '移除'; delete rm.dataset.sure; }, 3000); return; } guests.delete(g.key); del('guests', g.key); redraw(); };
    if (!g.off) {
      const seen = g.marks.filter(m => m.page <= reach).sort((a, b) => a.page - b.page), later = g.marks.length - seen.length;
      for (const m of seen) { const b = el('button', 'gm'); b.append(el('span', '', `第 ${m.page} 页`), el('span', '', m.note || '圈了一处，没写字')); b.onclick = () => { if (cur?.id === sheetBook) { $('shx').click(); go(m.page); } }; sec.append(b); }
      if (later) sec.append(el('p', 'later', `后面还有 ${later} 条，看到那一页就会出现。`));
    }
    box.append(sec);
  }
}

/* ---------- 批注包和备份 ---------- */
const TAG = 'MANGA-NOTES', me = ls.get('me') || { id: newId(), name: '' }; ls.set('me', me);
const cleanName = s => s.replace(/[\\/:*?"<>|\n\r\t]/g, ' ').trim().slice(0, 60) || '漫画';
const stamp = () => { const d = new Date(), p = n => String(n).padStart(2, '0'); return `${d.getFullYear()}-${p(d.getMonth() + 1)}-${p(d.getDate())}`; };
const say = (id, t, bad) => { $(id).textContent = t; $(id).className = bad ? 'warn' : ''; };
const asFile = (blob, name) => new File([blob], name, { type: 'text/plain' });
const canSend = matchMedia('(pointer:coarse)').matches && !!navigator.canShare?.({ files: [asFile(new Blob(['x']), 'x.txt')] });
async function saveFile(blob, name) {         // 手机用系统分享（能直接选微信、QQ），电脑就下载
  if (canSend) { try { await navigator.share({ files: [asFile(blob, name)] }); return true; } catch (e) { if (e?.name === 'AbortError') return false; } }
  download(blob, name); return true;
}
function download(blob, name) { const a = el('a'); a.href = URL.createObjectURL(blob); a.download = name; document.body.append(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(a.href), 60000); }
function thin(pts, e = .0012) {               // 去掉多余的点，圈的样子不变，消息短很多
  if (pts.length < 3) return pts; const [a, b] = [pts[0], pts.at(-1)], L = Math.hypot(b[0] - a[0], b[1] - a[1]); let far = 0, at = 0;
  for (let i = 1; i < pts.length - 1; i++) { const p = pts[i], d = L < 1e-6 ? Math.hypot(p[0] - a[0], p[1] - a[1]) : Math.abs((b[0] - a[0]) * (a[1] - p[1]) - (a[0] - p[0]) * (b[1] - a[1])) / L; if (d > far) { far = d; at = i; } }
  return far <= e ? [a, b] : [...thin(pts.slice(0, at + 1), e).slice(0, -1), ...thin(pts.slice(at), e)];
}
const through = async (u8, kind, max = Infinity) => {
  const rdr = new Blob([u8]).stream().pipeThrough(kind).getReader(), out = []; let n = 0;
  for (;;) { const { done, value } = await rdr.read(); if (done) break; n += value.length; if (n > max) { rdr.cancel().catch(() => {}); throw new Error('这条批注太大了，打不开。'); } out.push(value); }
  return new Uint8Array(await new Blob(out).arrayBuffer());
};
async function packText(book) {               // 一条能直接粘贴进聊天的消息：前面是人话，后面是批注码
  const b = books.get(book), list = allMarks(book).sort((a, z) => a.page - z.page || a.at - z.at), name = b?.name || list[0]?.bookName || '';
  const body = JSON.stringify({ tag: TAG, v: 1, kind: 'pack', from: me.name || '朋友', fromId: me.id, made: Date.now(), book: { id: book, name, pages: b?.pages || 0 },
    marks: list.map(m => ({ page: m.page, strokes: parse(m.strokes).map(k => thin(k).map(q => q.map(v => +v.toFixed(3)).join(',')).join(' ')).join(';'), note: m.note || '', at: m.at, tags: tagsOf({ ...m, mine: true }) })) });
  let u8 = new TextEncoder().encode(body), kind = 'j'; if (window.CompressionStream) try { u8 = await through(u8, new CompressionStream('deflate-raw')); kind = 'z'; } catch {}
  let s = ''; for (let i = 0; i < u8.length; i += 8192) s += String.fromCharCode(...u8.subarray(i, i + 8192));
  const url = location.origin + location.pathname.replace(/index\.html$/, '');
  return `我在《${name}》里圈了 ${list.length} 处，来看看～\n打开漫画批注本，点「收下朋友的批注」。收到的是文件，就选这个文件；收到的是文字，就整条粘贴。\n${url}\n【MN1${kind}:${btoa(s)}:MN】`;
}
async function openCode(t) {                  // 从整条消息里找出批注码；老的 txt 也认
  const m = /MN1([zj]):([A-Za-z0-9+/=\s]+):MN/.exec(t);
  if (!m) { if (/MN1[zj]:/.test(t)) throw new Error('这份批注不完整。文件就请朋友重新发，文字就回到聊天里长按，复制整条。'); return t; }
  try {
    const bin = atob(m[2].replace(/\s+/g, '')); let u8 = Uint8Array.from(bin, ch => ch.charCodeAt(0));
    if (m[1] === 'z') { if (!window.DecompressionStream) throw new Error('这个浏览器太旧，请更新系统，或换 Chrome 打开。'); u8 = await through(u8, new DecompressionStream('deflate-raw'), 2e7); }
    return new TextDecoder().decode(u8);
  } catch (e) { if (/[\u4e00-\u9fff]/.test(e.message)) throw e; throw new Error('这份批注读不出来，可能中间少了一段。请朋友重新发一次。'); }
}
let packed = '', packSeq = 0, packT = 0;
const SHORT = 1500;                          // 聊天框放得下的长度；更长就只给文件
let canFile = true;
async function prepare() {                    // 先备好，点按钮时才能马上分享
  const q = ++packSeq; lockSend(true); const t = await packText(sheetBook); if (q !== packSeq) return;
  packed = t; lockSend(false); $('pcopy').hidden = canFile && t.length > SHORT;
}
const lockSend = on => { $('psend').disabled = $('psave').disabled = $('pcopy').disabled = on; };
$('share').onclick = () => {
  const n = allMarks(sheetBook).length; $('pname').value = me.name; $('ptext').hidden = $('pcopy').hidden = true; packed = '';
  say('pmsg', n ? `会把 ${n} 处圈、你写的字和标签装进一个 txt 文件，字再多也放得下。里面没有漫画画面。` : '这本你还没圈过，先圈几处再来。'); lockSend(true); $('pack').hidden = false; if (n) prepare();
};
$('pname').oninput = e => { me.name = e.target.value.trim().slice(0, 20); ls.set('me', me); if (allMarks(sheetBook).length) { lockSend(true); clearTimeout(packT); packT = setTimeout(prepare, 200); } };
$('px').onclick = () => { $('pack').hidden = true; packSeq++; };
if (canSend) $('psend').textContent = '发送 txt 文件'; $('psave').hidden = !canSend;
const packFile = () => [new Blob([packed], { type: 'text/plain' }), cleanName(`${books.get(sheetBook)?.name || cur?.name || '漫画'} ${me.name || '朋友'}的批注`) + '.txt'];
const NEXT = '朋友收到后，点「收下朋友的批注」选这个文件，就能看到你的圈。';
$('psend').onclick = async () => { try { if (await saveFile(...packFile())) say('pmsg', (canSend ? '好了。' : '存好了，一般在「下载」里。把它发给朋友。') + NEXT); } catch { $('pcopy').hidden = false; say('pmsg', '这里存不了文件，请用「复制成文字」。', true); } };
$('psave').onclick = () => { download(...packFile()); say('pmsg', '存好了，一般在「下载」里。到 QQ、微信里选文件发出去。' + NEXT); };
$('pcopy').onclick = async () => {
  try { await navigator.clipboard.writeText(packed); say('pmsg', '已复制。去聊天里粘贴发给朋友，请朋友整条复制回来。'); }
  catch { $('ptext').value = packed; $('ptext').hidden = false; $('ptext').focus(); $('ptext').select(); say('pmsg', '没能自动复制。下面的字已经选中，请手动复制。', true); }
};
const okStrokes = s => typeof s === 'string' && s.length < 2e5 && /^[\d.,; ]*$/.test(s);
const okId = s => typeof s === 'string' && /^[0-9a-z]{4,64}$/i.test(s);
function readPack(t) {
  let o; try { o = JSON.parse(t.trim().replace(/^\uFEFF/, '')); } catch { throw new Error('这里面没有批注。请选朋友用漫画批注本发来的 txt。'); }
  if (o?.tag !== TAG || !Array.isArray(o.marks)) throw new Error('这不是漫画批注本的内容。');
  if (o.kind === 'backup') throw new Error('这是备份文件，请用「恢复备份」。');
  if (!okId(o.book?.id) || !okId(o.fromId)) throw new Error('这份批注不完整，请朋友重新发一次。');
  const list = o.marks.slice(0, 5000).filter(m => Number.isInteger(m?.page) && m.page > 0 && okStrokes(m.strokes)).map(m => ({ page: m.page, strokes: m.strokes, note: String(m.note || '').slice(0, 20000), at: +m.at || 0, tags: cleanTags(m.tags) }));
  return { book: o.book.id, name: String(o.book.name || '').slice(0, 200), pages: +o.book.pages || 0, from: String(o.from || '朋友').slice(0, 20), fromId: o.fromId, marks: list, got: Date.now() };
}
async function takePack(t) {
  const g = readPack(await openCode(t)); $('tgo').hidden = true;
  if (g.fromId === me.id) {                   // 自己发出去的那条：当备份用，补回丢了的
    const have = new Set(allMarks(g.book).map(m => m.page + ':' + m.at)); let n = 0;
    for (const m of g.marks) if (!have.has(m.page + ':' + m.at)) { setMark(newId(), { ...m, book: g.book, bookName: g.name, box: '' }); n++; }
    redraw(); return n ? `这是你自己发出去的，补回了 ${n} 处圈（没有截图）。` : '这是你自己发出去的，里面的圈都还在，不用收。';
  }
  const key = g.book + ':' + g.fromId, had = guests.get(key); saveGuest(key, { ...g, got: had?.got || g.got, off: false }); redraw();
  const b = books.get(g.book), twin = !b && [...books.values()].find(x => x.name === g.name);
  if (b && cur?.id !== g.book) { $('tgo').hidden = false; $('tgo').onclick = () => { $('taked').hidden = true; reopen(g.book, b); }; }
  return `收到${g.from}在《${g.name}》里的 ${g.marks.length} 处批注${had ? '，已换成最新的' : ''}。` + (b ? '翻到那一页，就会出现在画面上。' : twin ? '你书架上那本名字一样，但不是同一个 PDF 文件，页码会对不上。请和朋友用同一个文件。' : '你还没打开过这本。选同一个 PDF 文件打开，批注就会出现。');
}
const openTake = () => { $('tin').value = ''; $('tgo').hidden = true; $('tmore').open = false; say('tmsg', ''); $('taked').hidden = false; };
if (/Android/.test(navigator.userAgent)) $('tf').removeAttribute('accept'), $('rf').removeAttribute('accept');   // 有些安卓把 QQ、微信存的 txt 认成别的类型，限制了反而选不了
$('take').onclick = $('take2').onclick = openTake;
$('tx').onclick = () => { $('taked').hidden = true; };
$('tfile').onclick = () => $('tf').click();
const receive = async t => { try { say('tmsg', await takePack(t)); $('tin').value = ''; } catch (x) { say('tmsg', x.message, true); } };
$('tf').onchange = async e => { const f = e.target.files[0]; e.target.value = ''; if (!f) return; if (f.size > 2e7) return say('tmsg', '文件太大了，这应该不是朋友的批注。', true); receive(await f.text()); };
$('tok').onclick = () => { if (!$('tin').value.trim()) return say('tmsg', '先把朋友发来的整条文字粘贴到上面。', true); receive($('tin').value); };
$('tin').onpaste = () => setTimeout(() => $('tin').value.trim() && receive($('tin').value), 0);     // 一粘贴就收下，少点一步


const b64 = blob => new Promise((res, rej) => { const r = new FileReader(); r.onload = () => res(r.result); r.onerror = () => rej(r.error); r.readAsDataURL(blob); });
const unb64 = async s => { if (typeof s !== 'string' || !/^data:image\/jpeg;base64,[\w+/=]+$/.test(s)) return null; const bin = atob(s.slice(s.indexOf(',') + 1)), u = new Uint8Array(bin.length); for (let i = 0; i < bin.length; i++) u[i] = bin.charCodeAt(i); return new Blob([u], { type: 'image/jpeg' }); };
$('bk').onclick = async () => {
  say('bmsg', '正在打包…');
  try {
    const at = Date.now(), part = [`{"tag":"${TAG}","v":1,"kind":"backup","at":${at},"me":${JSON.stringify(me)},"books":${JSON.stringify([...books])},"guests":${JSON.stringify([...guests])},"marks":${JSON.stringify([...marks])},"pics":[`];
    let first = true; for (const [id, b] of pics) { if (!marks.has(id)) continue; part.push((first ? '' : ',') + JSON.stringify([id, await b64(b)])); first = false; } part.push(']}');
    if (await saveFile(new Blob(part, { type: 'text/plain' }), `漫画批注本备份 ${stamp()}.txt`)) { ls.set('backupAt', at); foot(); say('bmsg', '备份文件已交给系统保存。它包含你圈的截图，请自己留着，别直接发出去。'); } else say('bmsg', '取消了，没有备份。');
  } catch { say('bmsg', '备份没成功，请换 Safari 或 Chrome 再试。', true); }
};
$('rs').onclick = () => $('rf').click();
$('rf').onchange = async e => {
  const f = e.target.files[0]; e.target.value = ''; if (!f) return; say('bmsg', '正在恢复…');
  try {
    let o; const t = await f.text(); if (/MN1[zj]:/.test(t)) throw new Error('这是朋友的批注，请用「收下朋友的批注」。'); try { o = JSON.parse(t); } catch { throw new Error('这不是备份文件，或者文件不完整。'); }
    if (o?.tag !== TAG || o.kind !== 'backup') throw new Error('这不是漫画批注本的备份。朋友的批注包请用「收下朋友的批注」。');
    const P = new Map(o.pics || []); let n = 0;   // 合并：同一条留改得晚的，不会清掉现在的内容
    for (const [id, d] of o.marks || []) {
      if (!okId(id) || !okId(d?.book) || !Number.isInteger(d.page) || !okStrokes(d.strokes)) continue;
      const now = marks.get(id); if (now && (now.ed || now.at || 0) >= (+d.ed || +d.at || 0)) continue;
      const doc = { book: d.book, bookName: String(d.bookName || ''), page: d.page, note: String(d.note || ''), strokes: d.strokes, box: String(d.box || ''), at: +d.at || 0, ed: +d.ed || 0, tags: cleanTags(d.tags), noTags: cleanTags(d.noTags) };
      marks.set(id, doc); await put('marks', id, doc); const b = await unb64(P.get(id)); if (b) { pics.set(id, b); await keepPic(id, b); } n++;
    }
    for (const [id, b] of o.books || []) { const now = books.get(id); if (!okId(id) || !Number.isInteger(b?.page) || !Number.isInteger(b.pages) || (now && now.at >= b.at)) continue; const d = { name: String(b.name || ''), pages: b.pages, page: b.page, far: +b.far || b.page, frac: +b.frac || 0, mode: ['rtl', 'ltr', 'scroll'].includes(b.mode) ? b.mode : 'rtl', at: +b.at || 0 }; books.set(id, d); await put('books', id, d); }
    for (const [key, g] of o.guests || []) if (!guests.has(key)) try { const x = readPack(JSON.stringify({ tag: TAG, from: g.from, fromId: g.fromId, book: { id: g.book, name: g.name, pages: g.pages }, marks: g.marks })); saveGuest(x.book + ':' + x.fromId, { ...x, off: !!g.off }); } catch {}
    if (o.me && okId(o.me.id) && !me.name) { me.id = o.me.id; me.name = String(o.me.name || '').slice(0, 20); ls.set('me', me); }
    redraw(); foot(); say('bmsg', `恢复了 ${n} 条批注。漫画文件不在备份里，要重新选一次。`);
  } catch (x) { say('bmsg', x?.name === 'QuotaExceededError' ? '空间不够，只恢复了一部分。清出空间后再恢复一次。' : x.message, true); }
};
navigator.storage?.persist?.().catch(() => {});
showMarks(marksOn);

/* ---------- 说明 ---------- */
$('about').onclick = () => { $('info').hidden = false; $('ix').focus(); };
const closeInfo = () => { $('info').hidden = true; $('about').focus(); };
$('ix').onclick = closeInfo;
$('info').onclick = e => { if (e.target === $('info')) closeInfo(); };
$('info').onkeydown = e => { if (e.key === 'Escape') closeInfo(); };
