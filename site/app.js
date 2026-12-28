// Draws the graph files in data/theorems/ with the texts in data/nodes.json.
// The home page is #home, and each theorem has its own address, such as #infinite-primes.
(() => {
const AREAS = {
  'geometry': ['Geometry: lengths and angles', '#e6d2a4'],
  'linear-algebra': ['Linear algebra: inner products', '#7fa8e8'],
  'number-theory': ['Number theory: primes and divisibility', '#e3a98c'],
  'algebra': ['Algebra: sums, products, powers', '#d09ab8'],
  'order': ['Order: smaller and larger', '#9cc79b'],
  'real': ['Real numbers: roots and signs', '#7cc4c0'],
  'complex': ['Complex numbers', '#a593e2'],
  'logic': ['Logic', '#e4eaf5'],
};
const $ = id => document.getElementById(id);
const load = path => fetch(path).then(r => { if (!r.ok) throw Error(path); return r.json(); });
const wide = matchMedia('(min-width:861px)');
const PANEL = 390;
const files = {};
let dictionary, map = null;

// ---------- from a graph file to stars with fixed positions
const build = (graph, dict) => {
  const by = {};
  const star = name => by[name] ??= { name, down: [], up: [], ...dict.nodes[name] };
  star(graph.theorem);
  // Lemmas that only a tactic found are recorded in the file, but not drawn
  for (const l of graph.links) if (l.via === 'written') { star(l.from).down.push(star(l.to)); star(l.to).up.push(star(l.from)); }
  for (const n of graph.nodes) if (by[n.name]) by[n.name].depth = n.depth;
  const stars = Object.values(by).sort((a, b) => a.depth - b.depth || (a.name < b.name ? -1 : 1));
  const main = by[graph.theorem], deepest = Math.max(...stars.map(n => n.depth));
  // Distance from the centre follows the longest chain. The angle relaxes until linked stars sit close together
  stars.forEach((n, i) => { n.r = n.depth ? (deepest > 1 ? .3 + .7 * (n.depth - 1) / (deepest - 1) : .8) : 0; n.a = i * 2.4; });
  const place = n => { n.x = n.r * Math.cos(n.a); n.y = n.r * Math.sin(n.a); };
  stars.forEach(place);
  for (let step = 0; step < 900; step++) {
    const heat = .16 * (1 - step / 900) + .005;
    for (const n of stars) {
      if (n === main) continue;
      let fx = 0, fy = 0;
      for (const o of [...n.down, ...n.up]) { fx += (o.x - n.x) * .9; fy += (o.y - n.y) * .9; }
      for (const o of stars) if (o !== n) { const dx = n.x - o.x, dy = n.y - o.y, q = dx * dx + dy * dy + .002; fx += dx / q * .12; fy += dy / q * .12; }
      const turn = (-Math.sin(n.a) * fx + Math.cos(n.a) * fy) / Math.max(n.r, .2) * .05;
      n.a += Math.max(-heat, Math.min(heat, turn));
      place(n);
    }
  }
  const links = stars.flatMap(n => n.down.map(o => [n, o]));
  for (const n of stars) n.count = n.down.length + n.up.length;
  return { stars, main, links, by, most: Math.max(...stars.map(n => n.count)) };
};

// ---------- drawing
const glow = Object.fromEntries(Object.entries(AREAS).map(([k, [, c]]) => {
  const s = document.createElement('canvas'); s.width = s.height = 128;
  const q = s.getContext('2d'), r = q.createRadialGradient(64, 64, 0, 64, 64, 64);
  r.addColorStop(0, '#fff'); r.addColorStop(.1, c); r.addColorStop(.24, c + '66'); r.addColorStop(.55, c + '18'); r.addColorStop(1, c + '00');
  q.fillStyle = r; q.fillRect(0, 0, 128, 128);
  return [k, s];
}));
const tint = n => (AREAS[n.area] || AREAS.logic)[1];
// A fixed sequence, so the sky is the same on every visit
const random = seed => () => (seed = seed * 16807 % 2147483647) / 2147483647;
const backdrop = (g, W, H, cx, cy, R) => {
  g.fillStyle = '#000'; g.fillRect(0, 0, W, H);
  const f = g.createRadialGradient(cx, cy, 0, cx, cy, R);
  f.addColorStop(0, '#1d1d1d'); f.addColorStop(.45, '#121212'); f.addColorStop(1, '#000');
  g.fillStyle = f; g.fillRect(0, 0, W, H);
  const u = random(11);
  g.fillStyle = '#fff';
  for (let i = 0; i < W * H / 2600; i++) { g.globalAlpha = .15 + u() * .6; const d = u() < .05 ? 1.6 : .9; g.fillRect(u() * W, u() * H, d, d); }
  g.globalAlpha = 1;
};
const dust = (() => { const u = random(7); return Array.from({ length: 1500 }, (_, i) => {
  const r = Math.pow(u(), .7) * 1.25, a = (i % 2) * Math.PI + r * 3.4 + (u() + u() - 1) * .9;
  return { x: r * Math.cos(a), y: r * Math.sin(a), s: u() < .06 ? 1.7 : .9, o: .12 + u() * .4, c: ['#b4b4b4', '#cfcfcf', '#e8e8e8'][i % 3] };
}); })();
// v: centre (cx, cy), spread (sx, sy) and star size. lit: the star whose neighbours are highlighted
const drawMap = (g, m, v, lit) => {
  const near = lit && new Set([lit, ...lit.down, ...lit.up]);
  const at = o => [v.cx + o.x * v.sx, v.cy + o.y * v.sy];
  g.globalCompositeOperation = 'lighter';
  for (const d of dust) { const [x, y] = at(d); g.globalAlpha = d.o * (lit ? .5 : 1); g.fillStyle = d.c; g.fillRect(x, y, d.s, d.s); }
  for (const n of m.stars) [n.px, n.py] = at(n);
  const [mx, my] = at(m.main);
  for (const [a, b] of m.links) {
    const on = lit && (a === lit || b === lit);
    g.globalAlpha = lit ? (on ? .8 : .08) : .34; g.lineWidth = on ? 1.8 : 1.1;
    const l = g.createLinearGradient(a.px, a.py, b.px, b.py); l.addColorStop(0, tint(a)); l.addColorStop(1, tint(b)); g.strokeStyle = l;
    const hx = (a.px + b.px) / 2, hy = (a.py + b.py) / 2;
    g.beginPath(); g.moveTo(a.px, a.py); g.quadraticCurveTo(hx + (mx - hx) * .1, hy + (my - hy) * .1, b.px, b.py); g.stroke();
  }
  // Brightness grows in a straight line with the number of links
  for (const n of m.stars) {
    const s = (17 + 33 * Math.sqrt(n.count / m.most)) * v.size, b = .3 + .7 * n.count / m.most;
    g.globalAlpha = near && !near.has(n) ? b * .3 : b;
    g.drawImage(glow[n.area] || glow.logic, n.px - s, n.py - s, s * 2, s * 2);
  }
  g.globalCompositeOperation = 'source-over'; g.globalAlpha = 1;
};
const sharp = cv => { const p = Math.min(devicePixelRatio || 1, 2), W = cv.clientWidth, H = cv.clientHeight, g = cv.getContext('2d'); cv.width = W * p; cv.height = H * p; g.setTransform(p, 0, 0, p, 0, 0); return [g, W, H]; };

// ---------- the map page
const sky = $('sky');
let ctx, W = 0, H = 0, cx = 0, cy = 0, SX = 0, SY = 0, back, panX = 0, panY = 0, zoom = 1, sel = null, hover = null, lock = null, queued = false, down = null, moved = 0;
const redraw = () => { if (!queued) { queued = true; requestAnimationFrame(() => { queued = false; draw(); }); } };
const resize = () => {
  if (!map || $('map').hidden) return;
  [ctx, W, H] = sharp(sky);
  const head = document.querySelector('#map header'), free = wide.matches ? W - PANEL : W;
  const top = wide.matches ? 100 : head.offsetTop + head.offsetHeight + 24, bottom = wide.matches ? $('key').offsetTop : $('tools').offsetTop - 30;
  cx = free / 2; cy = (top + bottom) / 2; SY = (bottom - top) / 2.05; SX = Math.min(free * .42, SY * 1.45);
  back = document.createElement('canvas'); back.width = W; back.height = H;
  backdrop(back.getContext('2d'), W, H, cx, cy, Math.max(SX, SY) * 1.75);
  redraw();
};
const draw = () => {
  if (!map || !back) return;
  const g = ctx, lit = hover || lock;
  g.globalAlpha = 1; g.drawImage(back, 0, 0, W, H);
  drawMap(g, map, { cx: cx + panX, cy: cy + panY, sx: SX * zoom, sy: SY * zoom, size: Math.min(1.5, Math.sqrt(zoom)) * (Math.min(SX, SY) < 200 ? .8 : 1) }, lit);
  g.strokeStyle = '#fff'; g.lineWidth = 1.2; g.beginPath(); g.arc(sel.px, sel.py, sel === map.main ? 18 : 13, 0, 7); g.stroke();
  // The theorem's label always shows. Others show only while lit, each in the clearest free spot
  const right = wide.matches ? W - PANEL - 6 : W - 4, low = $('tools').offsetTop - 6, head = document.querySelector('#map header');
  const top = head.offsetTop + head.offsetHeight, side = head.offsetLeft + head.offsetWidth, boxes = [];
  const shown = [...new Set([map.main, ...(lit ? [lit, ...lit.down, ...lit.up] : [])])];
  g.textBaseline = 'middle'; g.lineJoin = 'round';
  for (const n of shown) {
    g.font = (n === map.main || n === lit ? '600 15px' : '500 14px') + ' "Instrument Sans",system-ui,sans-serif';
    const w = g.measureText(n.title).width, o = n === map.main ? 24 : n === sel ? 18 : 13;
    if (n.px < -20 || n.px > W + 20 || n.py < -20 || n.py > H + 20) continue;
    let best = null, least = 1e9;
    [[o, 0], [-o - w, 0], [-w / 2, o + 9], [-w / 2, -o - 9], [o - 4, 14], [o - 4, -14], [-o - w + 4, 14], [-o - w + 4, -14], [-w / 2, o + 27], [-w / 2, -o - 27], [o, 30], [o, -30], [-o - w, 30], [-o - w, -30]].forEach(([dx, dy], i) => {
      const x = Math.max(6, Math.min(right - w, n.px + dx)), y = n.py + dy;
      let cost = i + Math.abs(x - n.px - dx) * 2;
      if (y < 10 || y > low || (y < top && x < side)) cost += 300;
      for (const b of boxes) if (x < b[0] + b[2] + 8 && b[0] < x + w + 8 && Math.abs(y - b[1]) < 19) cost += 400;
      for (const q of shown) if (q.px > x - 6 && q.px < x + w + 6 && Math.abs(q.py - y) < 11) cost += q === n ? 150 : 60;
      if (cost < least) { least = cost; best = [x, y, w]; }
    });
    boxes.push(best);
    g.strokeStyle = '#000000e0'; g.lineWidth = 5; g.strokeText(n.title, best[0], best[1]); g.fillStyle = '#efefef'; g.fillText(n.title, best[0], best[1]);
  }
};
const chips = (box, stars) => {
  $(box).hidden = !stars.length;
  $(box).lastElementChild.replaceChildren(...stars.map(n => {
    const b = document.createElement('button'); b.textContent = n.title; b.style.setProperty('--c', tint(n)); b.onclick = () => pick(n); return b;
  }));
};
const pick = (n, keep = true) => {
  sel = n; hover = null; lock = keep ? n : null;
  const x = cx + panX + n.x * SX * zoom, y = cy + panY + n.y * SY * zoom, right = wide.matches ? W - PANEL - 10 : W;
  if (W && (x < 20 || x > right - 20 || y < 20 || y > H - 90)) { panX += cx - x; panY += cy - y; }
  $('kind').firstElementChild.style.background = tint(n);
  $('kind').lastElementChild.textContent = (AREAS[n.area] || [''])[0];
  $('name').textContent = n.title; $('math').textContent = n.notation; $('say').textContent = n.explanation;
  $('lean').lastElementChild.textContent = n.label || n.name;
  chips('downs', n.down); chips('ups', n.up); $('find').value = n.name;
  redraw();
};
const scale = (k, x = cx, y = cy) => { const z = Math.max(.6, Math.min(5, zoom * k)), q = z / zoom; panX = (x - cx) * (1 - q) + panX * q; panY = (y - cy) * (1 - q) + panY * q; zoom = z; redraw(); };
const reset = () => { zoom = 1; panX = panY = 0; pick(map.main, false); };
$('in').onclick = () => scale(1.25); $('out').onclick = () => scale(.8); $('reset').onclick = reset;
$('find').onchange = e => pick(map.by[e.target.value]);
const nearest = e => {
  const b = sky.getBoundingClientRect(), x = e.clientX - b.left, y = e.clientY - b.top; let best = null, q = e.pointerType === 'touch' ? 26 : 18;
  for (const n of map.stars) { const d = Math.hypot(n.px - x, n.py - y); if (d < q) { q = d; best = n; } }
  return best;
};
sky.onpointerdown = e => { down = [e.clientX, e.clientY]; moved = 0; sky.setPointerCapture(e.pointerId); };
sky.onpointermove = e => {
  if (down) {
    const dx = e.clientX - down[0], dy = e.clientY - down[1], lx = SX * zoom * 1.1, ly = SY * zoom * 1.1;
    moved += Math.abs(dx) + Math.abs(dy);
    if (moved > 5) { panX = Math.max(-lx, Math.min(lx, panX + dx)); panY = Math.max(-ly, Math.min(ly, panY + dy)); sky.classList.add('grab'); hover = null; redraw(); }
    down = [e.clientX, e.clientY];
  } else if (e.pointerType === 'mouse') {
    // A click keeps a star lit until another one is pointed at or clicked
    const n = nearest(e);
    if (n !== hover) { hover = n; if (n && n !== lock) lock = null; sky.classList.toggle('over', !!n); redraw(); }
  }
};
sky.onpointerup = e => { if (moved <= 5) { const n = nearest(e); if (n) pick(n); else { lock = null; redraw(); } } down = null; sky.classList.remove('grab'); };
sky.onpointercancel = () => { down = null; sky.classList.remove('grab'); };
sky.onpointerleave = () => { hover = null; redraw(); };
sky.addEventListener('wheel', e => { if (wide.matches || e.ctrlKey) { e.preventDefault(); const b = sky.getBoundingClientRect(); scale(Math.exp(-e.deltaY * .0012), e.clientX - b.left, e.clientY - b.top); } }, { passive: false });

const showMap = m => {
  map = m; back = null; sel = m.main;
  $('map').hidden = false;
  document.title = m.main.title;
  $('title').textContent = m.main.title;
  $('count').textContent = `${m.stars.length} stars, each a name written in the proof or in a result it names. The brighter the star, the more links it has.`;
  $('version').textContent = dictionary.mathlib;
  const areas = Object.keys(AREAS).filter(k => m.stars.some(n => n.area === k));
  $('key').replaceChildren(...areas.map(k => { const li = document.createElement('li'), i = document.createElement('i'); i.style.background = AREAS[k][1]; li.append(i, AREAS[k][0]); return li; }));
  $('find').replaceChildren(...areas.map(k => {
    const g = document.createElement('optgroup'); g.label = AREAS[k][0];
    g.append(...m.stars.filter(n => n.area === k).map(n => new Option(n.title, n.name))); return g;
  }));
  resize(); reset();
};

// ---------- the home page
const thumbs = [];
const paintThumb = ([cv, m]) => { if (!cv.clientWidth) return; const [g, w, h] = sharp(cv); backdrop(g, w, h, w / 2, h / 2, w * .6); drawMap(g, m, { cx: w / 2, cy: h / 2, sx: w * .4, sy: h * .42, size: .55 }, null); };
const showHome = maps => {
  map = null; document.title = 'Lean proofs as a night sky'; $('home').hidden = false;
  if (!thumbs.length) for (const [id, m] of maps) {
    const a = document.createElement('a'), cv = document.createElement('canvas'), h = document.createElement('h2'), p = document.createElement('p'), c = document.createElement('p');
    a.href = '#' + id; h.textContent = m.main.title; p.textContent = m.main.notation; c.textContent = `${m.stars.length} stars, ${m.links.length} links`;
    a.append(cv, h, p, c); $('list').append(a); thumbs.push([cv, m]);
  }
  thumbs.forEach(paintThumb);
};
const open = async id => files[id] ??= build(await load(`data/theorems/${id}.json`), dictionary);
const route = async () => {
  try {
    const [dict, index] = files["/start"] ??= await Promise.all([load('data/nodes.json'), load('data/index.json')]);
    dictionary = dict;
    const ids = index.theorems.map(t => t.id), id = location.hash.slice(1);
    const found = ids.includes(id), maps = found ? null : await Promise.all(ids.map(async i => [i, await open(i)])), one = found && await open(id);
    $('home').hidden = $('map').hidden = $('error').hidden = true;
    if (found) showMap(one); else showHome(maps);
    scrollTo(0, 0);
  } catch (e) {
    console.error(e);
    $('error').hidden = false; $('error').textContent = 'The map could not be loaded. Please reload the page. If you opened the file directly, start a local web server instead.';
  }
};
addEventListener('hashchange', route);
new ResizeObserver(() => { resize(); if (!$('home').hidden) thumbs.forEach(paintThumb); }).observe(document.body);
new ResizeObserver(resize).observe($('stage'));
document.fonts?.ready.then(() => { resize(); });
route();
})();
