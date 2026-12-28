/* 외출대장 사진 인식 핵심 로직 (웹·안드로이드 앱 공용)
 * 표의 줄을 찾아 이름 칸을 하나씩 분리하고, 읽은 글자를 등록된 명단과 확률로 대조한다.
 * 화면(DOM)이나 저장소를 쓰지 않는다. 사진은 메모리에서만 다룬다. */
(function (scope) {
  'use strict';
  function ocrCore(root) {

  /* ---------- 이미지 전처리 ---------- */
  function toGray(rgba, w, h) {
    const g = new Uint8Array(w * h);
    for (let i = 0, p = 0; i < g.length; i++, p += 4) g[i] = (rgba[p] * 77 + rgba[p + 1] * 150 + rgba[p + 2] * 29) >> 8;
    return g;
  }
  // 어두운 방, 손전등, 그림자처럼 밝기가 고르지 않아도 종이가 고르게 밝아지도록 맞춘다.
  function evenLight(gray, w, h) {
    const b = Math.max(12, Math.round(Math.max(w, h) / 70)), cw = Math.ceil(w / b), ch = Math.ceil(h / b), hist = new Uint32Array(256);
    let paper = new Float32Array(cw * ch);
    for (let cy = 0; cy < ch; cy++) for (let cx = 0; cx < cw; cx++) {
      hist.fill(0); let n = 0;
      for (let y = cy * b; y < Math.min(h, cy * b + b); y += 2) for (let x = cx * b; x < Math.min(w, cx * b + b); x += 2) { hist[gray[y * w + x]]++; n++; }
      let v = 255, left = n * .15; while (v > 0 && (left -= hist[v]) > 0) v--;
      paper[cy * cw + cx] = v;
    }
    for (let pass = 0; pass < 2; pass++) {
      const next = new Float32Array(paper.length);
      for (let y = 0; y < ch; y++) for (let x = 0; x < cw; x++) {
        let sum = 0, n = 0;
        for (let j = Math.max(0, y - 1); j <= Math.min(ch - 1, y + 1); j++) for (let i = Math.max(0, x - 1); i <= Math.min(cw - 1, x + 1); i++) { sum += paper[j * cw + i]; n++; }
        next[y * cw + x] = sum / n;
      }
      paper = next;
    }
    const out = new Uint8Array(gray.length);
    for (let y = 0; y < h; y++) {
      const gy = Math.max(0, Math.min(ch - 1, y / b - .5)), y0 = gy | 0, y1 = Math.min(ch - 1, y0 + 1), fy = gy - y0;
      for (let x = 0; x < w; x++) {
        const gx = Math.max(0, Math.min(cw - 1, x / b - .5)), x0 = gx | 0, x1 = Math.min(cw - 1, x0 + 1), fx = gx - x0;
        const level = (paper[y0 * cw + x0] * (1 - fx) + paper[y0 * cw + x1] * fx) * (1 - fy) + (paper[y1 * cw + x0] * (1 - fx) + paper[y1 * cw + x1] * fx) * fy;
        out[y * w + x] = Math.min(255, gray[y * w + x] * 225 / Math.max(6, level));
      }
    }
    return out;
  }
  // 못 읽었을 때 이유를 알려 주기 위해 사진이 너무 어두운지, 흔들리거나 초점이 나갔는지 잰다.
  function photoTrouble(raw, flat, w, h) {
    const hist = new Uint32Array(256); for (let i = 0; i < raw.length; i += 5) hist[raw[i]]++;
    let left = raw.length / 5 * .3, bright = 255; while (bright > 0 && (left -= hist[bright]) > 0) bright--;
    if (bright < 16) return 'dark';
    const s = shrink(flat, w, h, 2400), k = Math.max(s.w, s.h) / 2400, W = s.w + 1, sum = new Uint32Array(W * (s.h + 1));
    for (let y = 0; y < s.h; y++) { let row = 0; for (let x = 0; x < s.w; x++) { row += s.gray[y * s.w + x]; sum[(y + 1) * W + x + 1] = sum[y * W + x + 1] + row; } }
    const mean = (x, y, r) => { const x0 = Math.max(0, x - r), x1 = Math.min(s.w, x + r + 1), y0 = Math.max(0, y - r), y1 = Math.min(s.h, y + r + 1); return (sum[y1 * W + x1] - sum[y0 * W + x1] - sum[y1 * W + x0] + sum[y0 * W + x0]) / ((y1 - y0) * (x1 - x0)); };
    const near = Math.max(1, Math.round(3 * k)), far = Math.max(4, Math.round(16 * k)); let fine = 0, rough = 0;
    for (let i = 0; i < s.gray.length; i += 7) { const x = i % s.w, y = (i / s.w) | 0, a = mean(x, y, near), b = mean(x, y, far); if (b - a > 12) { fine += Math.abs(s.gray[i] - a); rough += b - a; } }
    return rough > 0 && fine / rough < .75 ? 'blur' : '';
  }
  // 표 줄과 글자 줄이 가장 또렷하게 겹쳐 보이는 각도를 찾는다. 7°까지는 줄 찾기에서 처리하므로 그대로 둔다.
  function findTilt(gray, w, h) {
    const s = shrink(gray, w, h, 900), mask = darkMask(s.gray, s.w, s.h, .88), xs = [], ys = [];
    let count = 0; for (let i = 0; i < mask.length; i++) count += mask[i];
    const skip = Math.max(1, Math.round(count / 30000)); let k = 0;
    for (let y = 0; y < s.h; y++) for (let x = 0; x < s.w; x++) if (mask[y * s.w + x] && k++ % skip === 0) {
      // 점이 바둑판처럼 놓여 45°에서 줄이 있는 것처럼 보이는 착시를 막으려고 위치를 반 칸 안에서 흩뜨린다.
      xs.push(x - s.w / 2 + (k * .6180339887) % 1 - .5); ys.push(y - s.h / 2 + (k * .7548776662) % 1 - .5);
    }
    if (xs.length < 200) return 0;
    const span = Math.ceil(Math.hypot(s.w, s.h)) + 4, a = new Float64Array(span), b = new Float64Array(span);
    const focus = deg => {
      const c = Math.cos(deg * Math.PI / 180), q = Math.sin(deg * Math.PI / 180); a.fill(0); b.fill(0);
      for (let i = 0; i < xs.length; i++) { a[Math.round(ys[i] * c - xs[i] * q + span / 2)]++; b[Math.round(xs[i] * c + ys[i] * q + span / 2)]++; }
      let v = 0; for (let i = 1; i < span; i++) v += (a[i] - a[i - 1]) ** 2 + (b[i] - b[i - 1]) ** 2; return v;
    };
    let best = 0, top = 0; const level = focus(0);
    for (let d = -45; d < 45; d += 1) { const v = focus(d); if (v > top) { top = v; best = d; } }
    const center = best; for (let d = center - .75; d <= center + .75; d += .25) { const v = focus(d); if (v > top) { top = v; best = d; } }
    return Math.abs(best) > 7 && top > level * 1.1 ? best : 0;
  }
  // 작은 사진은 먼저 키운다. 칸 여백과 줄 두께를 큰 사진과 같은 비율로 다루기 위해서다.
  function enlarge(gray, w, h) {
    const k = Math.min(3, 1600 / Math.max(w, h)); if (k < 1.1) return { gray, w, h, k: 1 };
    const W = Math.round(w * k), HH = Math.round(h * k), out = new Uint8Array(W * HH);
    for (let y = 0; y < HH; y++) for (let x = 0; x < W; x++) out[y * W + x] = sample(gray, w, h, (x + .5) / k - .5, (y + .5) / k - .5);
    return { gray: out, w: W, h: HH, k };
  }
  function level(gray, w, h, deg) {
    if (!deg) return { gray, w, h, map: p => p };
    const t = deg * Math.PI / 180, c = Math.cos(t), q = Math.sin(t), W = Math.ceil(w * Math.abs(c) + h * Math.abs(q)), HH = Math.ceil(w * Math.abs(q) + h * Math.abs(c)), out = new Uint8Array(W * HH);
    for (let y = 0; y < HH; y++) for (let x = 0; x < W; x++) { const X = x - W / 2, Y = y - HH / 2; out[y * W + x] = sample(gray, w, h, X * c - Y * q + w / 2, X * q + Y * c + h / 2); }
    return { gray: out, w: W, h: HH, map: ([x, y]) => [(x - w / 2) * c + (y - h / 2) * q + W / 2, -(x - w / 2) * q + (y - h / 2) * c + HH / 2] };
  }
  // 그림자가 져도 줄을 찾도록 주변 밝기와 비교해 어두운 점만 남긴다.
  function darkMask(gray, w, h, level) {
    const W = w + 1, sum = new Uint32Array(W * (h + 1));
    for (let y = 0; y < h; y++) {
      let row = 0;
      for (let x = 0; x < w; x++) { row += gray[y * w + x]; sum[(y + 1) * W + x + 1] = sum[y * W + x + 1] + row; }
    }
    const r = Math.max(8, Math.round(Math.max(w, h) / 90)), mask = new Uint8Array(w * h);
    for (let y = 0; y < h; y++) {
      const y0 = Math.max(0, y - r), y1 = Math.min(h, y + r + 1);
      for (let x = 0; x < w; x++) {
        const x0 = Math.max(0, x - r), x1 = Math.min(w, x + r + 1);
        const mean = (sum[y1 * W + x1] - sum[y0 * W + x1] - sum[y1 * W + x0] + sum[y0 * W + x0]) / ((y1 - y0) * (x1 - x0));
        const v = gray[y * w + x];
        if (v < mean * level && mean - v > 5) mask[y * w + x] = 1;
      }
    }
    return mask;
  }
  function dilate(mask, w, h, dx, dy) {
    const out = new Uint8Array(mask.length), step = dy ? w : 1;
    for (let y = dy; y < h - dy; y++) for (let x = dx; x < w - dx; x++) {
      const i = y * w + x; if (mask[i] | mask[i - step] | mask[i + step]) out[i] = 1;
    }
    return out;
  }

  /* ---------- 표 줄 찾기 ---------- */
  const SLOPES = Array.from({ length: 49 }, (_, i) => (i - 24) * .01);
  function verticalLines(mask, w, h) {
    const wide = dilate(mask, w, h, 1, 0), bands = Math.max(12, Math.round(h / 84)), bh = h / bands;
    const tracks = [];
    for (let b = 0; b < bands; b++) {
      const yc = (b + .5) * bh, ys = [];
      for (let y = Math.ceil(b * bh); y < (b + 1) * bh && y < h; y += 2) ys.push(y);
      const score = new Float32Array(w), slope = new Float32Array(w);
      for (const s of SLOPES) {
        const off = ys.map(y => y * w + Math.round((y - yc) * s)), margin = Math.ceil(Math.abs(s) * bh / 2) + 2;
        for (let x = margin; x < w - margin; x++) {
          let hit = 0;
          for (let i = 0; i < off.length; i++) hit += wide[off[i] + x];
          const v = hit / off.length - Math.abs(s) * .02;
          if (v > score[x]) { score[x] = v; slope[x] = s; }
        }
      }
      const points = peaks(score, .8, 4).map(p => ({ b, y: yc, x: p, s: slope[Math.round(p)], v: score[Math.round(p)] }));
      const used = new Set();
      const open = tracks.filter(t => b - t[t.length - 1].b <= 4).sort((a, c) => c.length - a.length);
      for (const t of open) {
        const last = t[t.length - 1], ref = t[Math.max(0, t.length - 5)];
        const s = t.length > 2 ? (last.x - ref.x) / (last.y - ref.y) : last.s;
        const want = last.x + s * (yc - last.y), tol = Math.max(5, w * .004) * (1 + .4 * (b - last.b - 1));
        let best = -1;
        points.forEach((p, i) => { if (!used.has(i) && Math.abs(p.x - want) <= tol && (best < 0 || Math.abs(p.x - want) < Math.abs(points[best].x - want))) best = i; });
        if (best >= 0) { used.add(best); t.push(points[best]); }
      }
      points.forEach((p, i) => { if (!used.has(i)) tracks.push([p]); });
    }
    // 반사나 접힌 자국으로 끊긴 같은 세로줄을 이어 붙인다.
    tracks.sort((a, c) => c.length - a.length);
    for (let i = 0; i < tracks.length; i++) for (let j = tracks.length - 1; j > i; j--) {
      const [up, low] = tracks[i][0].b < tracks[j][0].b ? [tracks[i], tracks[j]] : [tracks[j], tracks[i]], gap = low[0].b - up[up.length - 1].b;
      if (Math.min(up.length, low.length) < 3 || gap < 1 || gap > bands * .4) continue;
      const u = up[up.length - 1], l = low[0], mid = (u.y + l.y) / 2, reach = Math.max(6, w * .006) * (1 + gap * .15);
      if (Math.abs(lineAt(up, mid) - lineAt(low, mid)) > reach) continue;
      tracks[i] = [...up, ...low]; tracks.splice(j, 1); j = tracks.length;
    }
    return tracks.filter(t => t.length >= 2).map(t => ({ points: t, top: t[0].y - bh / 2, bottom: t[t.length - 1].y + bh / 2, at: y => lineAt(t, y) }));
  }
  function peaks(score, min, gap) {
    const out = []; let start = -1, last = -1;
    const flush = () => {
      if (start < 0) return;
      let top = 0; for (let i = start; i <= last; i++) top = Math.max(top, score[i]);
      let sum = 0, n = 0; for (let i = start; i <= last; i++) if (score[i] >= top - .03) { sum += i; n++; }
      out.push(sum / n); start = -1;
    };
    for (let i = 0; i < score.length; i++) if (score[i] >= min) { if (start >= 0 && i - last > gap) flush(); if (start < 0) start = i; last = i; }
    flush();
    return out;
  }
  function lineAt(t, y) {
    if (t.length === 1) return t[0].x + t[0].s * (y - t[0].y);
    let i = 1; while (i < t.length - 1 && t[i].y < y) i++;
    let a = t[i - 1], b = t[i];
    if (y < t[0].y && t.length > 3) { a = t[0]; b = t[3]; }
    if (y > t[t.length - 1].y && t.length > 3) { a = t[t.length - 4]; b = t[t.length - 1]; }
    return a.x + (b.x - a.x) * (y - a.y) / (b.y - a.y);
  }
  // 두 세로줄 사이에서 반복되는 가로줄을 찾아 칸으로 나눈다.
  function stripRows(tall, w, h, left, right) {
    const top = Math.max(2, Math.floor(Math.max(left.top, right.top) - h * .04)), bottom = Math.min(h - 3, Math.ceil(Math.min(left.bottom, right.bottom) + h * .04));
    if (bottom - top < h * .02) return null;
    const score = new Float32Array(h), slope = new Float32Array(h), n = 48;
    for (let y = top; y <= bottom; y++) {
      const a = left.at(y) + 4, b = right.at(y) - 4, c = (a + b) / 2;
      if (b - a < 16 || a < 0 || b >= w) continue;
      for (const s of SLOPES) {
        let hit = 0;
        for (let i = 0; i < n; i++) {
          const x = a + (b - a) * i / (n - 1), yy = Math.round(y + (x - c) * s);
          if (yy > 0 && yy < h) hit += tall[yy * w + Math.round(x)];
          if (i === 15 && hit < 9) break;
        }
        const v = hit / n - Math.abs(s) * .02;
        if (v > score[y]) { score[y] = v; slope[y] = s; }
      }
    }
    const lines = peaks(score, .8, 4).map(y => ({ y, s: slope[Math.round(y)] }));
    if (lines.length < 2) return null;
    const gaps = lines.slice(1).map((l, i) => l.y - lines[i].y).filter(g => g > h * .006 && g < h * .34);
    if (!gaps.length) return null;
    let pitch = 0, votes = 0;
    for (const g of gaps) { const near = gaps.filter(o => Math.abs(o - g) <= g * .16); if (near.length > votes) { votes = near.length; pitch = median(near); } }
    const rows = [];
    let local = pitch;
    for (let i = 1; i < lines.length; i++) {
      const a = lines[i - 1], b = lines[i], gap = b.y - a.y, k = Math.round(gap / local);
      if (k < 1 || k > 6 || Math.abs(gap / k - local) > local * .24) continue;
      if (k === 1) local = local * .7 + gap * .3;
      for (let j = 0; j < k; j++) {
        const y0 = a.y + gap * j / k, y1 = a.y + gap * (j + 1) / k, s0 = a.s + (b.s - a.s) * j / k, s1 = a.s + (b.s - a.s) * (j + 1) / k;
        rows.push(cell(left, right, y0, s0, y1, s1, k > 1));
      }
    }
    const real = rows.filter(r => !r.guessed).length;
    return real >= 2 ? { left, right, rows, pitch, real } : null;
  }
  // 흔들림·접힘으로 일부 가로줄이 안 보이면, 확인된 줄 간격을 이어서 빠진 칸을 채운다.
  function fillRows(strip, reach = 0) {
    const known = strip.rows, out = [], first = known[0], last = known[known.length - 1];
    const make = (y0, s0, y1, s1) => cell(strip.left, strip.right, y0, s0, y1, s1, true);
    const pitchAt = i => median(known.slice(Math.max(0, i - 2), i + 3).map(r => r.h));
    const top = Math.max(strip.left.top, strip.right.top), bottom = Math.max(reach, Math.min(strip.left.bottom, strip.right.bottom));
    let y = first.y0, p = pitchAt(0);
    for (let n = 0; n < 60 && y - p > top - p * .5; n++, y -= p) out.unshift(make(y - p, first.s0, y, first.s0));
    known.forEach((r, i) => {
      const before = known[i - 1];
      if (before) {
        const gap = r.y0 - before.y1, h = (pitchAt(i - 1) + pitchAt(i)) / 2, k = Math.round(gap / h);
        for (let j = 0; j < k && k < 80; j++) out.push(make(before.y1 + gap * j / k, before.s1 + (r.s0 - before.s1) * j / k, before.y1 + gap * (j + 1) / k, before.s1 + (r.s0 - before.s1) * (j + 1) / k));
      }
      out.push(r);
    });
    y = last.y1; p = pitchAt(known.length - 1);
    for (let n = 0; n < 60 && y + p < bottom + p * .5; n++, y += p) out.push(make(y, last.s1, y + p, last.s1));
    return { ...strip, rows: out };
  }
  function cell(left, right, y0, s0, y1, s1, guessed) {
    const corner = (line, y, s) => { const c = (left.at(y) + right.at(y)) / 2; let yy = y; for (let i = 0; i < 2; i++) yy = y + (line.at(yy) - c) * s; return [line.at(yy), yy]; };
    const tl = corner(left, y0, s0), tr = corner(right, y0, s0), bl = corner(left, y1, s1), br = corner(right, y1, s1);
    return { quad: [tl, tr, br, bl], x: (tl[0] + tr[0] + bl[0] + br[0]) / 4, y: (tl[1] + tr[1] + bl[1] + br[1]) / 4, w: (tr[0] - tl[0] + br[0] - bl[0]) / 2, h: y1 - y0, s: (s0 + s1) / 2, y0, y1, s0, s1, guessed };
  }
  function median(a) { const s = [...a].sort((x, y) => x - y); return s[s.length >> 1]; }

  function findStrips(gray, w, h, level = .88) {
    const mask = darkMask(gray, w, h, level), tall = dilate(mask, w, h, 0, 1), lines = verticalLines(mask, w, h);
    const strips = [];
    for (const a of lines) {
      // 바로 오른쪽 세로줄과 짝을 지운다.
      const next = lines.filter(b => b !== a).map(b => {
        const t = Math.max(a.top, b.top), e = Math.min(a.bottom, b.bottom), m = (t + e) / 2;
        return { b, t, e, d: e > t ? b.at(m) - a.at(m) : -1 };
      }).filter(o => o.d > Math.max(20, w * .02) && o.d < w * .5).sort((x, y) => x.d - y.d);
      const seen = [];
      for (const o of next.slice(0, 8)) {
        // 가까운 줄이 이 구간을 거의 다 덮을 때만 먼 줄을 건너뛴다. 짧게 끊긴 손글씨 획이 칸을 자르지 않게 한다.
        if (seen.some(s => Math.min(s.e, o.e) - Math.max(s.t, o.t) > (o.e - o.t) * .7)) continue;
        seen.push(o);
        const strip = stripRows(tall, w, h, a, o.b);
        if (strip) strips.push(strip);
      }
    }
    return { strips, lines };
  }

  /* ---------- 칸 → 모델 입력 ---------- */
  const H = 48;
  const VIEWS = { full: { r: 0 }, trim: { r: .15 }, narrow: { r: .24 }, print: { r: 0, print: true }, printTrim: { r: .15, print: true } };
  function cropCell(gray, w, h, quad, view) {
    const [tl, tr, br, bl] = quad, cw = Math.hypot(tr[0] - tl[0], tr[1] - tl[1]), ch = Math.hypot(bl[0] - tl[0], bl[1] - tl[1]);
    const iu = view.free ? 0 : Math.min(.08, 3.5 / cw), iv = view.free ? 0 : Math.max(.05, Math.min(.12, 3 / ch));
    const u0 = iu, u1 = 1 - iu - view.r, v0 = iv, v1 = 1 - iv;
    const width = Math.max(24, Math.min(480, Math.round(cw * (u1 - u0) * H / (ch * (v1 - v0)))));
    const px = new Float32Array(H * width), sub = Math.max(1, Math.min(4, Math.round(ch / H)));
    for (let j = 0; j < H; j++) for (let i = 0; i < width; i++) {
      let sum = 0;
      for (let q = 0; q < sub; q++) for (let p = 0; p < sub; p++) {
        const v = v0 + (v1 - v0) * (j + (q + .5) / sub) / H, u = u0 + (u1 - u0) * (i + (p + .5) / sub) / width;
        const x = (tl[0] * (1 - u) + tr[0] * u) * (1 - v) + (bl[0] * (1 - u) + br[0] * u) * v;
        const y = (tl[1] * (1 - u) + tr[1] * u) * (1 - v) + (bl[1] * (1 - u) + br[1] * u) * v;
        sum += sample(gray, w, h, x, y);
      }
      px[j * width + i] = sum / (sub * sub);
    }
    if (view.print) keepPrint(px);
    return { width, px };
  }
  function sample(g, w, h, x, y) {
    x = Math.max(0, Math.min(w - 1.001, x)); y = Math.max(0, Math.min(h - 1.001, y));
    const xi = x | 0, yi = y | 0, fx = x - xi, fy = y - yi, i = yi * w + xi;
    return (g[i] * (1 - fx) + g[i + 1] * fx) * (1 - fy) + (g[i + w] * (1 - fx) + g[i + w + 1] * fx) * fy;
  }
  // 인쇄 글자보다 옅은 손글씨 표시(○·×)를 흐리게 만든 보조 사진.
  function keepPrint(px) {
    const s = Float32Array.from(px).sort(), ink = s[Math.floor(s.length * .02)], paper = s[Math.floor(s.length * .7)], cut = ink + (paper - ink) * .42;
    for (let i = 0; i < px.length; i++) px[i] = px[i] <= ink ? 30 : px[i] >= cut ? 225 : 30 + 195 * (px[i] - ink) / (cut - ink);
  }

  /* ---------- 읽은 결과와 명단 대조 ---------- */
  function normalizeName(name) { return String(name).normalize('NFKC').replace(/[^가-힣0-9]/g, ''); }
  // ○·×·칸 선이 글자로 잘못 읽힐 때 자주 나오는 모양. 이름 뒤에 붙어도 다른 이름으로 보지 않는다.
  const MARK_LIKE = new Set([...'이아어에의인오으0OoQCcDXx1IlJ○×〇°ㅇ']);
  function extraCost(ch, after) {
    if (/[가-힣]/.test(ch)) return after && MARK_LIKE.has(ch) ? .8 : 5;
    if (/[0-9]/.test(ch)) return MARK_LIKE.has(ch) ? .8 : 3.5;
    return .25;
  }
  function makeLexicon(names, charIndex) {
    const lex = [], people = {};
    names.map(normalizeName).forEach(n => { people[n] = (people[n] || 0) + 1; });
    for (const name of Object.keys(people)) {
      if (!/^[가-힣]{2,6}[0-9]*$/.test(name)) continue;
      const ids = [...name].map(c => charIndex.get(c));
      if (ids.every(i => i > 0)) lex.push({ name, ids, people: people[name] });
      // 동그라미 표시는 ‘이’로 읽히기 쉬우므로 ‘○○이’는 ‘○○+동그라미’와 구분될 때만 확정한다.
      if (/^[가-힣]{2,}이$/.test(name) && !people[name.slice(0, -1)]) lex.push({ name: name.slice(0, -1), ids: ids.slice(0, -1), people: 0, shadow: true });
    }
    return lex;
  }
  function decodeFrames(p, T, C, chars) {
    const best = new Int32Array(T), peak = new Float32Array(T); let text = '', conf = 0, n = 0, prev = 0;
    for (let t = 0; t < T; t++) {
      let k = 0, m = -1; const o = t * C;
      for (let c = 0; c < C; c++) if (p[o + c] > m) { m = p[o + c]; k = c; }
      best[t] = k; peak[t] = Math.log(m + 1e-9);
      if (k !== prev && k !== 0) { text += chars[k]; conf += m; n++; }
      prev = k;
    }
    return { p, T, C, best, peak, text: text.trim(), conf: n ? conf / n : 0, chars };
  }
  // 이름이 칸 안 어디엔가 그대로 있을 때의 비용. 0에 가까울수록 확실하다.
  function nameCost(f, ids) {
    const { p, T, C, best, peak, chars } = f, n = ids.length, INF = 1e9, space = chars.length - 1;
    let state = new Float64Array(2 * n + 2).fill(INF); state[0] = 0; // 0:앞 군더더기, 2i+1:글자, 2i+2:글자 뒤 빈칸, 2n+1:뒤 군더더기
    for (let t = 0; t < T; t++) {
      const o = t * C, next = new Float64Array(2 * n + 2).fill(INF), k = best[t];
      const isNew = k !== 0 && k !== space && (t === 0 || best[t - 1] !== k);
      const blank = Math.min(12, peak[t] - Math.log(Math.max(p[o], p[o + space]) + 1e-6));
      next[0] = state[0] + (isNew ? extraCost(chars[k], false) : 0);
      for (let i = 0; i < n; i++) {
        const cost = Math.min(12, peak[t] - Math.log(p[o + ids[i]] + 1e-6)), c = 2 * i + 1;
        let from = Math.min(state[c], state[c - 1]);
        if (i > 0 && ids[i] !== ids[i - 1]) from = Math.min(from, state[c - 2]);
        next[c] = from + cost;
        if (i < n - 1) next[c + 1] = Math.min(state[c], state[c + 1]) + blank;
      }
      const tail = Math.min(state[2 * n - 1], state[2 * n + 1]);
      next[2 * n + 1] = tail + (isNew ? extraCost(chars[k], true) : 0);
      state = next;
    }
    return Math.min(state[2 * n - 1], state[2 * n + 1]);
  }
  function rankNames(f, lex) { return lex.map(l => ({ name: l.name, cost: nameCost(f, l.ids) })).sort((a, b) => a.cost - b.cost); }


  /* ---------- 글자 영역 찾기 (표 줄이 안 보이는 사진용) ---------- */
  function shrink(gray, w, h, limit) {
    const k = Math.min(1, limit / Math.max(w, h));
    if (k === 1) return { gray, w, h, k };
    const W = Math.max(1, Math.round(w * k)), HH = Math.max(1, Math.round(h * k)), out = new Uint8Array(W * HH), sx = w / W, sy = h / HH;
    for (let y = 0; y < HH; y++) {
      const y0 = Math.floor(y * sy), y1 = Math.max(y0 + 1, Math.min(h, Math.floor((y + 1) * sy)));
      for (let x = 0; x < W; x++) {
        const x0 = Math.floor(x * sx), x1 = Math.max(x0 + 1, Math.min(w, Math.floor((x + 1) * sx)));
        let sum = 0; for (let j = y0; j < y1; j++) for (let i = x0; i < x1; i++) sum += gray[j * w + i];
        out[y * W + x] = sum / ((y1 - y0) * (x1 - x0));
      }
    }
    return { gray: out, w: W, h: HH, k };
  }
  function turn(gray, w, h, quarter) {
    if (!quarter) return { gray, w, h };
    const W = quarter === 2 ? w : h, HH = quarter === 2 ? h : w, out = new Uint8Array(gray.length);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
      const X = quarter === 1 ? h - 1 - y : quarter === 2 ? w - 1 - x : y, Y = quarter === 1 ? x : quarter === 2 ? h - 1 - y : w - 1 - x;
      out[Y * W + X] = gray[y * w + x];
    }
    return { gray: out, w: W, h: HH };
  }
  function detectInput(gray, w, h) {
    const s = shrink(gray, w, h, 1280), W = Math.ceil(s.w / 32) * 32, HH = Math.ceil(s.h / 32) * 32, data = new Float32Array(3 * W * HH);
    const mean = [.406, .456, .485], std = [.225, .224, .229];
    for (let y = 0; y < HH; y++) for (let x = 0; x < W; x++) {
      const v = s.gray[Math.min(s.h - 1, y) * s.w + Math.min(s.w - 1, x)] / 255;
      for (let c = 0; c < 3; c++) data[(c * HH + y) * W + x] = (v - mean[c]) / std[c];
    }
    return { data, W, H: HH, k: s.k };
  }
  function textBoxes(prob, W, HH, k) {
    const seen = new Uint8Array(W * HH), stack = [], parts = [];
    for (let i = 0; i < prob.length; i++) {
      if (seen[i] || prob[i] < .3) continue;
      const xs = [], ys = []; let sum = 0; seen[i] = 1; stack.push(i);
      while (stack.length) {
        const q = stack.pop(), x = q % W, y = (q / W) | 0; xs.push(x); ys.push(y); sum += prob[q];
        for (const [n, ok] of [[q - 1, x > 0], [q + 1, x < W - 1], [q - W, y > 0], [q + W, y < HH - 1]]) if (ok && !seen[n] && prob[n] >= .3) { seen[n] = 1; stack.push(n); }
      }
      if (xs.length >= 16 && sum / xs.length >= .55) parts.push({ xs, ys });
      if (parts.length > 600) break;
    }
    // 긴 글자 줄의 기울기를 모아 사진 전체의 기울기로 쓴다.
    const angles = parts.map(p => {
      const n = p.xs.length, mx = p.xs.reduce((a, b) => a + b) / n, my = p.ys.reduce((a, b) => a + b) / n; let xx = 0, yy = 0, xy = 0;
      for (let i = 0; i < n; i++) { const a = p.xs[i] - mx, b = p.ys[i] - my; xx += a * a; yy += b * b; xy += a * b; }
      return { a: .5 * Math.atan2(2 * xy, xx - yy), long: xx > yy * 6 };
    }).filter(o => o.long && Math.abs(o.a) < .5).map(o => o.a);
    const angle = angles.length >= 3 ? median(angles) : 0, c = Math.cos(angle), s = Math.sin(angle);
    return parts.map(p => {
      let u0 = 1e9, u1 = -1e9, v0 = 1e9, v1 = -1e9;
      for (let i = 0; i < p.xs.length; i++) { const u = p.xs[i] * c + p.ys[i] * s, v = p.ys[i] * c - p.xs[i] * s; u0 = Math.min(u0, u); u1 = Math.max(u1, u + 1); v0 = Math.min(v0, v); v1 = Math.max(v1, v + 1); }
      const grow = (u1 - u0) * (v1 - v0) * 1.5 / (2 * (u1 - u0 + v1 - v0));
      return textBox((u0 - grow) / k, (v0 - grow) / k, (u1 + grow) / k, (v1 + grow) / k, c, s);
    }).filter(b => b.h > 8 && b.w > 5);
  }
  function textBox(u0, v0, u1, v1, c, s) {
    const at = (u, v) => [u * c - v * s, u * s + v * c];
    return { quad: [at(u0, v0), at(u1, v0), at(u1, v1), at(u0, v1)], u0, v0, u1, v1, c, s, w: u1 - u0, h: v1 - v0, v: (v0 + v1) / 2, u: (u0 + u1) / 2 };
  }

  /* ---------- 전체 인식 순서 ---------- */
  const VIEW_LIMIT = 9, SURE_COST = 1.7, SURE_GAP = 1.6, HINT_COST = 5.5;
  const digitsOf = text => { const m = String(text).replace(/\s/g, '').match(/^[^0-9가-힣]*([0-9]{1,3})[^0-9가-힣]*$/); return m ? +m[1] : 0; };
  const HEADER = /^(.명|이름|성함|연번|번호)$/;
  const nameLike = text => /^[^가-힣]*[가-힣](?:\s*[가-힣]){1,4}[^가-힣]*$/.test(text);

  // 같은 칸을 여러 방식으로 읽은 결과를 평균해 한 번의 오독에 흔들리지 않게 한다.
  function mergeReads(reads, lex) {
    const all = lex.map(l => ({ name: l.name, shadow: l.shadow, cost: reads.reduce((s, f) => s + Math.min(VIEW_LIMIT, nameCost(f, l.ids)), 0) / reads.length })).sort((a, b) => a.cost - b.cost);
    const clean = [...reads].sort((a, b) => b.conf - a.conf)[0];
    return { ranks: all.slice(0, 6), text: clean ? clean.text.replace(/[^가-힣0-9]/g, '') : '' };
  }
  const isSure = r => r.length > 0 && r[0].cost <= SURE_COST && (r.length < 2 || r[1].cost - r[0].cost >= SURE_GAP);
  // 한 사람은 한 줄에만 나온다. 확실한 줄부터 이름을 정하고 나머지는 남은 이름과 비교한다.
  function assignNames(rows, lex) {
    const room = new Map(lex.map(l => [l.name, l.people])), left = new Set(rows);
    for (;;) {
      let pick = null;
      for (const r of left) {
        const free = r.ranks.filter(x => room.get(x.name) > 0); if (!free.length) continue;
        const rivals = [...free.slice(1), ...r.ranks.filter(x => x.shadow)].map(x => x.cost), gap = rivals.length ? Math.min(...rivals) - free[0].cost : VIEW_LIMIT, key = free[0].cost - Math.min(gap, 6) * .5;
        if (!pick || key < pick.key) pick = { r, best: free[0], gap, key };
      }
      if (!pick) break;
      const { r, best, gap } = pick, first = r.ranks.find(x => !x.shadow); left.delete(r);
      // 더 잘 맞는 이름을 다른 줄이 이미 가져갔다면, 비슷한 다른 사람으로 바꿔 넣지 않는다.
      if (first.name !== best.name && first.cost < best.cost - .5) { if (first.cost > SURE_COST && best.cost <= HINT_COST) { r.name = best.name; r.sure = false; room.set(best.name, room.get(best.name) - 1); } continue; }
      const seen = [...r.text], diff = [...best.name].length === seen.length ? [...best.name].filter((c, i) => c !== seen[i]).length : 9;
      if (best.cost <= SURE_COST && gap >= SURE_GAP) { r.name = best.name; r.sure = true; }
      else if (best.cost <= HINT_COST || (diff === 1 && gap >= .8)) { r.name = best.name; r.sure = false; }
      if (r.name) room.set(r.name, room.get(r.name) - 1);
    }
    // 이름 뒤 숫자만 표시에 가려졌고, 숫자가 다른 동명이인은 모두 다른 줄에서 확인됐다면 남은 한 명으로 확정한다.
    const base = n => n.replace(/[0-9]+$/, ''), sureNames = new Set([...rows].filter(r => r.sure).map(r => r.name));
    for (const r of rows) if (!r.sure && r.text) {
      const family = lex.filter(l => /[0-9]$/.test(l.name) && base(l.name) === r.text), rest = family.filter(l => !sureNames.has(l.name));
      if (family.length > 1 && rest.length === 1 && !lex.some(l => l.name === r.text && !l.shadow) && rows.filter(o => !o.sure && o.text === r.text).length === 1) { r.name = rest[0].name; r.sure = true; }
    }
  }

  async function scan(original, engine) {
    const lex = makeLexicon(engine.names, engine.charIndex), say = engine.progress || (() => {});
    const quality = r => r ? r.rows.filter(x => x.sure).length + r.rows.filter(x => x.name && !x.sure).length * .3 : 0;
    const photo = enlarge(original.gray, original.w, original.h), flat = evenLight(photo.gray, photo.w, photo.h), base = level(flat, photo.w, photo.h, findTilt(flat, photo.w, photo.h)), pages = [];
    const pageAt = q => pages[q] || (pages[q] = turn(base.gray, base.w, base.h, q));
    let best = null, spare = null;
    // 보통 사진 → 옆이나 거꾸로 찍은 사진 → 흔들려 줄이 옅은 사진 순서로 시도한다.
    for (const [quarter, depth] of [[0, .88], [1, .88], [3, .88], [2, .88], [0, .94]]) {
      say(quarter ? '사진 방향을 바꿔 확인하는 중…' : '표에서 이름 칸을 찾는 중…');
      const probe = await probeTable(pageAt(quarter), lex, engine, depth);
      if (!probe) continue;
      probe.quarter = quarter;
      // 등록된 이름이 하나도 안 보이는 방향은 미뤄 두고 다른 방향부터 본다.
      if (!probe.hits) { if (!spare || probe.likely > spare.likely) spare = probe; if (probe.clear) break; continue; }
      const result = await readTable(probe, lex, engine);
      if (quality(result) > quality(best)) best = result;
      if (best && quality(best) >= Math.max(1, best.rows.length * .34)) break;
    }
    if (!best && spare) best = await readTable(spare, lex, engine);
    // 표 일부를 못 읽었으면 옅은 줄까지 찾아 다시 읽고, 그래도 빠진 줄은 글자 위치를 직접 찾아 채운다.
    const short = r => r.unread.length + r.rows.filter(x => x.name && !x.sure).length * .5 >= Math.max(2, (r.rows.length + r.unread.length) * .12) || r.cut;
    if (best && quality(best) && short(best)) {
      say('흐린 부분을 다시 확인하는 중…');
      const probe = await probeTable(pageAt(best.quarter), lex, engine, .94);
      if (probe && probe.hits) { probe.quarter = best.quarter; const again = await readTable(probe, lex, engine); if (quality(again) > quality(best) || (quality(again) === quality(best) && again.unread.length < best.unread.length)) best = again; }
      if (best.unread.length >= 2 || best.cut) {
        const found = await scanFree(pageAt(best.quarter), lex, engine, true);
        if (found) { const joined = joinResults(best, found, lex); best = quality(found) > quality(joined) ? found : joined; }
      }
    } else if (!best || (quality(best) < Math.max(2, best.rows.length * .34) && !(spare && spare.clear && best.rows.length))) {
      say('글자 위치를 직접 찾는 중…');
      const found = await scanFree(pageAt(0), lex, engine);
      if (found && quality(found) > quality(best)) best = found;
    }
    const got = best ? best.rows.filter(x => x.sure).length : 0, trouble = !best || got < (best.rows.length + best.unread.length) * .6 ? photoTrouble(photo.gray, flat, photo.w, photo.h) : '';
    if (!best) return { rows: [], lines: [], regions: [], unread: [], marked: false, view: null, trouble };
    best.trouble = trouble; best.lines = paperOrder(best.rows, best.unread);
    // 원본 사진의 점을 바로 세운 사진의 점으로 옮기는 식. 미리보기를 같은 방향으로 그리는 데 쓴다.
    const q = best.quarter || 0, W = base.w, HH = base.h, place = p => { const [x, y] = base.map([p[0] * photo.k, p[1] * photo.k]); return q === 1 ? [HH - y, x] : q === 2 ? [W - x, HH - y] : q === 3 ? [y, W - x] : [x, y]; };
    const o = place([0, 0]), i = place([1, 0]), j = place([0, 1]);
    best.view = { matrix: [i[0] - o[0], i[1] - o[1], j[0] - o[0], j[1] - o[1], o[0], o[1]], w: q % 2 ? HH : W, h: q % 2 ? W : HH };
    return best;
  }
  // 종이와 나란히 놓고 비교할 수 있게, 읽은 줄과 못 읽은 줄을 종이에 적힌 순서(왼쪽 단부터 위→아래)로 늘어놓는다.
  function paperOrder(rows, unread) {
    const all = [...rows, ...unread.map(u => ({ unread: true, number: u.label, quad: u.quad }))].map(r => ({ r, x: (r.quad[0][0] + r.quad[2][0]) / 2, y: (r.quad[0][1] + r.quad[2][1]) / 2, h: r.quad[3][1] - r.quad[0][1] }));
    if (!all.length) return [];
    const wide = median(all.map(o => o.h)) * 4; let column = 0, last = null;
    for (const o of [...all].sort((a, b) => a.x - b.x)) { if (last !== null && o.x - last > wide) column++; last = o.x; o.column = column; }
    return all.sort((a, b) => a.column - b.column || a.y - b.y).map(o => o.r);
  }
  // 표에서 읽은 결과에, 글자 위치로 찾은 결과 중 같은 이름 열에 있는 것만 보탠다.
  function joinResults(table, found, lex) {
    const middle = q => [(q[0][0] + q[2][0]) / 2, (q[0][1] + q[2][1]) / 2], rows = [...table.rows], unread = [...table.unread];
    const spans = table.regions.map(r => r.name).map(q => ({ at: y => { const f = (y - q[0][1]) / Math.max(1, q[3][1] - q[0][1]); return [q[0][0] + (q[3][0] - q[0][0]) * f, q[1][0] + (q[2][0] - q[1][0]) * f]; } }));
    for (const f of found.rows) {
      const [x, y] = middle(f.quad), high = f.quad[3][1] - f.quad[0][1], near = r => { const m = middle(r.quad); return Math.abs(m[1] - y) < high * .6 && Math.abs(m[0] - x) < high * 2.5; };
      if (!spans.some(s => { const [l, r] = s.at(y); return x > l - high * .5 && x < r + high * .5; })) continue;
      const i = rows.findIndex(near), gap = unread.findIndex(near);
      if (i >= 0) { if (!rows[i].sure && f.ranks[0].cost < rows[i].ranks[0].cost) rows[i] = { ...f, number: rows[i].number || f.number }; }
      else { rows.push({ ...f, number: gap >= 0 && unread[gap].label ? unread[gap].label : f.number }); if (gap >= 0) unread.splice(gap, 1); }
    }
    for (const r of rows) { r.name = ''; r.sure = false; }
    rows.sort((a, b) => a.quad[0][1] - b.quad[0][1]); assignNames(rows, lex);
    return { ...table, rows, unread };
  }

  async function readCells(engine, page, quads, view, onRow) {
    const out = [];
    for (let i = 0; i < quads.length; i += 6) {
      out.push(...await engine.read(quads.slice(i, i + 6).map(q => cropCell(page.gray, page.w, page.h, q, view))));
      if (onRow) onRow(Math.min(quads.length, i + 6));
    }
    return out;
  }
  function pickSpread(rows, n) {
    if (rows.length <= n) return rows;
    return Array.from({ length: n }, (_, i) => rows[Math.round(i * (rows.length - 1) / (n - 1))]);
  }

  async function probeTable(page, lex, engine, level) {
    const small = shrink(page.gray, page.w, page.h, 2400), up = 1 / small.k;
    const big = r => ({ ...r, quad: r.quad.map(q => [q[0] * up, q[1] * up]) });
    const strips = findStrips(small.gray, small.w, small.h, level).strips.filter(s => {
      const r = s.rows[s.rows.length >> 1], ratio = r.w / r.h; return ratio > .9 && ratio < 12 && r.h * up > 13;
    }).sort((a, b) => b.real - a.real).slice(0, 10);
    if (!strips.length) return null;
    for (const s of strips) {
      // 먼저 3칸만 읽어 보고, 이름이나 번호로 보이는 열만 더 읽는다.
      const spread = pickSpread(s.rows.filter(r => !r.guessed), 6), probe = [], reads = [];
      for (const part of [spread.filter((_, i) => i % 2 === 0), spread.filter((_, i) => i % 2 === 1)]) {
        if (probe.length && !reads.some(f => nameLike(f.text) || digitsOf(f.text))) break;
        probe.push(...part); reads.push(...await readCells(engine, page, part.map(r => big(r).quad), VIEWS.full));
      }
      s.hits = reads.filter(f => { const r = rankNames(f, lex); return isSure(r) || (r.length && r[0].cost < 3); }).length;
      s.names = reads.filter(f => nameLike(f.text)).length; s.sharp = reads.reduce((v, f) => v + (nameLike(f.text) ? f.conf : 0), 0); s.count = probe.length;
      s.numbers = reads.map((f, i) => ({ n: digitsOf(f.text), i: s.rows.indexOf(probe[i]) })).filter(o => o.n).sort((a, b) => a.i - b.i);
    }
    const top = Math.max(...strips.map(s => s.hits * 3 + s.names * (s.names >= s.count * .5 ? 1 : .2)));
    if (top <= 0) return null;
    // 이름이 두 단으로 나뉜 대장도 모두 읽는다.
    const chosen = strips.filter(s => { const v = s.hits * 3 + s.names; return v > 0 && (s.hits >= 1 ? s.hits >= s.count * .34 || v >= top * .9 : top < 3 * s.count && v >= top && s.names >= s.count * .5); });
    // 손글씨 획을 세로줄로 잘못 보면 같은 열이 두 번 잡힐 수 있다. 겹치는 열은 이름이 가장 많이 확인된 하나만 쓴다.
    const nameStrips = [];
    const worth = s => s.hits / s.count * s.real + s.names / s.count * .1;
    for (const s of chosen.sort((a, b) => worth(b) - worth(a))) {
      const a = s.rows[0], z = s.rows[s.rows.length - 1];
      if (!nameStrips.some(o => {
        const oa = o.rows[0], oz = o.rows[o.rows.length - 1], y = Math.min(z.y1, oz.y1) - Math.max(a.y0, oa.y0); if (y <= 0) return false;
        const m = (Math.min(z.y1, oz.y1) + Math.max(a.y0, oa.y0)) / 2, l = s.left.at(m), r = s.right.at(m), ol = o.left.at(m), or = o.right.at(m);
        return Math.min(r, or) - Math.max(l, ol) > Math.min(r - l, or - ol) * .5;
      })) nameStrips.push(s);
    }
    nameStrips.sort((a, b) => a.rows[0].x - b.rows[0].x);
    return { page, strips, nameStrips, big, hits: Math.max(...strips.map(s => s.hits)), likely: Math.max(...strips.map(s => s.sharp)), clear: strips.some(s => s.count >= 3 && s.sharp >= s.count * .7) };
  }
  async function readTable({ page, strips, nameStrips, big, quarter }, lex, engine) {
    const say = engine.progress || (() => {});
    // 이름 열의 아래쪽 줄이 안 보여도 옆 열(연번 등)이 이어지는 데까지는 이름이 있다고 보고 확인한다.
    const reach = Math.max(0, ...strips.filter(s => s.real >= 5).map(s => s.rows[s.rows.length - 1].y1));
    nameStrips.forEach((s, i) => { nameStrips[i] = fillRows(s, reach); });
    const rows = [], regions = [], unread = [], total = nameStrips.reduce((n, s) => n + s.rows.length, 0); let done = 0;
    for (const s of nameStrips) {
      const quads = s.rows.map(r => big(r).quad), reads = quads.map(() => []);
      const more = async (which, view, note) => { const got = await readCells(engine, page, which.map(i => quads[i]), view, note); got.forEach((f, i) => reads[which[i]].push(f)); };
      const unsure = (cost, gap) => quads.map((_, i) => i).filter(i => { const m = mergeReads(reads[i], lex), r = m.ranks;
        // 또렷하게 읽혔는데 비슷한 등록 이름조차 없으면 다시 읽어도 달라지지 않는다.
        if (reads[i].some(f => f.conf > .9) && !(r.length && r[0].cost < VIEW_LIMIT - .5)) return false;
        return !(isSure(r) && r[0].cost < cost && (r.length < 2 || r[1].cost - r[0].cost >= gap)); });
      await more(quads.map((_, i) => i), VIEWS.full, n => say(`이름 읽는 중… ${done + n}/${total}줄`));
      done += s.rows.length;
      const again = unsure(.5, 5);
      if (again.length) say(`겹쳐 쓴 표시가 있는 ${again.length}줄을 다시 확인하는 중…`);
      await more(again, VIEWS.trim);
      const doubt = unsure(.9, SURE_GAP);
      await more(doubt, VIEWS.printTrim); await more(doubt, VIEWS.print);
      const found = findSerial(s, strips), serial = found && fillRows(found), { numbers, first } = serial ? await readSerials(s, serial, page, big, engine) : { numbers: [], first: null };
      const list = s.rows.map((r, i) => ({ ...mergeReads(reads[i], lex), quad: quads[i], number: numbers[i] || 0, guessed: r.guessed }));
      // 머리글(성명)과 줄을 추정해 만든 빈 칸은 결과에서 뺀다.
      const keep = list.map((r, i) => isSure(r.ranks) || (!r.guessed && nameLike(r.text) && !(i < 3 && HEADER.test(r.text))));
      rows.push(...list.filter((_, i) => keep[i]));
      // 이름들 사이에 있는데 읽지 못한 줄은 빠뜨리지 않고 알린다(빛 반사·가림·얼룩).
      const from = keep.indexOf(true), to = keep.lastIndexOf(true);
      list.forEach((r, i) => { if (!keep[i] && ((i > from && i < to) || (from >= 0 && r.number && r.text && !HEADER.test(r.text)))) unread.push({ quad: r.quad, label: first === null ? 0 : i + first }); });
      const beside = serial ? serial.rows.map(r => big(r).quad).filter(q => q[1][1] > quads[0][0][1] - 9 && q[2][1] < quads[quads.length - 1][3][1] + 9) : [];
      regions.push({ name: outline(quads), serial: beside.length ? outline(beside) : null });
    }
    assignNames(rows, lex);
    // 이름 열이 옆 열보다 눈에 띄게 짧게 잡혔으면 아래쪽이나 위쪽이 잘린 것이다.
    const tall = s => s.rows[s.rows.length - 1].y1 - s.rows[0].y0, longest = Math.max(...strips.filter(s => s.real >= 4).map(tall), 0), cut = longest > 0 && nameStrips.length === 1 && tall(nameStrips[0]) < longest * .8;
    return { rows, regions, unread, cut, marked: true, page, quarter };
  }
  function outline(quads) { const a = quads[0], b = quads[quads.length - 1]; return [a[0], a[1], b[2], b[3]]; }
  function findSerial(name, strips) {
    // 줄이 하나 내려갈 때 번호도 하나 커지는 왼쪽 칸만 연번으로 인정한다.
    const mid = (name.left.top + name.left.bottom) / 2;
    return strips.filter(s => s.right.at(mid) < name.right.at(mid) - 5 && s.numbers.length >= 2 && commonShift(s.numbers.map(o => o.n - o.i), Math.max(2, s.numbers.length * .4)) !== null)
      .sort((a, b) => b.right.at(mid) - a.right.at(mid))[0] || null;
  }
  // 줄 순서와 번호의 차이가 가장 많이 일치하는 값. 일치가 적으면 번호 열로 보지 않는다.
  function commonShift(shifts, least) {
    const votes = new Map(); for (const v of shifts) votes.set(v, (votes.get(v) || 0) + 1);
    const top = [...votes].sort((a, b) => b[1] - a[1])[0]; return top && top[1] >= least ? top[0] : null;
  }
  async function readSerials(name, serial, page, big, engine) {
    const pair = name.rows.map(r => serial.rows.map(c => ({ c, d: Math.abs(c.y - (r.y + r.s * (c.x - r.x))) })).sort((a, b) => a.d - b.d)[0]).map((o, i) => o && o.d < name.rows[i].h * .4 ? o.c : null);
    const cells = pair.filter(Boolean), reads = await readCells(engine, page, cells.map(c => big(c).quad), VIEWS.full), frames = pair.map(c => c ? reads[cells.indexOf(c)] : null), got = frames.map(f => f ? digitsOf(f.text) : 0);
    const main = commonShift(got.map((n, i) => n ? n - i : null).filter(v => v !== null), 2);
    if (main === null) return { numbers: got.map(() => 0), first: null };
    // 앞뒤 번호와 어긋나게 읽힌 숫자는, 그 자리 번호의 모양이 실제로 보일 때만 바로잡고 아니면 버린다(번호를 지어내지 않는다).
    const numbers = got.map((n, i) => {
      const want = i + main; if (n === want) return n;
      if (!frames[i] || want < 1) return 0;
      return nameCost(frames[i], [...String(want)].map(c => engine.charIndex.get(c))) <= 2.5 ? want : 0;
    });
    return { numbers, first: main };
  }

  async function scanFree(page, lex, engine, upright) {
    let img = page, quarter = 0, boxes = await engine.detect(img);
    if (!boxes.length) return null;
    const tall = boxes.filter(b => b.h > b.w * 1.6).length > boxes.length * .45;
    let best = null;
    for (const q of upright ? [0] : tall ? [1, 3] : [0, 2]) {
      const t = q ? turn(page.gray, page.w, page.h, q) : page, bs = q ? await engine.detect(t) : boxes;
      const probe = [...bs].sort((a, b) => b.w / b.h - a.w / a.h).slice(0, 24).filter((_, i) => i % 2 === 0), reads = await readCells(engine, t, probe.map(b => b.quad), FREE);
      const v = reads.reduce((s, f) => s + (/[가-힣]/.test(f.text) ? f.conf : f.conf * .3), 0) / Math.max(1, reads.length);
      if (!best || v > best.v + .02) best = { v, img: t, boxes: bs, q };
    }
    img = best.img; boxes = best.boxes.slice(0, 260); quarter = best.q;
    // "류   민"처럼 벌려 쓴 이름은 두 조각으로 잡히므로 이어 붙인 후보도 읽는다.
    const joined = [];
    for (const a of boxes) for (const b of boxes) {
      const gap = b.u0 - a.u1, hh = Math.max(a.h, b.h);
      if (a !== b && gap > -hh * .4 && gap < hh * 3.2 && Math.abs(a.v - b.v) < hh * .4 && a.w < hh * 2 && b.w < hh * 2.4 && Math.min(a.h, b.h) > hh * .55) joined.push(textBox(a.u0, Math.min(a.v0, b.v0), b.u1, Math.max(a.v1, b.v1), a.c, a.s));
    }
    const all = [...boxes.filter(b => b.w < b.h * 9), ...joined.slice(0, 80)], reads = await readCells(engine, img, all.map(b => b.quad), FREE, n => engine.progress && engine.progress(`글자 읽는 중… ${n}/${all.length}`));
    const numbers = all.map((b, i) => ({ b, n: digitsOf(reads[i].text) })).filter(o => o.n);
    let rows = all.map((b, i) => ({ ...mergeReads([reads[i]], lex), box: b, quad: b.quad })).filter(r => r.ranks.length && (r.ranks[0].cost <= HINT_COST || (nameLike(r.text) && r.ranks[0].cost <= VIEW_LIMIT)));
    rows = rows.sort((a, b) => a.ranks[0].cost - b.ranks[0].cost).filter((r, i, l) => !l.slice(0, i).some(o => Math.abs(o.box.v - r.box.v) < r.box.h * .4 && Math.min(o.box.u1, r.box.u1) - Math.max(o.box.u0, r.box.u0) > 0));
    if (!rows.length) return null;
    // 이름들이 모인 세로 열만 남겨 표 밖의 글자와 섞이지 않게 한다.
    const sure = rows.filter(r => isSure(r.ranks));
    if (sure.length >= 4) { const xs = sure.map(r => r.box.u); rows = rows.filter(r => xs.filter(x => Math.abs(x - r.box.u) < r.box.h * 3).length >= 2); }
    for (const r of rows) {
      const near = numbers.filter(o => Math.abs(o.b.v - r.box.v) < r.box.h * .45 && o.b.u < r.box.u0 && r.box.u0 - o.b.u1 < r.box.h * 6).sort((a, b) => b.b.u - a.b.u)[0]; r.number = near ? near.n : 0;
    }
    rows.sort((a, b) => a.box.v - b.box.v);
    // 줄 간격으로 센 순서와 맞는 번호만 남긴다. 표시나 칸 선을 숫자로 읽은 것은 여기서 걸러진다.
    const steps = rows.slice(1).map((r, i) => r.box.v - rows[i].box.v).filter(d => d > rows[0].box.h * .5), step = steps.length ? median(steps) : 0, order = [0];
    for (let i = 1; i < rows.length; i++) order.push(order[i - 1] + (step ? Math.round((rows[i].box.v - rows[i - 1].box.v) / step) : 1));
    const keep = commonShift(rows.map((r, i) => r.number ? r.number - order[i] : null).filter(v => v !== null), 3);
    rows.forEach((r, i) => { if (keep === null || r.number - order[i] !== keep) r.number = 0; });
    assignNames(rows, lex);
    const missed = [], named = rows.map((r, i) => r.name ? i : -1).filter(i => i >= 0);
    named.slice(1).forEach((i, n) => { const p = named[n], a = rows[p], z = rows[i], gap = order[i] - order[p]; for (let g = 1; g < gap && gap < 40; g++) if (!rows.slice(p + 1, i).some((r, m) => order[p + 1 + m] === order[p] + g)) missed.push({ quad: a.quad.map((c, m) => [c[0] + (z.quad[m][0] - c[0]) * g / gap, c[1] + (z.quad[m][1] - c[1]) * g / gap]), label: keep === null ? 0 : order[p] + g + keep }); });
    const us = sure.map(r => r.box.u), vs = sure.map(r => r.box.v), inColumn = r => Math.abs(r.box.u - median(us)) < r.box.h * 1.5 && r.box.v > Math.min(...vs) && r.box.v < Math.max(...vs) + r.box.h * 4;
    return { rows: rows.filter(r => r.name || (sure.length >= 4 && nameLike(r.text) && !HEADER.test(r.text) && inColumn(r))), regions: [], unread: missed, marked: false, page: img, quarter };
  }
  const FREE = { r: 0, free: true };

  root.OcrCore = { toGray, evenLight, findTilt, shrink, turn, findStrips, cropCell, VIEWS, H, normalizeName, makeLexicon, decodeFrames, nameCost, rankNames, detectInput, textBoxes, scan };
  }
  ocrCore(scope);
  // 화면이 멈추지 않도록 같은 코드를 별도 작업자(Worker)에서도 실행한다.
  scope.OcrCore.source = '(' + ocrCore.toString() + ')(self);';
})(typeof self !== 'undefined' ? self : globalThis);
