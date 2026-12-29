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
  function photoTrouble(raw, flat, w, h, legible) {
    const hist = new Uint32Array(256); for (let i = 0; i < raw.length; i += 5) hist[raw[i]]++;
    let left = raw.length / 5 * .3, bright = 255; while (bright > 0 && (left -= hist[bright]) > 0) bright--;
    if (bright < 16) return 'dark';
    if (legible) return ''; // 다른 글자는 또렷이 읽히는데 이름만 없는 사진을 흔들렸다고 하지 않는다.
    const s = shrink(flat, w, h, 2400), k = Math.max(s.w, s.h) / 2400, W = s.w + 1, sum = new Uint32Array(W * (s.h + 1));
    for (let y = 0; y < s.h; y++) { let row = 0; for (let x = 0; x < s.w; x++) { row += s.gray[y * s.w + x]; sum[(y + 1) * W + x + 1] = sum[y * W + x + 1] + row; } }
    const mean = (x, y, r) => { const x0 = Math.max(0, x - r), x1 = Math.min(s.w, x + r + 1), y0 = Math.max(0, y - r), y1 = Math.min(s.h, y + r + 1); return (sum[y1 * W + x1] - sum[y0 * W + x1] - sum[y1 * W + x0] + sum[y0 * W + x0]) / ((y1 - y0) * (x1 - x0)); };
    const near = Math.max(1, Math.round(3 * k)), far = Math.max(4, Math.round(16 * k)); let fine = 0, rough = 0;
    for (let i = 0; i < s.gray.length; i += 7) { const x = i % s.w, y = (i / s.w) | 0, a = mean(x, y, near), b = mean(x, y, far); if (b - a > 12) { fine += Math.abs(s.gray[i] - a); rough += b - a; } }
    return rough > 0 && fine / rough < .75 ? 'blur' : '';
  }
  // 표 줄과 글자 줄이 가장 또렷하게 겹쳐 보이는 각도를 찾는다. 7°까지는 줄 찾기에서 처리하므로 그대로 둔다.
  // 표가 있는 사진은 그 각도에서 유난히 또렷해지지만, 바닥 무늬나 배경 때문에 엉뚱한 각도가 조금 더 또렷해 보이기도 한다. 차이가 크지 않으면 sure를 false로 돌려준다.
  function findTilt(gray, w, h) {
    const s = shrink(gray, w, h, 900), mask = darkMask(s.gray, s.w, s.h, .88), xs = [], ys = [];
    let count = 0; for (let i = 0; i < mask.length; i++) count += mask[i];
    const skip = Math.max(1, Math.round(count / 30000)); let k = 0;
    for (let y = 0; y < s.h; y++) for (let x = 0; x < s.w; x++) if (mask[y * s.w + x] && k++ % skip === 0) {
      // 점이 바둑판처럼 놓여 45°에서 줄이 있는 것처럼 보이는 착시를 막으려고 위치를 반 칸 안에서 흩뜨린다.
      xs.push(x - s.w / 2 + (k * .6180339887) % 1 - .5); ys.push(y - s.h / 2 + (k * .7548776662) % 1 - .5);
    }
    if (xs.length < 200) return { deg: 0, sure: false };
    const span = Math.ceil(Math.hypot(s.w, s.h)) + 4, a = new Float64Array(span), b = new Float64Array(span);
    const focus = deg => {
      const c = Math.cos(deg * Math.PI / 180), q = Math.sin(deg * Math.PI / 180); a.fill(0); b.fill(0);
      for (let i = 0; i < xs.length; i++) { a[Math.round(ys[i] * c - xs[i] * q + span / 2)]++; b[Math.round(xs[i] * c + ys[i] * q + span / 2)]++; }
      let v = 0; for (let i = 1; i < span; i++) v += (a[i] - a[i - 1]) ** 2 + (b[i] - b[i - 1]) ** 2; return v;
    };
    let best = 0, top = 0; const level = focus(0);
    for (let d = -45; d < 45; d += 1) { const v = focus(d); if (v > top) { top = v; best = d; } }
    const center = best; for (let d = center - .75; d <= center + .75; d += .25) { const v = focus(d); if (v > top) { top = v; best = d; } }
    return Math.abs(best) > 7 && top > level * 1.1 ? { deg: best, sure: top > level * 2.5 } : { deg: 0, sure: false };
  }
  // 작은 사진은 먼저 키운다. 칸 여백과 줄 두께를 큰 사진과 같은 비율로 다루기 위해서다.
  // 못 읽은 줄이 하얗게 날아갔는지. 다른 줄은 멀쩡한데 그 줄만 가장 밝은 값으로 채워졌으면 빛 반사다.
  function glared(lines, photo, [a, b, c, d, e, f]) {
    const det = a * d - b * c, burnt = l => {
      let n = 0; for (let j = 1; j < 8; j++) for (let i = 1; i < 24; i++) {
        const v = j / 8, u = i / 24, [tl, tr, br, bl] = l.quad, x = (tl[0] * (1 - u) + tr[0] * u) * (1 - v) + (bl[0] * (1 - u) + br[0] * u) * v - e, y = (tl[1] * (1 - u) + tr[1] * u) * (1 - v) + (bl[1] * (1 - u) + br[1] * u) * v - f;
        if (sample(photo.gray, photo.w, photo.h, (d * x - c * y) / det, (a * y - b * x) / det) >= 250) n++;
      }
      return n / 161;
    };
    const fine = lines.filter(l => l.sure).map(burnt); return fine.length > 0 && median(fine) < .2 && lines.some(l => !l.sure && !l.skipped && burnt(l) > .4);
  }
  // 표가 사진 위나 아래에서 잘렸는지. 잘린 사람은 ‘못 읽은 줄’로도 안 나오므로 따로 알린다.
  function offEdge(best, photo) {
    const [a, b, c, d, e, f] = best.view.matrix, det = a * d - b * c, back = (x, y) => [(d * (x - e) - c * (y - f)) / det, (a * (y - f) - b * (x - e)) / det];
    // 첫 이름 위나 마지막 이름 아래로 한 줄만 더 가도 사진 밖이면 잘린 것으로 본다. 머리글(성명)이나 1번이 보이면 위는 잘리지 않았다.
    const outside = (q, way) => { const m = way < 0 ? [q[0], q[1]] : [q[3], q[2]], [x, y] = back((m[0][0] + m[1][0]) / 2 + way * (q[3][0] - q[0][0]), (m[0][1] + m[1][1]) / 2 + way * (q[3][1] - q[0][1])); return x < 0 || y < 0 || x > photo.w || y > photo.h; };
    return best.regions.some(({ ends, headed }) => ends && ((!headed && outside(ends[0], -1)) || outside(ends[1], 1)));
  }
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
    return tracks.filter(t => t.length >= 2).slice(0, 70).map(t => ({ points: t, top: t[0].y - bh / 2, bottom: t[t.length - 1].y + bh / 2, at: y => lineAt(t, y) }));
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
    const rows = [], used = [lines[0]];
    let local = pitch;
    for (let i = 1; i < lines.length; i++) {
      const a = used[used.length - 1], b = lines[i], gap = b.y - a.y, next = lines[i + 1];
      // 이름에 그은 취소선이나 붙인 종이 모서리처럼 칸 안에 걸친 줄은 칸 경계로 보지 않는다.
      if (gap < local * .6 && next && Math.abs(next.y - a.y - local) <= local * .24) continue;
      used.push(b);
      if (gap < local * .7 || gap > local * 6.5) continue;
      const tall = gap > local * 1.28;
      if (!tall) local = local * .7 + gap * .3;
      // 보통보다 높은 칸은 원래 높은 한 줄일 수도, 사이의 가로줄이 안 보이는 여러 줄일 수도 있다. settleTall에서 정한다.
      rows.push({ ...cell(left, right, a.y, a.s, b.y, b.s, false), tall, unit: tall ? local : gap });
    }
    const real = rows.filter(r => !r.tall).length;
    return real >= 2 ? { left, right, rows, pitch, real, lines: used, raw: lines } : null;
  }
  // 줄 높이가 제각각인 표는 ‘보통 높이’로 칸을 가늠할 수 없다. 옆 열에도 같은 자리에 그어진 가로줄만 칸 경계로 삼아 낮은 칸까지 모두 살린다.
  function unevenRows(strip, strips) {
    // 고른 표에서 가로줄 몇 개가 안 보이면 간격이 2배·3배가 된다. 그런 배수가 아닌 간격이 많을 때만 제각각인 표로 본다.
    const uneven = ys => { const gaps = ys.slice(1).map((y, i) => y - ys[i]), odd = gaps.slice(1).filter((g, i) => { const r = Math.max(g, gaps[i]) / Math.min(g, gaps[i]); return r > 1.16 && Math.abs(r - Math.round(r)) > .15; }).length; return gaps.length >= 4 && odd >= 3 && odd >= gaps.length * .3; };
    if (!uneven(strip.raw.map(l => l.y))) return null;
    const center = (o, y) => (o.left.at(y) + o.right.at(y)) / 2, a = strip.raw[0].y, z = strip.raw[strip.raw.length - 1].y, m = (a + z) / 2;
    const peers = strips.filter(o => o !== strip && (o.right.at(m) < strip.left.at(m) + 6 || o.left.at(m) > strip.right.at(m) - 6) && Math.min(z, o.raw[o.raw.length - 1].y) - Math.max(a, o.raw[0].y) > (z - a) * .6
      && Math.min(o.raw.length, strip.raw.length) > Math.max(o.raw.length, strip.raw.length) * .7); // 칸이 합쳐진 열은 줄이 적어 증거가 되지 못한다.
    if (!peers.length) return null;
    const seen = peers.map(o => o.raw.map(l => ({ y: l.y + l.s * (center(strip, l.y) - center(o, l.y)), s: l.s }))), near = Math.max(4, strip.pitch * .14), edges = [];
    const votes = y => seen.filter(p => p.some(l => Math.abs(l.y - y) < near)).length, add = l => { if (!edges.some(e => Math.abs(e.y - l.y) < strip.pitch * .3)) edges.push(l); };
    strip.raw.filter(l => votes(l.y) >= Math.max(1, peers.length * .4)).forEach(add);
    seen.flat().filter(l => votes(l.y) >= Math.max(2, peers.length * .6)).forEach(add); // 이름 열에서만 가려진 가로줄
    edges.sort((x, y) => x.y - y.y);
    if (edges.length < strip.raw.length * .8 || !uneven(edges.map(e => e.y))) return null;
    const gaps = edges.slice(1).map((e, i) => e.y - edges[i].y);
    return gaps.map((g, i) => ({ ...cell(strip.left, strip.right, edges[i].y, edges[i].s, edges[i + 1].y, edges[i + 1].s, false), unit: g, uneven: true }));
  }
  // 칸 안에서 글씨가 있는 높이만 남긴다. 높은 칸에 작게 적힌 이름도 크게 읽기 위한 것이다.
  function inkBand(page, quad) {
    const { width, px } = cropCell(page.gray, page.w, page.h, quad, VIEWS.full), sort = Float32Array.from(px).sort(), ink = sort[Math.floor(sort.length * .01)], paper = sort[Math.floor(sort.length * .6)];
    if (paper - ink < 40) return null;
    const cut = paper - (paper - ink) * .45, runs = []; let from = -1, last = -9;
    for (let j = 0; j < H; j++) {
      let n = 0; for (let i = 2; i < width - 2; i++) if (px[j * width + i] < cut) n++;
      if (n < 2 || n > width * .8) continue;
      if (j - last > 3) { if (from >= 0) runs.push([from, last]); from = j; }
      last = j;
    }
    if (from >= 0) runs.push([from, last]);
    const main = runs.filter(r => r[1] > H * .2 && r[0] < H * .8).sort((x, y) => (y[1] - y[0]) - (x[1] - x[0]))[0];
    if (!main || main[1] - main[0] < 5) return null;
    const pad = Math.max(3, (main[1] - main[0]) * .28), t0 = Math.max(0, (main[0] - pad) / H), t1 = Math.min(1, (main[1] + 1 + pad) / H);
    return t1 - t0 < .8 ? [t0, t1] : null;
  }
  // 한 획으로 이어진 모양이 ○나 ×인지. ○는 가운데가 비고 사방으로 둘러 있고, ×는 가운데와 네 귀퉁이에만 획이 있다.
  function isMark(dots, width, x0, x1, y0, y1) {
    const w = x1 - x0 + 1, h = y1 - y0 + 1; if (h < 10 || w / h < .55 || w / h > 1.8) return false;
    const around = new Set(), zone = new Set(); let core = 0, side = 0;
    for (const k of dots) {
      const u = ((k % width) - x0 + .5) / w * 2 - 1, v = (((k / width) | 0) - y0 + .5) / h * 2 - 1, far = Math.max(Math.abs(u), Math.abs(v));
      if (far < .35) core++; if (Math.hypot(u, v) > .6) around.add(Math.floor((Math.atan2(v, u) / Math.PI + 1) * 8) % 16);
      if (far > .6) { if (Math.min(Math.abs(u), Math.abs(v)) > .3) zone.add(`${u > 0}${v > 0}`); else side++; }
    }
    return (core <= dots.length * .02 && around.size >= 12) || (core > 0 && ['truetrue', 'truefalse', 'falsetrue', 'falsefalse'].every(c => zone.has(c)) && side <= dots.length * .05 && dots.length < w * h * .45);
  }
  // 칸에서 글씨가 있는 부분만 바짝 두른 네 꼭짓점. 넓은 칸에 작게 쓴 이름은 칸째로 읽으면 글자가 너무 작아 빈칸처럼 보인다.
  // high는 칸 높이에서 글씨가 차지하는 비율, span은 칸 너비에서 글씨가 놓인 구간(0~1).
  const inkSeen = new WeakMap();
  function inkBox(page, quad) { if (!inkSeen.has(quad)) inkSeen.set(quad, findInk(page, quad)); return inkSeen.get(quad); }
  function findInk(page, quad) {
    const { width, px, u0, u1, v0, v1 } = cropCell(page.gray, page.w, page.h, quad, VIEWS.full), sort = Float32Array.from(px).sort(), at = f => sort[Math.floor((sort.length - 1) * f)];
    const paper = at(.6), noise = (paper - at(.3)) / .78, ink = at(.004); if (paper - ink < Math.max(18, noise * 6)) return null;
    const cut = paper - Math.max(9, noise * 4, (paper - ink) * .22), dark = new Uint8Array(px.length); for (let i = 0; i < px.length; i++) if (px[i] < cut) dark[i] = 1;
    // 칸 테두리에서 남은 선은 지운다.
    const across = j => { let n = 0; for (let i = 0; i < width; i++) n += dark[j * width + i]; return n > width * .6; }, down = i => { let n = 0; for (let j = 0; j < H; j++) n += dark[j * width + i]; return n > H * .75; };
    for (const js of [Array.from({ length: 9 }, (_, j) => j), Array.from({ length: 9 }, (_, j) => H - 1 - j)]) { const to = js.map(across).lastIndexOf(true); for (const j of js.slice(0, to + 1)) dark.fill(0, j * width, (j + 1) * width); }
    for (const is of [Array.from({ length: 9 }, (_, i) => i), Array.from({ length: 9 }, (_, i) => width - 1 - i)]) { const to = is.map(down).lastIndexOf(true); for (const i of is.slice(0, to + 1)) for (let j = 0; j < H; j++) dark[j * width + i] = 0; }
    // 이어진 획끼리 묶고, 티끌과 칸 가장자리에 걸친 부스러기는 뺀다.
    const parts = [], stack = [];
    for (let i = 0; i < dark.length; i++) if (dark[i]) {
      let x0 = width, x1 = 0, y0 = H, y1 = 0; const dots = []; stack.push(i); dark[i] = 0;
      while (stack.length) { const k = stack.pop(), x = k % width, y = (k / width) | 0; dots.push(k); if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y;
        for (let b = Math.max(0, y - 1); b <= Math.min(H - 1, y + 1); b++) for (let a = Math.max(0, x - 1); a <= Math.min(width - 1, x + 1); a++) if (dark[b * width + a]) { dark[b * width + a] = 0; stack.push(b * width + a); } }
      if (dots.length > 5 && !((y0 < 2 || y1 > H - 3) && y1 - y0 < 8)) parts.push({ x0, x1, y0, y1, mark: isMark(dots, width, x0, x1, y0, y1) });
    }
    if (!parts.length) return null;
    // 가로로 겹치는 획은 한 글자로 묶는다. 이름 뒤에 따로 적힌 ○·× 표시는 뺀다. 표시까지 두르면 글자가 그만큼 작아진다.
    let words = []; for (const p of parts.sort((a, b) => a.x0 - b.x0)) { const w = words[words.length - 1]; if (w && p.x0 <= w.x1 + 2) { w.x1 = Math.max(w.x1, p.x1); w.y0 = Math.min(w.y0, p.y0); w.y1 = Math.max(w.y1, p.y1); w.mark = false; } else words.push({ ...p }); }
    const tall = w => w.y1 - w.y0 + 1;
    while (words.length > 2) { const last = words[words.length - 1], usual = median(words.slice(0, -1).map(tall)); if (!(last.mark && tall(last) > usual * .8) && tall(last) < usual * 1.7) break; words.pop(); }
    // 이름과 멀리 떨어져 적힌 서명은 따로 본다. 왼쪽부터 보아 글자가 두 자 이상으로 보이는 첫 덩어리가 이름이다.
    const letter = [...words].map(tall).sort((a, b) => b - a)[Math.floor(words.length * .3)], groups = [[words[0]]];
    for (const w of words.slice(1)) { const g = groups[groups.length - 1]; if (w.x0 - g[g.length - 1].x1 > letter * 4) groups.push([w]); else g.push(w); }
    if (groups.length > 1) words = groups.find(g => g[g.length - 1].x1 - g[0].x0 > letter * 1.4) || groups.sort((a, b) => b.length - a.length)[0];
    const x0 = words[0].x0, x1 = words[words.length - 1].x1 + 1, y0 = Math.min(...words.map(w => w.y0)), y1 = Math.max(...words.map(w => w.y1)) + 1, high = (y1 - y0) / H;
    const box = pad => { const m = (y1 - y0) * pad, U = x => u0 + (u1 - u0) * x / width, V = y => v0 + (v1 - v0) * y / H, a = Math.max(0, U(x0 - m - (y1 - y0) * .1)), b = Math.min(1, U(x1 + m + (y1 - y0) * .1)), c = Math.max(0, V(y0 - m)), d = Math.min(1, V(y1 + m)), [tl, tr, br, bl] = quad;
      const on = (u, v) => [0, 1].map(i => (tl[i] * (1 - u) + tr[i] * u) * (1 - v) + (bl[i] * (1 - u) + br[i] * u) * v); return { quad: [on(a, c), on(b, c), on(b, d), on(a, d)], span: [a, b] }; };
    return { high, tall: high * (v1 - v0) * Math.hypot(quad[3][0] - quad[0][0], quad[3][1] - quad[0][1]), wide: (x1 - x0) / width, box };
  }
  // 이름 위에 취소선이 그어졌는지. 글자 사이에는 틈이 있으므로, 이름 전체를 끊김 없이 가로지르는 획은 취소선뿐이다.
  function struckOut(page, quad) {
    const box = inkBox(page, quad); if (!box) return false;
    const { width, px, u0, u1 } = cropCell(page.gray, page.w, page.h, quad, VIEWS.full), sort = Float32Array.from(px).sort(), at = f => sort[Math.floor((sort.length - 1) * f)], paper = at(.6), cut = paper - (paper - at(.01)) * .45;
    const [a, b] = box.box(0).span, x0 = Math.max(0, Math.round((a - u0) / (u1 - u0) * width) + 3), x1 = Math.min(width, Math.round((b - u0) / (u1 - u0) * width) - 3); if (x1 - x0 < 30) return false;
    for (let slope = -.12; slope <= .121; slope += .02) for (let j = Math.round(H * .28); j <= H * .72; j++) {
      let run = 0, gap = 0, best = 0;
      for (let x = x0; x < x1; x++) { const y = Math.round(j + slope * (x - (x0 + x1) / 2)); if (y < 1 || y > H - 2) { run = 0; continue; } if (px[y * width + x] < cut || px[(y - 1) * width + x] < cut) { run += gap + 1; gap = 0; best = Math.max(best, run); } else if (++gap > 1) { run = 0; gap = 0; } }
      if (best > (x1 - x0) * .85) return true;
    }
    return false;
  }
  // 칸의 a~b 구간(0~1)에 얼룩·펜·손가락 같은 것이 덮여 있는지.
  function covered(page, quad, a, b) {
    const { width, px } = cropCell(page.gray, page.w, page.h, quad, VIEWS.full), sort = Float32Array.from(px).sort(), ink = sort[Math.floor(sort.length * .01)], paper = sort[Math.floor(sort.length * .6)], cut = paper - (paper - ink) * .3;
    let n = 0, all = 0; for (let j = 8; j < H - 8; j++) for (let i = Math.max(0, Math.round(a * width)); i < Math.min(width, b * width); i++) { all++; if (px[j * width + i] < cut) n++; }
    return all > 0 && n > all * .06;
  }
  // 높은 칸을 옆 열(연번 등)의 가로줄로 판정한다. 옆 열에 줄이 있으면 그 자리에서 나누고, 옆 열도 똑같이 높으면 한 줄이다.
  function settleTall(strip, strips) {
    const uneven = unevenRows(strip, strips);
    if (uneven) return { ...strip, rows: uneven, uneven: true };
    if (!strip.rows.some(r => r.tall)) return strip;
    const beside = strips.filter(o => o !== strip && o.real >= Math.max(3, strip.real * .6) && Math.abs(o.pitch / strip.pitch - 1) < .25), rows = [];
    for (const r of strip.rows) {
      if (!r.tall) { rows.push(r); continue; }
      let cuts = null;
      for (const o of beside) {
        const from = (strip.left.at(r.y) + strip.right.at(r.y)) / 2 - (o.left.at(r.y) + o.right.at(r.y)) / 2, seen = o.lines.map(l => ({ y: l.y + l.s * from, s: l.s }));
        const inside = seen.filter(l => l.y > r.y0 + r.unit * .4 && l.y < r.y1 - r.unit * .4), near = y => seen.some(l => Math.abs(l.y - y) < r.unit * .3);
        if (inside.length) { cuts = inside; break; }
        if (near(r.y0) && near(r.y1)) cuts = cuts || [];
      }
      if (!cuts) { rows.push({ ...r, open: true }); continue; }
      // 옆 열도 똑같이 높으면 한 줄일 가능성이 크지만, 빛 반사로 두 열의 가로줄이 함께 지워졌을 수도 있어 읽어 보고 확정한다.
      if (!cuts.length) { rows.push({ ...r, open: true, one: r.h < r.unit * 2.7 }); continue; }
      const edges = [{ y: r.y0, s: r.s0 }, ...cuts, { y: r.y1, s: r.s1 }];
      for (let i = 1; i < edges.length; i++) {
        const piece = cell(strip.left, strip.right, edges[i - 1].y, edges[i - 1].s, edges[i].y, edges[i].s, false);
        rows.push(piece.h > r.unit * 1.28 ? { ...piece, unit: r.unit, tall: true, open: true, one: piece.h < r.unit * 2.7 } : { ...piece, unit: piece.h });
      }
    }
    return { ...strip, rows };
  }
  // 높은 칸은 글자가 가운데에 있으므로 보통 칸 높이만큼만 가운데를 읽는다.
  function middleBand(strip, r) {
    const pad = Math.max(0, (r.h - r.unit * 1.15) / 2), t = pad / r.h;
    return { ...cell(strip.left, strip.right, r.y0 + pad, r.s0 + (r.s1 - r.s0) * t, r.y1 - pad, r.s1 - (r.s1 - r.s0) * t, false), unit: r.unit, top: r.y0, foot: r.y1 };
  }
  // 제각각인 표에서 유난히 높은 칸은, 글씨가 위아래로 몇 덩이인지 세어 여러 줄이면 덩이 사이에서 나눈다(빛 반사 등으로 가로줄이 지워진 자리).
  function splitByInk(strip, rows, page, big) {
    const usual = median(rows.map(r => r.unit));
    return rows.flatMap(r => {
      if (r.unit < usual * 1.7) return [r];
      const [tl, tr, br, bl] = big(r).quad, N = Math.round(24 * r.unit / usual), M = 72, px = new Float32Array(N * M);
      for (let j = 0; j < N; j++) for (let i = 0; i < M; i++) { const v = (j + .5) / N, u = .06 + .88 * (i + .5) / M; px[j * M + i] = sample(page.gray, page.w, page.h, (tl[0] * (1 - u) + tr[0] * u) * (1 - v) + (bl[0] * (1 - u) + br[0] * u) * v, (tl[1] * (1 - u) + tr[1] * u) * (1 - v) + (bl[1] * (1 - u) + br[1] * u) * v); }
      const sort = Float32Array.from(px).sort(), ink = sort[Math.floor(sort.length * .01)], paper = sort[Math.floor(sort.length * .7)], cut = paper - (paper - ink) * .4, runs = [];
      if (paper - ink < 40) return [r];
      for (let j = 1; j < N - 1; j++) { let n = 0; for (let i = 0; i < M; i++) if (px[j * M + i] < cut) n++; if (n < 2 || n > M * .7) continue; const last = runs[runs.length - 1]; if (last && j - last[1] <= 4) last[1] = j; else runs.push([j, j]); }
      const words = runs.filter(o => o[1] - o[0] >= 5); if (words.length < 2) return [r];
      const cuts = [0, ...words.slice(1).map((o, i) => (words[i][1] + o[0] + 1) / 2 / N), 1], at = t => [r.y0 + r.h * t, r.s0 + (r.s1 - r.s0) * t];
      return cuts.slice(1).map((t, i) => { const c = cell(strip.left, strip.right, ...at(cuts[i]), ...at(t), false); return { ...c, unit: c.h, uneven: true }; });
    });
  }
  function splitEven(strip, r) {
    const k = Math.max(2, Math.round(r.h / r.unit));
    return Array.from({ length: k }, (_, j) => ({ ...cell(strip.left, strip.right, r.y0 + r.h * j / k, r.s0 + (r.s1 - r.s0) * j / k, r.y0 + r.h * (j + 1) / k, r.s0 + (r.s1 - r.s0) * (j + 1) / k, true), unit: r.unit }));
  }
  // 흔들림·접힘으로 일부 가로줄이 안 보이면, 확인된 줄 간격을 이어서 빠진 칸을 채운다.
  // between는 채워도 되는 높이의 범위. 같은 열이 위아래 여러 조각으로 잡혔을 때 다른 조각의 자리까지 채워 같은 줄이 두 번 나오지 않게 한다.
  function fillRows(strip, reach = 0, between = [-1e9, 1e9]) {
    const known = strip.rows, out = [], first = known[0], last = known[known.length - 1];
    const make = (y0, s0, y1, s1) => ({ ...cell(strip.left, strip.right, y0, s0, y1, s1, true), unit: y1 - y0 });
    const pitchAt = i => median(known.slice(Math.max(0, i - 2), i + 3).map(r => r.unit));
    const top = Math.max(strip.left.top, strip.right.top, between[0]), bottom = Math.min(Math.max(reach, Math.min(strip.left.bottom, strip.right.bottom)), between[1]);
    let y = first.y0, p = pitchAt(0);
    for (let n = 0; n < 60 && y - p > top - p * .5; n++, y -= p) out.unshift(make(y - p, first.s0, y, first.s0));
    known.forEach((r, i) => {
      const before = known[i - 1];
      if (before) {
        const a = before.foot ?? before.y1, gap = (r.top ?? r.y0) - a, h = (pitchAt(i - 1) + pitchAt(i)) / 2, k = Math.round(gap / h);
        for (let j = 0; j < k && k < 80; j++) out.push(make(a + gap * j / k, before.s1 + (r.s0 - before.s1) * j / k, a + gap * (j + 1) / k, before.s1 + (r.s0 - before.s1) * (j + 1) / k));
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
  const VIEWS = { full: { r: 0 }, trim: { r: .15 }, print: { r: 0, print: true }, printTrim: { r: .15, print: true } };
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
    return { width, px, u0, u1, v0, v1 };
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
  // 사진에서 찾을 수 있는 이름인지. 한자·영문만으로 된 이름은 찾을 수 없고, ‘金철수’를 ‘철수’로 줄여 다른 사람과 헷갈리지도 않게 한다.
  function readableName(name) { return /^[가-힣]{2,6}[0-9]*$/.test(normalizeName(name)) && !/\p{Script=Han}.*[가-힣]/su.test(String(name)); }
  function makeLexicon(names, charIndex) {
    const lex = [], people = {};
    names.filter(readableName).map(normalizeName).forEach(n => { people[n] = (people[n] || 0) + 1; });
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
  // hole을 주면 그 글자는 얼룩·펜·손가락에 가려 안 보인다고 치고, 그 자리에는 또렷한 다른 글자만 아니면 무엇이 있어도 된다고 본다.
  function nameCost(f, ids, hole = -1) {
    const { p, T, C, best, peak, chars, at } = f, col = id => at ? at[id] : id, cols = ids.map(col), blankAt = col(0), spaceAt = col(chars.length - 1), clear = hole < 0 ? null : clearness(f), n = ids.length, INF = 1e9, space = chars.length - 1;
    let state = new Float64Array(2 * n + 2).fill(INF); state[0] = 0; // 0:앞 군더더기, 2i+1:글자, 2i+2:글자 뒤 빈칸, 2n+1:뒤 군더더기
    for (let t = 0; t < T; t++) {
      const o = t * C, next = new Float64Array(2 * n + 2).fill(INF), k = best[t];
      const isNew = k !== 0 && k !== space && (t === 0 || best[t - 1] !== k);
      const blank = Math.min(12, peak[t] - Math.log(Math.max(p[o + blankAt], p[o + spaceAt]) + 1e-6));
      next[0] = state[0] + (isNew ? extraCost(chars[k], false) : 0);
      for (let i = 0; i < n; i++) {
        const cost = i === hole ? (isNew ? (/[가-힣]/.test(chars[k]) ? (clear[t] > .85 ? 6 : .6) : .15) : 0) : Math.min(12, peak[t] - Math.log(p[o + cols[i]] + 1e-6)), c = 2 * i + 1;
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
  // 읽은 결과에는 글자 만여 자의 확률이 다 들어 있어 한 칸에 2MB쯤 된다. 명단에 나오는 글자와 숫자만 남겨, 줄이 많아도 메모리가 불어나지 않게 한다.
  function slimmer(lex, engine, size) {
    const at = new Int32Array(size).fill(-1), ids = [...new Set([0, size - 1, ...[...'0123456789'].map(c => engine.charIndex.get(c)), ...lex.flatMap(l => l.ids)])].filter(i => i >= 0); ids.forEach((id, i) => { at[id] = i; });
    return f => { const p = new Float32Array(f.T * ids.length); for (let t = 0; t < f.T; t++) for (let i = 0; i < ids.length; i++) p[t * ids.length + i] = f.p[t * f.C + ids[i]]; f.p = p; f.C = ids.length; f.at = at; return f; };
  }
  // 글자가 시작되는 자리마다, 그 글자를 얼마나 또렷하게 읽었는지.
  function clearness(f) {
    if (f.clear) return f.clear;
    const out = new Float32Array(f.T);
    for (let t = 0; t < f.T;) { let e = t, top = -99; while (e < f.T && f.best[e] === f.best[t]) top = Math.max(top, f.peak[e++]); out[t] = Math.exp(top); t = e; }
    return f.clear = out;
  }
  // 칸 안에서 한글이 놓인 가로 위치(칸 너비 기준 0~1).
  function spotsOf(f, quad) {
    const [a, b] = f.span || [0, 1], [tl, tr, , bl] = f.quad || quad, share = f.quad ? 1 : .85, cw = Math.hypot(tr[0] - tl[0], tr[1] - tl[1]), ch = Math.hypot(bl[0] - tl[0], bl[1] - tl[1]), out = [];
    for (let t = 0; t < f.T;) { let e = t; while (e < f.T && f.best[e] === f.best[t]) e++; const c = f.chars[f.best[t]]; if (f.best[t] && /[가-힣]/.test(c)) out.push({ c, x: a + (b - a) * ((t + e) / 2 * 8 + 4) * ch * share / H / cw }); t = e; }
    return out;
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
  function mirror(gray, w, h) { const out = new Uint8Array(gray.length); for (let y = 0; y < h; y++) for (let x = 0, o = y * w, e = o + w - 1; x < w; x++) out[o + x] = gray[e - x]; return out; }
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
  // 열 맨 위에 적힌 말. 이름 열의 머리글이 보이면 글씨가 서툴러 이름이 안 읽혀도 그 열이 이름이고, 다른 열의 머리글이면 이름처럼 읽히는 말이 있어도 이름이 아니다.
  const NAME_TITLE = /^(?!확인|인솔|담당|보호|관리|당직|책임|작성|결재|승인|접수)((.{1,4})?(성명|이름|성함)|(외출|신청|대상|참석|방문|출입|복귀)자(명)?|.{0,2}[원생자]명)$/;
  const OTHER_TITLE = /^(연번|번호|순번|사유|목적지?|용무|행선지|장소|.{0,4}시간|일시|날짜|일자|기간|비고|소속|부서|호실|생활관|생활실|계급|직급|직책|구분|서명|사인|(확인|인솔|담당|보호|관리|당직|책임|작성|결재|승인|접수)(자|관|란)?(성?명|이름)?|연락처|전화(번호)?|차량번호|생년월일|나이|학번|주소|.{1,3}여부|결과|상태|출발|도착|복귀|귀가|귀소)$/;
  const nameLike = text => /^[^가-힣]*[가-힣](?:\s*[가-힣]){1,4}[^가-힣]*$/.test(text);

  // 같은 칸을 여러 방식으로 읽은 결과를 평균해 한 번의 오독에 흔들리지 않게 한다.
  function mergeReads(reads, lex) {
    const all = lex.map(l => ({ name: l.name, shadow: l.shadow, cost: reads.reduce((s, f) => s + Math.min(VIEW_LIMIT, nameCost(f, l.ids)), 0) / reads.length })).sort((a, b) => a.cost - b.cost);
    const clean = [...reads].sort((a, b) => b.conf - a.conf)[0];
    return { ranks: all.slice(0, 6), text: clean ? clean.text.replace(/[^가-힣0-9]/g, '') : '', conf: clean ? clean.conf : 0 };
  }
  // 한 글자가 가려졌다고 볼 때 맞는 이름들. 성·가운데·끝 어느 자리든 비워 두고 나머지 글자로 맞춘다. 두 글자 이름은 한 글자만으로 가릴 수 없어 뺀다.
  const HOLE_COST = 2;
  function hiddenLetter(reads, quad, lex) {
    const part = [];
    for (const l of lex) {
      const n = (l.name.match(/^[가-힣]+/) || [''])[0].length; if (l.shadow || n < 3) continue;
      let best = null;
      for (let m = 0; m < n; m++) { const cost = reads.reduce((s, f) => s + Math.min(VIEW_LIMIT, nameCost(f, l.ids, m)), 0) / reads.length; if (!best || cost < best.cost) best = { name: l.name, at: m, cost }; }
      if (best.cost <= HOLE_COST) part.push({ ...best, full: reads.reduce((s, f) => s + Math.min(12, nameCost(f, l.ids)), 0) / reads.length });
    }
    return { part, spots: spotsOf(reads[0], quad) };
  }
  // 획이 조금 가려지면 다른 사람 이름으로 또렷하게 읽힐 수 있는 관계인지. 받침이 가려진 ‘한’은 ‘하’로, 위가 가려진 ‘희·최’는 ‘의·죄’로 읽힌다.
  // 숫자는 유니코드 한글의 첫소리·가운뎃소리 차례. 왼쪽 모양에서 획이 더 있는 오른쪽 모양이 가려진 것일 수 있다(ㅇ←ㅎ, ㅅ←ㅈㅊ, ㅈ←ㅊ, ㄴ←ㄷㄹㅌ, ㅁ←ㅂ / ㅡ←ㅜㅗㅠㅛ, ㅣ←ㅢㅟㅚ, ㅏ←ㅘ, ㅓ←ㅝ, ㅐ←ㅙ, ㅔ←ㅞ).
  const MORE_FIRST = { 11: [18], 9: [12, 14], 12: [14], 2: [3, 5, 16], 6: [7] }, MORE_VOWEL = { 18: [13, 8, 17, 12], 20: [19, 16, 11], 0: [9], 4: [14], 1: [10], 5: [15] };
  function couldBeCovered(seen, real) {
    if (seen.length !== real.length || seen === real) return false;
    return [...seen].every((c, i) => {
      const d = real[i]; if (c === d) return true; if (!/[가-힣]/.test(c) || !/[가-힣]/.test(d)) return false;
      const [a, b] = [c, d].map(x => { const n = x.charCodeAt(0) - 0xac00; return [Math.floor(n / 588), Math.floor(n % 588 / 28), n % 28]; });
      return (a[0] === b[0] || (MORE_FIRST[a[0]] || []).includes(b[0])) && (a[1] === b[1] || (MORE_VOWEL[a[1]] || []).includes(b[1])) && (a[2] === b[2] || a[2] === 0);
    });
  }
  // 이름의 i번째 글자가 차지하는 높이(칸 높이 기준)와, 글씨라기엔 너무 빽빽하게 칠해진 데가 있는지.
  function letterShape(page, r, i) {
    const letters = [...r.name.replace(/[^가-힣]/g, '')], [tl, tr, , bl] = r.quad, wide = Math.hypot(tr[0] - tl[0], tr[1] - tl[1]), high = Math.hypot(bl[0] - tl[0], bl[1] - tl[1]);
    let k = 0, mid, half; const own = (r.spots || []).filter(o => o.c === letters[k] && ++k);
    if (own.length === letters.length) { mid = own[i].x; half = Math.min(high * .32 / wide, ...own.filter((_, j) => Math.abs(j - i) === 1).map(o => Math.abs(o.x - mid) / 2)); }
    else { const box = inkBox(page, r.quad); if (!box) return null; const [a, b] = box.box(0).span; half = (b - a) / letters.length / 2; mid = a + half * (2 * i + 1); }
    const { width, px, u0, u1 } = cropCell(page.gray, page.w, page.h, r.quad, VIEWS.full), sort = Float32Array.from(px).sort(), at = f => sort[Math.floor((sort.length - 1) * f)], paper = at(.6), cut = paper - Math.max(9, (paper - at(.3)) * 5, (paper - at(.004)) * .3);
    const X = u => Math.max(0, Math.min(width, Math.round((u - u0) / (u1 - u0) * width))), x0 = X(mid - half), x1 = X(mid + half); let top = -1, foot = -1, run = 0, solid = 0;
    if (x1 - x0 < 6) return null;
    for (let j = 1; j < H - 1; j++) {
      let n = 0, all = 0; for (let x = 0; x < width; x++) if (px[j * width + x] < cut) { all++; if (x >= x0 && x < x1) n++; }
      if (all > width * .6 && (j < 8 || j > H - 9)) continue; // 칸 테두리
      run = n > (x1 - x0) * .85 ? run + 1 : 0; solid = Math.max(solid, run);
      if (n > 1) { if (top < 0) top = j; foot = j; }
    }
    return top < 0 ? null : { tall: (foot - top + 1) / H, solid: solid >= 7 };
  }
  // 가려진 이름은 자동으로 고르지 않는다. 맞는 사람이 한 명이면 ‘확인 필요’로, 여럿이면 고를 수 있게 후보(options)로 내놓는다.
  function suggestHidden(rows, unread, lex, page) {
    const room = new Map(lex.map(l => [l.name, l.people])); for (const r of rows) if (r.name) room.set(r.name, room.get(r.name) - 1);
    const free = n => room.get(n) > 0, hangul = n => n.replace(/[^가-힣]/g, '');
    // 같은 열에서 확실히 읽은 세 글자 이름들의 글자 위치. 두 글자만 보일 때 어느 자리가 빈 것인지 가늠한다.
    const three = rows.filter(r => r.sure && r.spots && r.spots.length === 3 && hangul(r.name).length === 3), slots = three.length >= 3 ? [0, 1, 2].map(i => median(three.map(r => r.spots[i].x))) : null;
    // 돌려주는 값: 빈 자리 번호, 알 수 없으면 -1, 원래 두 글자를 가운데 붙여 쓴 모양이면 -2
    const emptySlot = spots => {
      if (!slots || !spots || spots.length !== 2) return -1;
      const miss = [[1, 2], [0, 2], [0, 1]].map(([a, b], at) => ({ at, d: Math.abs(spots[0].x - slots[a]) + Math.abs(spots[1].x - slots[b]) })).sort((a, b) => a.d - b.d);
      if (miss[0].d > (slots[2] - slots[0]) * .3) return -2;
      return miss[1].d - miss[0].d > (slots[2] - slots[0]) * .25 ? miss[0].at : -1;
    };
    const mask = o => [...o.name].map((c, i) => i === o.at ? '□' : c).join('');
    const settle = r => {
      let part = (r.part || []).filter(o => free(o.name) || o.name === r.name); if (!part.length) return;
      const low = Math.min(...part.map(o => o.cost)), at = emptySlot(r.spots); part = part.filter(o => o.cost <= low + 1);
      if (part.some(o => o.at === at)) part = part.filter(o => o.at === at);
      part.sort((a, b) => a.full - b.full || a.cost - b.cost);
      if (r.name && !part.some(o => o.name === r.name)) { const now = r.ranks.find(x => x.name === r.name); if (now && now.cost < low + 2) return; }
      if (r.name) room.set(r.name, room.get(r.name) + 1);
      r.name = ''; r.sure = false; r.options = null;
      // 확인도 한 번, 고르기도 한 번 누르는 일이므로, 조금이라도 헷갈리면 한 명으로 좁히지 않고 모두 보여 준다.
      if (part.length === 1 || part[0].full < part[1].full - 4) { r.name = part[0].name; room.set(r.name, room.get(r.name) - 1); if (hangul(r.text || '').length < 3) r.text = mask(part[0]); }
      else { r.options = part.slice(0, 5).map(o => o.name); if (part.every(o => mask(o) === mask(part[0]))) r.text = mask(part[0]); }
    };
    const order = r => (r.part || []).length;
    for (const r of rows.filter(r => !r.sure).sort((a, b) => order(a) - order(b))) settle(r);
    for (const u of unread) { u.text = ''; if (u.part && u.part.length) { u.ranks = []; settle(u); } }
    // 읽은 이름에 획만 더하면 되는 사람이 명단에 있고 다른 줄에도 없는데, 그 글자가 다른 글자보다 짧게 잘려 있거나 얼룩이 덮여 있으면 자동으로 고르지 않고 물어본다.
    const shapes = rows.filter(r => r.sure).slice(0, 14).flatMap(r => [...r.name.replace(/[^가-힣]/g, '')].map((_, i) => letterShape(page, r, i))).filter(o => o && !o.solid).map(o => o.tall), usual = shapes.length >= 6 ? median(shapes) : 1;
    const clipped = (r, real) => [...r.name].every((c, i) => c === real[i] || (o => !o || o.solid || o.tall < usual * .84)(letterShape(page, r, i)));
    for (const r of rows) if (r.name) {
      const fuller = lex.filter(l => !l.shadow && free(l.name) && couldBeCovered(r.name, l.name) && clipped(r, l.name)).map(l => l.name);
      if (fuller.length) { r.options = [r.name, ...fuller.slice(0, 4)]; r.name = ''; r.sure = false; }
    }
    // 줄을 그어 지운 이름은 빠지는 사람일 수 있으므로 자동으로 고르지 않는다.
    for (const r of rows) if (r.sure && struckOut(page, r.quad)) { r.sure = false; r.struck = true; }
    // ‘홍민’으로 읽혔어도 명단에 ‘홍□민’이 있고 그 사람이 다른 줄에 없으면, 한 글자가 가려진 것일 수 있다. 그 흔적이 있으면 직접 고르게 한다.
    for (const r of rows) if (r.sure && hangul(r.name).length === 2) {
      let k = 0; const own = (r.spots || []).filter(o => o.c === hangul(r.name)[k] && ++k); // 이름 뒤 ○표가 ‘이’로 읽힌 것은 뺀다.
      const at = emptySlot(own), step = slots ? (slots[2] - slots[0]) / 2 : 0, [a, b] = own.length === 2 ? own.map(o => o.x) : [0, 0];
      // 원래 벌려 쓴 두 글자 이름과 구분하려고, 비어 있어야 할 자리에 실제로 무언가 덮여 있는지도 본다.
      if (at === 1 ? !covered(page, r.quad, a + (b - a) * .28, b - (b - a) * .28) : at >= 0 && !covered(page, r.quad, slots[at] - step * .4, slots[at] + step * .4)) continue;
      // 두 글자 이름은 글자 자리가 세 글자 이름에서 하나 빠진 모양과 맞을 때만 의심한다.
      const longer = lex.filter(l => !l.shadow && free(l.name) && hangul(l.name).length === 3 && [0, 1, 2].some(i => (at === -1 || at === i) && [...hangul(l.name)].filter((_, j) => j !== i).join('') === hangul(r.name))).map(l => l.name);
      if (longer.length) { r.options = [r.name, ...longer.slice(0, 4)]; r.name = ''; r.sure = false; }
    }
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
    // 이름 뒤 숫자만 표시에 가려졌고, 숫자가 다른 동명이인은 모두 다른 줄에서 확인됐다면 남은 한 명을 ‘확인 필요’로 내놓는다. 사진에 숫자가 보이지 않으므로 자동으로 고르지는 않는다.
    const base = n => n.replace(/[0-9]+$/, ''), sureNames = new Set([...rows].filter(r => r.sure).map(r => r.name));
    for (const r of rows) if (!r.sure && r.text) {
      const family = lex.filter(l => /[0-9]$/.test(l.name) && base(l.name) === r.text), rest = family.filter(l => !sureNames.has(l.name));
      if (family.length > 1 && rest.length === 1 && !lex.some(l => l.name === r.text && !l.shadow) && rows.filter(o => !o.sure && o.text === r.text).length === 1) { r.name = rest[0].name; r.sure = false; }
    }
  }

  async function scan(original, engine) {
    const lex = engine.lex = makeLexicon(engine.names, engine.charIndex), say = engine.progress || (() => {});
    const quality = r => r ? r.rows.filter(x => x.sure).length + r.rows.filter(x => x.name && !x.sure).length * .3 : 0;
    const photo = enlarge(original.gray, original.w, original.h), flat = evenLight(photo.gray, photo.w, photo.h), tilt = findTilt(flat, photo.w, photo.h), pages = [];
    let base = level(flat, photo.w, photo.h, tilt.deg), upright = null;
    if (tilt.deg && !tilt.sure) {
      // 배경 무늬 때문에 기울기를 잘못 쟀을 수 있다. 잰 각도로 세운 사진에서 글자가 잘 안 읽히는데 그대로 둔 사진에서는 잘 읽히면 그대로 읽는다.
      upright = await findUpright(base, engine);
      if (upright.v < .6) { const other = level(flat, photo.w, photo.h, 0), found = await findUpright(other, engine); if (found.v > upright.v + .1) { base = other; upright = found; } }
    }
    const pageAt = (q, flip) => { const k = q + (flip ? 4 : 0); if (!pages[k]) { const g = flip ? mirror(base.gray, base.w, base.h) : base.gray; pages[k] = turn(g, base.w, base.h, q); } return pages[k]; };
    let best = null, spare = null;
    // 보통 사진으로 먼저 읽어 보고, 이름이 안 보이면 사진이 돌아갔거나 거울처럼 뒤집혔는지 확인해 그 방향으로 다시 읽는다.
    const plan = [[0, .88, false]], began = Date.now();
    for (let step = 0; step < plan.length; step++) {
      // 방향을 알 수 없는 사진(명단이 아닌 사진)에 오래 매달리지 않는다.
      if (step > 1 && !upright.known && Date.now() - began > 12000) break;
      const [quarter, depth, flip] = plan[step];
      say(quarter || flip ? '사진 방향을 바꿔 확인하는 중…' : '표에서 이름 칸을 찾는 중…');
      const probe = await probeTable(pageAt(quarter, flip), lex, engine, depth);
      if (probe) {
        probe.quarter = quarter; probe.flip = flip;
        // 등록된 이름이 하나도 안 보이는 방향은 미뤄 두고 다른 방향부터 본다.
        if (!probe.hits && !probe.titled) { if (!spare || probe.likely > spare.likely) spare = probe; if (probe.clear) break; } else {
          const result = await readTable(probe, lex, engine);
          if (quality(result) > quality(best) || !best) best = result;
          if (best && quality(best) >= Math.max(1, best.rows.length * .34)) break;
        }
      }
      if (step) continue;
      if (!upright) upright = await findUpright(pageAt(0), engine);
      if (upright.known) { if (upright.q || upright.flip) plan.push([upright.q, .88, upright.flip]); plan.push([upright.q, .94, upright.flip]); }
      else plan.push(...(upright.boxes.length < 3 ? [[0, .94, false]] : [[1, .88, false], [3, .88, false], [2, .88, false], [0, .94, false]]));
    }
    if (!best && spare) best = await readTable(spare, lex, engine);
    // 표 일부를 못 읽었으면 옅은 줄까지 찾아 다시 읽고, 그래도 빠진 줄은 글자 위치를 직접 찾아 채운다.
    const short = r => r.unread.length + r.rows.filter(x => x.name && !x.sure).length * .5 >= Math.max(2, (r.rows.length + r.unread.length) * .12) || r.cut || r.loose;
    // 느린 기기에서 하염없이 기다리지 않도록, 이미 오래 걸렸으면 덤으로 하는 재확인은 건너뛴다.
    const late = seconds => Date.now() - began > seconds * 1000;
    if (best && quality(best) && short(best) && late(25)) { /* 여기까지 읽은 결과를 쓴다 */ } else if (best && quality(best) && short(best)) {
      say('흐린 부분을 다시 확인하는 중…');
      const probe = await probeTable(pageAt(best.quarter, best.flip), lex, engine, .94);
      if (probe && probe.hits) { probe.quarter = best.quarter; probe.flip = best.flip; const again = await readTable(probe, lex, engine, best); if (quality(again) > quality(best) || (quality(again) === quality(best) && again.unread.length < best.unread.length)) best = again; }
      // 칸은 찾았어도 글자를 자신 없게 읽은 줄이 많으면 글자 위치를 직접 찾아 한 번 더 읽는다.
      const weak = best.unread.length + best.rows.filter(x => !x.sure && x.conf < .9).length;
      if (!late(40) && (best.unread.length >= 2 || best.cut || best.loose || weak >= Math.max(3, (best.rows.length + best.unread.length) * .2))) {
        const found = await scanFree(pageAt(best.quarter, best.flip), lex, engine, true);
        if (found) { found.quarter = best.quarter; found.flip = best.flip; const joined = joinResults(best, found, lex); best = quality(found) >= (best.loose ? quality(joined) : quality(joined) * 1.3 + 2) ? found : joined; } // 표로 읽은 결과는 못 읽은 줄과 번호까지 알고 있으므로 눈에 띄게 나을 때만 바꾼다. 줄을 짐작한 표라면 글자를 직접 찾은 쪽을 믿는다.
      }
    } else if (!best || (quality(best) < Math.max(2, best.rows.length * .34) && !(spare && spare.clear && best.rows.length))) {
      say('글자 위치를 직접 찾는 중…');
      const known = upright && upright.known, found = upright && !upright.boxes.length ? null : await scanFree(known ? pageAt(upright.q, upright.flip) : pageAt(0), lex, engine, known, upright && !(known && (upright.q || upright.flip)) ? upright.boxes : null);
      if (found && known) { found.quarter = upright.q; found.flip = upright.flip; }
      if (found && quality(found) > quality(best)) best = found;
    }
    if (best) {
      suggestHidden(best.rows, best.unread, lex, best.page);
      const found = best.unread.filter(u => u.name); // 가려진 한 글자를 빼고 맞는 사람이 한 명뿐인 줄
      if (found.length) { best.rows = [...best.rows, ...found.map(u => ({ ...u, conf: 1 }))]; best.unread = best.unread.filter(u => !u.name); }
    }
    // 흐려서 엉뚱하게 읽힌 글자를 '명단에 없는 이름'으로 보여 주지 않고, 읽지 못한 줄로 알린다.
    if (best) {
      const vague = best.rows.filter(x => !x.name && !x.options && x.conf < .75);
      if (vague.length) { best.unread = [...best.unread, ...vague.map(x => ({ quad: x.quad, number: x.number, guess: x.guess }))]; best.rows = best.rows.filter(x => !vague.includes(x)); }
    }
    const got = best ? best.rows.filter(x => x.name || x.options).length + best.unread.filter(x => x.options).length : 0, all = best ? best.rows.length + best.unread.length : 0;
    // 절반 가까이 못 읽었으면 다시 찍을 때 도움이 되도록 이유를 알린다. 글씨 높이(원본 사진의 점)가 SHORT보다 작으면 흐림보다 그쪽이 먼저다.
    const SHORT = 20, seen = best ? [...best.rows, ...best.unread].map(r => r.tall).filter(Boolean) : [], heights = seen.length >= 3 || !upright ? seen : upright.boxes.map(b => b.h * .7), letter = heights.length >= 3 ? median(heights) / photo.k : 99;
    let trouble = got < Math.max(1, all * .6) ? photoTrouble(photo.gray, flat, photo.w, photo.h, upright && (upright.v > .8 || (!best && upright.boxes.length < 25))) : ''; // 글자가 몇 군데 없는 사진은 명단이 아니므로 흔들렸다고 하지 않는다.
    if (trouble !== 'dark' && got < Math.max(1, all * .6) && letter < SHORT && (best || upright.boxes.length >= 25)) trouble = 'small';
    if (!best) return { rows: [], lines: [], regions: [], unread: [], marked: false, view: null, trouble };
    best.trouble = trouble; best.lines = paperOrder(best.rows, best.unread);
    const above = predictNumbers(best.lines);
    if (above) { const extra = new Set(best.lines.splice(0, above)); best.rows = best.rows.filter(r => !extra.has(r)); }
    // 원본 사진의 점을 바로 세운 사진의 점으로 옮기는 식. 미리보기를 같은 방향으로 그리는 데 쓴다.
    const q = best.quarter || 0, W = base.w, HH = base.h, place = p => { const m = base.map([p[0] * photo.k, p[1] * photo.k]), x = best.flip ? W - m[0] : m[0], y = m[1]; return q === 1 ? [HH - y, x] : q === 2 ? [W - x, HH - y] : q === 3 ? [y, W - x] : [x, y]; };
    const o = place([0, 0]), i = place([1, 0]), j = place([0, 1]);
    best.view = { matrix: [i[0] - o[0], i[1] - o[1], j[0] - o[0], j[1] - o[1], o[0], o[1]], w: q % 2 ? HH : W, h: q % 2 ? W : HH };
    // 빛 반사로 지워진 줄이 있으면 알린다.
    if (!best.trouble && glared(best.lines, original, best.view.matrix)) best.trouble = 'glare';
    best.cropped = offEdge(best, original);
    return best;
  }
  // 종이와 나란히 놓고 비교할 수 있게, 읽은 줄과 못 읽은 줄을 종이에 적힌 순서(왼쪽 단부터 위→아래)로 늘어놓는다.
  function paperOrder(rows, unread) {
    const all = [...rows, ...unread.map(u => ({ unread: true, number: u.number, guess: u.guess, quad: u.quad, options: u.options, text: u.text }))].map(r => ({ r, x: (r.quad[0][0] + r.quad[2][0]) / 2, y: (r.quad[0][1] + r.quad[2][1]) / 2, h: r.quad[3][1] - r.quad[0][1] }));
    if (!all.length) return [];
    const wide = median(all.map(o => o.h)) * 4; let column = 0, last = null;
    for (const o of [...all].sort((a, b) => a.x - b.x)) { if (last !== null && o.x - last > wide) column++; last = o.x; o.column = column; }
    return all.sort((a, b) => a.column - b.column || a.y - b.y).map(o => { o.r.column = o.column; return o.r; });
  }
  // 위에서 아래로 커지는 번호만 믿는다. 줄 순서와의 차이(v)가 같은 번호끼리 서로를 뒷받침한다. read: [{ i:줄, n:번호, v:n-i }]
  function risingNumbers(read) {
    const long = read.map(() => 1), from = read.map(() => -1);
    read.forEach((o, i) => { for (let j = 0; j < i; j++) { const w = long[j] + (read[j].v === o.v ? 1 : .4); if (read[j].n < o.n && w > long[i]) { long[i] = w; from[i] = j; } } });
    const chain = []; for (let i = long.indexOf(Math.max(...long)); i >= 0; i = from[i]) chain.unshift(read[i]);
    return chain;
  }
  // 번호가 안 보이는 줄은 위아래에서 읽은 번호와 줄 순서로 예측한다. 읽은 번호(number)와 섞이지 않게 guess에 따로 담는다.
  // 위아래로 헤아린 번호가 서로 다르면(사이에 줄이 빠졌거나 더해졌으면) 예측하지 않고 비워 둔다.
  // 읽은 번호가 건너뛰었으면 줄 자체를 못 찾은 사람이 있는 것이므로, 그 수만큼 ‘읽지 못한 줄’을 넣는다. 돌려주는 값은 머리글 등 1번보다 위에 있는 줄 수.
  function predictNumbers(lines) {
    let before = 0, above = 0; const skipped = [];
    for (const c of [...new Set(lines.map(l => l.column))]) {
      const part = lines.filter(l => l.column === c), known = risingNumbers(part.map((l, i) => ({ i, n: l.number || 0, v: (l.number || 0) - i })).filter(o => o.n)), taken = new Set(known.map(o => o.n));
      part.forEach((l, i) => {
        const here = known.find(o => o.i === i); if (here) { l.guess = 0; return; }
        const up = known.filter(o => o.i < i).pop(), down = known.find(o => o.i > i);
        const want = !known.length ? before + i + 1 : up && down && up.v === down.v ? i + up.v : l.guess || (!up ? i + down.v : !down ? i + up.v : 0);
        if (!c && !up && known.length >= 3 && i + down.v < 1 && !l.name && !l.options) above = i + 1;
        l.number = 0; l.guess = want > 0 && !taken.has(want) && !(up && want <= up.n) && !(down && want >= down.n) ? want : 0;
      });
      const last = part[part.length - 1], backed = o => known.filter(x => x.v === o.v).length >= 2; before = last.number || last.guess || before + part.length;
      // 첫 줄이 2~4번이면 그 위의 한두 줄을 못 찾은 것이다. 더 큰 번호로 시작하면 다음 장으로 본다.
      if (!skipped.length && c === lines[0].column && known.length && backed(known[0])) for (let j = 1; j < known[0].v && known[0].v <= 4; j++) skipped.push({ before: part[0], line: { unread: true, skipped: true, number: 0, guess: j, quad: part[0].quad, column: c } });
      known.slice(1).forEach((b, k) => {
        const a = known[k], miss = b.v - a.v;
        if (miss > 0 && miss <= 5 && backed(a) && backed(b)) for (let j = 1; j <= miss; j++) skipped.push({ before: part[b.i], line: { unread: true, skipped: true, number: 0, guess: b.i - a.i === 1 ? a.n + j : 0, quad: part[b.i].quad, column: c } });
      });
    }
    for (const o of skipped) lines.splice(lines.indexOf(o.before), 0, o.line);
    return above;
  }
  // 표에서 읽은 결과에, 글자 위치로 찾은 결과 중 같은 이름 열에 있는 것만 보탠다.
  function joinResults(table, found, lex) {
    const middle = q => [(q[0][0] + q[2][0]) / 2, (q[0][1] + q[2][1]) / 2], rows = [...table.rows], unread = [...table.unread];
    const spans = table.regions.map(r => r.name).map(q => ({ at: y => { const f = (y - q[0][1]) / Math.max(1, q[3][1] - q[0][1]); return [q[0][0] + (q[3][0] - q[0][0]) * f, q[1][0] + (q[2][0] - q[1][0]) * f]; } }));
    for (const f of found.rows) {
      const [x, y] = middle(f.quad), high = f.quad[3][1] - f.quad[0][1], near = r => {
        // 넓은 칸에서는 이름이 칸 가운데에 있지 않으므로, 칸을 가로지르는 기울어진 줄 위에 글자가 놓였는지로 같은 줄인지 본다.
        const [tl, tr, br, bl] = r.quad, l = middle([tl, tl, bl, bl]), e = middle([tr, tr, br, br]), t = (x - l[0]) / Math.max(1, e[0] - l[0]), m = middle(r.quad);
        return (t > -.3 && t < 1.3 && Math.abs(l[1] + (e[1] - l[1]) * t - y) < (bl[1] - tl[1] + br[1] - tr[1]) * .25) || (Math.abs(m[1] - y) < high * .6 && Math.abs(m[0] - x) < high * 2.5);
      };
      if (!spans.some(s => { const [l, r] = s.at(y); return x > l - high * .5 && x < r + high * .5; })) continue;
      const i = rows.findIndex(near), gap = unread.findIndex(near);
      // 찾은 글자 상자가 칸 안의 글씨를 다 덮지 못하면 이름의 일부만 읽은 것이다(이경태의 ‘이경’). 짧은 다른 이름으로 바꿔 넣지 않는다.
      const home = i >= 0 ? rows[i] : unread[gap], ink = home && inkBox(table.page, home.quad);
      // 칸을 간격만으로 짐작한 표에서는 한 칸이 이웃 줄까지 걸친다. 그 칸의 글씨와 높이가 다른 자리에 아직 없는 사람이 또렷이 적혀 있으면, 건너뛴 줄이므로 따로 넣는다.
      if (ink && isSure(f.ranks) && !rows.some(r => isSure(r.ranks) && r.ranks[0].name === f.ranks[0].name) && Math.abs(middle(ink.box(0).quad)[1] - y) > high * .5) { rows.push(f); continue; }
      if (ink) { const [a, b] = ink.box(0).quad, seen = Math.min(b[0], Math.max(f.quad[1][0], f.quad[2][0])) - Math.max(a[0], Math.min(f.quad[0][0], f.quad[3][0])); if (seen < (b[0] - a[0]) * .85) continue; }
      // 표에서 다른 이름에 가깝게 읽은 줄은 한 번 더 읽은 결과로 뒤집지 않고 ‘확인 필요’로 둔다. 표에서 짐작도 못 한 줄은 받아들이되, 한 번만 읽은 것이므로 더 또렷할 때만 확실하다고 본다.
      const was = i >= 0 ? rows[i].ranks[0] : null; if (was && was.cost <= HINT_COST && was.name !== f.ranks[0].name) continue;
      if (!was || was.cost > HINT_COST) f.ranks = f.ranks.map(x => ({ ...x, cost: x.cost + .7 }));
      if (i >= 0) { if (!rows[i].sure && f.ranks[0].cost < was.cost) rows[i] = { ...f, number: rows[i].number || f.number, guess: rows[i].guess }; }
      else { const u = unread[gap]; rows.push(u ? { ...f, number: u.number || f.number, guess: u.guess } : f); if (gap >= 0) unread.splice(gap, 1); }
    }
    for (const r of rows) { r.name = ''; r.sure = false; }
    rows.sort((a, b) => a.quad[0][1] - b.quad[0][1]); assignNames(rows, lex);
    return { ...table, rows, unread };
  }

  async function readCells(engine, page, quads, view, onRow) {
    const out = [];
    for (let i = 0; i < quads.length; i += 6) {
      const got = await engine.read(quads.slice(i, i + 6).map(q => cropCell(page.gray, page.w, page.h, q, view)));
      if (!engine.slim && got.length) engine.slim = slimmer(engine.lex || [], engine, got[0].C);
      for (const f of got) out.push(engine.slim(f));
      if (onRow) onRow(Math.min(quads.length, i + 6));
    }
    return out;
  }
  // 칸에 비해 글씨가 작으면(SMALL) 글씨만 바짝 잘라, 여백이 조금 다른 크기로 읽는다. 돌려주는 값: 칸마다 읽은 결과 목록(글씨가 크거나 빈칸이면 빈 목록).
  const SMALL = .72;
  async function readTight(engine, page, quads, pads) {
    const cuts = quads.flatMap((q, i) => { const b = inkBox(page, q); return b && b.high < SMALL ? pads.map(p => ({ i, high: b.high, ...b.box(p) })) : []; }), out = quads.map(() => []);
    (await readCells(engine, page, cuts.map(c => c.quad), FREE)).forEach((f, k) => out[cuts[k].i].push(Object.assign(f, { quad: cuts[k].quad, span: cuts[k].span, high: cuts[k].high })));
    return out;
  }
  // 명단 끝의 ‘이상 39명’ 같은 합계 줄인지. 이름 칸에는 글자 일부만 걸치므로 양옆까지 넓게 읽는다. 적힌 인원수를 돌려주고, 합계 줄이 아니면 -1, 합계 줄이지만 수가 안 읽히면 0.
  async function readTotal(engine, page, [tl, tr, br, bl]) {
    const on = (p, q, t) => [p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t], wide = [[-.9, 1.2], [0, 2.1], [.8, 2.9]].map(([a, b]) => [on(tl, tr, a), on(tl, tr, b), on(bl, br, b), on(bl, br, a)]);
    const reads = (await readCells(engine, page, wide, FREE)).map(f => ({ text: f.text.replace(/\s/g, ''), conf: f.conf })), count = reads.filter(f => f.conf > .8).map(f => f.text.match(/([0-9]{1,3})명/)).find(Boolean);
    return count ? +count[1] : reads.some(f => /이상|이하|여백|합계|총원|총인원|[0-9]명/.test(f.text)) ? 0 : -1;
  }
  function pickSpread(rows, n) {
    if (rows.length <= n) return rows;
    return Array.from({ length: n }, (_, i) => rows[Math.round(i * (rows.length - 1) / (n - 1))]);
  }

  async function probeTable(page, lex, engine, level) {
    const small = shrink(page.gray, page.w, page.h, 2400), up = 1 / small.k;
    const big = r => ({ ...r, quad: r.quad.map(q => [q[0] * up, q[1] * up]) });
    const strips = findStrips(small.gray, small.w, small.h, level).strips.filter(s => {
      const r = s.rows[s.rows.length >> 1], ratio = r.w / r.h; return ratio > .9 && ratio < 36 && r.h * up > 13;
    }).sort((a, b) => b.real - a.real).slice(0, 10);
    if (!strips.length) return null;
    // 명단에서 가장 긴 이름보다 긴 말(개인용무 등)이나 줄마다 되풀이되는 말은 사람 이름으로 세지 않는다.
    const longest = Math.max(3, ...lex.map(l => l.name.replace(/[^가-힣]/g, '').length)), person = text => nameLike(text) && text.replace(/[^가-힣]/g, '').length <= longest;
    for (const s of strips) {
      // 먼저 3칸만 읽어 보고, 이름이나 번호로 보이는 열만 더 읽는다.
      const spread = pickSpread(s.rows.filter(r => !r.guessed && !r.tall), 6), probe = [], reads = [];
      for (const part of [spread.filter((_, i) => i % 2 === 0), spread.filter((_, i) => i % 2 === 1)]) {
        if (probe.length && !reads.some(f => nameLike(f.text) || digitsOf(f.text))) break;
        const quads = part.map(r => big(r).quad), got = await readCells(engine, page, quads, VIEWS.full), dim = got.map((_, i) => i).filter(i => got[i].conf < .85 && !isSure(rankNames(got[i], lex)));
        const near = await readTight(engine, page, dim.map(i => quads[i]), [.04]); dim.forEach((i, k) => { if (near[k].length && near[k][0].conf > got[i].conf) got[i] = near[k][0]; });
        probe.push(...part); reads.push(...got);
      }
      s.hits = reads.filter(f => { const r = rankNames(f, lex); return isSure(r) || (r.length && r[0].cost < 3); }).length;
      const seen = new Map(); for (const f of reads) if (person(f.text)) { const t = f.text.replace(/[^가-힣]/g, ''); seen.set(t, Math.max(seen.get(t) || 0, f.conf)); }
      const title = reads.filter((f, i) => f.conf > .7 && s.rows.indexOf(probe[i]) < 2).map(f => f.text.replace(/[^가-힣]/g, ''));
      s.titled = title.some(t => NAME_TITLE.test(t)); s.other = !s.titled && title.some(t => OTHER_TITLE.test(t));
      s.names = seen.size; s.sharp = [...seen.values()].reduce((a, b) => a + b, 0); s.count = probe.length;
      s.numbers = reads.map((f, i) => ({ n: digitsOf(f.text), i: s.rows.indexOf(probe[i]) })).filter(o => o.n).sort((a, b) => a.i - b.i);
    }
    const titled = strips.some(s => s.titled), top = Math.max(...strips.map(s => s.other ? 0 : s.hits * 3 + s.names * (s.names >= s.count * .5 ? 1 : .2)));
    if (top <= 0 && !titled) return null;
    // 이름이 두 단으로 나뉜 대장도 모두 읽는다.
    // 차례로 커지는 번호 바로 오른쪽에 서로 다른 이름꼴의 글자가 적혀 있으면, 흐려서 명단과 맞지 않아도 이름 열이다(두 단으로 나뉜 대장의 흐린 쪽).
    const besideSerial = s => { const y = (s.left.top + s.left.bottom) / 2, x = s.left.at(y), wide = s.right.at(y) - x, t = findSerial(s, strips); return !!t && s.names >= Math.max(3, s.count * .5) && Math.abs(t.right.at(y) - x) < wide * .2; };
    const chosen = strips.filter(s => { const v = s.hits * 3 + s.names; if (s.titled) return true; if (s.other && Math.min(s.hits, s.names) < s.count * .5) return false; if (besideSerial(s)) return true; return v > 0 && (!titled || s.hits >= s.count * .5) && (s.hits >= 1 ? s.hits >= s.count * .34 || v >= top * .9 : top < 3 * s.count && v >= top && s.names >= s.count * .5); });
    // 손글씨 획을 세로줄로 잘못 보면 같은 열이 두 번 잡힐 수 있다. 겹치는 열은 이름이 가장 많이 확인된 하나만 쓴다.
    const nameStrips = [];
    const worth = s => s.hits / s.count * s.real + s.names / s.count * .1 + (s.titled ? .5 : 0);
    for (const s of chosen.sort((a, b) => worth(b) - worth(a))) {
      const a = s.rows[0], z = s.rows[s.rows.length - 1];
      if (!nameStrips.some(o => {
        const oa = o.rows[0], oz = o.rows[o.rows.length - 1], y = Math.min(z.y1, oz.y1) - Math.max(a.y0, oa.y0); if (y <= 0) return false;
        const m = (Math.min(z.y1, oz.y1) + Math.max(a.y0, oa.y0)) / 2, l = s.left.at(m), r = s.right.at(m), ol = o.left.at(m), or = o.right.at(m);
        return Math.min(r, or) - Math.max(l, ol) > Math.min(r - l, or - ol) * .5;
      })) nameStrips.push(s);
    }
    nameStrips.sort((a, b) => a.rows[0].x - b.rows[0].x);
    return { page, strips, nameStrips, big, titled, hits: Math.max(...strips.map(s => s.hits)), likely: Math.max(...strips.map(s => s.sharp)), clear: strips.some(s => s.count >= 3 && s.sharp >= s.count * .7) };
  }
  async function readTable({ page, strips, nameStrips, big, quarter, flip }, lex, engine, prior) {
    const say = engine.progress || (() => {});
    // 이름 열의 아래쪽 줄이 안 보여도 옆 열(연번 등)이 이어지는 데까지는 이름이 있다고 보고 확인한다.
    const reach = Math.max(0, ...strips.filter(s => s.real >= 5).map(s => s.rows[s.rows.length - 1].y1));
    const span = s => [s.rows[0].y0, s.rows[s.rows.length - 1].y1], spans = nameStrips.map(span), limits = nameStrips.map((s, i) => {
      const [top, foot] = spans[i], wide = s.rows[0].w, piece = nameStrips.filter((o, j) => { const y = (foot + spans[j][0]) / 2; return j !== i && (spans[j][0] > foot - s.rows[0].unit * .5 || spans[j][1] < top + s.rows[0].unit * .5) && Math.abs(o.left.at(y) - s.left.at(y)) < wide * .25 && Math.abs(o.right.at(y) - s.right.at(y)) < wide * .25; }).map(span);
      return [piece.some(p => p[1] < top + s.rows[0].unit * .5) ? top : -1e9, Math.min(1e9, ...piece.map(p => p[0]).filter(y => y > foot - s.rows[0].unit * .5))];
    });
    for (let i = 0; i < nameStrips.length; i++) {
      const s = settleTall(nameStrips[i], strips), rows = [];
      for (const r of s.rows) {
        if (!r.open) { rows.push(r); continue; }
        // 비교할 옆 열이 없으면 직접 읽어 본다. 가운데에 이름이 온전히 보이고 위아래에는 이름이 없으면 높은 한 줄이다.
        const one = middleBand(s, r), parts = splitEven(s, r), odd = parts.length % 2 === 1, got = await readCells(engine, page, [one, ...parts].map(x => big(x).quad), VIEWS.full);
        // 흐린 사진에서도 견줄 수 있게, 어느 쪽이 더 이름답게 읽히는지를 점수로 비교한다.
        const like = f => { const r = rankNames(f, lex)[0]; return Math.max(nameLike(f.text) ? f.conf : 0, r && r.cost < 4 ? 1 - r.cost * .1 : 0); };
        const mid = like(got[0]), outer = Math.max(...got.slice(1).filter((_, j) => !odd || j !== (parts.length - 1) / 2).map(like));
        rows.push(...(mid > outer || (mid === outer && r.one) ? [one] : parts));
      }
      nameStrips[i] = fillRows({ ...s, rows: s.uneven ? splitByInk(s, rows, page, big) : rows }, reach, limits[i]);
    }
    const rows = [], regions = [], unread = [], written = [], total = nameStrips.reduce((n, s) => n + s.rows.length, 0); let done = 0;
    for (const s of nameStrips) {
      const quads = s.rows.map(r => {
        const q = big(r).quad, t = r.uneven && inkBand(page, q); if (!t) return q;
        const on = (a, b, v) => [a[0] + (b[0] - a[0]) * v, a[1] + (b[1] - a[1]) * v];
        return [on(q[0], q[3], t[0]), on(q[1], q[2], t[0]), on(q[1], q[2], t[1]), on(q[0], q[3], t[1])];
      }), reads = quads.map(() => []);
      // 앞서 같은 자리에서 확실히 읽은 줄은 그 결과를 그대로 쓴다.
      const mid = q => [(q[0][0] + q[2][0]) / 2, (q[0][1] + q[2][1]) / 2, (q[3][1] - q[0][1] + q[2][1] - q[1][1]) / 2, Math.abs(q[1][0] - q[0][0])], old = (prior && prior.page === page ? prior.rows : []).filter(r => r.sure && r.reads).map(r => ({ r, m: mid(r.quad) })), kept = new Set();
      quads.forEach((q, i) => { const [x, y, high, wide] = mid(q), same = old.find(o => Math.abs(o.m[1] - y) < high * .2 && Math.abs(o.m[0] - x) < wide * .15 && Math.abs(o.m[2] / high - 1) < .2); if (same) { reads[i] = same.r.reads; kept.add(i); } });
      const more = async (which, view, note) => { const got = await readCells(engine, page, which.map(i => quads[i]), view, note); got.forEach((f, i) => reads[which[i]].push(f)); };
      const unsure = (cost, gap) => quads.map((_, i) => i).filter(i => !kept.has(i)).filter(i => { const m = mergeReads(reads[i], lex), r = m.ranks;
        // 또렷하게 읽혔는데 비슷한 등록 이름조차 없으면 다시 읽어도 달라지지 않는다.
        if (reads[i].some(f => f.conf > .9) && !(r.length && r[0].cost < VIEW_LIMIT - .5)) return false;
        return !(isSure(r) && r[0].cost < cost && (r.length < 2 || r[1].cost - r[0].cost >= gap)); });
      await more(quads.map((_, i) => i).filter(i => !kept.has(i)), VIEWS.full, n => say(`이름 읽는 중… ${done + n}/${total}줄`));
      done += s.rows.length;
      const again = unsure(.5, 5);
      if (again.length) say(`잘 안 보이는 ${again.length}줄을 다시 확인하는 중…`);
      // 칸에 비해 글씨가 작은 줄은 글씨만 키워 다시 읽는다. 칸째 읽은 것은 글자가 너무 작아 못 미더우므로 빼고 비교한다.
      const near = await readTight(engine, page, again.map(i => quads[i]), [.04, .14]), small = new Set();
      again.forEach((i, k) => { if (!near[k].length) return; small.add(i); reads[i] = near[k][0].high < .6 && near[k].some(f => /[가-힣]/.test(f.text)) ? near[k] : [...reads[i], ...near[k]]; });
      await more(again.filter(i => !small.has(i)), VIEWS.trim);
      const doubt = unsure(.9, SURE_GAP).filter(i => !small.has(i));
      await more(doubt, VIEWS.printTrim); await more(doubt, VIEWS.print);
      const known = findSerial(s, strips), found = known || guessSerial(s, strips), column = found && fillRows(settleTall(found, [s, ...strips]));
      const { numbers, want } = column ? await readSerials(s, column, page, big, engine, !known, strips) : { numbers: [], want: null }, serial = known || want ? column : null;
      const list = s.rows.map((r, i) => { const m = mergeReads(reads[i], lex); return { ...m, reads: reads[i], quad: quads[i], number: numbers[i] || 0, guess: want ? want[i] : 0, guessed: r.guessed, ...(isSure(m.ranks) ? { spots: spotsOf(reads[i][0], quads[i]) } : hiddenLetter(reads[i], quads[i], lex)) }; });
      // 머리글(성명)과 줄을 추정해 만든 빈 칸은 결과에서 뺀다.
      const firstSure = list.findIndex(r => isSure(r.ranks)), header = (r, i) => (i < 3 || i < firstSure) && (HEADER.test(r.text) || (i < 2 && /^성.$/.test(r.text) && !lex.some(l => l.name === r.text)));
      const keep = list.map((r, i) => isSure(r.ranks) || (!r.guessed && nameLike(r.text) && !header(r, i)));
      rows.push(...list.filter((_, i) => keep[i]));
      // 이름들 사이에 있는데 읽지 못한 줄은 빠뜨리지 않고 알린다(빛 반사·가림·얼룩).
      const from = keep.indexOf(true), to = keep.lastIndexOf(true), head = list.map((r, i) => i < from && !r.guessed && header(r, i)).lastIndexOf(true); // 머리글 바로 아래부터가 1번 줄이다.
      // 이름들보다 위나 아래라도 글씨가 적힌 칸이면 알린다. 이름이 아닌 말(이상 8명, 합계 등)이 또렷하게 읽힌 칸과 빈칸은 뺀다.
      const top = head >= 0 ? head : s.titled ? 0 : from, inked = (r, i) => !r.guessed && (s.titled || from >= 0) && i > top && !header(r, i) && !(r.conf > .8 && r.text.length > 1 && !nameLike(r.text)) && (b => b && b.high > .25)(inkBox(page, quads[i]));
      // 마지막 이름 아래에 글씨가 있으면 합계 줄인지 먼저 본다. 합계 줄부터는 이름이 아니고, 적힌 인원수는 빠진 줄이 없는지 견주는 데 쓴다.
      let end = list.length; for (let i = to + 1; from >= 0 && i < Math.min(list.length, to + 3); i++) { const n = await readTotal(engine, page, quads[i]); if (n < 0) continue; end = i; if (n) written.push(n); break; }
      list.forEach((r, i) => { if (!keep[i] && i < end) { if ((i > top && i < to) || (from >= 0 && r.number && r.text && !HEADER.test(r.text)) || inked(r, i)) unread.push({ quad: r.quad, number: r.number, guess: r.guess, part: r.guessed ? null : r.part, spots: r.spots }); } });
      for (const r of [...rows, ...unread]) if (r.tall === undefined) r.tall = (inkBox(page, r.quad) || { tall: 0 }).tall;
      const beside = serial ? serial.rows.map(r => big(r).quad).filter(q => q[1][1] > quads[0][0][1] - 9 && q[2][1] < quads[quads.length - 1][3][1] + 9) : [];
      regions.push({ name: outline(quads), serial: beside.length ? outline(beside) : null, headed: head >= 0 || numbers.find(n => n) === 1, ends: from >= 0 ? [quads[from], quads[to]] : null });
    }
    assignNames(rows, lex);
    // 이름 열이 옆 열보다 눈에 띄게 짧게 잡혔으면 아래쪽이나 위쪽이 잘린 것이다.
    const tall = s => s.rows[s.rows.length - 1].y1 - s.rows[0].y0, longest = Math.max(...strips.filter(s => s.real >= 4).map(tall), 0), cut = longest > 0 && nameStrips.length === 1 && tall(nameStrips[0]) < longest * .8;
    // 가로줄이 거의 안 보여 절반 넘게 간격만으로 짐작한 표는, 간격이 고르지 않으면 이름을 건너뛴다. 글자 위치를 직접 찾아 맞춰 봐야 한다.
    const loose = nameStrips.some(s => s.rows.filter(r => !r.guessed).length < s.rows.length * .5);
    return { rows, regions, unread, cut, loose, written: written.length === 1 ? written[0] : 0, marked: true, page, quarter, flip };
  }
  function outline(quads) { const a = quads[0], b = quads[quads.length - 1]; return [a[0], a[1], b[2], b[3]]; }
  function findSerial(name, strips) {
    // 줄이 하나 내려갈 때 번호도 하나 커지는 왼쪽 칸만 연번으로 인정한다.
    const mid = (name.left.top + name.left.bottom) / 2;
    return strips.filter(s => s.right.at(mid) < name.right.at(mid) - 5 && s.numbers.length >= 2 && commonShift(s.numbers.map(o => o.n - o.i), Math.max(2, s.numbers.length * .4)) !== null)
      .sort((a, b) => b.right.at(mid) - a.right.at(mid))[0] || null;
  }
  // 번호가 드문드문 보여 연번 열인지 확인하지 못했으면, 이름 바로 왼쪽 칸을 모두 읽어 보고 판단한다.
  function guessSerial(name, strips) {
    const mid = (name.left.top + name.left.bottom) / 2, wide = name.right.at(mid) - name.left.at(mid);
    return strips.filter(s => Math.abs(s.right.at(mid) - name.left.at(mid)) < wide * .1 && s.right.at(mid) - s.left.at(mid) < wide * 1.1 && s.names <= 1).sort((a, b) => b.real - a.real)[0] || null;
  }
  // 줄 순서와 번호의 차이가 가장 많이 일치하는 값. 일치가 적으면 번호 열로 보지 않는다.
  function commonShift(shifts, least) {
    const votes = new Map(); for (const v of shifts) votes.set(v, (votes.get(v) || 0) + 1);
    const top = [...votes].sort((a, b) => b[1] - a[1])[0]; return top && top[1] >= least ? top[0] : null;
  }
  // 줄마다 있어야 할 번호. 줄이 통째로 지워졌거나 접힌 자국을 줄로 센 자리를 지나면 번호와 줄 순서의 차이가 달라지므로, 차이가 같은 구간끼리 묶어 정한다.
  // 위아래 구간의 차이가 다른 사이 줄은 어느 쪽인지 알 수 없어 0(모름)으로 둔다.
  function serialSteps(got, doubtful) {
    const read = got.map((n, i) => ({ i, v: n - i, n })).filter(o => o.n), often = read.filter(o => read.filter(x => x.v === o.v).length >= 2);
    if (!often.length) return null;
    const rising = risingNumbers(often), chain = rising.filter(o => rising.filter(x => x.v === o.v).length >= 2);
    if (!chain.length || (doubtful && chain.length < read.length * .6)) return null;
    return got.map((_, i) => { const up = chain.filter(o => o.i <= i).pop(), down = chain.find(o => o.i >= i), v = !up ? down.v : !down || up.v === down.v ? up.v : null; return v === null ? 0 : Math.max(0, i + v); });
  }
  // 이름 줄이 연번 열의 어느 높이로 이어지는지. 종이가 휘면 멀리 떨어진 열끼리는 곧게 이어서 한두 줄씩 어긋나므로, 사이에 있는 칸을 하나씩 따라간다.
  function followRow(r, serial, strips) {
    const side = (c, a, b) => [(c.quad[a][0] + c.quad[b][0]) / 2, (c.quad[a][1] + c.quad[b][1]) / 2]; let [x, y] = side(r, 0, 3), slope = r.s;
    for (let n = 0; n < 12; n++) {
      const end = serial.right.at(y); if (x - end < r.unit * .5) break;
      const next = strips.filter(o => o !== serial && Math.abs(o.right.at(y) - x) < r.unit * .5 && o.left.at(y) > end - r.unit * .5).flatMap(o => o.rows.filter(c => !c.tall && !c.guessed).map(c => ({ c, d: Math.abs(side(c, 1, 2)[1] - y) }))).sort((a, b) => a.d - b.d)[0];
      if (!next || next.d > r.unit * .35) break;
      [x, y] = side(next.c, 0, 3); slope = next.c.s;
    }
    return y + slope * (serial.right.at(y) - x);
  }
  async function readSerials(name, serial, page, big, engine, doubtful, strips) {
    const pair = name.rows.map(r => {
      const y = followRow(r, serial, strips), near = serial.rows.map(c => ({ c, d: Math.abs((c.quad[1][1] + c.quad[2][1]) / 2 - y) })).sort((a, b) => a.d - b.d)[0];
      if (near && !near.c.guessed && !near.c.tall && near.d < r.unit * .4) return near.c;
      // 연번 칸을 따로 찾지 못한 줄은 이름 칸의 위아래 경계를 왼쪽으로 이어서 읽는다.
      const half = (serial.left.at(y) - serial.right.at(y)) / 2; return cell(serial.left, serial.right, y - r.h / 2 + r.s0 * half, r.s0, y + r.h / 2 + r.s1 * half, r.s1, true);
    });
    const cells = pair.filter(Boolean), reads = await readCells(engine, page, cells.map(c => big(c).quad), VIEWS.full), lost = reads.map((_, i) => i).filter(i => !digitsOf(reads[i].text)), near = await readTight(engine, page, lost.map(i => big(cells[i]).quad), [.1]);
    lost.forEach((i, k) => { if (near[k].length && digitsOf(near[k][0].text)) reads[i] = near[k][0]; });
    const frames = pair.map(c => c ? reads[cells.indexOf(c)] : null), got = frames.map(f => f ? digitsOf(f.text) : 0);
    const want = serialSteps(got, doubtful);
    if (!want) return { numbers: got.map(() => 0), want: null };
    // 앞뒤 번호와 어긋나게 읽힌 숫자는, 그 자리 번호의 모양이 실제로 보일 때만 바로잡고 아니면 버린다(번호를 지어내지 않는다).
    const numbers = got.map((n, i) => {
      if (n === want[i]) return n;
      if (!frames[i] || want[i] < 1) return 0;
      return nameCost(frames[i], [...String(want[i])].map(c => engine.charIndex.get(c))) <= 2.5 ? want[i] : 0;
    });
    return { numbers, want };
  }

  // 글자 위치를 한 번만 찾은 뒤, 몇 군데를 여러 방향(네 방향 × 좌우반전)으로 읽어 보고 가장 또렷하게 읽히는 방향을 고른다.
  async function findUpright(page, engine) {
    const boxes = await engine.detect(page), share = boxes.filter(b => b.h > b.w * 1.6).length / Math.max(1, boxes.length), long = b => Math.max(b.w / b.h, b.h / b.w);
    // 긴 글줄은 앞부분만 잘라 읽는다. 한꺼번에 읽으면 글자가 납작하게 눌린다.
    const front = ({ quad: [a, b, c, d], w, h }) => { const t = Math.min(1, 6 / long({ w, h })), on = (p, q) => [p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t]; return w > h ? [a, on(a, b), on(d, c), d] : [a, b, on(b, c), on(a, d)]; };
    // 제목·그림처럼 유난히 큰 것과 자잘한 것은 빼고, 보통 크기의 글줄을 골고루 고른다.
    const lines = boxes.filter(b => long(b) > 1.5 && Math.min(b.w, b.h) > 9).sort((a, b) => Math.min(b.w, b.h) - Math.min(a.w, a.h)), usual = lines.length > 16 ? lines.slice(Math.round(lines.length * .1), Math.round(lines.length * .6)) : lines, pick = usual.filter((_, i) => i % Math.ceil(usual.length / 8) === 0).map(front);
    if (pick.length < 3) return { boxes, known: false, v: 0 };
    const ways = [];
    for (const q of share > .6 ? [1, 3] : share < .25 ? [0, 2] : [0, 1, 2, 3]) for (const flip of [false, true]) {
      // 사진을 돌리는 대신 칸의 네 꼭짓점 순서를 바꿔, 같은 사진에서 바로 그 방향으로 읽는다.
      const reads = await readCells(engine, page, pick.map(([a, b, c, d]) => { const p = flip ? [b, a, d, c] : [a, b, c, d]; return p.map((_, i) => p[(i + 4 - q) % 4]); }), FREE);
      ways.push({ q, flip, v: reads.reduce((s, f) => s + f.conf * (/[\p{L}\p{N}].*[\p{L}\p{N}]/u.test(f.text) ? 1 : .3), 0) / reads.length });
    }
    ways.sort((a, b) => b.v - a.v);
    return { boxes, ...ways[0], known: ways[0].v > .55 && ways[0].v - ways[1].v > .1 };
  }
  // 글씨가 사진에 비해 작으면 한꺼번에 줄여 보아서는 글자가 뭉개져 이름이 낱글자로 흩어진다. 사진을 여섯 조각으로 나눠 크게 보고 찾는다.
  async function detectClosely(engine, page, rough) {
    const k = Math.min(1, 1280 / Math.max(page.w, page.h)); if (k > .75 || rough.length < 10 || median(rough.map(b => Math.min(b.w, b.h))) * k > 17) return rough;
    const nx = page.w > page.h ? 3 : 2, ny = 5 - nx, tw = Math.round(page.w / nx * 1.12), th = Math.round(page.h / ny * 1.12), { c, s } = rough[0], all = [];
    for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++) {
      const x0 = Math.min(page.w - tw, Math.round(page.w * i / nx)), y0 = Math.min(page.h - th, Math.round(page.h * j / ny)), gray = new Uint8Array(tw * th);
      for (let y = 0; y < th; y++) gray.set(page.gray.subarray((y0 + y) * page.w + x0, (y0 + y) * page.w + x0 + tw), y * tw);
      if (engine.progress) engine.progress(`작은 글자를 찾는 중… ${j * nx + i + 1}/${nx * ny}`);
      for (const b of await engine.detect({ gray, w: tw, h: th })) {
        const x = (b.quad[0][0] + b.quad[2][0]) / 2 + x0, y = (b.quad[0][1] + b.quad[2][1]) / 2 + y0, u = x * c + y * s, v = y * c - x * s; all.push(textBox(u - b.w / 2, v - b.h / 2, u + b.w / 2, v + b.h / 2, c, s));
      }
    }
    const kept = []; for (const b of all.sort((a, b) => b.w * b.h - a.w * a.h)) if (!kept.some(o => Math.min(o.u1, b.u1) - Math.max(o.u0, b.u0) > b.w * .5 && Math.min(o.v1, b.v1) - Math.max(o.v0, b.v0) > b.h * .5)) kept.push(b);
    return kept.length >= rough.length * .6 ? kept : rough;
  }
  async function scanFree(page, lex, engine, upright, known) {
    let img = page, quarter = 0, boxes = known || await engine.detect(img);
    if (!boxes.length) return null;
    const tall = boxes.filter(b => b.h > b.w * 1.6).length > boxes.length * .45;
    let best = null;
    for (const q of upright ? [0] : tall ? [1, 3] : [0, 2]) {
      const t = q ? turn(page.gray, page.w, page.h, q) : page, bs = q ? await engine.detect(t) : boxes;
      const probe = [...bs].sort((a, b) => b.w / b.h - a.w / a.h).slice(0, 24).filter((_, i) => i % 2 === 0), reads = await readCells(engine, t, probe.map(b => b.quad), FREE);
      const v = reads.reduce((s, f) => s + (/[가-힣]/.test(f.text) ? f.conf : f.conf * .3), 0) / Math.max(1, reads.length);
      if (!best || v > best.v + .02) best = { v, img: t, boxes: bs, q };
    }
    img = best.img; boxes = await detectClosely(engine, img, best.boxes); quarter = best.q;
    // "홍   민"처럼 벌려 쓴 이름은 두 조각으로 잡히므로 이어 붙인 후보도 읽는다.
    const joined = [];
    for (const a of boxes) for (const b of boxes) {
      const gap = b.u0 - a.u1, hh = Math.max(a.h, b.h);
      if (a !== b && gap > -hh * .4 && gap < hh * 3.2 && Math.abs(a.v - b.v) < hh * .4 && a.w < hh * 2 && b.w < hh * 2.4 && Math.min(a.h, b.h) > hh * .55) joined.push(textBox(a.u0, Math.min(a.v0, b.v0), b.u1, Math.max(a.v1, b.v1), a.c, a.s));
    }
    let all = [...boxes.filter(b => b.w < b.h * 9), ...joined];
    if (all.length > 150) {
      // 글자가 아주 많으면 이름 크기의 글자를 골고루 읽어 이름이 모인 세로 열을 찾고, 그 열과 왼쪽 번호만 끝까지 읽는다. 하나도 없으면 명단이 아니다.
      const shaped = all.filter(b => b.w > b.h * 1.3 && b.w < b.h * 6), some = pickSpread(shaped.sort((a, b) => a.v - b.v), 90), tried = await readCells(engine, img, some.map(b => b.quad), FREE, n => engine.progress && engine.progress(`글자 읽는 중… ${n}/${some.length}`));
      const hits = some.filter((_, i) => { const r = rankNames(tried[i], lex); return r.length && r[0].cost < 2.5; }); if (!hits.length) return null;
      all = all.filter(b => hits.some(h => b.u > h.u - h.h * 9 && b.u < h.u + h.h * 3)).slice(0, 500);
    }
    const reads = await readCells(engine, img, all.map(b => b.quad), FREE, n => engine.progress && engine.progress(`글자 읽는 중… ${n}/${all.length}`));
    const numbers = all.map((b, i) => ({ b, n: digitsOf(reads[i].text) })).filter(o => o.n);
    let rows = all.map((b, i) => ({ ...mergeReads([reads[i]], lex), box: b, quad: b.quad, frames: reads[i] })).filter(r => r.ranks.length && (r.ranks[0].cost <= HINT_COST || (nameLike(r.text) && r.ranks[0].cost <= VIEW_LIMIT)));
    // 이름의 일부만 덮은 상자가 짧은 다른 이름으로 또렷이 읽힐 수 있다. 같은 자리의 더 넓은 상자에서 다른 이름이 보이면 확실하다고 하지 않는다.
    const doubt = new Set(rows.filter(r => rows.some(o => o !== r && o.ranks[0].name !== r.ranks[0].name && o.ranks[0].cost < 5 && Math.abs(o.box.v - r.box.v) < r.box.h * .4 && o.box.w > r.box.w * 1.25 && Math.min(o.box.u1, r.box.u1) - Math.max(o.box.u0, r.box.u0) > r.box.w * .8)));
    for (const r of doubt) r.ranks = r.ranks.map(x => ({ ...x, cost: x.cost + SURE_COST }));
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
    // 단이 나뉘거나 중간에 한 줄이 빠지면 그 뒤로는 차이가 달라지므로, 같은 단에서 같은 차이가 세 번 이상 나온 번호는 모두 인정한다.
    const shift = rows.map((r, i) => r.number ? r.number - order[i] : null);
    rows.forEach((r, i) => { if (rows.filter((o, j) => shift[j] !== null && shift[j] === shift[i] && Math.abs(o.box.u - r.box.u) < r.box.h * 3).length < 3) r.number = 0; });
    assignNames(rows, lex);
    for (const r of rows) { if (!r.sure) r.part = hiddenLetter([r.frames], r.quad, lex).part; delete r.frames; }
    const missed = [], named = rows.map((r, i) => r.name ? i : -1).filter(i => i >= 0);
    named.slice(1).forEach((i, n) => { const p = named[n], a = rows[p], z = rows[i], gap = order[i] - order[p]; for (let g = 1; g < gap && gap < 40; g++) if (!rows.slice(p + 1, i).some((r, m) => order[p + 1 + m] === order[p] + g)) missed.push({ v: a.box.v + (z.box.v - a.box.v) * g / gap, quad: a.quad.map((c, m) => [c[0] + (z.quad[m][0] - c[0]) * g / gap, c[1] + (z.quad[m][1] - c[1]) * g / gap]), number: 0, guess: a.number ? a.number + g : 0 }); });
    // 이름들과 같은 세로 열에 글씨가 있는데 이름으로 읽지 못한 자리도 알린다. 이름이 여러 단으로 나뉜 명단은 단마다 따로 본다.
    const groups = []; for (const i of [...named].sort((a, b) => rows[a].box.u - rows[b].box.u)) { const g = groups[groups.length - 1], b = rows[i].box; if (g && b.u - g[g.length - 1].u < b.h * 3) g.push(b); else groups.push([b]); }
    for (const g of groups.filter(g => g.length >= 3)) {
      const u = median(g.map(b => b.u)), hh = median(g.map(b => b.h)), beside = b => Math.abs(b.u - u) < hh * 2, seen = [...rows.map(r => r.box).filter(beside).map(b => b.v), ...missed.map(m => m.v)];
      const word = i => reads[i].text.replace(/[^가-힣0-9]/g, ''), above = Math.max(-1e9, ...all.filter((b, i) => beside(b) && b.v < Math.min(...g.map(o => o.v)) && HEADER.test(word(i))).map(b => b.v));
      all.forEach((b, i) => {
        if (!beside(b) || b.h < hh * .5 || b.h > hh * 2 || b.w < hh * 1.3 || b.v < above + hh * .6 || seen.some(v => Math.abs(v - b.v) < hh * .7)) return;
        if (HEADER.test(word(i)) || (reads[i].conf > .8 && !nameLike(reads[i].text))) return; // 이름이 아닌 말이나 ○·× 표시가 또렷이 읽힌 자리
        seen.push(b.v); missed.push({ quad: b.quad, number: 0, guess: 0, v: b.v });
      });
    }
    for (const r of rows) r.tall = r.box.h * .7;
    const us = sure.map(r => r.box.u), vs = sure.map(r => r.box.v), inColumn = r => Math.abs(r.box.u - median(us)) < r.box.h * 1.5 && r.box.v > Math.min(...vs) && r.box.v < Math.max(...vs) + r.box.h * 4;
    return { rows: rows.filter(r => r.name || (sure.length >= 4 && nameLike(r.text) && !HEADER.test(r.text) && inColumn(r))), regions: [], unread: missed, marked: false, page: img, quarter };
  }
  const FREE = { r: 0, free: true };

  root.OcrCore = { inkBox, toGray, evenLight, findTilt, shrink, turn, findStrips, cropCell, VIEWS, H, normalizeName, makeLexicon, decodeFrames, nameCost, rankNames, readableName, detectInput, textBoxes, scan };
  }
  ocrCore(scope);
  // 화면이 멈추지 않도록 같은 코드를 별도 작업자(Worker)에서도 실행한다.
  scope.OcrCore.source = '(' + ocrCore.toString() + ')(self);';
})(typeof self !== 'undefined' ? self : globalThis);
