/* 사진을 열어 별도 작업자에서 인식하고 결과와 미리보기를 돌려준다 (웹·안드로이드 앱 공용).
 * 사진은 이 기기의 메모리에서만 다루며 저장하거나 밖으로 보내지 않는다. */
(function () {
  'use strict';
  const PACK_VERSION = '1', PACKS = ['ocr-pack-runtime.js', 'ocr-pack-model.js'];
  const base = new URL('.', document.currentScript.src).href;
  // WebAssembly SIMD 지원 확인용 최소 모듈
  const SIMD = new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 123, 3, 2, 1, 0, 10, 10, 1, 8, 0, 65, 0, 253, 15, 253, 98, 11]);
  let worker = null, starting = null, waiting = null, serial = 0, session = 0;

  function fail(message) { const e = new Error(message); e.friendly = true; return e; }
  function supported() { try { return typeof Worker === 'function' && WebAssembly.validate(SIMD); } catch (_) { return false; } }

  function workerMain() {
    let models = null;
    const bytes = b64 => { const s = atob(b64), a = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) a[i] = s.charCodeAt(i); return a; };
    async function start(pack) {
      const url = URL.createObjectURL(new Blob([pack.ort], { type: 'text/javascript' }));
      importScripts(url); URL.revokeObjectURL(url);
      const wasm = URL.createObjectURL(new Blob([bytes(pack.wasm)], { type: 'application/wasm' }));
      ort.env.wasm.numThreads = 1; ort.env.wasm.proxy = false; ort.env.logLevel = 'error';
      ort.env.wasm.wasmPaths = { 'ort-wasm-simd.wasm': wasm };
      const options = { executionProviders: ['wasm'], logSeverityLevel: 3 };
      const chars = ['', ...pack.chars, ' '];
      const rec = await ort.InferenceSession.create(bytes(pack.rec), options);
      URL.revokeObjectURL(wasm);
      models = { rec, det: null, detData: pack.det, options, chars, charIndex: new Map(chars.map((c, i) => [c, i])) };
    }
    function engine(names, progress) {
      const m = models;
      return {
        names, charIndex: m.charIndex, progress,
        async read(crops) {
          if (!crops.length) return [];
          const W = Math.max(96, ...crops.map(c => c.width)), plane = 48 * W, x = new Float32Array(crops.length * 3 * plane);
          crops.forEach((c, n) => {
            const at = n * 3 * plane;
            for (let j = 0; j < 48; j++) for (let i = 0; i < c.width; i++) x[at + j * W + i] = c.px[j * c.width + i] / 127.5 - 1;
            x.copyWithin(at + plane, at, at + plane); x.copyWithin(at + 2 * plane, at, at + plane);
          });
          const out = await m.rec.run({ [m.rec.inputNames[0]]: new ort.Tensor('float32', x, [crops.length, 3, 48, W]) });
          const t = out[m.rec.outputNames[0]], [, T, C] = t.dims;
          return crops.map((_, n) => OcrCore.decodeFrames(t.data.subarray(n * T * C, (n + 1) * T * C), T, C, m.chars));
        },
        async detect(page) {
          if (!m.det) { m.det = await ort.InferenceSession.create(bytes(m.detData), m.options); m.detData = null; }
          const d = OcrCore.detectInput(page.gray, page.w, page.h);
          const out = await m.det.run({ [m.det.inputNames[0]]: new ort.Tensor('float32', d.data, [1, 3, d.H, d.W]) });
          return OcrCore.textBoxes(out[m.det.outputNames[0]].data, d.W, d.H, d.k);
        }
      };
    }
    self.onmessage = async e => {
      const { id, pack, page, names } = e.data;
      try {
        if (pack) { await start(pack); self.postMessage({ id, ready: true }); return; }
        const r = await OcrCore.scan(page, engine(names, text => self.postMessage({ id, progress: text })));
        self.postMessage({ id, result: { view: r.view, marked: r.marked, trouble: r.trouble, cropped: !!r.cropped, written: r.written || 0, regions: r.regions, rows: r.lines.map(x => ({ unread: !!x.unread, name: x.name || '', sure: !!x.sure, struck: !!x.struck, number: x.number || 0, guess: x.guess || 0, options: x.options || null, text: x.text || '', quad: x.sure || x.skipped ? null : x.quad })) } });
      } catch (err) { self.postMessage({ id, error: String(err && err.message || err) }); }
    };
  }

  function loadScript(file) {
    return new Promise((resolve, reject) => {
      const s = document.createElement('script');
      s.src = base + file + '?v=' + PACK_VERSION; s.onload = () => { s.remove(); resolve(); };
      s.onerror = () => { s.remove(); reject(fail('인식 파일을 불러오지 못했습니다. 인터넷 연결을 확인하고 다시 시도해 주세요.')); };
      document.head.append(s);
    });
  }
  function ask(message, transfer, progress) {
    return new Promise((resolve, reject) => {
      const id = ++serial; waiting = { reject };
      worker.onmessage = e => {
        if (e.data.id !== id) return;
        if (e.data.progress) { progress(e.data.progress); return; }
        waiting = null; e.data.error ? reject(new Error(e.data.error)) : resolve(e.data.result);
      };
      worker.onerror = e => { e.preventDefault(); waiting = null; stop(); reject(new Error(e.message || 'worker')); };
      worker.postMessage({ id, ...message }, transfer || []);
    });
  }
  function start(progress) {
    if (starting) return starting;
    const mine = ++session;
    starting = (async () => {
      if (!supported()) throw fail(window.AndroidBridge ? 'Play 스토어에서 ‘Android System WebView’를 최신 버전으로 업데이트한 뒤 다시 시도해 주세요.' : '이 브라우저는 사진 인식을 지원하지 않습니다. 브라우저를 최신 버전으로 업데이트해 주세요.');
      progress('인식 기능을 준비하는 중…');
      window.OCR_PACK = {};
      await Promise.all(PACKS.map(loadScript));
      if (mine !== session) throw fail('취소했습니다.');
      const url = URL.createObjectURL(new Blob([OcrCore.source + '(' + workerMain.toString() + ')();'], { type: 'text/javascript' }));
      worker = new Worker(url); URL.revokeObjectURL(url);
      const pack = window.OCR_PACK; window.OCR_PACK = null;
      await ask({ pack }, null, progress);
    })();
    starting.catch(() => { if (mine === session) stop(); });
    return starting;
  }
  function stop() {
    session++;
    if (worker) worker.terminate();
    worker = null; starting = null;
    if (waiting) { const w = waiting; waiting = null; w.reject(fail('취소했습니다.')); }
  }

  // 휴대폰 사진은 매우 크므로 글자가 뭉개지지 않는 크기까지만 줄인다. 촬영 방향(EXIF)도 여기서 바로잡는다.
  async function openPhoto(blob) {
    let image, close = () => {};
    try { image = await createImageBitmap(blob, { imageOrientation: 'from-image' }); close = () => image.close(); } catch (_) {
      const url = URL.createObjectURL(blob);
      image = await new Promise((resolve, reject) => { const i = new Image(); i.onload = () => resolve(i); i.onerror = () => reject(fail('사진을 열 수 없습니다. JPG나 PNG 사진으로 다시 시도해 주세요.')); i.src = url; }).finally(() => URL.revokeObjectURL(url));
    }
    const w = image.naturalWidth || image.width, h = image.naturalHeight || image.height, k = Math.min(1, 3600 / Math.max(w, h));
    const canvas = document.createElement('canvas'); canvas.width = Math.max(1, Math.round(w * k)); canvas.height = Math.max(1, Math.round(h * k));
    const ctx = canvas.getContext('2d', { willReadFrequently: true }); ctx.imageSmoothingQuality = 'high';
    ctx.fillStyle = '#fff'; ctx.fillRect(0, 0, canvas.width, canvas.height); // 투명한 PNG가 까맣게 바뀌지 않게 흰 종이 위에 그린다.
    ctx.drawImage(image, 0, 0, canvas.width, canvas.height); close();
    return canvas;
  }
  // 찾은 연번·성명 열만 잘라 색 테두리를 그린 미리보기. 메모리에만 있다.
  function preview(canvas, result) {
    const view = result.view || { matrix: [1, 0, 0, 1, 0, 0], w: canvas.width, h: canvas.height }, rw = view.w, rh = view.h;
    const points = result.regions.flatMap(r => [...r.name, ...(r.serial || [])]);
    let x0 = 0, y0 = 0, x1 = rw, y1 = rh;
    if (points.length) {
      const xs = points.map(p => p[0]), ys = points.map(p => p[1]), pad = rw * .01;
      x0 = Math.max(0, Math.min(...xs) - pad); x1 = Math.min(rw, Math.max(...xs) + pad); y0 = Math.max(0, Math.min(...ys) - pad); y1 = Math.min(rh, Math.max(...ys) + pad);
    }
    const k = Math.min(1, 900 / (x1 - x0), 3200 / (y1 - y0)), out = document.createElement('canvas');
    out.width = Math.max(1, Math.round((x1 - x0) * k)); out.height = Math.max(1, Math.round((y1 - y0) * k));
    const c = out.getContext('2d'); c.scale(k, k); c.translate(-x0, -y0); c.save();
    c.transform(...view.matrix); // 기울거나 돌려 찍은 사진도 바로 세워 보여 준다.
    c.drawImage(canvas, 0, 0); c.restore();
    const draw = (quad, color) => { if (!quad) return; c.strokeStyle = color; c.lineWidth = Math.max(2, out.width * .008) / k; c.beginPath(); quad.forEach((p, i) => i ? c.lineTo(p[0], p[1]) : c.moveTo(p[0], p[1])); c.closePath(); c.stroke(); };
    for (const r of result.regions) { draw(r.serial, '#ffc32d'); draw(r.name, '#20d3b4'); }
    return out.toDataURL('image/jpeg', .8);
  }

  // 확인이 필요한 줄의 이름 칸만 잘라, 목록에서 종이와 바로 견줄 수 있게 한다. 메모리에만 있다.
  function snippet(canvas, view, [tl, tr, br, bl]) {
    const w = Math.hypot(tr[0] - tl[0], tr[1] - tl[1]), h = Math.hypot(bl[0] - tl[0], bl[1] - tl[1]) * 1.12, k = Math.min(3, 72 / h, 420 / w), out = document.createElement('canvas');
    out.width = Math.max(1, Math.round(w * k)); out.height = Math.max(1, Math.round(h * k));
    const c = out.getContext('2d'); c.imageSmoothingQuality = 'high'; c.fillStyle = '#fff'; c.fillRect(0, 0, out.width, out.height);
    c.translate(out.width / 2, out.height / 2); c.scale(k, k); c.rotate(-Math.atan2(tr[1] - tl[1] + br[1] - bl[1], tr[0] - tl[0] + br[0] - bl[0]));
    c.translate(-(tl[0] + tr[0] + br[0] + bl[0]) / 4, -(tl[1] + tr[1] + br[1] + bl[1]) / 4); c.transform(...view.matrix); c.drawImage(canvas, 0, 0);
    return out.toDataURL('image/jpeg', .8);
  }

  window.PhotoOcr = {
    async scan(blob, names, progress = () => {}) {
      const canvas = await openPhoto(blob);
      try {
        await start(progress);
        const w = canvas.width, h = canvas.height, gray = OcrCore.toGray(canvas.getContext('2d').getImageData(0, 0, w, h).data, w, h);
        const result = await ask({ page: { gray, w, h }, names }, [gray.buffer], progress);
        let image = ''; try { image = preview(canvas, result); } catch (_) {}
        const rows = result.rows.map(({ quad, ...row }) => { if (quad && result.view) try { row.image = snippet(canvas, result.view, quad); } catch (_) {} return row; });
        return { rows, trouble: result.trouble, cropped: result.cropped, written: result.written, marked: result.marked, preview: image };
      } finally { canvas.width = canvas.height = 1; }
    },
    stop
  };
})();
