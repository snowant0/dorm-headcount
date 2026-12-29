// 생활관 인원 현황 PWA 서비스 워커 — network-first
const CACHE_NAME = 'dorm-headcount-v12';
// 사진 인식용 큰 파일은 처음 쓸 때 한 번만 받아 따로 보관한다. 파일을 바꾸면 ocr-client.js의 PACK_VERSION과 함께 올린다.
const PACK_CACHE = 'dorm-ocr-1';
const ASSETS = [
  './',
  './index.html',
  './manifest.json',
  './icon-192.png',
  './icon-512.png',
  './ocr/ocr-core.js?v=34',
  './ocr/ocr-client.js?v=34'
];

self.addEventListener('install', (event) => {
  event.waitUntil(
    caches.open(CACHE_NAME).then((cache) => cache.addAll(ASSETS)).catch(() => {})
  );
  self.skipWaiting();
});

self.addEventListener('activate', (event) => {
  event.waitUntil(
    caches.keys().then((keys) =>
      Promise.all(
        keys
          .filter((k) => (k.indexOf('dorm-headcount-') === 0 && k !== CACHE_NAME) || (k.indexOf('dorm-ocr-') === 0 && k !== PACK_CACHE))
          .map((k) => caches.delete(k))
      )
    )
  );
  self.clients.claim();
});

self.addEventListener('fetch', (event) => {
  const req = event.request;
  if (req.method !== 'GET') return;

  const url = new URL(req.url);
  if (url.origin !== self.location.origin) return;

  if (url.pathname.indexOf('/ocr/ocr-pack-') >= 0) {
    event.respondWith(
      caches.open(PACK_CACHE).then((cache) =>
        cache.match(req).then((cached) => cached || fetch(req).then((res) => {
          if (res && res.ok) cache.put(req, res.clone()).catch(() => {});
          return res;
        }))
      )
    );
    return;
  }

  event.respondWith(
    fetch(req)
      .then((res) => {
        if (res && res.ok && res.type === 'basic') {
          const copy = res.clone();
          caches.open(CACHE_NAME).then((cache) => cache.put(req, copy)).catch(() => {});
        }
        return res;
      })
      .catch(() =>
        caches.match(req).then((cached) => {
          if (cached) return cached;
          if (req.mode === 'navigate') return caches.match('./index.html').then((page) => page || Response.error());
          return Response.error();
        })
      )
  );
});
