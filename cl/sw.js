// Service worker for Color Lines 9x9.
// Bump CACHE_VERSION whenever any cached file changes so installed clients update.
const CACHE_VERSION = 'v2';
const CACHE_NAME = 'color-lines-' + CACHE_VERSION;

const ASSETS = [
  './',
  './index.html',
  './colornt.js',
  './colornt_v2.js',
  './model.bin',
  './model_v2.bin',
  './manifest.webmanifest',
  './icons/apple-touch-icon.png',
  './icons/icon-192.png',
  './icons/icon-512.png',
  './icons/icon-maskable-512.png',
];

// Install: precache the entire app shell (bypassing the HTTP cache).
// The new worker stays in the "waiting" state; the page activates it via a
// SKIP_WAITING message at a moment that won't interrupt a game in progress.
self.addEventListener('install', (event) => {
  event.waitUntil(
    caches.open(CACHE_NAME).then((cache) =>
      Promise.all(
        ASSETS.map((url) =>
          cache.add(new Request(url, { cache: 'reload' }))
        )
      )
    )
  );
});

// Activate: drop old caches, take control of open pages.
self.addEventListener('activate', (event) => {
  event.waitUntil(
    caches.keys().then((keys) =>
      Promise.all(
        keys
          .filter((key) => key.startsWith('color-lines-') && key !== CACHE_NAME)
          .map((key) => caches.delete(key))
      )
    ).then(() => self.clients.claim())
  );
});

// Fetch strategy:
// - Navigations: network-first, so an online launch gets the newest index.html;
//   fall back to the cached page when offline. Fresh responses are put in the cache.
// - Other same-origin GET requests: cache-first, with the cached copy updated
//   opportunistically in the background when a new SW installs.
self.addEventListener('fetch', (event) => {
  const req = event.request;
  if (req.method !== 'GET') return;

  const url = new URL(req.url);
  if (url.origin !== self.location.origin) return;

  if (req.mode === 'navigate') {
    event.respondWith(
      fetch(req)
        .then((res) => {
          if (res && res.ok) {
            const copy = res.clone();
            caches.open(CACHE_NAME).then((cache) => cache.put(req, copy));
          }
          return res;
        })
        .catch(() =>
          caches.match(req).then((hit) => hit || caches.match('./index.html'))
        )
    );
    return;
  }

  event.respondWith(
    caches.match(req).then((hit) => {
      if (hit) return hit;
      return fetch(req).then((res) => {
        if (res && res.ok && res.type === 'basic') {
          const copy = res.clone();
          caches.open(CACHE_NAME).then((cache) => cache.put(req, copy));
        }
        return res;
      });
    })
  );
});

// The page tells the waiting worker to take over once it is safe to reload.
self.addEventListener('message', (event) => {
  if (event.data && event.data.type === 'SKIP_WAITING') {
    self.skipWaiting();
  }
});
