// Keeps a copy of True Kook on the device, so it can be played without internet.
// It only looks after game.html, its icons and its letters, never the other pages of the site.
const BOX = 'true-kook-2';
const FILES = ['/game.html', '/game.webmanifest', '/game-icon-192.png', '/game-icon-512.png'];
const isFont = u => u.hostname === 'fonts.googleapis.com' || u.hostname === 'fonts.gstatic.com';
const find = (box, req) => box.match(req, { ignoreSearch: !isFont(new URL(typeof req === 'string' ? req : req.url, location.href)), ignoreVary: true });

// the letters: the style sheet named in the game, and the latin files it points to
const saveFonts = async (box, html) => {
  const m = html.match(/https:\/\/fonts\.googleapis\.com\/css2[^"]+/);
  if (!m) return;
  const url = m[0].replace(/&amp;/g, '&');
  if (await find(box, url)) return;
  const r = await fetch(url);
  if (!r.ok) return;
  const css = await r.clone().text();
  const latin = css.split('/*').filter(p => /^ latin \*\//.test(p)).join('');
  const files = [...new Set([...(latin || css).matchAll(/url\((https:[^)]+)\)/g)].map(q => q[1]))];
  await Promise.all(files.map(f => box.add(f)));
  await box.put(url, r); // last, so a broken download is tried again
};

// the newest game from the internet, and a copy for later
const fresh = async () => {
  const r = await fetch('/game.html', { cache: 'no-cache' });
  if (r.ok) {
    const box = await caches.open(BOX), html = await r.clone().text();
    await box.put('/game.html', r.clone());
    await saveFonts(box, html).catch(() => {});
  }
  return r;
};

self.addEventListener('install', e => e.waitUntil((async () => {
  const box = await caches.open(BOX);
  await box.addAll(FILES.map(f => new Request(f, { cache: 'reload' }))); // straight from the internet, never an old copy
  await saveFonts(box, await (await box.match('/game.html')).text()).catch(() => {});
  await self.skipWaiting();
})()));

self.addEventListener('activate', e => e.waitUntil((async () => {
  for (const k of await caches.keys()) if (k.startsWith('true-kook-') && k !== BOX) await caches.delete(k);
  await self.clients.claim();
})()));

self.addEventListener('fetch', e => {
  const u = new URL(e.request.url);
  if (e.request.method !== 'GET') return;
  if (e.request.mode === 'navigate' && u.origin === location.origin && u.pathname === '/game.html') {
    // the newest version if it comes within 3 seconds, otherwise the copy (the new one is then ready for the next time)
    const net = fresh();
    e.waitUntil(net.catch(() => {}));
    e.respondWith((async () => {
      const copy = await find(await caches.open(BOX), '/game.html');
      if (!copy) return net;
      const r = await Promise.race([net.catch(() => null), new Promise(ok => setTimeout(ok, 3000, null))]);
      return r && r.ok ? r : copy;
    })());
  } else if (isFont(u) || (u.origin === location.origin && FILES.includes(u.pathname))) {
    e.respondWith((async () => (await find(await caches.open(BOX), e.request)) || fetch(e.request))());
  }
});
