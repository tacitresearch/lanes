// The client of live routes (docs/LIVE.md): lanesLive.watch(url, render) and lanesLive.unwatch(url).
// A route the server refuses to watch is shown as fetched and not watched until the page loads again.
(() => {
  const version = s => {
    const [lo, hi, ip] = (s || '').split(':');
    if (hi === undefined || ip === undefined) return null;
    return { xmin: BigInt(lo), xmax: BigInt(hi), xip: ip ? ip.split(',').map(BigInt) : [] };
  };
  const sees = (v, k) => k < v.xmax && (k < v.xmin || !v.xip.includes(k));
  const atLeast = (v, w) => {
    let gap = w.xmax <= v.xmax;
    if (!gap && w.xmin <= v.xmax && w.xmax - v.xmax <= BigInt(w.xip.length)) {
      gap = true;
      for (let k = v.xmax; k < w.xmax; k++) if (!w.xip.includes(k)) { gap = false; break; }
    }
    return gap && v.xip.every(k => !sees(w, k));
  };

  const routes = [];
  let source = null;
  let retry_ms = 500;
  let reopening = null;

  const fetchRoute = async r => {
    if (r.inflight) { r.again = true; return; }
    r.inflight = true;
    try {
      const headers = r.token ? { 'lanes-watching': r.token } : {};
      const res = await fetch(r.url, { headers, credentials: 'same-origin' });
      const body = await res.text();
      if (!routes.includes(r)) return;
      // 503 and 504 are the server's back-pressure and a call whose end is unknown: try again.
      if (res.status === 503 || res.status === 504) {
        r.retry_ms = Math.min(2 * (r.retry_ms || 250), 30000);
        setTimeout(() => fetchRoute(r), r.retry_ms);
        return;
      }
      r.retry_ms = 0;
      const v = version(res.headers.get('lanes-version'));
      if (v && r.version && !atLeast(v, r.version)) return;
      if (v) r.version = v;
      r.render(body, res);
      const token = res.headers.get('lanes-live');
      if (!token || r.refused) {
        if (r.token) { r.token = null; reopenSoon(retry_ms); }
      } else {
        r.token = token;
        if (res.headers.get('lanes-rewatch') === '1') reopenSoon(0);
      }
    } catch (e) {
      reopenSoon(retry_ms);
    } finally {
      r.inflight = false;
      if (r.again) { r.again = false; fetchRoute(r); }
    }
  };

  const reopenSoon = ms => {
    if (reopening) return;
    reopening = setTimeout(() => { reopening = null; open(); }, ms);
  };

  const open = () => {
    if (source) source.close();
    source = null;
    const held = routes.filter(r => r.token);
    if (!held.length) return;
    const s = new EventSource('/_lanes/live?' + held.map(r => 'w=' + encodeURIComponent(r.token)).join('&'));
    source = s;
    const each = (data, f) => data.split(' ').forEach(i => { const r = held[+i]; if (r) f(r); });
    const later = () => { s.close(); if (source === s) source = null; reopenSoon(retry_ms); retry_ms = Math.min(2 * retry_ms, 30000); };
    // A new connection: what was told on the last may be lost, so every route is fetched again.
    s.addEventListener('watching', () => { retry_ms = 500; routes.forEach(fetchRoute); });
    s.addEventListener('changed', e => each(e.data, fetchRoute));
    s.addEventListener('resync', () => routes.forEach(fetchRoute));
    s.addEventListener('refused', e => { console.warn('lanes live: refused', e.data); each(e.data, r => { r.refused = true; r.token = null; fetchRoute(r); }); });
    s.addEventListener('denied', e => { console.warn('lanes live: denied', e.data); later(); routes.forEach(r => { r.token = null; fetchRoute(r); }); });
    s.addEventListener('full', later);
    s.addEventListener('busy', later);
    s.onerror = () => { if (s.readyState === EventSource.CLOSED) later(); };
  };

  window.lanesLive = {
    watch(url, render) {
      const had = routes.find(r => r.url === url);
      if (had) { had.render = render; fetchRoute(had); return; }
      const r = { url, render, version: null, token: null, refused: false, inflight: false, again: false, retry_ms: 0 };
      routes.push(r);
      fetchRoute(r);
    },
    unwatch(url) {
      const i = routes.findIndex(r => r.url === url);
      if (i < 0) return;
      const [r] = routes.splice(i, 1);
      if (r.token) reopenSoon(0);
    },
  };

  // An element with `data-lanes-live="<url>"` shows the route's body: as HTML only when the server
  // says it is, else as text.
  const show = el => (body, res) => {
    if ((res.headers.get('content-type') || '').startsWith('text/html')) el.innerHTML = body;
    else el.textContent = body;
  };
  window.lanesLive.bind = (root = document) => root.querySelectorAll('[data-lanes-live]').forEach(el =>
    window.lanesLive.watch(el.dataset.lanesLive, show(el)));
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', () => window.lanesLive.bind());
  else window.lanesLive.bind();
})();
