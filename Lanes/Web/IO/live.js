// The client of live routes (docs/LIVE.md): lanesLive.watch(url, render) and lanesLive.unwatch(url).
// A route the server refuses to watch is shown as fetched and not watched until the page loads again.
(() => {
  const TOKENS_MAX = 16;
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

  // Lightweight DOM morpher: updates attributes/children in place so focused inputs, open
  // <details>/<dialog> elements, and scroll positions survive live refreshes.
  const syncAttrs = (cur, next) => {
    const nextNames = new Set();
    for (const a of next.attributes) {
      nextNames.add(a.name);
      if (cur.getAttribute(a.name) !== a.value) cur.setAttribute(a.name, a.value);
    }
    for (const a of Array.from(cur.attributes)) {
      if (a.name === 'open' && (cur.tagName === 'DETAILS' || cur.tagName === 'DIALOG')) continue;
      if (!nextNames.has(a.name)) cur.removeAttribute(a.name);
    }
    if (cur.tagName === 'INPUT' || cur.tagName === 'TEXTAREA') {
      if (document.activeElement !== cur) {
        if (cur.type === 'checkbox' || cur.type === 'radio') cur.checked = next.checked;
        else if (cur.value !== next.value) cur.value = next.value;
      }
    }
  };

  const morphNode = (cur, next) => {
    if (cur.nodeType !== next.nodeType || cur.nodeName !== next.nodeName) {
      cur.replaceWith(next);
      return;
    }
    if (cur.nodeType === Node.TEXT_NODE || cur.nodeType === Node.COMMENT_NODE) {
      if (cur.nodeValue !== next.nodeValue) cur.nodeValue = next.nodeValue;
      return;
    }
    if (cur.nodeType === Node.ELEMENT_NODE) {
      const nextSelectVal = cur.tagName === 'SELECT' ? next.value : null;
      syncAttrs(cur, next);
      if (cur.tagName === 'TEXTAREA' && document.activeElement === cur) return;
      morphChildren(cur, next);
      if (cur.tagName === 'SELECT' && document.activeElement !== cur) {
        if (cur.value !== nextSelectVal) cur.value = nextSelectVal;
      }
    }
  };

  const morphChildren = (curParent, nextParent) => {
    const keyed = new Map();
    for (const child of Array.from(curParent.childNodes)) {
      if (child.nodeType === Node.ELEMENT_NODE && child.id) keyed.set(child.id, child);
    }
    const nextNodes = Array.from(nextParent.childNodes);
    const nextIds = new Set();
    for (const n of nextNodes) {
      if (n.nodeType === Node.ELEMENT_NODE && n.id) nextIds.add(n.id);
    }
    let cursor = curParent.firstChild;
    for (const next of nextNodes) {
      const id = next.nodeType === Node.ELEMENT_NODE ? next.id : '';
      if (id && keyed.has(id)) {
        const match = keyed.get(id);
        keyed.delete(id);
        if (match !== cursor) curParent.insertBefore(match, cursor);
        const following = match.nextSibling;
        morphNode(match, next);
        cursor = following;
      } else if (id) {
        curParent.insertBefore(next, cursor);
      } else {
        while (cursor && cursor.nodeType === Node.ELEMENT_NODE && cursor.id && !nextIds.has(cursor.id)) {
          const doomed = cursor;
          cursor = cursor.nextSibling;
          doomed.remove();
        }
        if (cursor && !(cursor.nodeType === Node.ELEMENT_NODE && cursor.id && nextIds.has(cursor.id))) {
          const following = cursor.nextSibling;
          morphNode(cursor, next);
          cursor = following;
        } else {
          curParent.insertBefore(next, cursor);
        }
      }
    }
    while (cursor) {
      const doomed = cursor;
      cursor = cursor.nextSibling;
      doomed.remove();
    }
  };

  const morphHtml = (el, html) => {
    if (typeof document === 'undefined' || typeof document.createElement !== 'function' || !el.childNodes) {
      el.innerHTML = html;
      return;
    }
    const tpl = document.createElement('template');
    tpl.innerHTML = html;
    morphChildren(el, tpl.content);
  };

  const routes = [];
  let source = null;
  let retry_ms = 500;
  let rewatch_ms = 0;
  let reopening = null;
  let reopenAt = Infinity;

  const cancelRetry = r => {
    if (r.retryTimer !== null) { clearTimeout(r.retryTimer); r.retryTimer = null; }
  };

  const retryRoute = r => {
    cancelRetry(r);
    r.again = false;
    r.retry_ms = Math.min(2 * (r.retry_ms || 250), 30000);
    r.retryTimer = setTimeout(() => {
      r.retryTimer = null;
      if (routes.includes(r)) fetchRoute(r);
    }, r.retry_ms);
  };

  const fetchRoute = async r => {
    if (r.inflight) { r.again = true; return; }
    cancelRetry(r);
    r.inflight = true;
    let backedOff = false;
    try {
      const headers = r.token ? { 'lanes-watching': r.token } : {};
      const res = await fetch(r.url, { headers, credentials: 'same-origin' });
      const body = await res.text();
      if (!routes.includes(r)) return;
      // 503 and 504 are the server's back-pressure and a call whose end is unknown: try again.
      if (res.status === 503 || res.status === 504) {
        backedOff = true;
        retryRoute(r);
        return;
      }
      r.retry_ms = 0;
      if (res.status < 200 || res.status >= 300 || res.redirected || res.headers.get('hx-redirect')) {
        if (r.token) { r.token = null; reopenSoon(0); }
        return;
      }
      const v = version(res.headers.get('lanes-version'));
      if (v && r.version && !atLeast(v, r.version)) return;
      if (v) r.version = v;
      r.render(body, res);
      const token = res.headers.get('lanes-live');
      if (!token || r.refused) {
        if (r.token) { r.token = null; reopenSoon(retry_ms); }
      } else {
        r.token = token;
        if (res.headers.get('lanes-rewatch') === '1') {
          const delay = rewatch_ms;
          rewatch_ms = Math.min(rewatch_ms ? 2 * rewatch_ms : 250, 30000);
          reopenSoon(delay);
        } else {
          rewatch_ms = 0;
        }
      }
    } catch (e) {
      if (routes.includes(r)) {
        backedOff = true;
        retryRoute(r);
      }
    } finally {
      r.inflight = false;
      if (r.again && !backedOff && routes.includes(r)) { r.again = false; fetchRoute(r); }
    }
  };

  const reopenSoon = ms => {
    const at = Date.now() + ms;
    if (reopening !== null && reopenAt <= at) return;
    if (reopening !== null) clearTimeout(reopening);
    reopenAt = at;
    reopening = setTimeout(() => { reopening = null; reopenAt = Infinity; open(); }, ms);
  };

  const open = () => {
    if (source) source.close();
    source = null;
    const allHeld = routes.filter(r => r.token);
    if (!allHeld.length) return;
    if (allHeld.length > TOKENS_MAX) {
      console.warn('lanes live: watching first ' + TOKENS_MAX + ' of ' + allHeld.length + ' routes');
    }
    const held = allHeld.slice(0, TOKENS_MAX);
    const s = new EventSource('/_lanes/live?' + held.map(r => 'w=' + encodeURIComponent(r.token)).join('&'));
    source = s;
    const each = (data, f) => data.split(' ').filter(Boolean).forEach(i => { const r = held[+i]; if (r) f(r); });
    const later = () => {
      if (source !== s) return;
      s.close();
      source = null;
      reopenSoon(retry_ms);
      retry_ms = Math.min(2 * retry_ms, 30000);
    };
    // A new connection: what was told on the last may be lost, so every route is fetched again,
    // except a freshly hydrated SSR route whose server-rendered snapshot is already on screen.
    s.addEventListener('watching', () => {
      retry_ms = 500;
      routes.forEach(r => {
        if (r.hydrated) { r.hydrated = false; return; }
        fetchRoute(r);
      });
    });
    s.addEventListener('changed', e => { rewatch_ms = 0; each(e.data, fetchRoute); });
    s.addEventListener('resync', () => { rewatch_ms = 0; routes.forEach(fetchRoute); });
    s.addEventListener('refused', e => {
      console.warn('lanes live: refused', e.data);
      let dropped = false;
      each(e.data, r => {
        r.refused = true;
        if (r.token) { r.token = null; dropped = true; }
        fetchRoute(r);
      });
      if (dropped) reopenSoon(0);
    });
    s.addEventListener('denied', e => { console.warn('lanes live: denied', e.data); later(); routes.forEach(r => { r.token = null; fetchRoute(r); }); });
    s.addEventListener('full', later);
    s.addEventListener('busy', later);
    s.onerror = later;
  };

  window.lanesLive = {
    watch(url, render, initial) {
      const had = routes.find(r => r.url === url);
      if (had) { had.render = render; fetchRoute(had); return; }
      const token = initial && initial.token ? initial.token : null;
      const ver = initial && initial.version ? version(initial.version) : null;
      const hydrated = !!(token && ver);
      const r = { url, render, version: ver, token, hydrated, refused: false, inflight: false, again: false, retry_ms: 0, retryTimer: null };
      routes.push(r);
      if (hydrated) reopenSoon(0);
      else fetchRoute(r);
    },
    unwatch(url) {
      const i = routes.findIndex(r => r.url === url);
      if (i < 0) return;
      const [r] = routes.splice(i, 1);
      cancelRetry(r);
      if (r.token) reopenSoon(0);
    },
    morph: morphHtml,
  };

  // An element with `data-lanes-live="<url>"` morphs the route's HTML in place (preserving input
  // focus and re-activating htmx attributes), or sets textContent for non-HTML responses.
  const show = el => (body, res) => {
    if ((res.headers.get('content-type') || '').toLowerCase().startsWith('text/html')) {
      morphHtml(el, body);
      if (window.htmx && typeof window.htmx.process === 'function') window.htmx.process(el);
      if (typeof el.dispatchEvent === 'function' && typeof CustomEvent === 'function') {
        el.dispatchEvent(new CustomEvent('lanes:updated', { bubbles: true }));
      }
    } else {
      el.textContent = body;
    }
  };
  window.lanesLive.bind = (root = document) => root.querySelectorAll('[data-lanes-live]').forEach(el =>
    window.lanesLive.watch(el.dataset.lanesLive, show(el), {
      token: el.dataset.lanesToken,
      version: el.dataset.lanesVersion,
    }));
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', () => window.lanesLive.bind());
  else window.lanesLive.bind();
})();
