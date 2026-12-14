// The client of live routes (docs/LIVE.md): lanesLive.watch(url, render) and lanesLive.unwatch(url).
// Uses POST /_lanes/live subscription handles (off the URL) with in-place watch mutations,
// MutationObserver DOM cleanup, session-expiry navigation, and `lanes:changed` events for HTMX.
// A page with several live regions has the script once per region (`Lanes.Live`): it runs once,
// and a later copy binds what regions came since.
(() => {
  if (window.lanesLive) {
    if (typeof window.lanesLive.bind === 'function') window.lanesLive.bind();
    return;
  }
  const SUB_WATCHES_MAX = 64;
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

  const isEventOnly = el => {
    if (!el) return false;
    if (el.dataset && 'lanesEventOnly' in el.dataset) return true;
    if (typeof el.hasAttribute === 'function' && el.hasAttribute('data-lanes-event-only')) return true;
    const trig = typeof el.getAttribute === 'function' ? el.getAttribute('hx-trigger') : null;
    return !!(trig && /(^|[\s,])lanes:changed(\b|[\s,]|$)/.test(trig));
  };

  const routes = [];
  const byId = new Map();
  let nextWatchId = 0;
  let subHandle = null;
  let source = null;
  let retry_ms = 500;
  let rewatch_ms = 0;
  let syncTimer = null;
  let syncAt = Infinity;
  let syncing = false;
  let syncAgain = false;
  let expired = false;
  let observer = null;
  const pendingRemove = new Set();

  const cancelRetry = r => {
    if (r.retryTimer !== null) { clearTimeout(r.retryTimer); r.retryTimer = null; }
  };

  const clearSyncTimer = () => {
    if (syncTimer !== null) { clearTimeout(syncTimer); syncTimer = null; syncAt = Infinity; }
  };

  // An HX-Redirect the page may follow: a place on this origin. Anything else (another origin,
  // `javascript:`) is not navigated to, whatever answered with it.
  const sameOrigin = to => {
    if (!to) return null;
    try {
      const base = window.location && window.location.href;
      if (!base) return /^\/(?![\/\\])/.test(to) ? to : null;
      const url = new URL(to, base);
      const http = url.protocol === 'http:' || url.protocol === 'https:';
      return http && url.origin === new URL(base).origin ? to : null;
    } catch (_) {
      return null;
    }
  };

  const handleExpired = redirect => {
    if (expired) return;
    const redirectTo = sameOrigin(redirect);
    expired = true;
    clearSyncTimer();
    for (const r of routes) cancelRetry(r);
    if (source) { source.close(); source = null; }
    subHandle = null;
    pendingRemove.clear();
    if (observer && typeof observer.disconnect === 'function') { observer.disconnect(); observer = null; }
    let prevented = false;
    if (typeof CustomEvent === 'function') {
      const ev = new CustomEvent('lanes:expired', {
        bubbles: true,
        cancelable: true,
        detail: { redirect: redirectTo || null },
      });
      if (typeof window.dispatchEvent === 'function') {
        if (!window.dispatchEvent(ev)) prevented = true;
      } else if (typeof document !== 'undefined' && typeof document.dispatchEvent === 'function') {
        if (!document.dispatchEvent(ev)) prevented = true;
      }
      if (ev.defaultPrevented) prevented = true;
    }
    if (!prevented && window.location) {
      if (redirectTo && typeof window.location.assign === 'function') window.location.assign(redirectTo);
      else if (typeof window.location.reload === 'function') window.location.reload();
    }
  };

  // Let go of the subscription; the next sync creates another with the tokens the routes hold.
  // Nothing is fetched again for it: a watch whose token is older than a commit that touched what
  // it read is told `changed` at once (`Db.Live.missed`), so only routes that changed refetch.
  const dropSub = scheduleRetry => {
    if (source) { source.close(); source = null; }
    subHandle = null;
    pendingRemove.clear();
    for (const r of routes) r.syncedToken = null;
    if (scheduleRetry && !expired) {
      syncSoon(retry_ms);
      retry_ms = Math.min(2 * retry_ms, 30000);
    }
  };

  const postSub = async payload => {
    const res = await fetch('/_lanes/live', {
      method: 'POST',
      credentials: 'same-origin',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify(payload),
    });
    let data = null;
    try { data = JSON.parse(await res.text()); } catch (_) { data = null; }
    return { res, data };
  };

  const retryRoute = r => {
    if (expired) return;
    cancelRetry(r);
    r.again = false;
    r.retry_ms = Math.min(2 * (r.retry_ms || 250), 30000);
    r.retryTimer = setTimeout(() => {
      r.retryTimer = null;
      if (!expired && routes.includes(r)) fetchRoute(r);
    }, r.retry_ms);
  };

  // Each element decides for itself: one that is event-only or whose `lanes:changed` is canceled
  // is left to HTMX, and the route is fetched when any other element, or a watch with no element,
  // takes the built-in render.
  const notifyRoute = r => {
    if (expired || !routes.includes(r)) return;
    const handled = new Set();
    for (const el of Array.from(r.els || [])) {
      let byEvent = isEventOnly(el);
      if (typeof el.dispatchEvent === 'function' && typeof CustomEvent === 'function') {
        const ev = new CustomEvent('lanes:changed', {
          bubbles: true,
          cancelable: true,
          detail: { path: r.url, id: r.id },
        });
        const notCanceled = el.dispatchEvent(ev);
        if (!notCanceled || ev.defaultPrevented) byEvent = true;
      }
      if (byEvent) handled.add(el);
    }
    r.handled = handled;
    if (Array.from(r.renders.keys()).some(el => !el || !handled.has(el))) fetchRoute(r);
  };

  const fetchRoute = async r => {
    if (expired) return;
    if (r.inflight) { r.again = true; return; }
    cancelRetry(r);
    r.inflight = true;
    let backedOff = false;
    try {
      const headers = r.token ? { 'lanes-watching': r.token } : {};
      const res = await fetch(r.url, { headers, credentials: 'same-origin' });
      const body = await res.text();
      if (expired || !routes.includes(r)) return;
      // 503 and 504 are the server's back-pressure and a call whose end is unknown: try again.
      if (res.status === 503 || res.status === 504) {
        backedOff = true;
        retryRoute(r);
        return;
      }
      r.retry_ms = 0;
      // What a redirect led to is another place's answer: its HX-Redirect is not followed.
      const hxRedirect = res.redirected ? null : res.headers.get('hx-redirect');
      if (res.status === 401 || res.status === 403 || hxRedirect) {
        handleExpired(hxRedirect || null);
        return;
      }
      if (res.status < 200 || res.status >= 300 || res.redirected) {
        if (r.token) {
          r.token = null;
          if (r.syncedToken !== null) { r.syncedToken = null; pendingRemove.add(r.id); }
          syncSoon(0);
        }
        return;
      }
      const v = version(res.headers.get('lanes-version'));
      if (v && r.version && !atLeast(v, r.version)) return;
      if (v) r.version = v;
      const handled = r.handled;
      r.handled = null;
      for (const [el, render] of r.renders) {
        if (!(el && (isEventOnly(el) || (handled && handled.has(el))))) render(body, res);
      }
      const token = res.headers.get('lanes-live');
      if (!token || r.refused) {
        if (r.token) {
          r.token = null;
          if (r.syncedToken !== null) { r.syncedToken = null; pendingRemove.add(r.id); }
          syncSoon(retry_ms);
        }
      } else {
        const changedTok = r.token !== token;
        r.token = token;
        const mustRewatch = res.headers.get('lanes-rewatch') === '1' || r.syncedToken === null;
        // A route waiting to send its watch again after a share waits out its backoff.
        const shareWait = r.sharePending ? r.share_ms : 0;
        if (mustRewatch) {
          if (res.headers.get('lanes-rewatch') === '1') {
            const delay = rewatch_ms;
            rewatch_ms = Math.min(rewatch_ms ? 2 * rewatch_ms : 250, 30000);
            if (!changedTok) r.syncedToken = null;
            syncSoon(Math.max(delay, shareWait));
          } else {
            rewatch_ms = 0;
            syncSoon(shareWait);
          }
        } else {
          rewatch_ms = 0;
        }
      }
    } catch (_) {
      if (!expired && routes.includes(r)) {
        backedOff = true;
        retryRoute(r);
      }
    } finally {
      r.inflight = false;
      if (!expired && r.again && !backedOff && routes.includes(r)) { r.again = false; fetchRoute(r); }
    }
  };

  const syncSoon = ms => {
    if (expired) return;
    const at = Date.now() + ms;
    if (syncTimer !== null && syncAt <= at) return;
    if (syncTimer !== null) clearTimeout(syncTimer);
    syncAt = at;
    syncTimer = setTimeout(() => { syncTimer = null; syncAt = Infinity; sync(); }, ms);
  };

  const openStream = handle => {
    if (source) source.close();
    const s = new EventSource('/_lanes/live?sub=' + encodeURIComponent(handle));
    source = s;
    const each = (data, f) => data.split(' ').filter(Boolean).forEach(raw => {
      const r = byId.get(+raw);
      if (r && routes.includes(r)) f(r);
    });
    const later = () => {
      if (source !== s) return;
      dropSub(true);
    };
    s.addEventListener('watching', () => {
      if (source !== s || expired) return;
      retry_ms = 500;
      // A new stream: its watches start over, and so does each route's share backoff.
      routes.forEach(r => { r.share_ms = 0; r.sharePending = false; });
    });
    // A change shows a route's watch held, unless the route waits to send it again after a share:
    // a change queued before the share is told on the next pull.
    s.addEventListener('changed', e => {
      rewatch_ms = 0;
      each(e.data, r => { if (!r.sharePending) r.share_ms = 0; notifyRoute(r); });
    });
    s.addEventListener('resync', () => {
      rewatch_ms = 0;
      routes.forEach(r => { r.share_ms = 0; r.sharePending = false; notifyRoute(r); });
    });
    s.addEventListener('refused', e => {
      console.warn('lanes live: refused', e.data);
      let dropped = false;
      each(e.data, r => {
        r.refused = true;
        if (r.token) {
          r.token = null;
          if (r.syncedToken !== null) { r.syncedToken = null; pendingRemove.add(r.id); }
          dropped = true;
        }
        fetchRoute(r);
      });
      if (dropped) syncSoon(0);
    });
    // Over the client's share of watches: nothing was kept of them; send them again once there
    // may be room. Each route backs off on its own (500 ms doubling to 30 s) until a change or a
    // resync told for it, or a new stream, shows its watch is held. An upsert answered `ok` does
    // not: the share is the live machine's to decide, after the answer.
    s.addEventListener('share', e => {
      if (source !== s) return;
      let wait = 0;
      each(e.data, r => {
        if (!r.token) return;
        r.syncedToken = null;
        r.sharePending = true;
        r.share_ms = Math.min(2 * (r.share_ms || 250), 30000);
        wait = Math.max(wait, r.share_ms);
      });
      if (wait) syncSoon(wait);
    });
    s.addEventListener('expired', () => {
      if (source !== s) return;
      handleExpired(null);
    });
    s.addEventListener('denied', e => {
      console.warn('lanes live: denied', e.data);
      dropSub(true);
      routes.forEach(r => { r.token = null; r.syncedToken = null; fetchRoute(r); });
    });
    s.addEventListener('full', later);
    s.addEventListener('busy', later);
    s.onerror = later;
  };

  const sync = async () => {
    if (expired) return;
    if (syncing) { syncAgain = true; return; }
    syncing = true;
    try {
      const allHeld = routes.filter(r => r.token && !r.refused);
      if (allHeld.length > SUB_WATCHES_MAX) {
        console.warn('lanes live: watching first ' + SUB_WATCHES_MAX + ' of ' + allHeld.length + ' routes');
      }
      const held = allHeld.slice(0, SUB_WATCHES_MAX);

      if (!subHandle || !source) {
        if (source) { source.close(); source = null; }
        subHandle = null;
        pendingRemove.clear();
        if (!held.length) return;
        const { res, data } = await postSub({
          op: 'create',
          watches: held.map(r => ({ id: r.id, token: r.token })),
        });
        if (expired) return;
        if (res.status === 401 || (data && data.code === 'expired')) {
          handleExpired(res.headers.get('hx-redirect'));
          return;
        }
        if (res.status === 403) {
          routes.forEach(r => { r.token = null; r.syncedToken = null; fetchRoute(r); });
          syncSoon(retry_ms);
          retry_ms = Math.min(2 * retry_ms, 30000);
          return;
        }
        if (!res.ok && res.status !== 200 || !data || !data.ok || !data.handle) {
          syncSoon(retry_ms);
          retry_ms = Math.min(2 * retry_ms, 30000);
          return;
        }
        subHandle = data.handle;
        const refusedCreate = new Set(Array.isArray(data.refused) ? data.refused : []);
        for (const r of held) {
          if (refusedCreate.has(r.id)) {
            console.warn('lanes live: refused', String(r.id));
            r.refused = true;
            r.token = null;
            r.syncedToken = null;
          } else {
            r.syncedToken = r.token;
          }
        }
        openStream(subHandle);
        return;
      }

      if (!held.length) {
        const closing = subHandle;
        subHandle = null;
        pendingRemove.clear();
        if (source) { source.close(); source = null; }
        try { await postSub({ op: 'close', handle: closing }); } catch (_) {}
        return;
      }

      const toRemove = Array.from(pendingRemove);
      if (toRemove.length > 0) {
        const { res, data } = await postSub({ op: 'remove', handle: subHandle, ids: toRemove });
        if (expired) return;
        if (res.status === 401 || (data && data.code === 'expired')) {
          handleExpired(res.headers.get('hx-redirect'));
          return;
        }
        if (res.status === 404) {
          dropSub(false);
          syncAgain = true;
          return;
        }
        if (res.status >= 200 && res.status < 300) {
          for (const id of toRemove) pendingRemove.delete(id);
        } else {
          syncSoon(retry_ms);
          retry_ms = Math.min(2 * retry_ms, 30000);
          return;
        }
      }

      const toUpsert = held.filter(r => r.token !== r.syncedToken);
      if (toUpsert.length > 0) {
        const { res, data } = await postSub({
          op: 'upsert',
          handle: subHandle,
          watches: toUpsert.map(r => ({ id: r.id, token: r.token })),
        });
        if (expired) return;
        if (res.status === 401 || (data && data.code === 'expired')) {
          handleExpired(res.headers.get('hx-redirect'));
          return;
        }
        if (res.status === 404) {
          dropSub(false);
          syncAgain = true;
          return;
        }
        if (res.status === 403) {
          toUpsert.forEach(r => { r.token = null; r.syncedToken = null; fetchRoute(r); });
          return;
        }
        if (res.status >= 200 && res.status < 300 && data && data.ok) {
          const refusedUpsert = new Set(Array.isArray(data.refused) ? data.refused : []);
          for (const r of toUpsert) {
            if (refusedUpsert.has(r.id)) {
              console.warn('lanes live: refused', String(r.id));
              r.refused = true;
              r.token = null;
              r.syncedToken = null;
            } else {
              r.syncedToken = r.token;
              r.sharePending = false;
            }
          }
        } else {
          syncSoon(retry_ms);
          retry_ms = Math.min(2 * retry_ms, 30000);
        }
      }
    } catch (_) {
      if (!expired) {
        syncSoon(retry_ms);
        retry_ms = Math.min(2 * retry_ms, 30000);
      }
    } finally {
      syncing = false;
      if (!expired && syncAgain) { syncAgain = false; syncSoon(0); }
    }
  };

  const cleanupRemovedEl = node => {
    for (const r of routes.slice()) {
      if (!r.els || r.els.size === 0) continue;
      for (const el of Array.from(r.els)) {
        // An element moved (removed and added back) is still connected, and stays watched.
        const removed = el.isConnected === false || (el.isConnected === undefined && (el === node ||
          (node && typeof node.contains === 'function' && node.contains(el))));
        if (removed) { r.els.delete(el); r.renders.delete(el); }
      }
      if (r.bound && r.els.size === 0) window.lanesLive.unwatch(r.url);
    }
  };

  const ensureObserver = () => {
    if (observer || expired || typeof MutationObserver !== 'function') return;
    const root = typeof document !== 'undefined' ? (document.body || document.documentElement) : null;
    if (!root) return;
    observer = new MutationObserver(mutations => {
      for (const m of mutations) {
        if (!m.removedNodes) continue;
        for (const node of Array.from(m.removedNodes)) cleanupRemovedEl(node);
      }
    });
    observer.observe(root, { childList: true, subtree: true });
  };

  window.lanesLive = {
    watch(url, render, initial) {
      if (expired) return;
      const had = routes.find(r => r.url === url);
      if (had) {
        // Several regions of one page share its route: each element keeps its own render, and one
        // rendered from the page it was served in needs no fetch of its own.
        had.renders.set(initial && initial.el ? initial.el : null, render);
        if (initial && initial.el) {
          had.els.add(initial.el);
          ensureObserver();
        }
        const ver = initial && initial.version ? version(initial.version) : null;
        if (!(initial && initial.token && ver)) { fetchRoute(had); return; }
        // A route that lost its token, or whose watch was refused, takes the new element's token
        // and version when they are not older than what it shows, and watches again.
        if ((!had.token || had.refused) && (!had.version || atLeast(ver, had.version))) {
          had.token = initial.token;
          had.version = ver;
          had.refused = false;
          if (had.syncedToken !== null) { had.syncedToken = null; pendingRemove.add(had.id); }
          syncSoon(0);
        }
        return;
      }
      const token = initial && initial.token ? initial.token : null;
      const ver = initial && initial.version ? version(initial.version) : null;
      const hydrated = !!(token && ver);
      const id = nextWatchId++;
      const els = new Set();
      const bound = !!(initial && initial.el);
      if (bound) { els.add(initial.el); ensureObserver(); }
      const r = {
        id, url, renders: new Map([[initial && initial.el ? initial.el : null, render]]),
        version: ver, token, syncedToken: null,
        refused: false, inflight: false, again: false, retry_ms: 0, retryTimer: null, share_ms: 0,
        sharePending: false,
        els, bound,
      };
      routes.push(r);
      byId.set(id, r);
      if (hydrated) syncSoon(0);
      else fetchRoute(r);
    },
    unwatch(url) {
      const i = routes.findIndex(r => r.url === url);
      if (i < 0) return;
      const [r] = routes.splice(i, 1);
      byId.delete(r.id);
      cancelRetry(r);
      if (r.syncedToken !== null || r.token) {
        if (r.syncedToken !== null) pendingRemove.add(r.id);
        syncSoon(0);
      }
    },
    morph: morphHtml,
  };

  // An element with `data-lanes-live="<url>"` (`Lanes.Live`) is a region of the page at <url>: told
  // it may have changed, the page is fetched again, and the children of the element of the same
  // id in it are morphed into this one (preserving input focus and re-activating htmx
  // attributes). A whole page that no longer has the region is another page now (a session ended,
  // say): live updates stop and it is loaded in full, as on expiry. A response that is not a whole
  // page is a fragment, and the element takes it whole. One that is not HTML sets textContent.
  const isDocument = html => /^\s*(<!doctype|<html[\s>])/i.test(html);
  const regionIn = (el, html) => {
    if (typeof document === 'undefined' || typeof document.createElement !== 'function') return null;
    const tpl = document.createElement('template');
    tpl.innerHTML = html;
    return el.id ? tpl.content.getElementById(el.id) : null;
  };
  const show = el => (body, res) => {
    if ((res.headers.get('content-type') || '').toLowerCase().startsWith('text/html')) {
      const region = el.id ? regionIn(el, body) : null;
      if (region) morphChildren(el, region);
      else if (!isDocument(body)) morphHtml(el, body);
      else if (typeof document === 'undefined' || typeof document.createElement !== 'function') return;
      else { handleExpired(null); return; }
      if (window.htmx && typeof window.htmx.process === 'function') window.htmx.process(el);
      if (typeof el.dispatchEvent === 'function' && typeof CustomEvent === 'function') {
        el.dispatchEvent(new CustomEvent('lanes:updated', { bubbles: true }));
      }
    } else {
      el.textContent = body;
    }
  };
  // Binding is safe to repeat: an element already watched is not watched again, and one removed
  // and added back is watched again. `root` itself is bound when it is a region.
  const watched = el => routes.some(r => r.els.has(el));
  window.lanesLive.bind = (root = document) => {
    const els = typeof root.querySelectorAll === 'function'
      ? Array.from(root.querySelectorAll('[data-lanes-live]')) : [];
    if (typeof root.matches === 'function' && root.matches('[data-lanes-live]')) els.unshift(root);
    for (const el of els) {
      if (watched(el)) continue;
      window.lanesLive.watch(el.dataset.lanesLive, show(el), {
        token: el.dataset.lanesToken,
        version: el.dataset.lanesVersion,
        el,
      });
    }
  };
  // A region htmx swaps in (`htmx:load`, on the new content) is bound, as on page load.
  if (typeof document.addEventListener === 'function') {
    document.addEventListener('htmx:load', e => { if (e && e.target) window.lanesLive.bind(e.target); });
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', () => window.lanesLive.bind());
  else window.lanesLive.bind();
})();
