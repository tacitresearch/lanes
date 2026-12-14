"""Tests of `Lanes/Web/IO/live.js` in Node, offline: `python3 -m unittest discover -s scripts -p 'test_*.py'`."""
import os
import shutil
import subprocess
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIVE_JS = os.path.join(ROOT, "Lanes", "Web", "IO", "live.js")

HARNESS = r"""
const fs = require('fs');
const vm = require('vm');
const assert = require('assert');

const code = fs.readFileSync(process.argv[1], 'utf8');

function mkRes(body, { status = 200, headers = {} } = {}) {
  const lower = {};
  for (const [k, v] of Object.entries(headers)) lower[k.toLowerCase()] = v;
  return {
    status,
    ok: status >= 200 && status < 300,
    headers: { get: k => lower[k.toLowerCase()] ?? null },
    text: async () => body,
  };
}

function makeEl(dataset = {}, attrs = {}) {
  const listeners = new Map();
  const dispatched = [];
  const attrMap = Object.assign({}, attrs);
  return {
    dataset,
    innerHTML: '',
    textContent: '',
    isConnected: true,
    dispatched,
    getAttribute(k) { return k in attrMap ? attrMap[k] : null; },
    hasAttribute(k) { return k in attrMap; },
    setAttribute(k, v) { attrMap[k] = v; },
    addEventListener(type, fn) {
      if (!listeners.has(type)) listeners.set(type, []);
      listeners.get(type).push(fn);
    },
    dispatchEvent(ev) {
      dispatched.push(ev);
      for (const fn of listeners.get(ev.type) || []) fn(ev);
      return !ev.defaultPrevented;
    },
  };
}

function makeEnv(fetchImpl, { subImpl = null } = {}) {
  let now = 0;
  let nextId = 1;
  let nextHandle = 1;
  const timers = new Map();
  const sources = [];
  const warns = [];
  const subPosts = [];
  const subs = new Map();
  const navs = [];
  const observers = [];
  const winListeners = new Map();
  const winEvents = [];

  function setTimeoutFake(fn, ms) {
    const id = nextId++;
    timers.set(id, { at: now + Math.max(0, ms || 0), fn, delay: ms || 0 });
    return id;
  }
  function clearTimeoutFake(id) {
    timers.delete(id);
  }
  async function flushMicrotasks() {
    for (let i = 0; i < 30; i++) await Promise.resolve();
  }
  async function runDue(limit = 50) {
    let ran = 0;
    while (ran < limit) {
      let pick = null;
      for (const [id, t] of timers.entries()) {
        if (t.at <= now && (!pick || t.at < pick.t.at)) pick = { id, t };
      }
      if (!pick) break;
      timers.delete(pick.id);
      pick.t.fn();
      await flushMicrotasks();
      ran++;
    }
    return ran;
  }
  async function advance(ms) {
    now += ms;
    return runDue();
  }

  class FakeCustomEvent {
    constructor(type, init = {}) {
      this.type = type;
      this.bubbles = !!init.bubbles;
      this.cancelable = !!init.cancelable;
      this.detail = init.detail === undefined ? null : init.detail;
      this.defaultPrevented = false;
    }
    preventDefault() {
      if (this.cancelable) this.defaultPrevented = true;
    }
  }

  class FakeMutationObserver {
    constructor(cb) {
      this.cb = cb;
      this.disconnected = false;
      this.observed = null;
      observers.push(this);
    }
    observe(target, opts) {
      this.observed = { target, opts };
    }
    disconnect() {
      this.disconnected = true;
    }
    notifyRemoved(nodes) {
      if (!this.disconnected) this.cb([{ removedNodes: nodes }]);
    }
  }

  class FakeEventSource {
    constructor(url) {
      this.url = url;
      this.closed = false;
      this.readyState = 0; // CONNECTING
      this.listeners = new Map();
      this.onerror = null;
      sources.push(this);
    }
    addEventListener(type, fn) {
      if (!this.listeners.has(type)) this.listeners.set(type, []);
      this.listeners.get(type).push(fn);
    }
    emit(type, data) {
      if (this.closed) return;
      for (const fn of this.listeners.get(type) || []) fn({ data });
    }
    triggerError(readyState = 0) {
      this.readyState = readyState;
      if (this.onerror) this.onerror({});
    }
    close() {
      this.closed = true;
      this.readyState = 2;
    }
  }
  FakeEventSource.CONNECTING = 0;
  FakeEventSource.OPEN = 1;
  FakeEventSource.CLOSED = 2;

  async function defaultSubHandler(payload) {
    if (payload.op === 'create') {
      const h = 'sub_' + (nextHandle++);
      const m = new Map();
      for (const w of payload.watches || []) m.set(w.id, w.token);
      subs.set(h, m);
      return mkRes(JSON.stringify({ ok: true, op: 'subscribed', handle: h, count: m.size, refused: [] }));
    }
    if (payload.op === 'upsert') {
      const m = subs.get(payload.handle);
      if (!m) return mkRes(JSON.stringify({ ok: false, code: 'not_found', error: 'missing' }), { status: 404 });
      for (const w of payload.watches || []) m.set(w.id, w.token);
      return mkRes(JSON.stringify({ ok: true, op: 'subscribed', handle: payload.handle, count: m.size, refused: [] }));
    }
    if (payload.op === 'remove') {
      const m = subs.get(payload.handle);
      if (!m) return mkRes(JSON.stringify({ ok: false, code: 'not_found', error: 'missing' }), { status: 404 });
      for (const id of payload.ids || []) m.delete(id);
      return mkRes(JSON.stringify({ ok: true, op: 'removed', handle: payload.handle, count: m.size }));
    }
    if (payload.op === 'close') {
      subs.delete(payload.handle);
      return mkRes(JSON.stringify({ ok: true, op: 'closed', handle: payload.handle }));
    }
    return mkRes(JSON.stringify({ ok: false, code: 'bad_request', error: 'bad op' }), { status: 400 });
  }

  async function wrappedFetch(url, opts = {}) {
    if (url === '/_lanes/live' && (opts.method || 'GET').toUpperCase() === 'POST') {
      const payload = JSON.parse(opts.body || '{}');
      subPosts.push(payload);
      if (subImpl) return subImpl(payload, defaultSubHandler);
      return defaultSubHandler(payload);
    }
    return fetchImpl(url, opts);
  }

  const elements = [];
  const bodyNode = { nodeType: 1 };
  const doc = {
    readyState: 'complete',
    body: bodyNode,
    documentElement: bodyNode,
    querySelectorAll() { return elements; },
    addEventListener() {},
  };
  const win = {
    location: {
      assign(url) { navs.push({ kind: 'assign', url }); },
      reload() { navs.push({ kind: 'reload' }); },
    },
    addEventListener(type, fn) {
      if (!winListeners.has(type)) winListeners.set(type, []);
      winListeners.get(type).push(fn);
    },
    dispatchEvent(ev) {
      winEvents.push(ev);
      for (const fn of winListeners.get(ev.type) || []) fn(ev);
      return !ev.defaultPrevented;
    },
  };
  const ctx = {
    window: win,
    document: doc,
    EventSource: FakeEventSource,
    CustomEvent: FakeCustomEvent,
    MutationObserver: FakeMutationObserver,
    fetch: wrappedFetch,
    setTimeout: setTimeoutFake,
    clearTimeout: clearTimeoutFake,
    Date: { now: () => now },
    console: { warn: (...a) => warns.push(a.join(' ')) },
    encodeURIComponent,
    BigInt,
    Math,
  };
  vm.runInNewContext(code, ctx);
  return {
    window: win,
    lanesLive: win.lanesLive,
    sources,
    timers,
    warns,
    subPosts,
    subs,
    navs,
    observers,
    winEvents,
    elements,
    flushMicrotasks,
    advance,
    runDue,
    now: () => now,
  };
}

async function runAll() {
  // 1. Initial network error retries with backoff and recovers via POST create + SSE ?sub=<handle>.
  {
    let calls = 0;
    const rendered = [];
    const env = makeEnv(async () => {
      calls++;
      if (calls === 1) throw new Error('offline');
      return mkRes('ok', { headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok1', 'lanes-rewatch': '1' } });
    });
    env.lanesLive.watch('/a', b => rendered.push(b));
    await env.flushMicrotasks();
    assert.strictEqual(calls, 1);
    assert.strictEqual(rendered.length, 0);
    assert.strictEqual(env.timers.size, 1, 'must schedule retry timer after initial network failure');
    await env.advance(500);
    assert.strictEqual(calls, 2);
    assert.deepStrictEqual(rendered, ['ok']);
    assert.strictEqual(env.subPosts.length, 1);
    assert.strictEqual(env.subPosts[0].op, 'create');
    assert.deepStrictEqual(env.subPosts[0].watches, [{ id: 0, token: 'tok1' }]);
    assert.strictEqual(env.sources.length, 1);
    assert.strictEqual(env.sources[0].url, '/_lanes/live?sub=sub_1');
  }

  // 2. 503/504 backoff is respected even if triggered again while inflight, and unwatch cancels timer.
  {
    let calls = 0;
    let resolveFirst;
    const env = makeEnv(() => {
      calls++;
      if (calls === 1) return new Promise(res => { resolveFirst = res; });
      return Promise.resolve(mkRes('ok', { headers: { 'lanes-version': '1:2:' } }));
    });
    env.lanesLive.watch('/b', () => {});
    await env.flushMicrotasks();
    env.lanesLive.watch('/b', () => {});
    resolveFirst(mkRes('busy', { status: 503 }));
    await env.flushMicrotasks();
    assert.strictEqual(calls, 1, '503 must not immediately re-fetch bypassing backoff');
    assert.strictEqual(env.timers.size, 1);
    env.lanesLive.unwatch('/b');
    assert.strictEqual(env.timers.size, 0, 'unwatch must cancel retry timer');
    await env.advance(10000);
    assert.strictEqual(calls, 1);
  }

  // 3. Consecutive lanes-rewatch: 1 backs off POST upsert instead of 0ms infinite storm, keeping SSE open.
  {
    let n = 0;
    const env = makeEnv(async () => {
      n++;
      return mkRes('v' + n, {
        headers: { 'lanes-version': `${n}:${n + 1}:`, 'lanes-live': 't' + n, 'lanes-rewatch': '1' }
      });
    });
    env.lanesLive.watch('/loop', () => {});
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.sources.length, 1);
    assert.strictEqual(env.subPosts.length, 1);
    assert.strictEqual(env.subPosts[0].op, 'create');
    // Force a second fetch returning lanes-rewatch: 1 (without reset by changed/resync) -> must back off 250ms
    env.lanesLive.watch('/loop', () => {});
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.subPosts.length, 1, 'second consecutive rewatch must back off (>0ms)');
    await env.advance(250);
    assert.strictEqual(env.subPosts.length, 2, 'backed-off rewatch must send POST upsert');
    assert.strictEqual(env.subPosts[1].op, 'upsert');
    assert.strictEqual(env.sources.length, 1, 'POST upsert must NOT tear down EventSource');
  }

  // 4. More than 64 routes caps POST create at 64 watches (no URL cap / no infinite denied loop).
  {
    const env = makeEnv(async url => mkRes('ok', {
      headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok_' + url.slice(1), 'lanes-rewatch': '1' }
    }));
    for (let i = 0; i < 70; i++) env.lanesLive.watch('/r' + i, () => {});
    await env.flushMicrotasks();
    await env.advance(500);
    assert.strictEqual(env.sources.length, 1);
    assert.ok(env.sources[0].url.startsWith('/_lanes/live?sub='));
    assert.ok(!env.sources[0].url.includes('tok_'), 'tokens must never appear in SSE URL');
    const created = env.subPosts.find(p => p.op === 'create');
    assert.ok(created);
    assert.strictEqual(created.watches.length, 64, 'POST subscription must cap watches at 64');
  }

  // 5. refused SSE event drops token and sends POST remove without tearing down EventSource.
  {
    const env = makeEnv(async url => mkRes('ok', {
      headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok_' + url.slice(1), 'lanes-rewatch': '1' }
    }));
    env.lanesLive.watch('/r0', () => {});
    env.lanesLive.watch('/r1', () => {});
    await env.flushMicrotasks();
    await env.advance(1000);
    assert.strictEqual(env.sources.length, 1);
    const s0 = env.sources[0];
    s0.emit('refused', '0');
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.sources.length, 1, 'refused must update subscription in place without reopening SSE');
    assert.strictEqual(s0.closed, false);
    const rem = env.subPosts.find(p => p.op === 'remove');
    assert.ok(rem, 'refused must send POST remove');
    assert.deepStrictEqual(rem.ids, [0]);
  }

  // 5b. share SSE event keeps the token and upserts the watch again after a backoff, without
  // removing it or reopening the SSE stream.
  {
    const env = makeEnv(async url => mkRes('ok', {
      headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok_' + url.slice(1), 'lanes-rewatch': '1' }
    }));
    env.lanesLive.watch('/r0', () => {});
    env.lanesLive.watch('/r1', () => {});
    await env.flushMicrotasks();
    await env.advance(1000);
    assert.strictEqual(env.sources.length, 1);
    const s0 = env.sources[0];
    s0.emit('share', '0');
    await env.flushMicrotasks();
    await env.advance(0);
    assert.ok(!env.subPosts.some(p => p.op === 'upsert'), 'share must wait before sending the watch again');
    await env.advance(1000);
    const up = env.subPosts.find(p => p.op === 'upsert');
    assert.ok(up, 'share must upsert the watch again after a backoff');
    assert.deepStrictEqual(up.watches.map(w => w.id), [0]);
    assert.ok(!env.subPosts.some(p => p.op === 'remove'), 'share must not remove the watch');
    assert.strictEqual(env.sources.length, 1, 'share must keep the SSE stream');
    assert.strictEqual(s0.closed, false);
    // A second share backs the route off further, though the upsert was taken; a change told for
    // it starts it over.
    const upserts = () => env.subPosts.filter(p => p.op === 'upsert').length;
    const before = upserts();
    s0.emit('share', '0');
    await env.flushMicrotasks();
    await env.advance(600);
    assert.strictEqual(upserts(), before, 'a second share must wait longer than the first');
    await env.advance(500);
    assert.strictEqual(upserts(), before + 1, 'a second share must upsert again after 1 s');
    s0.emit('changed', '0');
    await env.flushMicrotasks();
    s0.emit('share', '0');
    await env.flushMicrotasks();
    await env.advance(600);
    assert.ok(upserts() >= before + 2, 'a change told must start the backoff over');
  }

  // 5b'. A change queued before a share is told after it: it does not start the backoff over.
  {
    const env = makeEnv(async url => mkRes('ok', {
      headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok_' + url.slice(1), 'lanes-rewatch': '0' }
    }));
    env.lanesLive.watch('/r0', () => {});
    await env.flushMicrotasks();
    await env.advance(1000);
    const s0 = env.sources[0];
    const upserts = () => env.subPosts.filter(p => p.op === 'upsert').length;
    s0.emit('share', '0');
    await env.flushMicrotasks();
    await env.advance(1000);
    const n = upserts();
    s0.emit('share', '0');
    s0.emit('changed', '0');
    await env.flushMicrotasks();
    await env.advance(600);
    assert.strictEqual(upserts(), n, 'a change queued before a share must not start its backoff over');
    await env.advance(500);
    assert.strictEqual(upserts(), n + 1, 'the second share must upsert again after 1 s');
  }

  // 5c. A stream cut and its handle let go on the server: an upsert on it is answered 404, and the
  // client subscribes again with the tokens it holds, fetching nothing; a route that changed
  // meanwhile is told `changed` on the new stream and fetched once.
  {
    let fetches = [];
    const env = makeEnv(async url => {
      fetches.push(url);
      return mkRes('ok', { headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok_' + url.slice(1), 'lanes-rewatch': '1' } });
    });
    env.lanesLive.watch('/r0', () => {});
    env.lanesLive.watch('/r1', () => {});
    await env.flushMicrotasks();
    await env.advance(1000);
    assert.strictEqual(env.sources.length, 1);
    const s0 = env.sources[0];
    s0.emit('watching', '2');
    await env.flushMicrotasks();
    const before = fetches.length;
    // The server lets the stream's handle go (its socket closed); the client has yet to see it.
    const created = env.subPosts.find(p => p.op === 'create');
    assert.ok(created);
    env.subs.clear();
    s0.emit('share', '0');
    await env.flushMicrotasks();
    await env.advance(1000);
    const up = env.subPosts.filter(p => p.op === 'upsert');
    assert.strictEqual(up.length, 1, 'the share retry must upsert on the old handle');
    const creates = env.subPosts.filter(p => p.op === 'create');
    assert.strictEqual(creates.length, 2, 'a 404 on upsert must subscribe again');
    assert.deepStrictEqual(creates[1].watches.map(w => [w.id, w.token]).sort(),
      [[0, 'tok_r0'], [1, 'tok_r1']], 'the new subscription must carry the tokens held');
    assert.strictEqual(env.sources.length, 2, 'a new stream must be opened');
    const s1 = env.sources[1];
    assert.ok(s0.closed, 'the old stream must be closed');
    s1.emit('watching', '2');
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(fetches.length, before, 'subscribing again must fetch nothing when nothing changed');
    s1.emit('changed', '1');
    await env.flushMicrotasks();
    await env.advance(0);
    assert.deepStrictEqual(fetches.slice(before), ['/r1'], 'a route changed meanwhile must be fetched exactly once');
  }

  // 5d. A stream that errors subscribes again with the tokens it holds, fetching nothing.
  {
    let fetches = 0;
    const env = makeEnv(async url => {
      fetches++;
      return mkRes('ok', { headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok_' + url.slice(1), 'lanes-rewatch': '1' } });
    });
    env.lanesLive.watch('/r0', () => {});
    await env.flushMicrotasks();
    await env.advance(1000);
    const s0 = env.sources[0];
    s0.emit('watching', '1');
    await env.flushMicrotasks();
    const before = fetches;
    s0.triggerError(2);
    await env.flushMicrotasks();
    await env.advance(30000);
    assert.strictEqual(env.sources.length, 2, 'an errored stream must be opened again');
    env.sources[1].emit('watching', '1');
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(fetches, before, 'an errored stream must not fetch its routes again');
  }

  // 5e. A resync and a new stream start a route's share backoff over, as a change told for it does.
  {
    const env = makeEnv(async url => mkRes('ok', {
      headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok_' + url.slice(1), 'lanes-rewatch': '0' }
    }));
    env.lanesLive.watch('/r0', () => {});
    await env.flushMicrotasks();
    await env.advance(1000);
    const s0 = env.sources[0];
    const upserts = () => env.subPosts.filter(p => p.op === 'upsert').length;
    for (let i = 0; i < 3; i++) { s0.emit('share', '0'); await env.flushMicrotasks(); await env.advance(5000); }
    const n = upserts();
    s0.emit('resync', 'all');
    await env.flushMicrotasks();
    await env.advance(0);
    s0.emit('share', '0');
    await env.flushMicrotasks();
    await env.advance(600);
    assert.ok(upserts() > n, 'a resync must start the share backoff over');
    for (let i = 0; i < 3; i++) { s0.emit('share', '0'); await env.flushMicrotasks(); await env.advance(5000); }
    const m = upserts();
    s0.emit('watching', '1');
    await env.flushMicrotasks();
    s0.emit('share', '0');
    await env.flushMicrotasks();
    await env.advance(600);
    assert.ok(upserts() > m, 'a new stream must start the share backoff over');
  }

  // 6. Empty changed payload does NOT trigger route 0.
  {
    let calls = 0;
    const env = makeEnv(async () => {
      calls++;
      return mkRes('ok', { headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok0', 'lanes-rewatch': calls === 1 ? '1' : '0' } });
    });
    env.lanesLive.watch('/x', () => {});
    await env.flushMicrotasks();
    await env.advance(0);
    const before = calls;
    env.sources[0].emit('changed', '');
    await env.flushMicrotasks();
    assert.strictEqual(calls, before, 'empty changed payload must not refetch route 0');
  }

  // 7. onerror closes and schedules reconnect even when readyState is CONNECTING.
  {
    const env = makeEnv(async () => mkRes('ok', {
      headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok0', 'lanes-rewatch': '1' }
    }));
    env.lanesLive.watch('/e', () => {});
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.sources.length, 1);
    env.sources[0].triggerError(0); // CONNECTING
    assert.strictEqual(env.sources[0].closed, true, 'onerror must close EventSource even in CONNECTING');
    await env.advance(500);
    assert.strictEqual(env.sources.length, 2);
    assert.strictEqual(env.sources[1].url, '/_lanes/live?sub=sub_2');
  }

  // 8. Version monotonicity rejects older snapshots & show() handles case-insensitive Text/HTML.
  {
    const el1 = makeEl({ lanesLive: '/h' });
    const el2 = makeEl({ lanesLive: '/p' });
    let seq = 0;
    const env = makeEnv(async url => {
      seq++;
      if (url === '/h') {
        if (seq === 1) return mkRes('<b>new</b>', { headers: { 'content-type': 'Text/HTML; charset=utf-8', 'lanes-version': '5:10:' } });
        return mkRes('<b>old</b>', { headers: { 'content-type': 'text/html', 'lanes-version': '3:4:' } });
      }
      return mkRes('<b>plain</b>', { headers: { 'content-type': 'text/plain', 'lanes-version': '1:2:' } });
    });
    env.lanesLive.bind({ querySelectorAll: () => [el1, el2] });
    await env.flushMicrotasks();
    assert.strictEqual(el1.innerHTML, '<b>new</b>');
    assert.strictEqual(el2.textContent, '<b>plain</b>');
    env.lanesLive.watch('/h', (b) => { el1.innerHTML = b; });
    await env.flushMicrotasks();
    assert.strictEqual(el1.innerHTML, '<b>new</b>', 'older snapshot must be ignored');
  }

  // 9. SSR hydration: data-lanes-token + data-lanes-version sends POST create and opens SSE without GET fetch.
  {
    let fetches = 0;
    const el = makeEl({ lanesLive: '/ssr', lanesToken: 'ssr_tok', lanesVersion: '2:5:' });
    el.innerHTML = '<p>initial</p>';
    const env = makeEnv(async () => {
      fetches++;
      return mkRes('<p>updated</p>', {
        headers: { 'content-type': 'text/html', 'lanes-version': '2:6:', 'lanes-live': 'ssr_tok', 'lanes-rewatch': '0' }
      });
    });
    env.lanesLive.bind({ querySelectorAll: () => [el] });
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(fetches, 0, 'hydrated SSR live region must not perform redundant initial fetch');
    assert.strictEqual(env.sources.length, 1);
    assert.strictEqual(env.sources[0].url, '/_lanes/live?sub=sub_1');
    assert.strictEqual(env.subPosts.length, 1);
    assert.strictEqual(env.subPosts[0].watches[0].token, 'ssr_tok');
    env.sources[0].emit('watching', '1');
    await env.flushMicrotasks();
    assert.strictEqual(fetches, 0, 'initial watching event on hydrated route must not refetch');
    env.sources[0].emit('changed', '0');
    await env.flushMicrotasks();
    assert.strictEqual(fetches, 1, 'changed event must refetch hydrated route');
    assert.strictEqual(el.innerHTML, '<p>updated</p>');
  }

  // 10. Redirected responses drop watch without rendering; 401 and HX-Redirect stop live client & navigate.
  {
    const rendered = [];
    let call = 0;
    const env = makeEnv(async () => {
      call++;
      if (call === 1) return mkRes('ok', { headers: { 'lanes-version': '1:2:', 'lanes-live': 't1', 'lanes-rewatch': '1' } });
      if (call === 2) return Object.assign(mkRes('<html>login</html>', { status: 200 }), { redirected: true });
      return mkRes('', { status: 200, headers: { 'hx-redirect': '/login' } });
    });
    env.lanesLive.watch('/sec', b => rendered.push(b));
    await env.flushMicrotasks();
    await env.advance(0);
    assert.deepStrictEqual(rendered, ['ok']);
    assert.strictEqual(env.sources.length, 1);
    env.sources[0].emit('changed', '0');
    await env.flushMicrotasks();
    await env.advance(0);
    assert.deepStrictEqual(rendered, ['ok'], 'redirected response must not render');
    assert.strictEqual(env.sources[0].closed, true, 'redirected response must close SSE');
    assert.strictEqual(env.subPosts[env.subPosts.length - 1].op, 'close');
    env.lanesLive.watch('/sec', b => rendered.push(b));
    await env.flushMicrotasks();
    assert.deepStrictEqual(rendered, ['ok'], 'HX-Redirect must not render');
    assert.deepStrictEqual(env.navs, [{ kind: 'assign', url: '/login' }]);
  }

  // 10b. An HX-Redirect off this origin, or on the answer a redirect led to, is not navigated to.
  for (const [target, redirected] of [['javascript:alert(1)', false], ['https://evil.example/x', false],
      ['//evil.example/x', false], ['/\\evil.example/x', false], ['/login', true]]) {
    const env = makeEnv(async () =>
      Object.assign(mkRes('', { status: 200, headers: { 'hx-redirect': target } }), { redirected }));
    env.lanesLive.watch('/sec', () => {});
    await env.flushMicrotasks();
    await env.advance(0);
    assert.ok(!env.navs.some(n => n.kind === 'assign'), `must not navigate to ${target}`);
  }

  // 11. syncSoon(0) preempts a longer pending backoff timer.
  {
    const env = makeEnv(async () =>
      mkRes('ok', { headers: { 'lanes-version': '1:2:', 'lanes-live': 't1', 'lanes-rewatch': '1' } })
    );
    env.lanesLive.watch('/p1', () => {});
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.sources.length, 1);
    env.sources[0].triggerError();
    assert.strictEqual(env.timers.size, 1);
    env.lanesLive.watch('/p2', () => {}, { token: 't2', version: '1:3:' });
    await env.advance(10);
    assert.strictEqual(env.sources.length, 2, 'syncSoon(0) must preempt longer backoff timer');
  }

  // 12. DOM morph: keyed element tag change removes trailing stale siblings (no DOM leak).
  {
    class FakeNode {
      constructor(nodeType, nodeName, { id = '', text = '' } = {}) {
        this.nodeType = nodeType;
        this.nodeName = nodeName;
        this.tagName = nodeType === 1 ? nodeName : undefined;
        this.id = id;
        this.nodeValue = text;
        this.parentNode = null;
        this.childNodes = [];
        this.attributes = [];
      }
      get firstChild() { return this.childNodes[0] || null; }
      get nextSibling() {
        if (!this.parentNode) return null;
        const i = this.parentNode.childNodes.indexOf(this);
        return i >= 0 && i + 1 < this.parentNode.childNodes.length ? this.parentNode.childNodes[i + 1] : null;
      }
      getAttribute(n) { const a = this.attributes.find(x => x.name === n); return a ? a.value : null; }
      setAttribute(n, v) {
        const a = this.attributes.find(x => x.name === n);
        if (a) a.value = v; else this.attributes.push({ name: n, value: v });
        if (n === 'id') this.id = v;
      }
      removeAttribute(n) {
        this.attributes = this.attributes.filter(x => x.name !== n);
        if (n === 'id') this.id = '';
      }
      remove() {
        if (!this.parentNode) return;
        const idx = this.parentNode.childNodes.indexOf(this);
        if (idx >= 0) this.parentNode.childNodes.splice(idx, 1);
        this.parentNode = null;
      }
      insertBefore(node, ref) {
        if (node.parentNode) node.remove();
        node.parentNode = this;
        if (!ref) { this.childNodes.push(node); return node; }
        const idx = this.childNodes.indexOf(ref);
        if (idx < 0) this.childNodes.push(node);
        else this.childNodes.splice(idx, 0, node);
        return node;
      }
      replaceWith(next) {
        const parent = this.parentNode;
        if (!parent) return;
        if (next.parentNode) next.remove();
        const idx = parent.childNodes.indexOf(this);
        parent.childNodes[idx] = next;
        next.parentNode = parent;
        this.parentNode = null;
      }
      getElementById(id) {
        for (const c of this.childNodes) {
          if (c.nodeType === 1 && c.id === id) return c;
          const found = c.getElementById ? c.getElementById(id) : null;
          if (found) return found;
        }
        return null;
      }
    }
    const parseMini = html => {
      const root = new FakeNode(11, '#document-fragment');
      const re = /<(\w+)(?:\s+id="([^"]*)")?>([^<]*)<\/\1>/g;
      let m;
      while ((m = re.exec(html)) !== null) {
        const el = new FakeNode(1, m[1].toUpperCase(), { id: m[2] || '' });
        if (m[2]) el.setAttribute('id', m[2]);
        if (m[3]) el.insertBefore(new FakeNode(3, '#text', { text: m[3] }), null);
        root.insertBefore(el, null);
      }
      return root;
    };
    const doc = {
      readyState: 'complete',
      activeElement: null,
      querySelectorAll() { return []; },
      addEventListener() {},
      createElement(tag) {
        if (tag === 'template') {
          let content = new FakeNode(11, '#document-fragment');
          return {
            set innerHTML(h) { content = parseMini(h); },
            get content() { return content; },
          };
        }
        return new FakeNode(1, tag.toUpperCase());
      },
    };
    const win = {};
    vm.runInNewContext(code, {
      window: win,
      document: doc,
      Node: { ELEMENT_NODE: 1, TEXT_NODE: 3, COMMENT_NODE: 8 },
      EventSource: class {},
      fetch: async () => mkRes(''),
      setTimeout,
      clearTimeout,
      console,
      encodeURIComponent,
      BigInt,
      Math,
    });
    const host = new FakeNode(1, 'SECTION');
    for (const c of Array.from(parseMini('<div id="x">old</div><p>stale1</p><p>stale2</p>').childNodes)) {
      host.insertBefore(c, null);
    }
    win.lanesLive.morph(host, '<span id="x">new</span>');
    assert.strictEqual(host.childNodes.length, 1, 'trailing siblings must not leak on keyed tag change');
    assert.strictEqual(host.childNodes[0].tagName, 'SPAN');
    assert.strictEqual(host.childNodes[0].id, 'x');
    assert.strictEqual(host.childNodes[0].childNodes[0].nodeValue, 'new');

    const host2 = new FakeNode(1, 'SECTION');
    for (const c of Array.from(parseMini('<p>lead</p><div id="x">old</div><p>tail</p>').childNodes)) {
      host2.insertBefore(c, null);
    }
    win.lanesLive.morph(host2, '<span id="x">moved</span>');
    assert.strictEqual(host2.childNodes.length, 1, 'moved keyed tag change must remove all stale siblings');
    assert.strictEqual(host2.childNodes[0].tagName, 'SPAN');
    assert.strictEqual(host2.childNodes[0].id, 'x');

    // 12b. A region (`Lanes.Live`) refreshes from the page it is on: the page is fetched again and
    // the children of the element of the region's id in it are morphed in; the rest of the page is
    // not. A page without the region is loaded in full. The script loaded twice runs once, and
    // binding again watches nothing again.
    const parseTree = html => {
      const root = new FakeNode(11, '#document-fragment');
      const stack = [root];
      const re = /<(\/?)(\w+)(?:\s+id="([^"]*)")?[^>]*>|([^<]+)/g;
      let m;
      while ((m = re.exec(html)) !== null) {
        const top = stack[stack.length - 1];
        if (m[4] !== undefined) { top.insertBefore(new FakeNode(3, '#text', { text: m[4] }), null); continue; }
        if (m[1]) { if (stack.length > 1) stack.pop(); continue; }
        const el = new FakeNode(1, m[2].toUpperCase());
        if (m[3]) el.setAttribute('id', m[3]);
        top.insertBefore(el, null);
        stack.push(el);
      }
      return root;
    };
    const page = items => '<html><head><title>t</title></head><body><h1>head</h1>' +
      '<ul id="lines">' + items.map(([id, t]) => `<li id="${id}">${t}</li>`).join('') + '</ul></body></html>';
    let pages = [page([['l1', 'a'], ['l2', 'b']]), '<html><body><p>signed out</p></body></html>'];
    const fetched = [];
    const reloads = [];
    const ctx2 = {
      window: { location: { reload() { reloads.push(1); } } },
      document: {
        readyState: 'complete',
        activeElement: null,
        querySelectorAll() { return []; },
        addEventListener() {},
        createElement(tag) {
          let content = new FakeNode(11, '#document-fragment');
          return { set innerHTML(h) { content = parseTree(h); }, get content() { return content; } };
        },
      },
      Node: { ELEMENT_NODE: 1, TEXT_NODE: 3, COMMENT_NODE: 8 },
      EventSource: class { addEventListener() {} close() {} },
      fetch: async (url, opts = {}) => {
        if (url === '/_lanes/live') return mkRes('{}', { status: 400 });
        fetched.push(url);
        return mkRes(pages.shift(), { headers: { 'content-type': 'text/html' } });
      },
      setTimeout: () => 0,
      clearTimeout: () => {},
      Date,
      console,
      encodeURIComponent,
      BigInt,
      Math,
    };
    vm.runInNewContext(code, ctx2);
    const first = ctx2.window.lanesLive;
    vm.runInNewContext(code, ctx2);
    assert.strictEqual(ctx2.window.lanesLive, first, 'the script loaded twice must run once');
    const region = parseTree('<ul id="lines"><li id="l1">a</li></ul>').childNodes[0];
    region.dataset = { lanesLive: '/?page=2' };
    const flush = async () => { for (let i = 0; i < 30; i++) await Promise.resolve(); };
    first.bind({ querySelectorAll: () => [region] });
    first.bind({ querySelectorAll: () => [region] });
    await flush();
    assert.deepStrictEqual(fetched, ['/?page=2'], 'a region fetches its own page, query string kept, once though bound twice');
    assert.strictEqual(region.childNodes.length, 2, 'the region takes the children of its id in the page');
    assert.strictEqual(region.childNodes[1].id, 'l2');
    assert.ok(!region.getElementById('lines') && region.childNodes.every(c => c.tagName === 'LI'),
      'no other part of the page is swapped into the region');
    const again = parseTree('<ul id="lines"><li id="l9">kept</li></ul>').childNodes[0];
    again.dataset = { lanesLive: '/?page=2' };
    first.bind({ querySelectorAll: () => [again] });
    await flush();
    assert.strictEqual(fetched.length, 2);
    assert.strictEqual(again.childNodes[0].id, 'l9', 'a page without the region is not morphed in');
    assert.strictEqual(reloads.length, 1, 'a page without the region is loaded in full');

    // Two regions of one page share its route: both hydrated, neither fetches, and one refetch of
    // the page morphs each from its own id. An element with no id takes the response whole and
    // never reloads the page.
    const ctx3Fetched = [];
    const reloads3 = [];
    const two = '<html><body><p id="a"><b>a2</b></p><p id="b"><i>b2</i></p></body></html>';
    let fetchImpl3 = async url => { ctx3Fetched.push(url); return mkRes(two, { headers: { 'content-type': 'text/html', 'lanes-version': '2:9:' } }); };
    const ctx3 = Object.assign({}, ctx2, {
      window: { location: { reload() { reloads3.push(1); } } },
      fetch: async (url, opts = {}) => url === '/_lanes/live' ? mkRes('{}', { status: 400 }) : fetchImpl3(url),
    });
    vm.runInNewContext(code, ctx3);
    const live3 = ctx3.window.lanesLive;
    const regA = parseTree('<p id="a"><b>a1</b></p>').childNodes[0];
    const regB = parseTree('<p id="b"><i>b1</i></p>').childNodes[0];
    regA.dataset = { lanesLive: '/', lanesToken: 't', lanesVersion: '1:2:' };
    regB.dataset = { lanesLive: '/', lanesToken: 't', lanesVersion: '1:2:' };
    live3.bind({ querySelectorAll: () => [regA, regB] });
    await flush();
    assert.deepStrictEqual(ctx3Fetched, [], 'regions hydrated from the page they are on fetch nothing');
    live3.watch('/', () => {}, {});
    await flush();
    assert.deepStrictEqual(ctx3Fetched, ['/']);
    assert.strictEqual(regA.childNodes[0].tagName, 'B', 'the first region is morphed from its id');
    assert.strictEqual(regA.childNodes[0].childNodes[0].nodeValue, 'a2');
    assert.strictEqual(regB.childNodes[0].childNodes[0].nodeValue, 'b2', 'the second region too');
    const bare = parseTree('<div></div>').childNodes[0];
    bare.dataset = { lanesLive: '/frag' };
    fetchImpl3 = async url => { ctx3Fetched.push(url); return mkRes('<span>x</span>', { headers: { 'content-type': 'text/html' } }); };
    live3.bind({ querySelectorAll: () => [bare] });
    await flush();
    assert.strictEqual(bare.childNodes[0].tagName, 'SPAN', 'an element with no id takes the response whole');
    assert.strictEqual(reloads3.length, 0, 'an element with no id never reloads the page');
  }

  // 13. In-place watch mutations: upsert and remove reuse single EventSource; removing last sends close.
  {
    const env = makeEnv(async url => mkRes('ok:' + url, {
      headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok_' + url.slice(1), 'lanes-rewatch': '1' }
    }));
    env.lanesLive.watch('/a', () => {}, { token: 'tok_a', version: '1:2:' });
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.sources.length, 1);
    const sse = env.sources[0];
    assert.strictEqual(env.subPosts.length, 1);
    assert.strictEqual(env.subPosts[0].op, 'create');

    // Add second watch -> POST upsert on same handle, same EventSource
    env.lanesLive.watch('/b', () => {}, { token: 'tok_b', version: '1:2:' });
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.sources.length, 1, 'adding a watch must not tear down EventSource');
    assert.strictEqual(sse.closed, false);
    assert.strictEqual(env.subPosts.length, 2);
    assert.strictEqual(env.subPosts[1].op, 'upsert');
    assert.strictEqual(env.subPosts[1].handle, 'sub_1');
    assert.deepStrictEqual(env.subPosts[1].watches, [{ id: 1, token: 'tok_b' }]);

    // Remove first watch -> POST remove on same handle, same EventSource
    env.lanesLive.unwatch('/a');
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.sources.length, 1, 'removing one of two watches must not tear down EventSource');
    assert.strictEqual(sse.closed, false);
    assert.strictEqual(env.subPosts.length, 3);
    assert.strictEqual(env.subPosts[2].op, 'remove');
    assert.deepStrictEqual(env.subPosts[2].ids, [0]);

    // Remove last watch -> POST close and closes EventSource
    env.lanesLive.unwatch('/b');
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(sse.closed, true, 'removing last watch must close EventSource');
    assert.strictEqual(env.subPosts.length, 4);
    assert.strictEqual(env.subPosts[3].op, 'close');
    assert.strictEqual(env.subPosts[3].handle, 'sub_1');
  }

  // 14. MutationObserver DOM cleanup automatically unwatches removed bound elements.
  {
    const el1 = makeEl({ lanesLive: '/m1', lanesToken: 'tm1', lanesVersion: '1:2:' });
    const el2 = makeEl({ lanesLive: '/m2', lanesToken: 'tm2', lanesVersion: '1:2:' });
    const env = makeEnv(async () => mkRes('ok'));
    env.lanesLive.bind({ querySelectorAll: () => [el1, el2] });
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.observers.length, 1, 'bind must attach MutationObserver');
    assert.strictEqual(env.sources.length, 1);

    // Simulate DOM removal of el1 inside a removed wrapper container.
    const wrapper = { contains: n => n === el1 };
    el1.isConnected = false;
    env.observers[0].notifyRemoved([wrapper]);
    await env.flushMicrotasks();
    await env.advance(0);
    const rem = env.subPosts.find(p => p.op === 'remove');
    assert.ok(rem, 'removing watched element from DOM must send POST remove');
    assert.deepStrictEqual(rem.ids, [0]);
    assert.strictEqual(env.sources[0].closed, false);

    // Remove second element -> closes subscription & SSE
    el2.isConnected = false;
    env.observers[0].notifyRemoved([el2]);
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.sources[0].closed, true);
    assert.strictEqual(env.subPosts[env.subPosts.length - 1].op, 'close');
  }

  // 15. Session expiry/revocation stops reconnect loops, dispatches lanes:expired, and reloads cleanly.
  {
    const env = makeEnv(async () => mkRes('ok', { headers: { 'lanes-version': '1:2:', 'lanes-live': 't1' } }));
    env.lanesLive.watch('/s', () => {}, { token: 't1', version: '1:2:' });
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.sources.length, 1);
    env.sources[0].emit('expired', 'session revoked');
    await env.flushMicrotasks();
    assert.strictEqual(env.sources[0].closed, true, 'expired event must close SSE');
    assert.strictEqual(env.timers.size, 0, 'expired event must not schedule reconnect');
    assert.strictEqual(env.winEvents.length, 1);
    assert.strictEqual(env.winEvents[0].type, 'lanes:expired');
    assert.deepStrictEqual(env.navs, [{ kind: 'reload' }]);
    await env.advance(60000);
    assert.strictEqual(env.sources.length, 1, 'no reconnects after expired');

    // 401 on POST /_lanes/live with cancelable lanes:expired listener prevents reload
    const env2 = makeEnv(
      async () => mkRes('ok'),
      { subImpl: async () => mkRes(JSON.stringify({ ok: false, code: 'expired', error: 'revoked' }), { status: 401 }) }
    );
    env2.window.addEventListener('lanes:expired', ev => ev.preventDefault());
    env2.lanesLive.watch('/s2', () => {}, { token: 't2', version: '1:2:' });
    await env2.flushMicrotasks();
    await env2.advance(0);
    assert.strictEqual(env2.winEvents.length, 1);
    assert.strictEqual(env2.winEvents[0].type, 'lanes:expired');
    assert.strictEqual(env2.navs.length, 0, 'preventDefault on lanes:expired must suppress reload');
    assert.strictEqual(env2.timers.size, 0, '401 must not schedule reconnect loop');
    assert.strictEqual(env2.sources.length, 0);
  }

  // 16. HTMX composition: lanes:changed custom event dispatched; skips double-fetch for HTMX / event-only / prevented.
  {
    const fetched = [];
    const plainEl = makeEl({ lanesLive: '/plain', lanesToken: 'tp', lanesVersion: '1:2:' });
    const htmxEl = makeEl(
      { lanesLive: '/htmx', lanesToken: 'th', lanesVersion: '1:2:' },
      { 'hx-get': '/htmx', 'hx-trigger': 'load, lanes:changed' }
    );
    const eventOnlyEl = makeEl(
      { lanesLive: '/ev', lanesToken: 'te', lanesVersion: '1:2:', lanesEventOnly: '' },
      { 'data-lanes-event-only': '' }
    );
    const preventedEl = makeEl({ lanesLive: '/prev', lanesToken: 'tpr', lanesVersion: '1:2:' });
    preventedEl.addEventListener('lanes:changed', ev => ev.preventDefault());

    const env = makeEnv(async url => {
      fetched.push(url);
      return mkRes('<p>fresh:' + url + '</p>', {
        headers: { 'content-type': 'text/html', 'lanes-version': '1:3:', 'lanes-live': 't_next', 'lanes-rewatch': '0' }
      });
    });
    env.lanesLive.bind({ querySelectorAll: () => [plainEl, htmxEl, eventOnlyEl, preventedEl] });
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.sources.length, 1);
    assert.deepStrictEqual(fetched, []);

    // Trigger changed for all 4 routes (ids 0, 1, 2, 3)
    env.sources[0].emit('changed', '0 1 2 3');
    await env.flushMicrotasks();

    // Every element received a bubbling lanes:changed CustomEvent with detail { path, id }.
    for (const [idx, [el, path]] of [
      [plainEl, '/plain'], [htmxEl, '/htmx'], [eventOnlyEl, '/ev'], [preventedEl, '/prev']
    ].entries()) {
      const ev = el.dispatched.find(e => e.type === 'lanes:changed');
      assert.ok(ev, `${path} must receive lanes:changed event`);
      assert.strictEqual(ev.bubbles, true);
      assert.strictEqual(ev.detail.path, path);
      assert.strictEqual(ev.detail.id, idx);
    }
    // Only the plain element refetched via live.js; HTMX, event-only, and prevented skipped double-fetch.
    assert.deepStrictEqual(fetched, ['/plain'], 'HTMX / event-only / preventDefault must not double-fetch');
    assert.strictEqual(plainEl.innerHTML, '<p>fresh:/plain</p>');
    assert.ok(plainEl.dispatched.some(e => e.type === 'lanes:updated'), 'plain element emits lanes:updated after morph');
  }

  // 17. Elements of one route decide for themselves: one whose lanes:changed is canceled does not
  // keep the route from being fetched for another, and is not rendered itself.
  {
    const fetched = [];
    const shown = makeEl({ lanesLive: '/page', lanesToken: 'tp', lanesVersion: '1:2:' });
    const byHtmx = makeEl({ lanesLive: '/page', lanesToken: 'tp', lanesVersion: '1:2:' });
    byHtmx.addEventListener('lanes:changed', ev => ev.preventDefault());
    const env = makeEnv(async url => {
      fetched.push(url);
      return mkRes('<p>fresh</p>', {
        headers: { 'content-type': 'text/html', 'lanes-version': '1:3:', 'lanes-live': 'tp', 'lanes-rewatch': '0' }
      });
    });
    env.lanesLive.bind({ querySelectorAll: () => [shown, byHtmx] });
    await env.flushMicrotasks();
    await env.advance(0);
    assert.deepStrictEqual(fetched, [], 'two hydrated elements of one route fetch nothing');
    env.sources[0].emit('changed', '0');
    await env.flushMicrotasks();
    assert.deepStrictEqual(fetched, ['/page'], 'a canceled event on one element does not stop the other');
    assert.strictEqual(shown.innerHTML, '<p>fresh</p>');
    assert.strictEqual(byHtmx.innerHTML, '', 'the element left to HTMX is not rendered');
  }

  // 18. A route whose watch was refused takes the token of an element bound to it later, and
  // watches again under it.
  {
    const env = makeEnv(async () => mkRes('<p>x</p>', { headers: { 'content-type': 'text/html' } }), {
      subImpl: async (payload, dflt) => {
        if (payload.op === 'create' && (payload.watches || []).some(w => w.token === 'old')) {
          return mkRes(JSON.stringify({ ok: true, op: 'subscribed', handle: 'sub_r', count: 0, refused: [0] }));
        }
        return dflt(payload);
      },
    });
    const first = makeEl({ lanesLive: '/r', lanesToken: 'old', lanesVersion: '1:2:' });
    env.lanesLive.bind({ querySelectorAll: () => [first] });
    await env.flushMicrotasks();
    await env.advance(0);
    const later = makeEl({ lanesLive: '/r', lanesToken: 'new', lanesVersion: '1:3:' });
    env.lanesLive.bind({ querySelectorAll: () => [later] });
    await env.flushMicrotasks();
    await env.advance(0);
    await env.advance(1000);
    const sent = env.subPosts.flatMap(p => (p.watches || []).map(w => w.token));
    assert.ok(sent.includes('new'), `the later element's token is watched: ${JSON.stringify(env.subPosts)}`);
  }

  console.log('ALL_OK');
}

runAll().catch(e => { console.error(e); process.exit(1); });
"""


class LiveJs(unittest.TestCase):
    def test_client_rules_and_regressions(self):
        node = shutil.which("node")
        if not node:
            self.skipTest("node is not installed")
        res = subprocess.run(
            [node, "-e", HARNESS, LIVE_JS],
            capture_output=True,
            text=True,
            timeout=15,
        )
        self.assertEqual(res.returncode, 0, f"node failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")
        self.assertIn("ALL_OK", res.stdout)


if __name__ == "__main__":
    unittest.main()
