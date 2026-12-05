"""Tests of `Lanes/Web/IO/live.js` in Node, offline: `python3 -m unittest discover -s scripts -p 'test_*.py'`."""
import json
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

function makeEnv(fetchImpl) {
  let now = 0;
  let nextId = 1;
  const timers = new Map();
  const sources = [];
  const warns = [];

  function setTimeoutFake(fn, ms) {
    const id = nextId++;
    timers.set(id, { at: now + Math.max(0, ms || 0), fn, delay: ms || 0 });
    return id;
  }
  function clearTimeoutFake(id) {
    timers.delete(id);
  }
  async function flushMicrotasks() {
    for (let i = 0; i < 20; i++) await Promise.resolve();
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

  const elements = [];
  const doc = {
    readyState: 'complete',
    querySelectorAll() { return elements; },
    addEventListener() {},
  };
  const win = {};
  const ctx = {
    window: win,
    document: doc,
    EventSource: FakeEventSource,
    fetch: fetchImpl,
    setTimeout: setTimeoutFake,
    clearTimeout: clearTimeoutFake,
    console: { warn: (...a) => warns.push(a.join(' ')) },
    encodeURIComponent,
    BigInt,
    Math,
  };
  vm.runInNewContext(code, ctx);
  return {
    lanesLive: win.lanesLive,
    sources,
    timers,
    warns,
    elements,
    flushMicrotasks,
    advance,
    runDue,
    now: () => now,
  };
}

function mkRes(body, { status = 200, headers = {} } = {}) {
  const lower = {};
  for (const [k, v] of Object.entries(headers)) lower[k.toLowerCase()] = v;
  return {
    status,
    headers: { get: k => lower[k.toLowerCase()] ?? null },
    text: async () => body,
  };
}

async function runAll() {
  // 1. Initial network error retries with backoff and recovers.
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
    assert.strictEqual(env.sources.length, 1);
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
    // Trigger second fetch while first is inflight -> sets r.again = true
    env.lanesLive.watch('/b', () => {});
    resolveFirst(mkRes('busy', { status: 503 }));
    await env.flushMicrotasks();
    assert.strictEqual(calls, 1, '503 must not immediately re-fetch bypassing backoff');
    assert.strictEqual(env.timers.size, 1);
    // Unwatch cancels pending retry timer
    env.lanesLive.unwatch('/b');
    assert.strictEqual(env.timers.size, 0, 'unwatch must cancel retry timer');
    await env.advance(10000);
    assert.strictEqual(calls, 1);
  }

  // 3. Consecutive lanes-rewatch: 1 backs off instead of 0ms infinite storm.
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
    // First rewatch is immediate (0ms)
    await env.advance(0);
    assert.strictEqual(env.sources.length, 1);
    // Emit watching -> refetches -> returns lanes-rewatch: 1 -> must NOT reopen at 0ms
    env.sources[0].emit('watching', '1');
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.sources.length, 1, 'second consecutive rewatch must back off (>0ms)');
    await env.advance(250);
    assert.strictEqual(env.sources.length, 2);
  }

  // 4. More than 16 routes caps EventSource URL at 16 tokens (no infinite denied loop).
  {
    const env = makeEnv(async url => mkRes('ok', {
      headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok_' + url.slice(1), 'lanes-rewatch': '1' }
    }));
    for (let i = 0; i < 20; i++) env.lanesLive.watch('/r' + i, () => {});
    await env.flushMicrotasks();
    await env.advance(500);
    assert.ok(env.sources.length >= 1);
    const lastUrl = env.sources[env.sources.length - 1].url;
    const count = (lastUrl.match(/[?&]w=/g) || []).length;
    assert.strictEqual(count, 16, 'EventSource must cap tokens at 16');
  }

  // 5. refused event drops token and reopens EventSource without it.
  {
    const env = makeEnv(async url => mkRes('ok', {
      headers: { 'lanes-version': '1:2:', 'lanes-live': 'tok_' + url.slice(1), 'lanes-rewatch': '1' }
    }));
    env.lanesLive.watch('/r0', () => {});
    env.lanesLive.watch('/r1', () => {});
    await env.flushMicrotasks();
    await env.advance(1000);
    const s0 = env.sources[env.sources.length - 1];
    assert.ok(s0.url.includes('tok_r0') && s0.url.includes('tok_r1'));
    s0.emit('refused', '0');
    await env.flushMicrotasks();
    await env.advance(0);
    const s1 = env.sources[env.sources.length - 1];
    assert.notStrictEqual(s1, s0, 'refused must reopen stream without refused token');
    assert.ok(!s1.url.includes('tok_r0') && s1.url.includes('tok_r1'));
  }

  // 6. Empty changed payload does NOT trigger held[0].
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
  }

  // 8. Version monotonicity rejects older snapshots & show() handles case-insensitive Text/HTML.
  {
    const el1 = { dataset: { lanesLive: '/h' }, innerHTML: '', textContent: '' };
    const el2 = { dataset: { lanesLive: '/p' }, innerHTML: '', textContent: '' };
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
    // Second fetch returns older version 3:4: -> must be ignored
    env.lanesLive.watch('/h', (b, r) => { el1.innerHTML = b; });
    await env.flushMicrotasks();
    assert.strictEqual(el1.innerHTML, '<b>new</b>', 'older snapshot must be ignored');
  }

  // 9. SSR hydration: data-lanes-token + data-lanes-version opens SSE without an initial fetch.
  {
    let fetches = 0;
    const el = {
      dataset: { lanesLive: '/ssr', lanesToken: 'ssr_tok', lanesVersion: '2:5:' },
      innerHTML: '<p>initial</p>',
      textContent: '',
    };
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
    assert.ok(env.sources[0].url.includes('w=ssr_tok'));
    env.sources[0].emit('watching', '1');
    await env.flushMicrotasks();
    assert.strictEqual(fetches, 0, 'initial watching event on hydrated route must not refetch');
    env.sources[0].emit('changed', '0');
    await env.flushMicrotasks();
    assert.strictEqual(fetches, 1, 'changed event must refetch hydrated route');
    assert.strictEqual(el.innerHTML, '<p>updated</p>');
  }

  // 10. Non-2xx, redirected, and HX-Redirect responses must not render and must drop the watch.
  {
    const rendered = [];
    let call = 0;
    const env = makeEnv(async () => {
      call++;
      if (call === 1) return mkRes('ok', { headers: { 'lanes-version': '1:2:', 'lanes-live': 't1', 'lanes-rewatch': '1' } });
      if (call === 2) return Object.assign(mkRes('<html>login</html>', { status: 200 }), { redirected: true });
      if (call === 3) return mkRes('unauth', { status: 401 });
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
    env.lanesLive.watch('/sec', b => rendered.push(b));
    await env.flushMicrotasks();
    env.lanesLive.watch('/sec', b => rendered.push(b));
    await env.flushMicrotasks();
    assert.deepStrictEqual(rendered, ['ok'], '401 and HX-Redirect must not render');
  }

  // 11. reopenSoon(0) preempts a longer pending backoff timer.
  {
    const env = makeEnv(async () =>
      mkRes('ok', { headers: { 'lanes-version': '1:2:', 'lanes-live': 't1', 'lanes-rewatch': '1' } })
    );
    env.lanesLive.watch('/p1', () => {});
    await env.flushMicrotasks();
    await env.advance(0);
    assert.strictEqual(env.sources.length, 1);
    // Simulate SSE error scheduling a 500ms backoff reopen.
    env.sources[0].triggerError();
    assert.strictEqual(env.timers.size, 1);
    // Hydrated watch triggers reopenSoon(0), which must preempt the 500ms timer.
    env.lanesLive.watch('/p2', () => {}, { token: 't2', version: '1:3:' });
    await env.advance(10);
    assert.strictEqual(env.sources.length, 2, 'reopenSoon(0) must preempt longer backoff timer');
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

    // Also test reordered keyed tag change with trailing siblings.
    const host2 = new FakeNode(1, 'SECTION');
    for (const c of Array.from(parseMini('<p>lead</p><div id="x">old</div><p>tail</p>').childNodes)) {
      host2.insertBefore(c, null);
    }
    win.lanesLive.morph(host2, '<span id="x">moved</span>');
    assert.strictEqual(host2.childNodes.length, 1, 'moved keyed tag change must remove all stale siblings');
    assert.strictEqual(host2.childNodes[0].tagName, 'SPAN');
    assert.strictEqual(host2.childNodes[0].id, 'x');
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
