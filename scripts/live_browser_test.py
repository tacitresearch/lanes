#!/usr/bin/env python3
"""Real headless Chromium test for `Lanes/Web/IO/live.js` against `examples/chat`.

Verifies end-to-end in a real browser against a live Lanes HTTP server:
1. Initial SSR page loads `/_lanes/live.js` with zero console/page errors and opens a real SSE
   `EventSource` to `/_lanes/live`.
2. External `POST /say` pushes a real SSE `changed` event and morphs `#lines` in place without
   reloading the page, preserving focus and typed text in `<input id="line">`.
3. Subsequent `POST /say` updates `#lines` monotonically in order.
4. Restarting the server on the same port triggers real browser `EventSource` reconnect + resync
   and updates `#lines` without reloading the page.
5. The page's form, by htmx: a refused line is swapped in with its error beside the field, and a
   line said is answered with an empty form while the live region shows it.
6. On SQLite, a page open while the server restarts takes the restarted server's first answer.
7. On the library's fixture (`lanesLiveFixture`), an element on a fragment route takes the
   fragment whole without a reload.

Usage:
    python3 scripts/live_browser_test.py [path/to/chat-binary]
"""
import os
import re
import shutil
import signal
import socket
import subprocess
import tempfile
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

from playwright.sync_api import sync_playwright

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_BIN = os.path.join(ROOT, "examples", "chat", ".lake", "build", "bin", "chat")
FIXTURE_BIN = os.path.join(ROOT, ".lake", "build", "bin", "lanesLiveFixture")
LIVE_KEY = "lanes-browser-test-live-key-0123456789"


def pick_free_port():
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def start_chat(binary, port=0, store=("--memory",), extra_env=None):
    if port == 0:
        port = pick_free_port()
    env = dict(os.environ, LANES_LIVE_KEY=LIVE_KEY, **(extra_env or {}))
    proc = subprocess.Popen(
        [binary, *store, str(port)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env,
        cwd=tempfile.mkdtemp(),  # no `.env` but the test's
    )
    deadline = time.monotonic() + 15.0
    line = ""
    while time.monotonic() < deadline:
        if proc.poll() is not None:
            err = proc.stderr.read() if proc.stderr else ""
            raise RuntimeError(f"chat exited early ({proc.returncode}): {err}")
        line = proc.stdout.readline()
        if line:
            m = re.search(r"http://127\.0\.0\.1:(\d+)", line)
            if m:
                return proc, int(m.group(1))
    stop_chat(proc)
    raise RuntimeError(f"chat did not announce listening port; last line: {line!r}")


def stop_chat(proc):
    if proc is None or proc.poll() is not None:
        return
    proc.send_signal(signal.SIGTERM)
    try:
        proc.wait(timeout=10)
    except subprocess.TimeoutExpired:
        proc.kill()
        proc.wait(timeout=5)


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def post_say(port, text):
    """Say `text` as the page's form does without htmx: answered `303` to `/`, not followed."""
    req = urllib.request.Request(
        f"http://127.0.0.1:{port}/say",
        data=urllib.parse.urlencode({"line": text}).encode("utf-8"),
        headers={
            "Content-Type": "application/x-www-form-urlencoded",
            "Origin": f"http://127.0.0.1:{port}",
        },
        method="POST",
    )
    try:
        resp = urllib.request.build_opener(_NoRedirect).open(req, timeout=5)
        status, location = resp.status, resp.headers.get("Location")
        resp.close()
    except urllib.error.HTTPError as e:
        status, location = e.code, e.headers.get("Location")
    if status != 303 or location != "/":
        raise AssertionError(f"POST /say returned {status} to {location!r}, not 303 to '/'")


def launch_browser(p):
    explicit = os.environ.get("LANES_BROWSER")
    if explicit:
        return p.chromium.launch(headless=True, executable_path=explicit)
    try:
        return p.chromium.launch(headless=True)
    except Exception:
        for candidate in ("google-chrome", "chromium", "chromium-browser"):
            found = shutil.which(candidate)
            if found:
                return p.chromium.launch(headless=True, executable_path=found)
        raise


def main():
    binary = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_BIN
    if not os.path.isfile(binary):
        sys.exit(f"chat binary not found at {binary}; build examples/chat first")

    proc = None
    try:
        proc, port = start_chat(binary, port=0)
        url = f"http://127.0.0.1:{port}/"
        console_errors = []
        page_errors = []
        live_js_status = None
        live_js_set_cookie = None
        page_rewatch_headers = []

        with sync_playwright() as p:
            browser = launch_browser(p)
            try:
                page = browser.new_page()
                page.route("**/favicon.ico", lambda route: route.fulfill(status=204))
                page.on("pageerror", lambda err: page_errors.append(str(err)))
                page.on(
                    "console",
                    lambda msg: console_errors.append(msg.text)
                    if msg.type == "error"
                    else None,
                )

                def on_response(resp):
                    nonlocal live_js_status, live_js_set_cookie
                    if resp.url.endswith("/_lanes/live.js"):
                        live_js_status = resp.status
                        live_js_set_cookie = resp.headers.get("set-cookie")
                    elif resp.url == url and resp.request.resource_type == "fetch":
                        # live.js fetches the page again: its region refreshes from the page it is on.
                        page_rewatch_headers.append(resp.headers.get("lanes-rewatch"))

                page.on("response", on_response)

                # 1. Load SSR page and wait for real EventSource stream connection.
                with page.expect_response(
                    lambda r: "/_lanes/live?" in r.url and r.status == 200,
                    timeout=10000,
                ):
                    page.goto(url, wait_until="domcontentloaded")

                assert live_js_status == 200, f"expected /_lanes/live.js 200, got {live_js_status}"
                assert live_js_set_cookie is None, f"static /_lanes/live.js emitted Set-Cookie: {live_js_set_cookie!r}"
                assert page.evaluate("() => typeof window.lanesLive === 'object'"), "window.lanesLive missing"
                page.evaluate("() => { window.__lanesMarker = 'no-reload'; }")

                # Focus input and type a draft to verify DOM morph preserves focus and value.
                page.focus("#line")
                page.fill("#line", "draft-in-progress")

                # 2. External POST /say updates #lines live via SSE without reload or rewatch.
                post_say(port, "hello-from-browser-test-1")
                page.wait_for_function(
                    "() => Array.from(document.querySelectorAll('#lines li')).map(e => e.textContent)"
                    ".includes('hello-from-browser-test-1')",
                    timeout=10000,
                )
                assert page.evaluate("() => window.__lanesMarker") == "no-reload", "page reloaded unexpectedly"
                assert page.evaluate("() => document.activeElement && document.activeElement.id") == "line", \
                    "input lost focus during live morph"
                assert page.input_value("#line") == "draft-in-progress", "input value lost during live morph"
                assert page_rewatch_headers and page_rewatch_headers[0] == "0", \
                    f"expected lanes-rewatch: 0 on first SSR-hydrated refresh of the page, got {page_rewatch_headers!r}"

                # 3. Second POST /say renders monotonically in order, preserving existing keyed DOM node identity.
                page.evaluate("() => { window.__firstLi = document.querySelector('#lines li'); }")
                post_say(port, "hello-from-browser-test-2")
                page.wait_for_function(
                    "() => {"
                    "  const xs = Array.from(document.querySelectorAll('#lines li')).map(e => e.textContent);"
                    "  return xs.length === 2 && xs[0] === 'hello-from-browser-test-1' && xs[1] === 'hello-from-browser-test-2';"
                    "}",
                    timeout=10000,
                )
                assert page.evaluate("() => document.querySelector('#lines li') === window.__firstLi"), \
                    "existing keyed <li> node was detached/replaced during live morph"
                assert page.evaluate("() => window.__lanesMarker") == "no-reload"

                # 4. Direct live.js DOM morpher checks: keyed prepend, <select> value after option add,
                # focused <textarea> preservation, and non-OK fetchRoute guard.
                morph_ok = page.evaluate("""() => {
                  const host = document.createElement('div');
                  host.innerHTML = '<ul><li id="a">one</li><li id="b">two</li></ul>'
                    + '<select id="sel"><option value="1">1</option></select>'
                    + '<textarea id="ta">initial</textarea>';
                  document.body.appendChild(host);
                  const aRef = host.querySelector('#a');
                  const bRef = host.querySelector('#b');
                  const ta = host.querySelector('#ta');
                  ta.focus();
                  ta.value = 'user-typing';
                  window.lanesLive.morph(host,
                    '<ul><li id="c">zero</li><li id="a">one-v2</li><li id="b">two</li></ul>'
                    + '<select id="sel"><option value="1">1</option><option value="2" selected>2</option></select>'
                    + '<textarea id="ta">server-reset</textarea>');
                  const ok = host.querySelector('#a') === aRef
                    && host.querySelector('#b') === bRef
                    && aRef.textContent === 'one-v2'
                    && host.querySelector('#c').nextSibling === aRef
                    && host.querySelector('#sel').value === '2'
                    && document.activeElement === ta
                    && ta.value === 'user-typing';
                  host.remove();
                  const host2 = document.createElement('div');
                  host2.innerHTML = '<div id="x">old</div><p>stale</p>';
                  document.body.appendChild(host2);
                  window.lanesLive.morph(host2, '<span id="x">new</span>');
                  const tagChangeOk = host2.childNodes.length === 1
                    && host2.firstChild.tagName === 'SPAN'
                    && host2.firstChild.id === 'x'
                    && host2.firstChild.textContent === 'new';
                  host2.remove();
                  return ok && tagChangeOk;
                }""")
                assert morph_ok, "live.js DOM morph failed keyed prepend / select / focused textarea / tag-change checks"

                # Non-OK response on a watched route must not overwrite the target element.
                page.evaluate("""() => {
                  const box = document.createElement('div');
                  box.id = 'guard-404';
                  box.textContent = 'keep-me';
                  document.body.appendChild(box);
                  window.lanesLive.watch('/does-not-exist-404', (body) => { box.textContent = body; });
                }""")
                page.wait_for_timeout(300)
                assert page.evaluate("() => document.getElementById('guard-404').textContent") == "keep-me", \
                    "fetchRoute morphed a 404 error response into the target element"
                page.evaluate("() => { window.lanesLive.unwatch('/does-not-exist-404'); document.getElementById('guard-404').remove(); }")

                # 4b. Regions as they come and go.
                def lines():
                    return page.evaluate(
                        "() => Array.from(document.querySelectorAll('#lines li')).map(e => e.textContent)")

                def said_shows(text):
                    post_say(port, text)
                    page.wait_for_function(
                        "t => Array.from(document.querySelectorAll('#lines li')).map(e => e.textContent).includes(t)",
                        arg=text, timeout=10000)

                # The region moved in the page (removed and added back) stays watched.
                page.evaluate("""() => {
                  const ul = document.getElementById('lines');
                  const parent = ul.parentNode, next = ul.nextSibling;
                  ul.remove();
                  parent.insertBefore(ul, next);
                }""")
                said_shows("after-move")

                # A region htmx swaps in, with no token, is bound (`htmx:load`) and fills from its page.
                page.evaluate("""() => htmx.swap('#lines', '<ul id="lines" data-lanes-live="/"></ul>',
                  { swapStyle: 'outerHTML' })""")
                page.wait_for_function("() => document.querySelectorAll('#lines li').length === 3", timeout=10000)
                said_shows("after-swap")

                # An element of the page's route whose lanes:changed is canceled (left to htmx) does not
                # keep the region from refreshing, and is not rendered itself.
                page.evaluate("""() => {
                  const d = document.createElement('div');
                  d.id = 'by-htmx';
                  d.setAttribute('data-lanes-live', '/');
                  d.setAttribute('data-lanes-event-only', '');
                  d.textContent = 'untouched';
                  d.addEventListener('lanes:changed', e => e.preventDefault());
                  document.body.appendChild(d);
                  window.lanesLive.bind(document.body);
                }""")
                said_shows("after-canceled")
                assert page.text_content("#by-htmx") == "untouched", "an element left to htmx was rendered"
                assert lines() == ["hello-from-browser-test-1", "hello-from-browser-test-2", "after-move",
                                   "after-swap", "after-canceled"], f"unexpected lines: {lines()!r}"
                assert page.evaluate("() => window.__lanesMarker") == "no-reload", "a region reloaded the page"
                page.evaluate("() => document.getElementById('by-htmx').remove()")

                # 5. Restart server on the same port with the same live key and verify reconnect + resync.
                stop_chat(proc)
                proc = None
                proc, restarted_port = start_chat(binary, port=port)
                assert restarted_port == port, f"expected restart on port {port}, got {restarted_port}"

                # One commit on the fresh store: its versions begin past the earlier process's
                # (`HeardRing.base`), so live.js takes its answer though it has made fewer commits.
                post_say(port, "after-restart-1")

                page.wait_for_function(
                    "() => Array.from(document.querySelectorAll('#lines li')).map(e => e.textContent)"
                    ".includes('after-restart-1')",
                    timeout=15000,
                )
                items = page.evaluate(
                    "() => Array.from(document.querySelectorAll('#lines li')).map(e => e.textContent)"
                )
                assert items == ["after-restart-1"], f"unexpected items after reconnect: {items!r}"
                assert page.evaluate("() => window.__lanesMarker") == "no-reload", \
                    "page reloaded during reconnect"

                # 6. The page's form, by htmx: a line refused is answered `422` and swapped in with
                # its error beside the field, without a reload; a line said is answered with an empty form,
                # and the live region shows it, without a reload.
                page.fill("#line", "")
                with page.expect_response(lambda r: r.url.endswith("/say") and r.status == 422):
                    page.click("#say button")
                page.wait_for_selector("#say .error", timeout=5000)
                assert page.text_content("#say .error") == "a line must not be empty", \
                    f"unexpected field error: {page.text_content('#say .error')!r}"
                assert page.evaluate("() => window.__lanesMarker") == "no-reload", \
                    "a refused line reloaded the page"
                page.fill("#line", "said-from-the-form")
                with page.expect_response(lambda r: r.url.endswith("/say") and r.status == 200):
                    page.click("#say button")
                page.wait_for_function(
                    "() => Array.from(document.querySelectorAll('#lines li')).map(e => e.textContent)"
                    ".includes('said-from-the-form')",
                    timeout=10000,
                )
                assert page.query_selector("#say .error") is None, "the form kept its error after a line was said"
                assert page.input_value("#line") == "", "the form kept the line said"
                assert page.evaluate("() => window.__lanesMarker") == "no-reload", \
                    "a line said reloaded the page"

                # Filter benign network-drop and intentional 404 and 422 console errors.
                real_console_errors = [
                    e for e in console_errors
                    if "ERR_CONNECTION_REFUSED" not in e and "net::ERR_" not in e
                    and "status of 404" not in e and "status of 422" not in e
                ]
                assert not page_errors, f"uncaught page errors: {page_errors!r}"
                assert not real_console_errors, f"console errors: {real_console_errors!r}"
            finally:
                browser.close()
    finally:
        stop_chat(proc)

    sqlite_restart(binary)
    fragment(FIXTURE_BIN)

    print("PASS live.js real Chromium browser test (SSR, rewatch=0, SSE update, keyed prepend/select/textarea morph, 404 guard, fragment, moved/swapped/canceled regions, reconnect resync, htmx form, SQLite restart under an open page)")


def fragment(binary):
    """7. On the library's fixture (`LanesTests/LiveFixtureMain.lean`), a hand-written element with
    an id on a fragment route takes the fragment whole, and does not reload the page."""
    if not os.path.isfile(binary):
        sys.exit(f"fixture binary not found at {binary}; run `lake build lanesLiveFixture` first")
    proc, port = start_chat(binary, port=0)
    try:
        with sync_playwright() as p:
            browser = launch_browser(p)
            try:
                page = browser.new_page()
                page.route("**/favicon.ico", lambda route: route.fulfill(status=204))
                page_errors = []
                page.on("pageerror", lambda err: page_errors.append(str(err)))
                with page.expect_response(
                    lambda r: "/_lanes/live?" in r.url and r.status == 200, timeout=10000
                ):
                    page.goto(f"http://127.0.0.1:{port}/", wait_until="domcontentloaded")
                page.evaluate("() => { window.__lanesMarker = 'no-reload'; }")
                page.evaluate("""() => {
                  const d = document.createElement('div');
                  d.id = 'frag';
                  d.setAttribute('data-lanes-live', '/items');
                  document.body.appendChild(d);
                  window.lanesLive.bind(document.body);
                }""")
                page.wait_for_function("() => document.querySelectorAll('#frag li').length === 2", timeout=10000)
                assert page.evaluate("() => Array.from(document.querySelectorAll('#frag li')).map(e => e.textContent)") \
                    == ["one", "two"], "the fragment was not taken whole"
                assert page.evaluate("() => window.__lanesMarker") == "no-reload", "a fragment reloaded the page"
                assert not page_errors, f"uncaught page errors: {page_errors!r}"
            finally:
                browser.close()
    finally:
        stop_chat(proc)


def sqlite_restart(binary):
    """6. On SQLite, a page open while the server restarts takes the restarted server's answers:
    its versions begin past the earlier process's (`HeardRing.base`), though it has made fewer
    commits than the page has seen."""
    tmp = tempfile.mkdtemp(prefix="lanes-live-sqlite-")
    sqlite = {"DATABASE_URL": f"sqlite:{os.path.join(tmp, 'chat.db')}"}
    proc, port = start_chat(binary, store=(), extra_env=sqlite)
    try:
        post_say(port, "sqlite-1")
        post_say(port, "sqlite-2")
        with sync_playwright() as p:
            browser = launch_browser(p)
            try:
                page = browser.new_page()
                page.goto(f"http://127.0.0.1:{port}/", wait_until="domcontentloaded")
                page.wait_for_function("() => document.querySelectorAll('#lines li').length === 2", timeout=10000)
                page.evaluate("() => { window.__lanesMarker = 'no-reload'; }")
                stop_chat(proc)
                proc = None
                proc, _ = start_chat(binary, port=port, store=(), extra_env=sqlite)
                post_say(port, "sqlite-3")
                page.wait_for_function(
                    "() => Array.from(document.querySelectorAll('#lines li')).map(e => e.textContent)"
                    ".includes('sqlite-3')",
                    timeout=15000,
                )
                items = page.evaluate(
                    "() => Array.from(document.querySelectorAll('#lines li')).map(e => e.textContent)"
                )
                assert items == ["sqlite-1", "sqlite-2", "sqlite-3"], f"unexpected items after the SQLite restart: {items!r}"
                assert page.evaluate("() => window.__lanesMarker") == "no-reload", "page reloaded during the SQLite restart"
            finally:
                browser.close()
    finally:
        stop_chat(proc)
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
