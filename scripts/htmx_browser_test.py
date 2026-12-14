#!/usr/bin/env python3
"""Real headless Chromium test of an htmx write, against `examples/counter`.

`Hx.script` (htmx and the lines of `Lanes/Web/Html/htmx-lanes.js`) is checked in a real browser:
1. The page loads `/_lanes/htmx.js` and `/_lanes/live.js` with no console or page error.
2. A click on the form's button is an htmx `POST /increment` (`HX-Request`), answered with a
   fragment that replaces the count without loading the page again, twice in a row.
3. With no `<meta name="csrf-token">` on the page the request has no `X-CSRF-Token` header; with
   one, as `<Hx.Head csrf={.token t}/>` renders for a session, the header carries its content,
   under the name the tag gives when it gives one.
4. An answer of `422` is swapped in; htmx evaluates no attribute and runs no `<script>` of what
   it swaps in (`allowEval` and `allowScriptTags` are off).
5. An htmx `DELETE` form as `Form` renders it, on a page with no meta tag: the request's URL has
   neither hidden field, and its token is in the header, read from the field the form's
   `data-lanes-csrf-field` names: `csrf`, or another name (`Form`'s `csrfField`), in the header
   `data-lanes-csrf-header` names when it names one (`Form`'s `csrfHeader`); in a hand-written
   form that names no field, an `Hx.request` button's request carries the form's `csrf` field.

Usage:
    python3 scripts/htmx_browser_test.py [path/to/counter-binary]
"""
import os
import re
import signal
import subprocess
import tempfile
import sys
import threading
import time

from playwright.sync_api import sync_playwright

from live_browser_test import launch_browser, pick_free_port

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_BIN = os.path.join(ROOT, "examples", "counter", ".lake", "build", "bin", "counter")


def start_counter(binary):
    env = dict(os.environ, LANES_LIVE_KEY="lanes-browser-test-live-key-0123456789")
    proc = subprocess.Popen(
        [binary, "--memory", str(pick_free_port())],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env,
        cwd=tempfile.mkdtemp(),  # no `.env` but the test's
    )
    deadline = time.monotonic() + 15.0
    line = ""
    while time.monotonic() < deadline:
        if proc.poll() is not None:
            raise RuntimeError(f"counter exited early ({proc.returncode}): {line}{proc.stdout.read()}")
        line = proc.stdout.readline()
        m = re.search(r"http://127\.0\.0\.1:(\d+)", line)
        if m:
            # The server logs each request: read what it writes, so that a full pipe cannot stop it.
            threading.Thread(target=lambda: [None for _ in proc.stdout], daemon=True).start()
            return proc, int(m.group(1))
    stop(proc)
    raise RuntimeError(f"counter did not announce its port; last line: {line!r}")


def stop(proc):
    if proc.poll() is not None:
        return
    proc.send_signal(signal.SIGTERM)
    try:
        proc.wait(timeout=10)
    except subprocess.TimeoutExpired:
        proc.kill()
        proc.wait(timeout=5)


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def main():
    binary = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_BIN
    if not os.path.isfile(binary):
        sys.exit(f"counter binary not found at {binary}; build examples/counter first")
    proc, port = start_counter(binary)
    try:
        errors, statuses, posts = [], {}, []
        with sync_playwright() as p:
            browser = launch_browser(p)
            try:
                page = browser.new_page()
                page.route("**/favicon.ico", lambda route: route.fulfill(status=204))
                page.on("pageerror", lambda err: errors.append(str(err)))
                page.on("console", lambda msg: errors.append(msg.text) if msg.type == "error" else None)
                page.on("response", lambda r: statuses.__setitem__(r.url.split(str(port), 1)[1], r.status))
                page.on("request", lambda r: posts.append(r) if r.method == "POST" and r.url.endswith("/increment") else None)
                deletes = []
                page.on("request", lambda r: deletes.append(r) if r.method == "DELETE" else None)

                # 1. The page loads both scripts.
                page.goto(f"http://127.0.0.1:{port}/")
                page.wait_for_function("window.htmx !== undefined && window.lanesLive !== undefined")
                check(statuses.get("/_lanes/htmx.js") == 200, f"/_lanes/htmx.js: {statuses}")
                check(page.locator("#counter .count").inner_text() == "Count: 0", "the count starts at 0")

                # 2. A click is an htmx POST whose answer replaces the count in place.
                page.evaluate("window.__sameDocument = true")
                page.click("#counter button")
                page.wait_for_function("document.querySelector('#counter .count').textContent === 'Count: 1'")
                check(len(posts) == 1, f"one POST /increment, got {len(posts)}")
                first = posts[0].all_headers()
                check(first.get("hx-request") == "true", f"HX-Request on the POST: {first}")
                # 3a. No meta tag on the page: no token header.
                check("x-csrf-token" not in first, f"no X-CSRF-Token without the meta tag: {first}")

                # 3b. A session's page has the meta tag: the next request carries its content.
                page.evaluate(
                    "document.head.insertAdjacentHTML('beforeend',"
                    " '<meta name=\"csrf-token\" content=\"token-of-the-session\">')")
                page.click("#counter button")
                page.wait_for_function("document.querySelector('#counter .count').textContent === 'Count: 2'")
                check(len(posts) == 2, f"two POSTs /increment, got {len(posts)}")
                second = posts[1].all_headers()
                check(second.get("x-csrf-token") == "token-of-the-session",
                      f"X-CSRF-Token from the meta tag: {second}")
                page.evaluate(
                    "document.querySelector('meta[name=\"csrf-token\"]')"
                    ".setAttribute('data-header', 'X-XSRF-Token')")

                # 4. A 422 is swapped in like any other answer, and nothing is evaluated.
                page.route("**/increment", lambda route: route.fulfill(
                    status=422, content_type="text/html",
                    body='<p class="count">Count: 2</p><p class="error">At its limit.</p>'
                         '<script>window.__scriptRan = true</script>'))
                page.click("#counter button")
                page.wait_for_function("document.querySelector('#counter .error') !== null")
                check(page.locator("#counter .error").inner_text() == "At its limit.", "the 422's body is shown")
                third = posts[2].all_headers()
                check(third.get("x-xsrf-token") == "token-of-the-session" and "x-csrf-token" not in third,
                      f"the header the meta tag names: {third}")
                check(page.evaluate("htmx.config.allowEval === false"), "htmx evaluates nothing")
                check(page.evaluate("window.__scriptRan === undefined"), "a swapped-in <script> did not run")

                # 5. An htmx DELETE form, with no meta tag on the page.
                page.unroute("**/increment")
                page.evaluate("""() => {
                  document.querySelector('meta[name="csrf-token"]').remove();
                  document.body.insertAdjacentHTML('beforeend',
                    '<form id="remove" method="post" action="/increment" hx-delete="/increment"'
                    + ' data-lanes-csrf-field="csrf" hx-params="not csrf,_method" hx-swap="none">'
                    + '<input type="hidden" name="csrf" value="token-of-the-form">'
                    + '<input type="hidden" name="_method" value="DELETE">'
                    + '<button type="submit">Remove</button></form>'
                    + '<form id="remove-token" method="post" action="/increment" hx-delete="/increment"'
                    + ' data-lanes-csrf-field="token" data-lanes-csrf-header="X-XSRF-Token"'
                    + ' hx-params="not token,_method" hx-swap="none">'
                    + '<input type="hidden" name="token" value="token-of-another-field">'
                    + '<input type="hidden" name="_method" value="DELETE">'
                    + '<button type="submit">Remove</button></form>'
                    + '<form id="by-hand" method="post" action="/increment">'
                    + '<input type="hidden" name="csrf" value="token-of-a-form-by-hand">'
                    + '<button type="button" hx-delete="/increment" hx-params="not csrf" hx-swap="none">'
                    + 'Remove</button></form>');
                  htmx.process(document.getElementById('remove'));
                  htmx.process(document.getElementById('remove-token'));
                  htmx.process(document.getElementById('by-hand'));
                }""")
                with page.expect_response(lambda r: r.request.method == "DELETE"):
                    page.click("#remove button")
                check(len(deletes) == 1, f"one DELETE, got {len(deletes)}")
                check(deletes[0].url == f"http://127.0.0.1:{port}/increment",
                      f"no field in the DELETE's URL: {deletes[0].url}")
                removed = deletes[0].all_headers()
                check(removed.get("x-csrf-token") == "token-of-the-form",
                      f"the form's token in the header: {removed}")
                with page.expect_response(lambda r: r.request.method == "DELETE"):
                    page.click("#remove-token button")
                check(len(deletes) == 2, f"two DELETEs, got {len(deletes)}")
                check(deletes[1].url == f"http://127.0.0.1:{port}/increment",
                      f"no field in the second DELETE's URL: {deletes[1].url}")
                named = deletes[1].all_headers()
                check(named.get("x-xsrf-token") == "token-of-another-field" and "x-csrf-token" not in named,
                      f"the token of the field the form names in the header it names: {named}")
                with page.expect_response(lambda r: r.request.method == "DELETE"):
                    page.click("#by-hand button")
                check(len(deletes) == 3, f"three DELETEs, got {len(deletes)}")
                byHand = deletes[2].all_headers()
                check(byHand.get("x-csrf-token") == "token-of-a-form-by-hand",
                      f"the csrf field of a form that names none in the header: {byHand}")
                check(page.evaluate("window.__sameDocument === true"), "the page was not loaded again")
                # The browser logs the 422, and the 405 `counter` answers a DELETE; nothing else is an error.
                unexpected = [e for e in errors if "422" not in e and "405" not in e]
                check(not unexpected, f"console or page errors: {unexpected}")
            finally:
                browser.close()
        print("htmx browser test: ok")
    finally:
        stop(proc)


if __name__ == "__main__":
    main()
