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

Usage:
    python3 scripts/live_browser_test.py [path/to/chat-binary]
"""
import os
import re
import shutil
import signal
import subprocess
import sys
import time
import urllib.request

from playwright.sync_api import sync_playwright

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_BIN = os.path.join(ROOT, "examples", "chat", ".lake", "build", "bin", "chat")
LIVE_KEY = "lanes-browser-test-live-key-0123456789"


def start_chat(binary, port=0):
    env = dict(os.environ, CHAT_LIVE_KEY=LIVE_KEY)
    proc = subprocess.Popen(
        [binary, "--memory", str(port)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env=env,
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


def post_say(port, text):
    req = urllib.request.Request(
        f"http://127.0.0.1:{port}/say",
        data=text.encode("utf-8"),
        headers={"Content-Type": "text/plain; charset=utf-8"},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=5) as resp:
        if resp.status not in (200, 204):
            raise AssertionError(f"POST /say returned {resp.status}")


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
                    nonlocal live_js_status
                    if resp.url.endswith("/_lanes/live.js"):
                        live_js_status = resp.status

                page.on("response", on_response)

                # 1. Load SSR page and wait for real EventSource stream connection.
                with page.expect_response(
                    lambda r: "/_lanes/live?" in r.url and r.status == 200,
                    timeout=10000,
                ):
                    page.goto(url, wait_until="domcontentloaded")

                assert live_js_status == 200, f"expected /_lanes/live.js 200, got {live_js_status}"
                assert page.evaluate("() => typeof window.lanesLive === 'object'"), "window.lanesLive missing"
                page.evaluate("() => { window.__lanesMarker = 'no-reload'; }")

                # Focus input and type a draft to verify DOM morph preserves focus and value.
                page.focus("#line")
                page.fill("#line", "draft-in-progress")

                # 2. External POST /say updates #lines live via SSE without reload.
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

                # 3. Second POST /say renders monotonically in order.
                post_say(port, "hello-from-browser-test-2")
                page.wait_for_function(
                    "() => {"
                    "  const xs = Array.from(document.querySelectorAll('#lines li')).map(e => e.textContent);"
                    "  return xs.length === 2 && xs[0] === 'hello-from-browser-test-1' && xs[1] === 'hello-from-browser-test-2';"
                    "}",
                    timeout=10000,
                )
                assert page.evaluate("() => window.__lanesMarker") == "no-reload"

                # 4. Restart server on the same port with the same live key and verify reconnect + resync.
                stop_chat(proc)
                proc = None
                proc, restarted_port = start_chat(binary, port=port)
                assert restarted_port == port, f"expected restart on port {port}, got {restarted_port}"

                # Three commits on the fresh memory store bring its commit version past the pre-restart
                # version (2), satisfying live.js's monotonic version check on resync.
                post_say(port, "after-restart-1")
                post_say(port, "after-restart-2")
                post_say(port, "after-restart-3")

                page.wait_for_function(
                    "() => Array.from(document.querySelectorAll('#lines li')).map(e => e.textContent)"
                    ".includes('after-restart-3')",
                    timeout=15000,
                )
                items = page.evaluate(
                    "() => Array.from(document.querySelectorAll('#lines li')).map(e => e.textContent)"
                )
                assert items == ["after-restart-1", "after-restart-2", "after-restart-3"], \
                    f"unexpected items after reconnect: {items!r}"
                assert page.evaluate("() => window.__lanesMarker") == "no-reload", \
                    "page reloaded during reconnect"

                # Filter benign network-drop errors emitted while the server was intentionally stopped.
                real_console_errors = [
                    e for e in console_errors
                    if "ERR_CONNECTION_REFUSED" not in e and "net::ERR_" not in e
                ]
                assert not page_errors, f"uncaught page errors: {page_errors!r}"
                assert not real_console_errors, f"console errors: {real_console_errors!r}"
            finally:
                browser.close()
    finally:
        stop_chat(proc)

    print("PASS live.js real Chromium browser test (SSR, SSE update, focus morph, monotonic order, reconnect resync)")


if __name__ == "__main__":
    main()
