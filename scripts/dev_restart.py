#!/usr/bin/env python3
"""`lanes dev` end to end, on a built application: it serves, serves a new process after a file
changes, serves nothing while the build fails and again once it builds, and at SIGTERM stops the
application and exits 0. Each wait is bounded.

    python3 scripts/dev_restart.py <lanes binary> <application dir> [port]

CI runs it on the application `lanes new` writes (`.github/workflows/ci.yml`, job `app`).
"""

import os
import queue
import re
import signal
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request

STARTED = re.compile(r"^lanes dev: started .* \(pid (\d+)\)$")


def fail(message, lines):
    print("\n".join(lines), file=sys.stderr)
    sys.exit(f"dev_restart: {message}")


def alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    # A child that exited and is not yet reaped by `lanes dev` is a zombie: not serving.
    try:
        with open(f"/proc/{pid}/stat") as f:
            return f.read().split(")")[-1].split()[0] != "Z"
    except FileNotFoundError:
        return True


def ready(port):
    try:
        with urllib.request.urlopen(f"http://127.0.0.1:{port}/readyz", timeout=2) as r:
            return r.status == 200
    except (urllib.error.URLError, OSError):
        return False


def main():
    lanes, app = sys.argv[1], sys.argv[2]
    port = sys.argv[3] if len(sys.argv) > 3 else "8094"
    dev = subprocess.Popen([lanes, "dev", "--", port], cwd=app, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, start_new_session=True)
    lines, seen = [], queue.Queue()

    def read():
        for line in dev.stdout:
            seen.put(line.rstrip("\n"))
        seen.put(None)

    threading.Thread(target=read, daemon=True).start()

    def until(pattern, seconds):
        deadline = time.monotonic() + seconds
        while True:
            try:
                line = seen.get(timeout=max(0.0, deadline - time.monotonic()))
            except queue.Empty:
                fail(f"no line matched {pattern!r} within {seconds} s", lines)
            if line is None:
                fail(f"`lanes dev` ended before a line matched {pattern!r}", lines)
            lines.append(line)
            found = re.search(pattern, line)
            if found:
                return found

    def serving(seconds):
        pid = int(until(STARTED.pattern, seconds).group(1))
        deadline = time.monotonic() + 30
        while not ready(port):
            if time.monotonic() > deadline:
                fail(f"the application (pid {pid}) is not ready within 30 s", lines)
            time.sleep(0.2)
        return pid

    main_lean = os.path.join(app, "Main.lean")
    with open(main_lean) as f:
        source = f.read()
    try:
        first = serving(900)
        # A change of time alone: Lake has nothing to rebuild, and `lanes dev` starts it again.
        os.utime(main_lean)
        until(r"^lanes dev: Main\.lean changed$", 10)
        second = serving(300)
        if second == first or alive(first):
            fail(f"after a change the application is still pid {first}", lines)
        with open(main_lean, "a") as f:
            f.write("\ndef brokenByDevRestart : Nat := \"not a number\"\n")
        until(r"^lanes dev: the build failed", 300)
        if alive(second) or ready(port):
            fail("something is served while the build fails", lines)
        with open(main_lean, "w") as f:
            f.write(source)
        third = serving(300)
        dev.send_signal(signal.SIGTERM)
        until(r"^lanes dev: stopped$", 30)
        if dev.wait(timeout=10) != 0:
            fail(f"`lanes dev` exited {dev.returncode} at SIGTERM", lines)
        if alive(third):
            fail(f"the application (pid {third}) still runs after `lanes dev` stopped", lines)
    finally:
        with open(main_lean, "w") as f:
            f.write(source)
        if dev.poll() is None:
            os.killpg(dev.pid, signal.SIGKILL)
    print("dev_restart: served, restarted at a change, served nothing while the build failed, "
          "and stopped at SIGTERM")


if __name__ == "__main__":
    main()
