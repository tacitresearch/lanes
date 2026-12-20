#!/usr/bin/env python3
"""`lanes dev` end to end, on a built application: it serves, serves a new process after a file
changes, serves nothing while the build fails and again once it builds, and at SIGTERM stops the
application and exits 0. Then, started as `lake exe lanes dev`, which passes no signal on, it stops
the application and exits when `lake` is sent SIGTERM. Each wait is bounded.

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


class Dev:
    """A `lanes dev` started with `command` in `app`, its output read as it comes."""

    def __init__(self, command, app):
        self.proc = subprocess.Popen(command, cwd=app, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, text=True, start_new_session=True)
        self.lines, self.seen = [], queue.Queue()
        threading.Thread(target=self.read, daemon=True).start()

    def read(self):
        for line in self.proc.stdout:
            self.seen.put(line.rstrip("\n"))
        self.seen.put(None)

    def next(self, seconds, waiting_for):
        try:
            line = self.seen.get(timeout=max(0.0, seconds))
        except queue.Empty:
            fail(f"no line matched {waiting_for!r} within the time given", self.lines)
        if line is not None:
            self.lines.append(line)
        return line

    def until(self, pattern, seconds):
        deadline = time.monotonic() + seconds
        while True:
            line = self.next(deadline - time.monotonic(), pattern)
            if line is None:
                fail(f"`lanes dev` ended before a line matched {pattern!r}", self.lines)
            found = re.search(pattern, line)
            if found:
                return found

    def ended(self, seconds):
        """Wait for the end of the output: every process that writes it, `lanes dev` and the
        application, has exited."""
        deadline = time.monotonic() + seconds
        while self.next(deadline - time.monotonic(), "the end of the output") is not None:
            pass

    def quiet(self, seconds):
        """Wait `seconds`, through which nothing is built: with no change, `lanes dev` builds
        nothing more, though the first build wrote `lake-manifest.json`, which is watched."""
        deadline = time.monotonic() + seconds
        while (left := deadline - time.monotonic()) > 0:
            try:
                line = self.seen.get(timeout=left)
            except queue.Empty:
                return
            if line is None:
                fail("`lanes dev` ended while nothing changed", self.lines)
            self.lines.append(line)
            if line.startswith("lanes dev: building") or line.endswith(" changed"):
                fail("`lanes dev` built again with no change", self.lines)

    def serving(self, port, seconds):
        pid = int(self.until(STARTED.pattern, seconds).group(1))
        deadline = time.monotonic() + 30
        while not ready(port):
            if time.monotonic() > deadline:
                fail(f"the application (pid {pid}) is not ready within 30 s", self.lines)
            time.sleep(0.2)
        return pid

    def kill(self):
        """Kill what is left of its process group, which `lake`'s children stay in after it."""
        try:
            os.killpg(self.proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        except PermissionError:
            # Some hosts still see the process group while reaping its last zombie.
            if self.proc.poll() is None:
                raise


def main():
    lanes, app = sys.argv[1], sys.argv[2]
    port = sys.argv[3] if len(sys.argv) > 3 else "8094"
    main_lean = os.path.join(app, "Main.lean")
    with open(main_lean) as f:
        source = f.read()
    # As at the first `lanes dev` of an application `lanes new` made: no manifest, which its build
    # then writes.
    manifest = os.path.join(app, "lake-manifest.json")
    kept = None
    if os.path.exists(manifest):
        with open(manifest, "rb") as f:
            kept = f.read()
        os.remove(manifest)
    dev = Dev([lanes, "dev", "--", port], app)
    try:
        first = dev.serving(port, 900)
        dev.quiet(3)
        # Exercise creation, editing and removal only in a fresh generated project.
        env = os.path.join(app, ".env")
        if not os.path.lexists(env):
            try:
                for content in ("# first\n", "# second\n", None):
                    if content is None:
                        os.remove(env)
                    else:
                        with open(env, "w") as f:
                            f.write(content)
                    dev.until(r"^lanes dev: \.env changed$", 10)
                    first = dev.serving(port, 300)
                    dev.quiet(1)
            finally:
                if os.path.isfile(env):
                    os.remove(env)
        # A change of time alone: Lake has nothing to rebuild, and `lanes dev` starts it again.
        os.utime(main_lean)
        dev.until(r"^lanes dev: Main\.lean changed$", 10)
        second = dev.serving(port, 300)
        if second == first or alive(first):
            fail(f"after a change the application is still pid {first}", dev.lines)
        with open(main_lean, "a") as f:
            f.write("\ndef brokenByDevRestart : Nat := \"not a number\"\n")
        dev.until(r"^lanes dev: the build failed", 300)
        if alive(second) or ready(port):
            fail("something is served while the build fails", dev.lines)
        with open(main_lean, "w") as f:
            f.write(source)
        third = dev.serving(port, 300)
        dev.proc.send_signal(signal.SIGTERM)
        dev.until(r"^lanes dev: stopped$", 30)
        if dev.proc.wait(timeout=10) != 0:
            fail(f"`lanes dev` exited {dev.proc.returncode} at SIGTERM", dev.lines)
        if alive(third):
            fail(f"the application (pid {third}) still runs after `lanes dev` stopped", dev.lines)
    finally:
        with open(main_lean, "w") as f:
            f.write(source)
        dev.kill()
        # The application's manifest, as it was, so that its checkout is left unchanged.
        if kept is not None:
            with open(manifest, "wb") as f:
                f.write(kept)
    # `lake exe` runs `lanes dev` as its child and passes no signal on: `lanes dev` sees `lake`
    # exit and stops.
    dev = Dev(["lake", "exe", "lanes", "dev", "--", port], app)
    try:
        served = dev.serving(port, 900)
        dev.proc.send_signal(signal.SIGTERM)
        dev.until(r"^lanes dev: stopped$", 30)
        dev.ended(30)
        # Reap the terminated Lake parent before checking for a leftover process group.
        dev.proc.wait(timeout=10)
        if alive(served):
            fail(f"the application (pid {served}) still runs after `lake` was stopped", dev.lines)
    finally:
        dev.kill()
    print("dev_restart: served, restarted at a change, served nothing while the build failed, "
          "stopped at SIGTERM, and stopped when `lake exe lanes dev` was sent SIGTERM")


if __name__ == "__main__":
    main()
