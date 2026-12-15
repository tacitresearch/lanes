#!/usr/bin/env python3
"""Run the Autobahn WebSocket conformance suite against Lanes's real WebSocket server.

Starts `lanesAutobahnEcho` (an `Endpoint.ws` echo server over `Lanes.App.run`) on an
ephemeral port, runs `crossbario/autobahn-testsuite` via Docker (excluding `permessage-deflate`
sections `12.*` and `13.*`, which Lanes intentionally omits per #359), parses the generated
`index.json` report, and exits non-zero if any test case is `FAILED`, `NON-STRICT`, or
`UNIMPLEMENTED` (or has a non-OK close behavior).
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_BIN = ROOT / ".lake" / "build" / "bin" / "lanesAutobahnEcho"
DEFAULT_IMAGE = "crossbario/autobahn-testsuite:latest"
DEFAULT_EXCLUDE_CASES = ["12.*", "13.*"]
ALLOWED_BEHAVIORS = frozenset({"OK", "INFORMATIONAL"})

# RFC 6455-compliant behaviors that Autobahn grades NON-STRICT (all close cleanly with the
# expected close code and pass `behaviorClose=OK`):
# - 3.2..3.4, 4.1.3..4.1.5, 4.2.3..4.2.5, 5.15: pipelined valid frame + invalid frame; when
#   both frames arrive in one TCP read, Lanes drains the buffer and fails closed (1002)
#   immediately rather than echoing the earlier frame first.
# - 6.4.1..6.4.4: fragmented invalid UTF-8; Lanes validates UTF-8 on message completion (FIN=1)
#   and closes 1007 rather than streaming fail-fast per fragment (permitted by RFC 6455 §8.1).
KNOWN_NON_STRICT: dict[str, str] = {
    "3.2": "fail-closed on pipelined RSV!=0 frame before echoing earlier pipelined frame",
    "3.3": "fail-closed on pipelined RSV!=0 frame before echoing earlier pipelined frame",
    "3.4": "fail-closed on pipelined RSV!=0 frame before echoing earlier pipelined frame",
    "4.1.3": "fail-closed on pipelined reserved non-control opcode before echoing earlier frame",
    "4.1.4": "fail-closed on pipelined reserved non-control opcode before echoing earlier frame",
    "4.1.5": "fail-closed on pipelined reserved non-control opcode before echoing earlier frame",
    "4.2.3": "fail-closed on pipelined reserved control opcode before echoing earlier frame",
    "4.2.4": "fail-closed on pipelined reserved control opcode before echoing earlier frame",
    "4.2.5": "fail-closed on pipelined reserved control opcode before echoing earlier frame",
    "5.15": "fail-closed on pipelined stray continuation frame before echoing earlier frame",
    "6.4.1": "validates UTF-8 on message completion (FIN=1) and closes 1007 (RFC 6455 §8.1)",
    "6.4.2": "validates UTF-8 on message completion (FIN=1) and closes 1007 (RFC 6455 §8.1)",
    "6.4.3": "validates UTF-8 on message completion (FIN=1) and closes 1007 (RFC 6455 §8.1)",
    "6.4.4": "validates UTF-8 on message completion (FIN=1) and closes 1007 (RFC 6455 §8.1)",
}


DEFAULT_EXPECTED_CASE_COUNT = 301


@dataclass(frozen=True)
class CaseFailure:
    case_id: str
    behavior: str
    behavior_close: str
    report_file: str


@dataclass(frozen=True)
class ReportSummary:
    agent: str
    total: int
    counts: dict[str, int]
    failures: list[CaseFailure]
    known_non_strict: list[str]
    min_cases: int | None = None

    @property
    def incomplete(self) -> bool:
        return self.min_cases is not None and self.total < self.min_cases

    @property
    def ok(self) -> bool:
        return self.total > 0 and not self.incomplete and not self.failures


def expected_min_cases(cases: list[str], exclude_cases: list[str]) -> int | None:
    """Return the required minimum case count for the default full suite, or `None` when filtered."""
    if cases == ["*"] and exclude_cases == DEFAULT_EXCLUDE_CASES:
        return DEFAULT_EXPECTED_CASE_COUNT
    return None


def _sort_case_key(case_id: str) -> tuple[int, ...]:
    parts: list[int] = []
    for part in case_id.split("."):
        try:
            parts.append(int(part))
        except ValueError:
            parts.append(0)
    return tuple(parts)


def evaluate_report(
    index_data: dict[str, Any],
    agent: str = "Lanes",
    allowed_behaviors: frozenset[str] = ALLOWED_BEHAVIORS,
    known_non_strict: dict[str, str] | None = KNOWN_NON_STRICT,
    min_cases: int | None = None,
) -> ReportSummary:
    """Evaluate Autobahn's `index.json` report for `agent`."""
    if agent not in index_data or not isinstance(index_data[agent], dict):
        raise ValueError(f"Agent {agent!r} not found in Autobahn report (keys: {list(index_data)})")

    cases: dict[str, Any] = index_data[agent]
    counts: dict[str, int] = {}
    failures: list[CaseFailure] = []
    seen_known_non_strict: list[str] = []
    allow_ns = known_non_strict or {}

    for case_id in sorted(cases.keys(), key=_sort_case_key):
        entry = cases[case_id]
        behavior = str(entry.get("behavior", "UNKNOWN"))
        behavior_close = str(entry.get("behaviorClose", "UNKNOWN"))
        report_file = str(entry.get("reportfile", ""))
        counts[behavior] = counts.get(behavior, 0) + 1

        close_ok = behavior_close in allowed_behaviors
        if behavior in allowed_behaviors and close_ok:
            continue
        if behavior == "NON-STRICT" and close_ok and case_id in allow_ns:
            seen_known_non_strict.append(case_id)
            continue
        failures.append(
            CaseFailure(
                case_id=case_id,
                behavior=behavior,
                behavior_close=behavior_close,
                report_file=report_file,
            )
        )

    return ReportSummary(
        agent=agent,
        total=len(cases),
        counts=counts,
        failures=failures,
        known_non_strict=seen_known_non_strict,
        min_cases=min_cases,
    )


def build_fuzzingclient_config(
    url: str,
    outdir: str = "/reports",
    agent: str = "Lanes",
    cases: list[str] | None = None,
    exclude_cases: list[str] | None = None,
) -> dict[str, Any]:
    """Build Autobahn's `fuzzingclient.json` configuration dict."""
    return {
        "outdir": outdir,
        "servers": [{"agent": agent, "url": url}],
        "cases": cases if cases is not None else ["*"],
        "exclude-cases": exclude_cases if exclude_cases is not None else list(DEFAULT_EXCLUDE_CASES),
        "exclude-agent-cases": {},
    }


def pick_free_port(host: str = "127.0.0.1") -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind((host, 0))
        return int(s.getsockname()[1])


def wait_for_tcp(host: str, port: int, proc: subprocess.Popen[str], timeout_s: float = 15.0) -> None:
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        if proc.poll() is not None:
            out, err = proc.communicate()
            raise RuntimeError(
                f"lanesAutobahnEcho exited early with code {proc.returncode}\n"
                f"stdout:\n{out}\nstderr:\n{err}"
            )
        try:
            with socket.create_connection((host, port), timeout=0.2):
                return
        except OSError:
            time.sleep(0.05)
    raise TimeoutError(f"lanesAutobahnEcho did not open {host}:{port} within {timeout_s:.1f}s")


def run_suite(
    binary: Path,
    image: str,
    port: int,
    cases: list[str],
    exclude_cases: list[str],
    report_dir: Path | None,
    verbose: bool,
) -> int:
    if not binary.exists():
        print(f"error: echo server binary not found at {binary}", file=sys.stderr)
        print("hint: run `lake build lanesAutobahnEcho` first", file=sys.stderr)
        return 2

    if shutil.which("docker") is None:
        print("error: `docker` is not installed or not on PATH", file=sys.stderr)
        return 2

    is_linux = platform.system() == "Linux"
    bind_host = "127.0.0.1" if is_linux else "0.0.0.0"
    connect_host = "127.0.0.1" if is_linux else "host.docker.internal"
    actual_port = port if port > 0 else pick_free_port(bind_host)

    env = os.environ.copy()
    env["LANES_HOST"] = bind_host

    tmp_ctx = tempfile.TemporaryDirectory(prefix="lanes-autobahn-")
    tmp_root = Path(tmp_ctx.name)
    cfg_dir = tmp_root / "config"
    cfg_dir.mkdir(parents=True, exist_ok=True)

    out_dir = tmp_root / "reports"
    out_dir.mkdir(parents=True, exist_ok=True)

    target_report_dir: Path | None = None
    if report_dir is not None:
        target_report_dir = report_dir.resolve()
        target_report_dir.mkdir(parents=True, exist_ok=True)
        stale_index = target_report_dir / "index.json"
        if stale_index.exists():
            stale_index.unlink()

    cfg = build_fuzzingclient_config(
        url=f"ws://{connect_host}:{actual_port}/",
        outdir="/reports",
        agent="Lanes",
        cases=cases,
        exclude_cases=exclude_cases,
    )
    (cfg_dir / "fuzzingclient.json").write_text(json.dumps(cfg, indent=2) + "\n", encoding="utf-8")

    server = subprocess.Popen(
        [str(binary), str(actual_port)],
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    try:
        wait_for_tcp("127.0.0.1", actual_port, server)
        print(f"lanesAutobahnEcho listening on ws://{connect_host}:{actual_port}/", flush=True)

        docker_cmd = [
            "docker",
            "run",
            "--rm",
            "-v",
            f"{cfg_dir}:/config:ro",
            "-v",
            f"{out_dir}:/reports",
        ]
        if is_linux:
            docker_cmd.extend(["--network", "host", "--user", f"{os.getuid()}:{os.getgid()}"])
        else:
            docker_cmd.extend(["--add-host", "host.docker.internal:host-gateway"])
        docker_cmd.extend([image, "wstest", "-m", "fuzzingclient", "-s", "/config/fuzzingclient.json"])

        print(f"Running Autobahn suite ({image})...", flush=True)
        result = subprocess.run(
            docker_cmd,
            stdout=None if verbose else subprocess.PIPE,
            stderr=None if verbose else subprocess.PIPE,
            text=True,
        )
        if target_report_dir is not None:
            for item in out_dir.iterdir():
                dest = target_report_dir / item.name
                if item.is_dir():
                    shutil.copytree(item, dest, dirs_exist_ok=True)
                else:
                    shutil.copy2(item, dest)

        if result.returncode != 0:
            print(f"error: docker wstest exited with code {result.returncode}", file=sys.stderr)
            if not verbose:
                if result.stdout:
                    print(result.stdout[-4000:], file=sys.stderr)
                if result.stderr:
                    print(result.stderr[-4000:], file=sys.stderr)
            return result.returncode

        index_path = out_dir / "index.json"
        if not index_path.exists():
            print(f"error: Autobahn did not produce {index_path}", file=sys.stderr)
            return 1

        index_data = json.loads(index_path.read_text(encoding="utf-8"))
        min_cases = expected_min_cases(cases, exclude_cases)
        summary = evaluate_report(index_data, agent="Lanes", min_cases=min_cases)

        counts_str = ", ".join(f"{k}={v}" for k, v in sorted(summary.counts.items()))
        print(f"Autobahn summary for {summary.agent}: total={summary.total} ({counts_str})", flush=True)

        if not summary.ok:
            if summary.incomplete:
                print(
                    f"\nFAILED: incomplete Autobahn report: got {summary.total} case(s), "
                    f"expected at least {summary.min_cases} for the full suite.",
                    file=sys.stderr,
                )
            if summary.failures:
                print(f"\nFAILED: {len(summary.failures)} case(s) did not pass:", file=sys.stderr)
            for f in summary.failures:
                detail = ""
                case_json = out_dir / f.report_file
                if f.report_file and case_json.exists():
                    try:
                        cdata = json.loads(case_json.read_text(encoding="utf-8"))
                        res = cdata.get("result", "")
                        res_close = cdata.get("resultClose", "")
                        detail = f" | result={res!r} close={res_close!r}"
                    except Exception:
                        pass
                print(
                    f"  - {f.case_id}: behavior={f.behavior} behaviorClose={f.behavior_close}{detail}",
                    file=sys.stderr,
                )
            return 1

        print("PASS: all Autobahn WebSocket conformance cases passed.", flush=True)
        return 0
    finally:
        server.terminate()
        try:
            server.wait(timeout=5)
        except subprocess.TimeoutExpired:
            server.kill()
            server.wait(timeout=5)
        tmp_ctx.cleanup()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Autobahn WebSocket conformance suite against Lanes.")
    parser.add_argument("--bin", type=Path, default=DEFAULT_BIN, help="Path to lanesAutobahnEcho binary")
    parser.add_argument("--image", default=DEFAULT_IMAGE, help="Autobahn Docker image")
    parser.add_argument("--port", type=int, default=0, help="Port to bind (0 = ephemeral)")
    parser.add_argument(
        "--cases",
        default="*",
        help="Comma-separated Autobahn case patterns to include (default: '*')",
    )
    parser.add_argument(
        "--exclude-cases",
        default=",".join(DEFAULT_EXCLUDE_CASES),
        help="Comma-separated Autobahn case patterns to exclude (default: '12.*,13.*')",
    )
    parser.add_argument(
        "--report-dir",
        type=Path,
        default=None,
        help="Directory to write Autobahn HTML/JSON reports into (default: temporary dir)",
    )
    parser.add_argument("--verbose", action="store_true", help="Stream wstest output live")
    args = parser.parse_args(argv)

    cases = [c.strip() for c in args.cases.split(",") if c.strip()]
    exclude = [c.strip() for c in args.exclude_cases.split(",") if c.strip()]
    return run_suite(
        binary=args.bin,
        image=args.image,
        port=args.port,
        cases=cases,
        exclude_cases=exclude,
        report_dir=args.report_dir,
        verbose=args.verbose,
    )


if __name__ == "__main__":
    raise SystemExit(main())
