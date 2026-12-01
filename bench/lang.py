#!/usr/bin/env python3
"""Lean, Lanes and Go on language benchmarks: `bench/lang.py [--runs N] [--quick]`.

Builds `go/lang` and the Lake executables `benchLang` and `benchLangPar`, runs each case `runs`
times pinned with `taskset`, and prints a Markdown table of medians, writing it and every run to
`results/<date>-<commit>-lang.{md,json}`.
"""
import json, os, statistics, subprocess, sys, datetime

HERE = os.path.dirname(os.path.abspath(__file__))
GO = os.path.join(HERE, ".build", "lang")
LEAN = os.path.join(HERE, ".lake", "build", "bin", "benchLang")
PAR = os.path.join(HERE, ".lake", "build", "bin", "benchLangPar")

runs = 5
quick = "--quick" in sys.argv
if "--runs" in sys.argv:
    runs = int(sys.argv[sys.argv.index("--runs") + 1])


def build():
    subprocess.run(["go", "build", "-o", GO, "./lang"], cwd=os.path.join(HERE, "go"), check=True)
    subprocess.run(["lake", "build", "benchLang", "benchLangPar"], cwd=HERE, check=True)


def once(cmd, cpus, threads):
    env = dict(os.environ, GOMAXPROCS=str(threads), LEAN_NUM_THREADS=str(threads))
    out = subprocess.run(["taskset", "-c", cpus] + cmd, env=env, capture_output=True, text=True, timeout=600)
    if out.returncode != 0:
        raise RuntimeError(f"{cmd}: {out.stderr}")
    _, _, ms, sum_ = out.stdout.split()
    return float(ms), sum_


def case(group, name, impl, cmd, cpus, threads, unit=None):
    times, sums = [], set()
    for _ in range(runs):
        ms, s = once(cmd, cpus, threads)
        times.append(ms)
        sums.add(s)
    r = {"group": group, "name": name, "impl": impl, "cmd": " ".join(cmd), "cpus": cpus,
         "threads": threads, "ms": times, "median_ms": statistics.median(times),
         "spread": (max(times) - min(times)) / statistics.median(times), "checksums": sorted(sums)}
    if unit:
        r["per"] = unit
    print(f"{group:12} {name:34} {impl:22} {r['median_ms']:10.1f} ms  ±{r['spread']*100:4.0f}%  {sorted(sums)}", flush=True)
    return r


def single():
    sizes = {"binarytrees": 18, "fannkuch": 10, "nbody": 5_000_000, "spectralnorm": 2000,
             "mandelbrot": 4000, "hashmap": 2_000_000}
    if quick:
        sizes = {"binarytrees": 14, "fannkuch": 8, "nbody": 100_000, "spectralnorm": 200,
                 "mandelbrot": 400, "hashmap": 100_000}
    tuned = {"fannkuch", "nbody", "spectralnorm", "mandelbrot"}
    rs = []
    for b, n in sizes.items():
        rs.append(case("single", f"{b} {n}", "go", [GO, b, str(n)], "0", 1))
        rs.append(case("single", f"{b} {n}", "lean", [LEAN, b, str(n)], "0", 1))
        if b in tuned:
            rs.append(case("single", f"{b} {n}", "lean, tuned", [LEAN, b + "-tuned", str(n)], "0", 1))
    return rs


def concurrent():
    ncpu = os.cpu_count() or 1
    widths = [w for w in (1, 2, 4, 8, 16, 32) if w <= ncpu]
    mandel = 400 if quick else 4000
    sky = 10_000 if quick else 1_000_000
    pp_fast, pp_slow = (10_000, 1_000) if quick else (1_000_000, 100_000)
    ring_hops = 10 if quick else 1000
    rs = []
    for w in widths:
        cpus = f"0-{w - 1}"
        rs.append(case("mandelbrot", f"{mandel}, {w} cpus", "go", [GO, "mandelbrot", str(mandel), str(w)], cpus, w))
        rs.append(case("mandelbrot", f"{mandel}, {w} cpus", "lean, tuned", [LEAN, "mandelbrot-tuned", str(mandel), str(w)], cpus, w))
    for w in (1, widths[-1]):
        cpus = f"0-{w - 1}"
        rs.append(case("skynet", f"{sky}, {w} cpus", "go", [GO, "skynet", str(sky)], cpus, w))
        rs.append(case("skynet", f"{sky}, {w} cpus", "lean tasks", [PAR, "skynet", str(sky)], cpus, w))
    two = "0-1"
    rs.append(case("ping-pong", f"2 actors", "go", [GO, "ring", "2", "1", str(pp_fast)], two, 2, pp_fast))
    rs.append(case("ping-pong", f"2 actors", "lean tasks", [PAR, "ring-tasks", "2", "1", str(pp_slow)], two, 2, pp_slow))
    rs.append(case("ping-pong", f"2 actors", "lean threads", [PAR, "ring-threads", "2", "1", str(pp_slow)], two, 2, pp_slow))
    rs.append(case("ping-pong", f"2 actors", "lanes, 1 core", [PAR, "ring-cores", "2", "1", str(pp_fast), "1"], two, 2, pp_fast))
    rs.append(case("ping-pong", f"2 actors", "lanes, 2 cores", [PAR, "ring-cores", "2", "1", str(pp_slow), "2"], two, 2, pp_slow))
    msgs = 1000 * ring_hops
    for w in (1, widths[-1]):
        cpus = f"0-{w - 1}"
        name = f"1000 actors, {w} cpus"
        rs.append(case("ring", name, "go", [GO, "ring", "1000", "1000", str(ring_hops)], cpus, w, msgs))
        rs.append(case("ring", name, "lean tasks", [PAR, "ring-tasks", "1000", "1000", str(ring_hops)], cpus, w, msgs))
    for w in widths:
        cpus = f"0-{w - 1}"
        name = f"1000 actors, {w} cpus"
        rs.append(case("ring", name, f"lanes, {w} cores", [PAR, "ring-cores", "1000", "1000", str(ring_hops), str(w), "1"], cpus, w, msgs))
        if w > 1:
            rs.append(case("ring", name, f"lanes, {w} cores, spread", [PAR, "ring-cores", "1000", "1000", str(ring_hops), str(w), "0"], cpus, w, msgs))
    return rs


def table(rs):
    lines = ["| group | case | implementation | median ms | spread | per message |", "| --- | --- | --- | ---: | ---: | ---: |"]
    for r in rs:
        per = f"{r['median_ms'] * 1e6 / r['per']:.0f} ns" if "per" in r else ""
        lines.append(f"| {r['group']} | {r['name']} | {r['impl']} | {r['median_ms']:.1f} | {r['spread']*100:.0f}% | {per} |")
    return "\n".join(lines)


def main():
    build()
    rs = single() + concurrent()
    commit = subprocess.run(["git", "rev-parse", "--short=12", "HEAD"], cwd=HERE, capture_output=True, text=True).stdout.strip()
    cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "?")
    head = f"{datetime.date.today()}, commit {commit}, {os.cpu_count()} CPUs ({cpu}), {runs} runs a case, medians.\n\n"
    md = head + table(rs) + "\n"
    print("\n" + md)
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    stem = os.path.join(HERE, "results", f"{datetime.date.today()}-{commit}-lang")
    open(stem + ".md", "w").write(md)
    json.dump(rs, open(stem + ".json", "w"), indent=1)


main()
