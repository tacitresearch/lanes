#!/usr/bin/env python3
"""Where a server's CPU goes, from a report of macOS's `sample`:

    sample_shares.py <report> <seconds sampled> <user CPU s> <system CPU s>

`sample` records every thread's stack at each tick, running or not. A stack whose leaf is user
code, or a system call that never sleeps, counts as one tick of CPU for its owner. A stack whose
leaf is a system call that sleeps (a wait on a condition, a lock, `kevent`) is a thread asleep or
a thread in the kernel on its way to or from sleep, and `sample` cannot tell which: the CPU of
those is the process's measured CPU less the ticks counted, and is reported as one line.
"""
import collections
import re
import sys

SLEEPS = {"__psynch_cvwait", "__psynch_mutexwait", "__ulock_wait", "__semwait_signal", "kevent",
          "__select", "poll", "mach_msg2_trap"}
WAKES = {"__psynch_cvsignal", "__psynch_cvbroad", "__psynch_mutexdrop", "__ulock_wake",
         "__psynch_cvclrprepost", "swtch_pri", "thread_switch"}
SOCKET = {"read", "write", "writev", "sendmsg", "recvmsg", "sendto", "recvfrom", "kevent64",
          "accept", "close", "shutdown", "setsockopt", "getsockopt", "fcntl", "ioctl"}

# The first pattern found in a frame's name gives its owner; a frame of none is its caller's.
OWNERS = [
    ("allocating and freeing", r"^_?mi_|^lean_alloc|^lean_free|^lean_dec_ref|^lean_inc_ref|"
                               r"^lean::lean_del|^lean_del|^lean_mark_mt|malloc|^free$|^_platform_mem"),
    ("locks, in user code", r"^_?pthread_|^std::mutex|^std::condition_variable|^std::__1::mutex"),
    ("Lean's task manager", r"lean::task_manager|^lean_task_|lean::task_|^lean_io_bind_task|"
                            r"^lean_io_map_task|^lean_io_as_task|^lean_io_promise|^lean_io_wait|"
                            r"^lean_io_get_task_state|lean::lthread"),
    ("libuv and Lean's event loop", r"^uv_|^uv__|lean::event_loop|^lean_uv_"),
]
LEAN_OWNERS = [
    ("the PostgreSQL client, driver and pool", r"Lanes_Postgres|Lanes_Db_|Lanes_Pool"),
    ("HTTP: reading, writing, the connection", r"Lanes_Http|Lanes_Web"),
    ("the runtime: scheduler, gate, actors", r"Lanes_Runtime|Lanes_Sched|Lanes_Parker|lanes_park|Lanes_block"),
    ("Std.Async", r"Std_Async|Std_Internal_IO_Async|Std_Internal_UV|Std_Net"),
]


def stacks(path):
    """(thread, frames from its root to the leaf, ticks in that leaf itself), and the ticks a thread."""
    lines = open(path).read().split("\n")
    out, stack, ticks, thread = [], [], 0, None

    def close(depth):
        while stack and stack[-1][0] >= depth:
            _, name, count, below = stack.pop()
            if count > below:
                out.append((thread, [frame[1] for frame in stack] + [name], count - below))

    for line in lines[lines.index("Call graph:") + 1:]:
        match = re.match(r"^([ +!:|]*?)(\d+) (.*)$", line)
        if not match:
            if not line.strip():
                break
            continue
        depth, count, rest = len(match.group(1)), int(match.group(2)), match.group(3)
        close(depth)
        if rest.startswith("Thread_"):
            ticks = max(ticks, count)
            thread = rest.split()[0]
            stack.append([depth, "", count, 0])
            continue
        stack[-1][3] += count
        stack.append([depth, re.sub(r"\s+\(in .*$", "", rest), count, 0])
    close(-1)
    return out, ticks


def lean_owner(name):
    found = [(m.start(), owner) for owner, pattern in LEAN_OWNERS for m in [re.search(pattern, name)] if m]
    return min(found)[1] if found else None


def subsystem(frames):
    """Whose lock or condition a thread-switching system call is on."""
    for frame in reversed(frames):
        for name, pattern in [
            ("the event loop's lock", r"lean::event_loop|^uv_"),
            ("the task manager's lock and conditions", r"task_manager|^lean_task_|^lean_io_"),
            ("the runtime's parks", r"lanes_park|lanes_unpark|Lanes_Parker"),
        ]:
            if re.search(pattern, frame):
                return name
    return "other"


def thread_kind(frames):
    text = " ".join(frames)
    for name, pattern in [
        ("the thread in IO.wait, woken when any task ends", r"task_manager::wait_for"),
        ("task worker", r"task_manager::spawn_worker"),
        ("the event loop", r"lean::event_loop::start"),
    ]:
        if re.search(pattern, text):
            return name
    return None


def owner(frames):
    leaf = frames[-1]
    if leaf in WAKES:
        return "kernel: waking a thread, on " + subsystem(frames)
    if leaf in SOCKET:
        return "kernel: sockets"
    for name, pattern in OWNERS:
        if re.search(pattern, leaf):
            return name
    for frame in reversed(frames):
        for name, pattern in OWNERS[2:]:
            if re.search(pattern, frame):
                return name
        if lean_owner(frame):
            return lean_owner(frame)
    return "other"


def main():
    report, seconds, user_s, system_s = sys.argv[1], *map(float, sys.argv[2:5])
    found, ticks = stacks(report)
    tick_s = seconds / ticks
    cpu = collections.Counter()
    queued = collections.Counter()
    kind = {}
    state = collections.defaultdict(collections.Counter)
    for thread, frames, count in found:
        kind[thread] = thread_kind(frames) or kind.get(thread)
        if frames[-1] == "__psynch_mutexwait":
            queued[subsystem(frames)] += count
            state[thread]["queued"] += count
        elif frames[-1] in SLEEPS:
            state[thread]["asleep"] += count
        else:
            state[thread]["running"] += count
            cpu[owner(frames)] += count * tick_s
    measured = user_s + system_s
    cpu["kernel: putting threads to sleep and switching to them"] = measured - sum(cpu.values())
    print(f"{ticks} ticks a thread over {seconds:.1f} s; measured CPU {user_s:.2f} s user, {system_s:.2f} s system")
    print("\nShare of the server's CPU:")
    for name, value in cpu.most_common():
        print(f"  {100 * value / measured:5.1f}%  {name}")
    print("\nThreads queued for a lock, on average:")
    for name, count in queued.most_common():
        print(f"  {count / ticks:5.2f}  {name}")
    print("\nA thread's ticks, % running or in a system call that never sleeps, queued for a lock, asleep:")
    kinds = collections.defaultdict(collections.Counter)
    for thread, counts in state.items():
        kinds[kind[thread] or "other"].update(counts, threads=1)
    for name, counts in kinds.items():
        total = counts["running"] + counts["queued"] + counts["asleep"]
        print(f"  {100 * counts['running'] / total:5.1f} {100 * counts['queued'] / total:5.1f} "
              f"{100 * counts['asleep'] / total:5.1f}  {counts['threads']} x {name}")


if __name__ == "__main__":
    main()
