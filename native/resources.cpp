/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Process observations for Lanes.Web.IO.Cores. Called only at scrape time and on
C++ termination. The latter must work without Lean, its executor or its logger.
*/
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <lean/lean.h>
#include <exception>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <libproc.h>
#endif
#if defined(__APPLE__) || defined(__GLIBC__)
#include <dlfcn.h>
#include <execinfo.h>
#endif

namespace {
using Sample = void (*)(void *, const char *, const char *, uint64_t);

#ifdef __linux__
// Procfs and cgroup files report length zero. Never parse a truncated record.
bool read_small(const char *path, char *buf, size_t cap) {
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return false;
    size_t used = 0;
    while (used < cap) {
        ssize_t n = read(fd, buf + used, cap - used);
        if (n <= 0) {
            close(fd);
            buf[used] = '\0';
            return n == 0 && used != 0;
        }
        used += static_cast<size_t>(n);
    }
    close(fd);
    return false;
}

void number(Sample emit, void *ctx, const char *text, const char *name,
            const char *help, uint64_t scale = 1) {
    while (*text == ' ' || *text == '\t') ++text;
    if (*text < '0' || *text > '9') return; // Includes unlimited ("max").
    // Lean's Linux sysroot may predate the host libc's C23 strtoull symbol.
    const char *end = text;
    uint64_t n = 0;
    do {
        unsigned digit = *end++ - '0';
        if (n > (UINT64_MAX - digit) / 10) return;
        n = n * 10 + digit;
    } while (*end >= '0' && *end <= '9');
    if (n > UINT64_MAX / scale) return;
    while (*end == ' ' || *end == '\t') ++end;
    if (scale == 1024) {
        if (strncmp(end, "kB", 2)) return;
        end += 2;
    }
    if (*end == '\0' || *end == '\n') emit(ctx, name, help, n * scale);
}

void cgroup(Sample emit, void *ctx) {
    char group[PATH_MAX], path[PATH_MAX], value[64];
    if (!read_small("/proc/self/cgroup", group, sizeof group)) return;
    char *line = group;
    while (line && strncmp(line, "0::/", 4) != 0) {
        line = strchr(line, '\n');
        if (line) ++line;
    }
    if (!line) return;
    line += 3;
    line[strcspn(line, "\n")] = '\0';
    size_t path_size = strlen(line);
    if (strstr(line, "/../") || (path_size >= 3 && !strcmp(line + path_size - 3, "/.."))) return;
    auto field = [&](const char *file, const char *name, const char *help) {
        int len = snprintf(path, sizeof path, "/sys/fs/cgroup%s/%s", line, file);
        if (len > 0 && static_cast<size_t>(len) < sizeof path && read_small(path, value, sizeof value))
            number(emit, ctx, value, name, help);
    };
    field("pids.current", "cgroup_pids_current", "Tasks charged to the current cgroup.");
    field("pids.max", "cgroup_pids_limit", "Finite task limit on the current cgroup.");
    field("memory.current", "cgroup_memory_bytes", "Memory charged to the current cgroup.");
    field("memory.max", "cgroup_memory_limit_bytes", "Finite memory limit on the current cgroup.");
}
#endif

void snapshot(Sample emit, void *ctx) {
    const char *threads = "Current OS threads in this process.";
    const char *rss = "Resident memory of this process in bytes.";
    const char *virt = "Virtual address space of this process in bytes.";
#ifdef __linux__
    char buf[16384];
    if (read_small("/proc/self/status", buf, sizeof buf)) {
        for (char *p = buf; p; ) {
            if (!strncmp(p, "Threads:", 8)) number(emit, ctx, p+8, "process_threads", threads);
            if (!strncmp(p, "VmRSS:", 6)) number(emit, ctx, p+6, "process_resident_memory_bytes", rss, 1024);
            if (!strncmp(p, "VmSize:", 7)) number(emit, ctx, p+7, "process_virtual_memory_bytes", virt, 1024);
            p = strchr(p, '\n');
            if (p) ++p;
        }
    }
    cgroup(emit, ctx);
#elif defined(__APPLE__)
    struct proc_taskinfo info;
    if (proc_pidinfo(getpid(), PROC_PIDTASKINFO, 0, &info, sizeof info) == sizeof info) {
        emit(ctx, "process_threads", threads, info.pti_threadnum);
        emit(ctx, "process_resident_memory_bytes", rss, info.pti_resident_size);
        emit(ctx, "process_virtual_memory_bytes", virt, info.pti_virtual_size);
    }
#else
    (void)threads; (void)rss; (void)virt;
#endif
    auto limit = [&](int resource, const char *name, const char *help) {
        struct rlimit lim;
        if (getrlimit(resource, &lim) == 0 && lim.rlim_cur != RLIM_INFINITY)
            emit(ctx, name, help, lim.rlim_cur);
    };
    limit(RLIMIT_NPROC, "process_nproc_limit", "Finite soft process limit for the real user ID.");
    limit(RLIMIT_AS, "process_address_space_limit_bytes", "Finite soft process address space limit.");
    limit(RLIMIT_STACK, "process_stack_limit_bytes", "Soft main stack limit, distinct from Lean worker stacks.");
}

lean_object *pair(lean_object *a, lean_object *b) {
    lean_object *p = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p, 0, a);
    lean_ctor_set(p, 1, b);
    return p;
}

void append(void *ctx, const char *name, const char *help, uint64_t n) {
    auto out = static_cast<lean_object **>(ctx);
    *out = lean_array_push(*out, pair(lean_mk_string(name), pair(lean_mk_string(help), lean_uint64_to_nat(n))));
}

// This runs in std::terminate, never in a signal handler. Keep the existing
// runtime's exception message and exit semantics. A second failure must not recurse.
// Use compiler atomics so host libstdc++ assertion helpers aren't needed by leanc.
std::terminate_handler previous = nullptr;
pthread_once_t installed = PTHREAD_ONCE_INIT;
// A stalled log collector must not hold up termination. Do one bounded write
// per line and restore the shared file status flags before chaining.
template <typename... Args>
bool line(const char *fmt, Args... args) {
    char buf[512];
    int size = snprintf(buf, sizeof buf, fmt, args...);
    if (size <= 0 || static_cast<size_t>(size) >= sizeof buf) return false;
    int flags = fcntl(STDERR_FILENO, F_GETFL);
    if (flags < 0) return false;
    bool change = !(flags & O_NONBLOCK);
    if (change && fcntl(STDERR_FILENO, F_SETFL, flags | O_NONBLOCK) < 0) return false;
    ssize_t written = write(STDERR_FILENO, buf, static_cast<size_t>(size));
    if (change) (void)fcntl(STDERR_FILENO, F_SETFL, flags);
    return written == size;
}

void diagnostics() {
    // A closed pipe must not bypass the previous handler on this dying thread.
    sigset_t mask;
    sigemptyset(&mask);
    sigaddset(&mask, SIGPIPE);
    if (pthread_sigmask(SIG_BLOCK, &mask, nullptr) != 0) return;
    if (!line("lanes: native termination pid=%ld\n", (long)getpid())) return;
    snapshot([](void *, const char *name, const char *, uint64_t n) {
        line("lanes: %s=%llu\n", name, (unsigned long long)n);
    }, nullptr);
#if defined(__APPLE__) || defined(__GLIBC__)
    void *frames[48];
    int count = backtrace(frames, 48);
    for (int i = 0; i < count; ++i) {
        Dl_info info = {};
        if (!dladdr(frames[i], &info) || !info.dli_fname) continue;
        const char *base = strrchr(info.dli_fname, '/');
        auto offset = (uintptr_t)frames[i] - (uintptr_t)info.dli_fbase;
        if (!line("lanes: frame=%d %.128s+0x%llx %.240s\n", i,
            base ? base+1 : info.dli_fname, (unsigned long long)offset,
            info.dli_sname ? info.dli_sname : "")) break;
    }
#endif
}

void report() noexcept {
    static bool reporting = false;
    if (__atomic_test_and_set(&reporting, __ATOMIC_RELAXED)) abort();
    diagnostics();
    if (auto handler = __atomic_load_n(&previous, __ATOMIC_ACQUIRE)) handler();
    abort();
}
void install() {
    __atomic_store_n(&previous, std::set_terminate(report), __ATOMIC_RELEASE);
}
} // namespace

extern "C" LEAN_EXPORT lean_obj_res lanes_process_resources(void) {
    lean_object *out = lean_mk_empty_array();
    snapshot(append, &out);
    return out;
}

extern "C" LEAN_EXPORT lean_obj_res lanes_install_terminate_report(void) {
    pthread_once(&installed, install);
    return lean_box(0);
}
