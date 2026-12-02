/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

What a readiness loop of a thread's own needs of the operating system: non-blocking TCP sockets,
which of them may be read or written (epoll on Linux, kqueue elsewhere, both edge-triggered),
and a pipe one thread gives sockets to another through.
It moves bytes and reports readiness, and decides nothing. Declared in
`Lanes/Lib/Net/IO/Loop.lean`; arguments are borrowed unless said.
*/
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <stdint.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/resource.h>
#include <unistd.h>
#include <lean/lean.h>
#ifdef __linux__
#include <sched.h>
#include <sys/epoll.h>
#else
#include <sys/event.h>
#endif

#define LOOP_FAILED 0xFFFFFFFFu
#define LOOP_EVENTS 256
#define LOOP_READABLE 1
#define LOOP_WRITABLE 2
#define LOOP_HUNG_UP 4
#define LOOP_ENDED 0xFFFFFFFDu
#define LOOP_UNACCEPTED 0xFFFFFFFEu
#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif

static int loop_prepare(int fd) {
    int one = 1;
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags < 0 || fcntl(fd, F_SETFL, flags | O_NONBLOCK) < 0) return -1;
    fcntl(fd, F_SETFD, FD_CLOEXEC);
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
#ifdef SO_NOSIGPIPE
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
#endif
    return 0;
}

static struct sockaddr_in loop_address(uint32_t ipv4, uint16_t port) {
    struct sockaddr_in a;
    memset(&a, 0, sizeof a);
    a.sin_family = AF_INET;
    a.sin_addr.s_addr = htonl(ipv4);
    a.sin_port = htons(port);
    return a;
}

LEAN_EXPORT uint32_t lanes_loop_new(void) {
#ifdef __linux__
    int fd = epoll_create1(EPOLL_CLOEXEC);
#else
    int fd = kqueue();
    if (fd >= 0) fcntl(fd, F_SETFD, FD_CLOEXEC);
#endif
    return fd < 0 ? LOOP_FAILED : (uint32_t)fd;
}

/* The CPUs the process may run on. */
LEAN_EXPORT uint32_t lanes_loop_cpus(void) {
#ifdef __linux__
    cpu_set_t allowed;
    if (sched_getaffinity(0, sizeof allowed, &allowed) == 0 && CPU_COUNT(&allowed) > 0)
        return (uint32_t)CPU_COUNT(&allowed);
#endif
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    return n > 0 ? (uint32_t)n : 1;
}

/* The process may have as many files open as its hard limit allows: a connection is one. */
LEAN_EXPORT lean_obj_res lanes_loop_files(void) {
    struct rlimit limit;
    if (getrlimit(RLIMIT_NOFILE, &limit) == 0 && limit.rlim_cur < limit.rlim_max) {
        limit.rlim_cur = limit.rlim_max;
        setrlimit(RLIMIT_NOFILE, &limit);
    }
    return lean_box(0);
}

/* The calling thread runs on the `index`th CPU it is allowed, counted round. */
LEAN_EXPORT uint8_t lanes_loop_pin(uint32_t index) {
#ifdef __linux__
    cpu_set_t allowed, one;
    if (sched_getaffinity(0, sizeof allowed, &allowed) != 0) return 0;
    int count = CPU_COUNT(&allowed);
    if (count == 0) return 0;
    int want = (int)(index % (uint32_t)count);
    for (int cpu = 0; cpu < CPU_SETSIZE; cpu++) {
        if (!CPU_ISSET(cpu, &allowed)) continue;
        if (want-- == 0) {
            CPU_ZERO(&one);
            CPU_SET(cpu, &one);
            return pthread_setaffinity_np(pthread_self(), sizeof one, &one) == 0;
        }
    }
    return 0;
#else
    (void)index;
    return 1;
#endif
}

/* A listening socket. */
LEAN_EXPORT uint32_t lanes_loop_listen(uint32_t ipv4, uint16_t port, uint32_t backlog) {
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) return LOOP_FAILED;
    int one = 1;
    struct sockaddr_in a = loop_address(ipv4, port);
    if (setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one) != 0
        || bind(fd, (struct sockaddr *)&a, sizeof a) != 0
        || listen(fd, (int)backlog) != 0
        || loop_prepare(fd) != 0) {
        close(fd);
        return LOOP_FAILED;
    }
    return (uint32_t)fd;
}

/* The port a socket is bound to, 0 if it has none. */
LEAN_EXPORT uint16_t lanes_loop_port(uint32_t fd) {
    struct sockaddr_in a;
    socklen_t size = sizeof a;
    if (getsockname((int)fd, (struct sockaddr *)&a, &size) != 0) return 0;
    return ntohs(a.sin_port);
}

/* The address of a socket's peer: 4 bytes, 16 for IPv6, none if it cannot be told. */
LEAN_EXPORT lean_obj_res lanes_loop_peer(uint32_t fd) {
    struct sockaddr_storage a;
    socklen_t size = sizeof a;
    const void *from = NULL;
    size_t n = 0;
    if (getpeername((int)fd, (struct sockaddr *)&a, &size) == 0) {
        if (a.ss_family == AF_INET) { from = &((struct sockaddr_in *)&a)->sin_addr; n = 4; }
        else if (a.ss_family == AF_INET6) { from = &((struct sockaddr_in6 *)&a)->sin6_addr; n = 16; }
    }
    lean_object *out = lean_alloc_sarray(1, n, n);
    if (n) memcpy(lean_sarray_cptr(out), from, n);
    return out;
}

/* The next connection waiting on a listening socket, LOOP_FAILED when none is, or
   LOOP_UNACCEPTED when the system could not give one: no file or no memory is left, or the
   listener is not one. */
/* An error of one connection that is already gone, which accept(2) says to retry. */
static int accept_again(int error) {
    switch (error) {
    case EINTR: case ECONNABORTED: case EPROTO: case ENETDOWN: case ENETUNREACH:
    case EHOSTDOWN: case EHOSTUNREACH: case ENOPROTOOPT: case EOPNOTSUPP:
#ifdef ENONET
    case ENONET:
#endif
        return 1;
    default:
        return 0;
    }
}

LEAN_EXPORT uint32_t lanes_loop_accept(uint32_t listener) {
    for (int tries = 0; tries < 16; tries++) {
#ifdef __linux__
        int fd = accept4((int)listener, NULL, NULL, SOCK_NONBLOCK | SOCK_CLOEXEC);
        if (fd >= 0) {
            int one = 1;
            setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
            return (uint32_t)fd;
        }
#else
        int fd = accept((int)listener, NULL, NULL);
        if (fd >= 0) {
            if (loop_prepare(fd) == 0) return (uint32_t)fd;
            close(fd);
            continue;
        }
#endif
        if (accept_again(errno)) continue;
        return errno == EAGAIN || errno == EWOULDBLOCK ? LOOP_FAILED : LOOP_UNACCEPTED;
    }
    return LOOP_UNACCEPTED;
}

/* A pipe: its reading end in the low 32 bits and its writing end above, or UINT64_MAX. */
LEAN_EXPORT uint64_t lanes_loop_pipe(void) {
    int ends[2];
    if (pipe(ends) != 0) return UINT64_MAX;
    for (int i = 0; i < 2; i++) {
        int flags = fcntl(ends[i], F_GETFL, 0);
        if (flags < 0 || fcntl(ends[i], F_SETFL, flags | O_NONBLOCK) < 0) {
            close(ends[0]);
            close(ends[1]);
            return UINT64_MAX;
        }
        fcntl(ends[i], F_SETFD, FD_CLOEXEC);
    }
    return (uint64_t)(uint32_t)ends[1] << 32 | (uint32_t)ends[0];
}

/* Whether the pipe took `socket`: it does not when it is full or cannot be written. A write
   of 4 bytes to a pipe is whole or not at all (PIPE_BUF), so a reader finds whole numbers. */
LEAN_EXPORT uint8_t lanes_loop_give(uint32_t pipe, uint32_t socket) {
    ssize_t n;
    do { n = write((int)pipe, &socket, sizeof socket); } while (n < 0 && errno == EINTR);
    return n == sizeof socket;
}

/* The next socket given through the pipe, LOOP_FAILED when none waits, or LOOP_ENDED when none
   waits and the writing end is closed. */
LEAN_EXPORT uint32_t lanes_loop_receive(uint32_t pipe) {
    uint32_t socket;
    ssize_t n;
    do { n = read((int)pipe, &socket, sizeof socket); } while (n < 0 && errno == EINTR);
    if (n == sizeof socket) return socket;
    return n == 0 ? LOOP_ENDED : LOOP_FAILED;
}

/* Starts connecting to an address of 4 bytes, or 16 for IPv6. The socket is writable once it is
   connected, and a write to one that could not connect says it is broken. */
LEAN_EXPORT uint32_t lanes_loop_connect(b_lean_obj_arg address, uint16_t port) {
    struct sockaddr_storage to;
    socklen_t size;
    memset(&to, 0, sizeof to);
    if (lean_sarray_size(address) == 4) {
        struct sockaddr_in *a = (struct sockaddr_in *)&to;
        a->sin_family = AF_INET;
        memcpy(&a->sin_addr, lean_sarray_cptr(address), 4);
        a->sin_port = htons(port);
        size = sizeof *a;
    } else if (lean_sarray_size(address) == 16) {
        struct sockaddr_in6 *a = (struct sockaddr_in6 *)&to;
        a->sin6_family = AF_INET6;
        memcpy(&a->sin6_addr, lean_sarray_cptr(address), 16);
        a->sin6_port = htons(port);
        size = sizeof *a;
    } else return LOOP_FAILED;
    int fd = socket(to.ss_family, SOCK_STREAM, 0);
    if (fd < 0) return LOOP_FAILED;
    if (loop_prepare(fd) != 0) { close(fd); return LOOP_FAILED; }
    int r;
    do { r = connect(fd, (struct sockaddr *)&to, size); } while (r != 0 && errno == EINTR);
    if (r != 0 && errno != EINPROGRESS) { close(fd); return LOOP_FAILED; }
    return (uint32_t)fd;
}

/* From now on the loop reports each time `fd` becomes readable or writable. */
LEAN_EXPORT uint8_t lanes_loop_add(uint32_t loop, uint32_t fd) {
#ifdef __linux__
    struct epoll_event e;
    memset(&e, 0, sizeof e);
    e.events = EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET;
    e.data.u64 = fd;
    return epoll_ctl((int)loop, EPOLL_CTL_ADD, (int)fd, &e) == 0;
#else
    struct kevent changes[2];
    EV_SET(&changes[0], fd, EVFILT_READ, EV_ADD | EV_CLEAR, 0, 0, NULL);
    EV_SET(&changes[1], fd, EVFILT_WRITE, EV_ADD | EV_CLEAR, 0, 0, NULL);
    return kevent((int)loop, changes, 2, NULL, 0, NULL) == 0;
#endif
}

/* No more is written to the socket: its peer reads the end after what was written. */
LEAN_EXPORT lean_obj_res lanes_loop_shutdown(uint32_t fd) {
    shutdown((int)fd, SHUT_WR);
    return lean_box(0);
}

/* Closing a socket takes it out of its loop. */
LEAN_EXPORT lean_obj_res lanes_loop_close(uint32_t fd) {
    close((int)fd);
    return lean_box(0);
}

/* Waits at most `timeout_ms` and writes what is ready into `events`, which it owns: 8 bytes
   each, the socket's number shifted left by 8 over LOOP_READABLE, LOOP_WRITABLE and
   LOOP_HUNG_UP. A socket that failed or whose peer sends no more is reported readable and hung
   up: its end comes after what is left to read. */
LEAN_EXPORT lean_obj_res lanes_loop_wait(uint32_t loop, lean_obj_arg events, uint32_t timeout_ms) {
    if (!lean_is_exclusive(events) || lean_sarray_capacity(events) < 8 * LOOP_EVENTS) {
        lean_dec(events);
        events = lean_alloc_sarray(1, 0, 8 * LOOP_EVENTS);
    }
    uint8_t *out = lean_sarray_cptr(events);
    int n;
#ifdef __linux__
    struct epoll_event ready[LOOP_EVENTS];
    int wait_ms = timeout_ms > 2147483647u ? 2147483647 : (int)timeout_ms;
    n = epoll_wait((int)loop, ready, LOOP_EVENTS, wait_ms);
    for (int i = 0; i < n; i++) {
        uint32_t got = ready[i].events;
        uint64_t flags = 0;
        if (got & EPOLLIN) flags |= LOOP_READABLE;
        if (got & (EPOLLRDHUP | EPOLLHUP | EPOLLERR)) flags |= LOOP_READABLE | LOOP_HUNG_UP;
        if (got & EPOLLOUT) flags |= LOOP_WRITABLE;
        uint64_t val = ready[i].data.u64 << 8 | flags;
        memcpy(out + 8 * (size_t)i, &val, sizeof val);
    }
#else
    struct kevent ready[LOOP_EVENTS];
    struct timespec t = { timeout_ms / 1000, (long)(timeout_ms % 1000) * 1000000 };
    n = kevent((int)loop, NULL, 0, ready, LOOP_EVENTS, &t);
    for (int i = 0; i < n; i++) {
        uint64_t val = (uint64_t)ready[i].ident << 8
            | (ready[i].filter == EVFILT_WRITE ? LOOP_WRITABLE : LOOP_READABLE)
            | (ready[i].flags & (EV_EOF | EV_ERROR) ? LOOP_READABLE | LOOP_HUNG_UP : 0);
        memcpy(out + 8 * (size_t)i, &val, sizeof val);
    }
#endif
    lean_sarray_set_size(events, n > 0 ? 8 * (size_t)n : 0);
    return events;
}

LEAN_EXPORT uint64_t lanes_loop_event(b_lean_obj_arg events, size_t index) {
    size_t size = lean_sarray_size(events);
    if (index >= size / 8) return 0;
    uint64_t e;
    memcpy(&e, lean_sarray_cptr(events) + 8 * index, sizeof e);
    return e;
}

static _Thread_local uint8_t loop_buffer[65536];

/* `Loop.Read`: `bytes` holds what was read, at most `max` bytes and 65536; `again` when
   nothing is there to read yet; `ended` when the peer sends no more; `broken`. */
LEAN_EXPORT lean_obj_res lanes_loop_read(uint32_t fd, size_t max) {
    if (max > sizeof loop_buffer) max = sizeof loop_buffer;
    ssize_t n;
    do { n = recv((int)fd, loop_buffer, max, 0); } while (n < 0 && errno == EINTR);
    if (n > 0) {
        lean_object *bytes = lean_alloc_sarray(1, (size_t)n, (size_t)n);
        memcpy(lean_sarray_cptr(bytes), loop_buffer, (size_t)n);
        lean_object *r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, bytes);
        return r;
    }
    if (n == 0) return lean_box(2);
    return lean_box(errno == EAGAIN || errno == EWOULDBLOCK ? 1 : 3);
}

/* How many bytes of `bytes` from `from` the socket took, 0 when it takes none now;
   `UINT64_MAX` when it is broken. */
LEAN_EXPORT uint64_t lanes_loop_write(uint32_t fd, b_lean_obj_arg bytes, size_t from) {
    size_t size = lean_sarray_size(bytes);
    if (from >= size) return 0;
    ssize_t n;
    do {
        n = send((int)fd, lean_sarray_cptr(bytes) + from, size - from, MSG_NOSIGNAL);
    } while (n < 0 && errno == EINTR);
    if (n >= 0) return (uint64_t)n;
    return errno == EAGAIN || errno == EWOULDBLOCK ? 0 : UINT64_MAX;
}
