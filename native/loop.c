/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

What a readiness loop of a thread's own needs of the operating system: non-blocking TCP sockets,
which of them may be read or written (epoll on Linux, kqueue on BSD/macOS, wepoll/IOCP on
Windows), and a pipe one thread gives sockets to another through.
It moves bytes and reports readiness, and decides nothing. Declared in
`Lanes/Lib/Net/IO/Loop.lean`; arguments are borrowed unless said.
*/
#define LOOP_FAILED 0xFFFFFFFFu
#define LOOP_EVENTS 256
#define LOOP_READABLE 1
#define LOOP_WRITABLE 2
#define LOOP_HUNG_UP 4
#define LOOP_ENDED 0xFFFFFFFDu
#define LOOP_UNACCEPTED 0xFFFFFFFEu

#ifdef _WIN32
#include "wepoll.h"
#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <lean/lean.h>

typedef enum { WIN_FREE = 0, WIN_SOCKET = 1, WIN_LOOP = 2 } win_kind;
typedef struct {
    win_kind kind;
    uint32_t gen;
    SOCKET sock;
    HANDLE ep;
    uint32_t loop_id;
    uint32_t loop_gen;
    uint8_t in_loop;
    uint8_t want_read;
    uint8_t want_write;
    uint8_t pipe_busy;
} win_slot;

static INIT_ONCE lanes_wsa_once = INIT_ONCE_STATIC_INIT;
static SRWLOCK lanes_table_lock = SRWLOCK_INIT;
static win_slot *lanes_table = NULL;
static size_t lanes_table_cap = 0;

static BOOL CALLBACK lanes_wsa_startup(PINIT_ONCE o, PVOID p, PVOID *c) {
    (void)o; (void)p; (void)c;
    WSADATA wsa;
    WSAStartup(MAKEWORD(2, 2), &wsa);
    return TRUE;
}

static void lanes_wsa_init(void) {
    InitOnceExecuteOnce(&lanes_wsa_once, lanes_wsa_startup, NULL, NULL);
}

static int win_prepare(SOCKET s) {
    u_long nb = 1;
    if (ioctlsocket(s, FIONBIO, &nb) != 0) return -1;
    int one = 1;
    setsockopt(s, IPPROTO_TCP, TCP_NODELAY, (const char *)&one, sizeof one);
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

static uint32_t win_alloc_slot_locked(void) {
    for (size_t i = 1; i < lanes_table_cap; i++) {
        if (lanes_table[i].kind == WIN_FREE) return (uint32_t)i;
    }
    size_t next = lanes_table_cap ? lanes_table_cap * 2 : 256;
    if (next > (1u << 20)) return LOOP_FAILED;
    win_slot *grown = realloc(lanes_table, next * sizeof *grown);
    if (!grown) return LOOP_FAILED;
    size_t start = lanes_table_cap ? lanes_table_cap : 1;
    memset(grown + lanes_table_cap, 0, (next - lanes_table_cap) * sizeof *grown);
    lanes_table = grown;
    lanes_table_cap = next;
    return (uint32_t)start;
}

static uint32_t win_alloc_socket(SOCKET s, uint8_t want_write) {
    AcquireSRWLockExclusive(&lanes_table_lock);
    uint32_t id = win_alloc_slot_locked();
    if (id != LOOP_FAILED) {
        lanes_table[id].kind = WIN_SOCKET;
        lanes_table[id].sock = s;
        lanes_table[id].ep = NULL;
        lanes_table[id].loop_id = 0;
        lanes_table[id].loop_gen = 0;
        lanes_table[id].in_loop = 0;
        lanes_table[id].want_read = 1;
        lanes_table[id].want_write = want_write;
        lanes_table[id].pipe_busy = 0;
    }
    ReleaseSRWLockExclusive(&lanes_table_lock);
    return id;
}

static SOCKET win_get_sock(uint32_t id) {
    SOCKET s = INVALID_SOCKET;
    AcquireSRWLockShared(&lanes_table_lock);
    if (id < lanes_table_cap && lanes_table[id].kind == WIN_SOCKET) s = lanes_table[id].sock;
    ReleaseSRWLockShared(&lanes_table_lock);
    return s;
}

static uint8_t win_set_interest(uint32_t id, int check_gen, uint32_t expected_gen,
                                int set_read, uint8_t wr, int set_write, uint8_t ww) {
    HANDLE ep = NULL;
    SOCKET s = INVALID_SOCKET;
    uint32_t sgen = 0;
    uint32_t events = 0;
    uint8_t prev_write = 0;
    int changed = 0;
    AcquireSRWLockExclusive(&lanes_table_lock);
    if (id < lanes_table_cap && lanes_table[id].kind == WIN_SOCKET
        && (!check_gen || lanes_table[id].gen == expected_gen)) {
        win_slot *slot = &lanes_table[id];
        prev_write = slot->want_write;
        uint8_t next_r = set_read ? wr : slot->want_read;
        uint8_t next_w = set_write ? ww : slot->want_write;
        if (next_r != slot->want_read || next_w != slot->want_write) {
            slot->want_read = next_r;
            slot->want_write = next_w;
            if (slot->in_loop && slot->loop_id < lanes_table_cap
                && lanes_table[slot->loop_id].kind == WIN_LOOP
                && lanes_table[slot->loop_id].gen == slot->loop_gen) {
                ep = lanes_table[slot->loop_id].ep;
                s = slot->sock;
                sgen = slot->gen;
                if (next_r) events |= EPOLLIN | EPOLLRDHUP;
                if (next_w) events |= EPOLLOUT;
                changed = 1;
            }
        }
    }
    ReleaseSRWLockExclusive(&lanes_table_lock);
    if (changed && ep && s != INVALID_SOCKET) {
        struct epoll_event ev;
        memset(&ev, 0, sizeof ev);
        ev.events = events;
        ev.data.u64 = ((uint64_t)sgen << 32) | (uint64_t)id;
        epoll_ctl(ep, EPOLL_CTL_MOD, s, &ev);
    }
    return prev_write;
}

LEAN_EXPORT uint32_t lanes_loop_new(void) {
    lanes_wsa_init();
    HANDLE ep = epoll_create1(0);
    if (!ep) return LOOP_FAILED;
    AcquireSRWLockExclusive(&lanes_table_lock);
    uint32_t id = win_alloc_slot_locked();
    if (id != LOOP_FAILED) {
        lanes_table[id].kind = WIN_LOOP;
        lanes_table[id].sock = INVALID_SOCKET;
        lanes_table[id].ep = ep;
        lanes_table[id].in_loop = 0;
        lanes_table[id].want_read = 0;
        lanes_table[id].want_write = 0;
    }
    ReleaseSRWLockExclusive(&lanes_table_lock);
    if (id == LOOP_FAILED) epoll_close(ep);
    return id;
}

LEAN_EXPORT uint32_t lanes_loop_cpus(void) {
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    return si.dwNumberOfProcessors > 0 ? (uint32_t)si.dwNumberOfProcessors : 1;
}

/* The CPUs the calling thread may run on. Windows gives a thread's mask only as what setting
   one replaces: the process's is set, and what it replaced put back. */
LEAN_EXPORT uint32_t lanes_loop_thread_cpus(void) {
    DWORD_PTR proc_mask = 0, sys_mask = 0;
    if (!GetProcessAffinityMask(GetCurrentProcess(), &proc_mask, &sys_mask) || proc_mask == 0)
        return lanes_loop_cpus();
    DWORD_PTR was = SetThreadAffinityMask(GetCurrentThread(), proc_mask);
    if (was == 0) return lanes_loop_cpus();
    SetThreadAffinityMask(GetCurrentThread(), was);
    uint32_t count = 0;
    for (int bit = 0; bit < (int)(sizeof(DWORD_PTR) * 8); bit++) {
        if (was & ((DWORD_PTR)1 << bit)) count++;
    }
    return count > 0 ? count : 1;
}

/* The calling thread may run on every CPU the process may. */
LEAN_EXPORT lean_obj_res lanes_loop_unpin(void) {
    DWORD_PTR proc_mask = 0, sys_mask = 0;
    if (GetProcessAffinityMask(GetCurrentProcess(), &proc_mask, &sys_mask) && proc_mask != 0)
        SetThreadAffinityMask(GetCurrentThread(), proc_mask);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res lanes_loop_files(void) {
    return lean_box(0);
}

LEAN_EXPORT uint8_t lanes_loop_pin(uint32_t index) {
    DWORD_PTR proc_mask = 0, sys_mask = 0;
    if (!GetProcessAffinityMask(GetCurrentProcess(), &proc_mask, &sys_mask) || proc_mask == 0)
        return 0;
    uint32_t count = 0;
    for (int bit = 0; bit < (int)(sizeof(DWORD_PTR) * 8); bit++) {
        if (proc_mask & ((DWORD_PTR)1 << bit)) count++;
    }
    if (count == 0) return 0;
    uint32_t want = index % count;
    for (int bit = 0; bit < (int)(sizeof(DWORD_PTR) * 8); bit++) {
        DWORD_PTR mask = (DWORD_PTR)1 << bit;
        if (!(proc_mask & mask)) continue;
        if (want-- == 0) return SetThreadAffinityMask(GetCurrentThread(), mask) != 0;
    }
    return 0;
}

static uint32_t win_listen_sock(const struct sockaddr *addr, int addrlen, int family, uint32_t backlog) {
    lanes_wsa_init();
    SOCKET s = socket(family, SOCK_STREAM, IPPROTO_TCP);
    if (s == INVALID_SOCKET) return LOOP_FAILED;
    int one = 1;
    if (family == AF_INET6) {
        int zero = 0;
        setsockopt(s, IPPROTO_IPV6, IPV6_V6ONLY, (const char *)&zero, sizeof zero);
    }
    if (setsockopt(s, SOL_SOCKET, SO_EXCLUSIVEADDRUSE, (const char *)&one, sizeof one) != 0
        || bind(s, addr, addrlen) != 0
        || listen(s, (int)backlog) != 0
        || win_prepare(s) != 0) {
        closesocket(s);
        return LOOP_FAILED;
    }
    uint32_t id = win_alloc_socket(s, 0);
    if (id == LOOP_FAILED) closesocket(s);
    return id;
}

LEAN_EXPORT uint32_t lanes_loop_listen(uint32_t ipv4, uint16_t port, uint32_t backlog) {
    struct sockaddr_in a = loop_address(ipv4, port);
    return win_listen_sock((const struct sockaddr *)&a, (int)sizeof a, AF_INET, backlog);
}

LEAN_EXPORT uint8_t lanes_loop_supports_reuseport(void) {
    return 0;
}

LEAN_EXPORT uint32_t lanes_loop_listen_reuseport(uint32_t ipv4, uint16_t port, uint32_t backlog) {
    (void)ipv4; (void)port; (void)backlog;
    return LOOP_FAILED;
}

LEAN_EXPORT uint32_t lanes_loop_listen_addr(b_lean_obj_arg address, uint16_t port, uint32_t backlog) {
    struct sockaddr_storage a;
    int size;
    memset(&a, 0, sizeof a);
    if (lean_sarray_size(address) == 4) {
        struct sockaddr_in *a4 = (struct sockaddr_in *)&a;
        a4->sin_family = AF_INET;
        memcpy(&a4->sin_addr, lean_sarray_cptr(address), 4);
        a4->sin_port = htons(port);
        size = (int)sizeof *a4;
    } else if (lean_sarray_size(address) == 16) {
        struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)&a;
        a6->sin6_family = AF_INET6;
        memcpy(&a6->sin6_addr, lean_sarray_cptr(address), 16);
        a6->sin6_port = htons(port);
        size = (int)sizeof *a6;
    } else return LOOP_FAILED;
    return win_listen_sock((const struct sockaddr *)&a, size, a.ss_family, backlog);
}

LEAN_EXPORT uint16_t lanes_loop_port(uint32_t id) {
    SOCKET s = win_get_sock(id);
    if (s == INVALID_SOCKET) return 0;
    struct sockaddr_storage a;
    int size = (int)sizeof a;
    if (getsockname(s, (struct sockaddr *)&a, &size) != 0) return 0;
    if (a.ss_family == AF_INET) return ntohs(((struct sockaddr_in *)&a)->sin_port);
    if (a.ss_family == AF_INET6) return ntohs(((struct sockaddr_in6 *)&a)->sin6_port);
    return 0;
}

LEAN_EXPORT lean_obj_res lanes_loop_peer(uint32_t id) {
    SOCKET s = win_get_sock(id);
    struct sockaddr_storage a;
    int size = (int)sizeof a;
    const void *from = NULL;
    size_t n = 0;
    if (s != INVALID_SOCKET && getpeername(s, (struct sockaddr *)&a, &size) == 0) {
        if (a.ss_family == AF_INET) { from = &((struct sockaddr_in *)&a)->sin_addr; n = 4; }
        else if (a.ss_family == AF_INET6) { from = &((struct sockaddr_in6 *)&a)->sin6_addr; n = 16; }
    }
    lean_object *out = lean_alloc_sarray(1, n, n);
    if (n) memcpy(lean_sarray_cptr(out), from, n);
    return out;
}

LEAN_EXPORT uint32_t lanes_loop_accept(uint32_t listener) {
    SOCKET ls = win_get_sock(listener);
    if (ls == INVALID_SOCKET) return LOOP_UNACCEPTED;
    for (int tries = 0; tries < 16; tries++) {
        SOCKET s = accept(ls, NULL, NULL);
        if (s != INVALID_SOCKET) {
            if (win_prepare(s) == 0) {
                uint32_t id = win_alloc_socket(s, 0);
                if (id != LOOP_FAILED) return id;
            }
            closesocket(s);
            continue;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR || err == WSAECONNRESET) continue;
        /* Asked again only once none waits. After any other error (no handle or buffer left)
           the connection still waits, and a listener asked again would be ready at once, for
           as long as the error lasts: the acceptor tries again at its next tick. */
        if (err != WSAEWOULDBLOCK) return LOOP_UNACCEPTED;
        win_set_interest(listener, 0, 0, 1, 1, 0, 0);
        return LOOP_FAILED;
    }
    win_set_interest(listener, 0, 0, 1, 1, 0, 0);
    return LOOP_UNACCEPTED;
}

LEAN_EXPORT lean_obj_res lanes_loop_close(uint32_t id);

/* A connected loopback TCP socket pair acting as a non-blocking pipe. */
LEAN_EXPORT uint64_t lanes_loop_pipe(void) {
    lanes_wsa_init();
    SOCKET ls = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
    if (ls == INVALID_SOCKET) return UINT64_MAX;
    int one = 1;
    struct sockaddr_in a = loop_address(0x7F000001u, 0);
    int len = (int)sizeof a;
    if (setsockopt(ls, SOL_SOCKET, SO_EXCLUSIVEADDRUSE, (const char *)&one, sizeof one) != 0
        || bind(ls, (struct sockaddr *)&a, (int)sizeof a) != 0
        || listen(ls, 1) != 0
        || getsockname(ls, (struct sockaddr *)&a, &len) != 0) {
        closesocket(ls);
        return UINT64_MAX;
    }
    SOCKET w = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
    if (w == INVALID_SOCKET || connect(w, (struct sockaddr *)&a, (int)sizeof a) != 0) {
        if (w != INVALID_SOCKET) closesocket(w);
        closesocket(ls);
        return UINT64_MAX;
    }
    SOCKET r = accept(ls, NULL, NULL);
    closesocket(ls);
    struct sockaddr_in wname, rpeer;
    memset(&wname, 0, sizeof wname);
    memset(&rpeer, 0, sizeof rpeer);
    int wlen = (int)sizeof wname, rlen = (int)sizeof rpeer;
    if (r == INVALID_SOCKET
        || getsockname(w, (struct sockaddr *)&wname, &wlen) != 0
        || getpeername(r, (struct sockaddr *)&rpeer, &rlen) != 0
        || wname.sin_family != AF_INET || rpeer.sin_family != AF_INET
        || wname.sin_addr.s_addr != htonl(0x7F000001u)
        || rpeer.sin_addr.s_addr != htonl(0x7F000001u)
        || wname.sin_port != rpeer.sin_port
        || win_prepare(r) != 0 || win_prepare(w) != 0) {
        if (r != INVALID_SOCKET) closesocket(r);
        closesocket(w);
        return UINT64_MAX;
    }
    uint32_t rid = win_alloc_socket(r, 0);
    uint32_t wid = win_alloc_socket(w, 0);
    if (rid == LOOP_FAILED || wid == LOOP_FAILED) {
        if (rid != LOOP_FAILED) lanes_loop_close(rid); else closesocket(r);
        if (wid != LOOP_FAILED) lanes_loop_close(wid); else closesocket(w);
        return UINT64_MAX;
    }
    return ((uint64_t)wid << 32) | (uint64_t)rid;
}

LEAN_EXPORT uint8_t lanes_loop_give(uint32_t pipe, uint32_t socket_id) {
    SOCKET s = INVALID_SOCKET;
    uint32_t gen = 0;
    for (;;) {
        AcquireSRWLockExclusive(&lanes_table_lock);
        if (pipe >= lanes_table_cap || lanes_table[pipe].kind != WIN_SOCKET) {
            ReleaseSRWLockExclusive(&lanes_table_lock);
            return 0;
        }
        if (!lanes_table[pipe].pipe_busy) {
            lanes_table[pipe].pipe_busy = 1;
            s = lanes_table[pipe].sock;
            gen = lanes_table[pipe].gen;
            ReleaseSRWLockExclusive(&lanes_table_lock);
            break;
        }
        ReleaseSRWLockExclusive(&lanes_table_lock);
        SwitchToThread();
    }
    if (s == INVALID_SOCKET) {
        AcquireSRWLockExclusive(&lanes_table_lock);
        if (pipe < lanes_table_cap && lanes_table[pipe].gen == gen) lanes_table[pipe].pipe_busy = 0;
        ReleaseSRWLockExclusive(&lanes_table_lock);
        return 0;
    }
    const char *p = (const char *)&socket_id;
    int sent = 0;
    int timeouts = 0;
    while (sent < (int)sizeof socket_id) {
        int n = send(s, p + sent, (int)sizeof socket_id - sent, 0);
        if (n > 0) {
            sent += n;
            timeouts = 0;
            continue;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            if (sent == 0) break;
            WSAPOLLFD pfd = { s, POLLWRNORM, 0 };
            int pr = WSAPoll(&pfd, 1, 100);
            if (pr == 0) {
                if (++timeouts < 50) continue;
                break;
            }
            if (pr < 0 || (pfd.revents & (POLLERR | POLLHUP | POLLNVAL))) break;
            continue;
        }
        break;
    }
    if (sent > 0 && sent < (int)sizeof socket_id) {
        shutdown(s, SD_BOTH);
    }
    AcquireSRWLockExclusive(&lanes_table_lock);
    if (pipe < lanes_table_cap && lanes_table[pipe].gen == gen) lanes_table[pipe].pipe_busy = 0;
    ReleaseSRWLockExclusive(&lanes_table_lock);
    return (uint8_t)(sent == (int)sizeof socket_id);
}

LEAN_EXPORT uint32_t lanes_loop_receive(uint32_t pipe) {
    SOCKET s = win_get_sock(pipe);
    if (s == INVALID_SOCKET) return LOOP_FAILED;
    uint32_t val = 0;
    int peek;
    do {
        peek = recv(s, (char *)&val, (int)sizeof val, MSG_PEEK);
    } while (peek < 0 && WSAGetLastError() == WSAEINTR);
    if (peek == 0) {
        win_set_interest(pipe, 0, 0, 1, 0, 0, 0);
        return LOOP_ENDED;
    }
    if (peek < (int)sizeof val) {
        win_set_interest(pipe, 0, 0, 1, 1, 0, 0);
        return LOOP_FAILED;
    }
    char *p = (char *)&val;
    int got = 0;
    while (got < (int)sizeof val) {
        int n = recv(s, p + got, (int)sizeof val - got, 0);
        if (n > 0) {
            got += n;
            continue;
        }
        if (n == 0) {
            win_set_interest(pipe, 0, 0, 1, 0, 0, 0);
            return LOOP_ENDED;
        }
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            WSAPOLLFD pfd = { s, POLLRDNORM, 0 };
            int pr = WSAPoll(&pfd, 1, 100);
            if (pr <= 0 || (pfd.revents & (POLLERR | POLLHUP | POLLNVAL))) return LOOP_FAILED;
            continue;
        }
        return LOOP_FAILED;
    }
    return val;
}

LEAN_EXPORT uint32_t lanes_loop_connect(b_lean_obj_arg address, uint16_t port) {
    lanes_wsa_init();
    struct sockaddr_storage to;
    int size;
    memset(&to, 0, sizeof to);
    if (lean_sarray_size(address) == 4) {
        struct sockaddr_in *a = (struct sockaddr_in *)&to;
        a->sin_family = AF_INET;
        memcpy(&a->sin_addr, lean_sarray_cptr(address), 4);
        a->sin_port = htons(port);
        size = (int)sizeof *a;
    } else if (lean_sarray_size(address) == 16) {
        struct sockaddr_in6 *a = (struct sockaddr_in6 *)&to;
        a->sin6_family = AF_INET6;
        memcpy(&a->sin6_addr, lean_sarray_cptr(address), 16);
        a->sin6_port = htons(port);
        size = (int)sizeof *a;
    } else return LOOP_FAILED;
    SOCKET s = socket(to.ss_family, SOCK_STREAM, IPPROTO_TCP);
    if (s == INVALID_SOCKET) return LOOP_FAILED;
    if (win_prepare(s) != 0) { closesocket(s); return LOOP_FAILED; }
    int r = connect(s, (struct sockaddr *)&to, size);
    if (r != 0) {
        int err = WSAGetLastError();
        if (err != WSAEWOULDBLOCK && err != WSAEINPROGRESS && err != WSAEISCONN) {
            closesocket(s);
            return LOOP_FAILED;
        }
    }
    uint32_t id = win_alloc_socket(s, 1);
    if (id == LOOP_FAILED) closesocket(s);
    return id;
}

LEAN_EXPORT uint8_t lanes_loop_add(uint32_t loop, uint32_t fd) {
    HANDLE ep = NULL;
    SOCKET s = INVALID_SOCKET;
    uint32_t lgen = 0, sgen = 0;
    uint8_t ww = 0;
    AcquireSRWLockExclusive(&lanes_table_lock);
    if (loop < lanes_table_cap && lanes_table[loop].kind == WIN_LOOP
        && fd < lanes_table_cap && lanes_table[fd].kind == WIN_SOCKET) {
        ep = lanes_table[loop].ep;
        lgen = lanes_table[loop].gen;
        s = lanes_table[fd].sock;
        sgen = lanes_table[fd].gen;
        lanes_table[fd].want_read = 1;
        ww = lanes_table[fd].want_write;
        lanes_table[fd].in_loop = 1;
        lanes_table[fd].loop_id = loop;
        lanes_table[fd].loop_gen = lgen;
    }
    ReleaseSRWLockExclusive(&lanes_table_lock);
    if (!ep || s == INVALID_SOCKET) return 0;
    struct epoll_event ev;
    memset(&ev, 0, sizeof ev);
    ev.events = EPOLLIN | EPOLLRDHUP | (ww ? EPOLLOUT : 0u);
    ev.data.u64 = ((uint64_t)sgen << 32) | (uint64_t)fd;
    if (epoll_ctl(ep, EPOLL_CTL_ADD, s, &ev) != 0) {
        if (errno != EEXIST || epoll_ctl(ep, EPOLL_CTL_MOD, s, &ev) != 0) {
            AcquireSRWLockExclusive(&lanes_table_lock);
            if (fd < lanes_table_cap && lanes_table[fd].kind == WIN_SOCKET
                && lanes_table[fd].gen == sgen && lanes_table[fd].loop_id == loop
                && lanes_table[fd].loop_gen == lgen) {
                lanes_table[fd].in_loop = 0;
            }
            ReleaseSRWLockExclusive(&lanes_table_lock);
            return 0;
        }
    }
    return 1;
}

LEAN_EXPORT lean_obj_res lanes_loop_shutdown(uint32_t id) {
    SOCKET s = win_get_sock(id);
    if (s != INVALID_SOCKET) shutdown(s, SD_SEND);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res lanes_loop_close(uint32_t id) {
    SOCKET s = INVALID_SOCKET;
    HANDLE sock_ep = NULL;
    HANDLE close_ep = NULL;
    SOCKET stack_socks[256];
    SOCKET *detach = stack_socks;
    size_t detach_len = 0, detach_cap = 256;
    AcquireSRWLockExclusive(&lanes_table_lock);
    if (id < lanes_table_cap) {
        if (lanes_table[id].kind == WIN_SOCKET) {
            s = lanes_table[id].sock;
            if (lanes_table[id].in_loop && lanes_table[id].loop_id < lanes_table_cap
                && lanes_table[lanes_table[id].loop_id].kind == WIN_LOOP
                && lanes_table[lanes_table[id].loop_id].gen == lanes_table[id].loop_gen) {
                sock_ep = lanes_table[lanes_table[id].loop_id].ep;
            }
            lanes_table[id].kind = WIN_FREE;
            lanes_table[id].sock = INVALID_SOCKET;
            lanes_table[id].in_loop = 0;
            lanes_table[id].want_read = 0;
            lanes_table[id].want_write = 0;
            lanes_table[id].pipe_busy = 0;
            lanes_table[id].gen++;
        } else if (lanes_table[id].kind == WIN_LOOP) {
            uint32_t old_gen = lanes_table[id].gen;
            close_ep = lanes_table[id].ep;
            lanes_table[id].kind = WIN_FREE;
            lanes_table[id].ep = NULL;
            lanes_table[id].gen++;
            for (size_t i = 1; i < lanes_table_cap; i++) {
                if (lanes_table[i].kind == WIN_SOCKET && lanes_table[i].in_loop
                    && lanes_table[i].loop_id == id && lanes_table[i].loop_gen == old_gen) {
                    lanes_table[i].in_loop = 0;
                    if (detach_len == detach_cap) {
                        size_t next_cap = detach_cap * 2;
                        SOCKET *grown = detach == stack_socks
                            ? malloc(next_cap * sizeof *grown)
                            : realloc(detach, next_cap * sizeof *grown);
                        if (grown) {
                            if (detach == stack_socks)
                                memcpy(grown, stack_socks, detach_len * sizeof *grown);
                            detach = grown;
                            detach_cap = next_cap;
                        }
                    }
                    if (detach_len < detach_cap) detach[detach_len++] = lanes_table[i].sock;
                }
            }
        }
    }
    ReleaseSRWLockExclusive(&lanes_table_lock);
    if (sock_ep && s != INVALID_SOCKET) epoll_ctl(sock_ep, EPOLL_CTL_DEL, s, NULL);
    if (s != INVALID_SOCKET) closesocket(s);
    if (close_ep) {
        /* Detach every registered socket and drain cancelled AFD_POLL IRPs through IOCP
           before epoll_close, so wepoll's port_delete never frees a sock_state while the
           Windows kernel is still completing NtCancelIoFileEx into its IO_STATUS_BLOCK. */
        for (size_t i = 0; i < detach_len; i++) {
            epoll_ctl(close_ep, EPOLL_CTL_DEL, detach[i], NULL);
        }
        struct epoll_event drain[LOOP_EVENTS];
        for (int tries = 0; tries < 8; tries++) {
            int drained = epoll_wait(close_ep, drain, LOOP_EVENTS, 25);
            if (drained <= 0) break;
        }
        epoll_close(close_ep);
    }
    if (detach != stack_socks) free(detach);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res lanes_loop_wait(uint32_t loop, lean_obj_arg events, uint32_t timeout_ms) {
    if (!lean_is_exclusive(events) || lean_sarray_capacity(events) < 8 * LOOP_EVENTS) {
        lean_dec(events);
        events = lean_alloc_sarray(1, 0, 8 * LOOP_EVENTS);
    }
    HANDLE ep = NULL;
    AcquireSRWLockShared(&lanes_table_lock);
    if (loop < lanes_table_cap && lanes_table[loop].kind == WIN_LOOP) ep = lanes_table[loop].ep;
    ReleaseSRWLockShared(&lanes_table_lock);
    if (!ep) {
        lean_sarray_set_size(events, 0);
        return events;
    }
    struct epoll_event ready[LOOP_EVENTS];
    int wait_ms = timeout_ms > 2147483647u ? 2147483647 : (int)timeout_ms;
    int n = epoll_wait(ep, ready, LOOP_EVENTS, wait_ms);
    uint8_t *out = lean_sarray_cptr(events);
    size_t written = 0;
    for (int i = 0; i < n; i++) {
        uint32_t id = (uint32_t)(ready[i].data.u64 & 0xFFFFFFFFu);
        uint32_t gen = (uint32_t)(ready[i].data.u64 >> 32);
        uint32_t got = ready[i].events;
        uint64_t flags = 0;
        if (got & EPOLLIN) flags |= LOOP_READABLE;
        if (got & (EPOLLRDHUP | EPOLLHUP | EPOLLERR)) flags |= LOOP_READABLE | LOOP_HUNG_UP;
        if (got & EPOLLOUT) flags |= LOOP_WRITABLE;
        int clr_r = (got & (EPOLLIN | EPOLLRDHUP | EPOLLHUP | EPOLLERR)) != 0;
        int clr_w = (got & (EPOLLOUT | EPOLLHUP | EPOLLERR)) != 0;
        if (clr_r || clr_w) {
            uint8_t was_writing = win_set_interest(id, 1, gen, clr_r, 0, clr_w, 0);
            if ((got & (EPOLLHUP | EPOLLERR)) && was_writing) flags |= LOOP_WRITABLE;
        }
        if (flags == 0) continue;
        uint64_t val = ((uint64_t)id << 8) | flags;
        memcpy(out + 8 * written, &val, sizeof val);
        written++;
    }
    lean_sarray_set_size(events, 8 * written);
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

LEAN_EXPORT lean_obj_res lanes_loop_read(uint32_t id, size_t max) {
    SOCKET s = win_get_sock(id);
    if (s == INVALID_SOCKET) return lean_box(3);
    if (max == 0) {
        lean_object *r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, lean_alloc_sarray(1, 0, 0));
        return r;
    }
    if (max > sizeof loop_buffer) max = sizeof loop_buffer;
    int n = recv(s, (char *)loop_buffer, (int)max, 0);
    if (n > 0) {
        /* A read of fewer bytes than asked is taken for the socket's last until it is reported
           again (`Channel.drained`), so it is asked for here: no later read would. */
        if ((size_t)n < max) win_set_interest(id, 0, 0, 1, 1, 0, 0);
        lean_object *bytes = lean_alloc_sarray(1, (size_t)n, (size_t)n);
        memcpy(lean_sarray_cptr(bytes), loop_buffer, (size_t)n);
        lean_object *r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, bytes);
        return r;
    }
    if (n < 0) {
        if (WSAGetLastError() == WSAEWOULDBLOCK) {
            win_set_interest(id, 0, 0, 1, 1, 0, 0);
            return lean_box(1);
        }
        win_set_interest(id, 0, 0, 1, 0, 0, 0);
        return lean_box(3);
    }
    win_set_interest(id, 0, 0, 1, 0, 0, 0);
    return lean_box(2);
}

LEAN_EXPORT uint64_t lanes_loop_write(uint32_t id, b_lean_obj_arg bytes, size_t from) {
    SOCKET s = win_get_sock(id);
    if (s == INVALID_SOCKET) return UINT64_MAX;
    size_t size = lean_sarray_size(bytes);
    if (from >= size) return 0;
    size_t rem = size - from;
    int chunk = rem > INT_MAX ? INT_MAX : (int)rem;
    int n = send(s, (const char *)(lean_sarray_cptr(bytes) + from), chunk, 0);
    if (n >= 0) {
        if ((size_t)n < rem) win_set_interest(id, 0, 0, 0, 0, 1, 1);
        return (uint64_t)n;
    }
    if (WSAGetLastError() == WSAEWOULDBLOCK) {
        win_set_interest(id, 0, 0, 0, 0, 1, 1);
        return 0;
    }
    return UINT64_MAX;
}

#else

#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>
#include <lean/lean.h>
#ifdef __linux__
#include <sched.h>
#include <sys/epoll.h>
#else
#include <sys/event.h>
#endif

#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif

static pthread_once_t loop_sigpipe_once = PTHREAD_ONCE_INIT;

static void loop_ignore_sigpipe(void) {
    signal(SIGPIPE, SIG_IGN);
}

static void loop_init_once(void) {
    pthread_once(&loop_sigpipe_once, loop_ignore_sigpipe);
}

static int loop_socket(int family) {
#ifdef SOCK_CLOEXEC
    return socket(family, SOCK_STREAM | SOCK_CLOEXEC, 0);
#else
    int fd = socket(family, SOCK_STREAM, 0);
    if (fd >= 0) fcntl(fd, F_SETFD, FD_CLOEXEC);
    return fd;
#endif
}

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

static uint64_t loop_now_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
    return (uint64_t)ts.tv_sec * 1000u + (uint64_t)(ts.tv_nsec / 1000000l);
}

static int loop_read_only(int fd) {
    int fl = fcntl(fd, F_GETFL, 0);
    if (fl >= 0 && (fl & O_ACCMODE) == O_RDONLY) return 1;
#ifdef SO_ACCEPTCONN
    int listening = 0;
    socklen_t len = sizeof listening;
    if (getsockopt(fd, SOL_SOCKET, SO_ACCEPTCONN, &listening, &len) == 0 && listening != 0)
        return 1;
#endif
    return 0;
}

LEAN_EXPORT uint32_t lanes_loop_new(void) {
    loop_init_once();
#ifdef __linux__
    int fd = epoll_create1(EPOLL_CLOEXEC);
#else
    int fd = kqueue();
    if (fd >= 0) fcntl(fd, F_SETFD, FD_CLOEXEC);
#endif
    return fd < 0 ? LOOP_FAILED : (uint32_t)fd;
}

#ifdef __linux__
/* The CPUs the process was allowed before any thread was pinned. A thread inherits its
   creator's CPUs, so a thread a pinned core starts would otherwise read, and keep, one. */
static cpu_set_t loop_unpinned;
static int loop_unpinned_known;
static pthread_once_t loop_unpinned_once = PTHREAD_ONCE_INIT;

static void loop_unpinned_save(void) {
    loop_unpinned_known = sched_getaffinity(0, sizeof loop_unpinned, &loop_unpinned) == 0
        && CPU_COUNT(&loop_unpinned) > 0;
}
#endif

/* The CPUs the process may run on, whichever thread asks. */
LEAN_EXPORT uint32_t lanes_loop_cpus(void) {
#ifdef __linux__
    pthread_once(&loop_unpinned_once, loop_unpinned_save);
    if (loop_unpinned_known) return (uint32_t)CPU_COUNT(&loop_unpinned);
#endif
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    return n > 0 ? (uint32_t)n : 1;
}

/* The CPUs the calling thread may run on. */
LEAN_EXPORT uint32_t lanes_loop_thread_cpus(void) {
#ifdef __linux__
    cpu_set_t allowed;
    if (sched_getaffinity(0, sizeof allowed, &allowed) == 0 && CPU_COUNT(&allowed) > 0)
        return (uint32_t)CPU_COUNT(&allowed);
#endif
    return lanes_loop_cpus();
}

/* The calling thread may run on every CPU the process may: a thread a pinned core started is
   no longer held to that core's CPU. */
LEAN_EXPORT lean_obj_res lanes_loop_unpin(void) {
#ifdef __linux__
    pthread_once(&loop_unpinned_once, loop_unpinned_save);
    if (loop_unpinned_known)
        pthread_setaffinity_np(pthread_self(), sizeof loop_unpinned, &loop_unpinned);
#endif
    return lean_box(0);
}

/* The process may have as many files open as its hard limit allows: a connection is one.
   macOS returns RLIM_INFINITY for rlim_max, which setrlimit rejects with EINVAL; clamp to
   OPEN_MAX (at least 10240) so macOS does not remain at 256 FDs. */
LEAN_EXPORT lean_obj_res lanes_loop_files(void) {
    struct rlimit limit;
    if (getrlimit(RLIMIT_NOFILE, &limit) == 0 && limit.rlim_cur < limit.rlim_max) {
        rlim_t target = limit.rlim_max;
#ifdef __APPLE__
        rlim_t cap = 10240;
#ifdef OPEN_MAX
        if ((rlim_t)OPEN_MAX > cap) cap = (rlim_t)OPEN_MAX;
#endif
        if (target == RLIM_INFINITY || target > cap) target = cap;
#endif
        if (target > limit.rlim_cur) {
            limit.rlim_cur = target;
            if (setrlimit(RLIMIT_NOFILE, &limit) != 0) {
#ifdef __APPLE__
                if (limit.rlim_cur > 10240) {
                    limit.rlim_cur = 10240;
                    setrlimit(RLIMIT_NOFILE, &limit);
                }
#endif
            }
        }
    }
    return lean_box(0);
}

/* The calling thread runs on the `index`th CPU the process is allowed, counted round. */
LEAN_EXPORT uint8_t lanes_loop_pin(uint32_t index) {
#ifdef __linux__
    cpu_set_t one;
    pthread_once(&loop_unpinned_once, loop_unpinned_save);
    if (!loop_unpinned_known) return 0;
    int want = (int)(index % (uint32_t)CPU_COUNT(&loop_unpinned));
    for (int cpu = 0; cpu < CPU_SETSIZE; cpu++) {
        if (!CPU_ISSET(cpu, &loop_unpinned)) continue;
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

static uint32_t loop_listen_sock(const struct sockaddr *addr, socklen_t addrlen, int family,
                                 uint32_t backlog) {
    int fd = loop_socket(family);
    if (fd < 0) return LOOP_FAILED;
    int one = 1;
    if (family == AF_INET6) {
        int zero = 0;
        setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &zero, sizeof zero);
    }
    if (setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one) != 0
        || bind(fd, addr, addrlen) != 0
        || listen(fd, (int)backlog) != 0
        || loop_prepare(fd) != 0) {
        close(fd);
        return LOOP_FAILED;
    }
    return (uint32_t)fd;
}

/* A listening IPv4 socket. */
LEAN_EXPORT uint32_t lanes_loop_listen(uint32_t ipv4, uint16_t port, uint32_t backlog) {
    struct sockaddr_in a = loop_address(ipv4, port);
    return loop_listen_sock((const struct sockaddr *)&a, sizeof a, AF_INET, backlog);
}

LEAN_EXPORT uint8_t lanes_loop_supports_reuseport(void) {
#ifdef SO_REUSEPORT
    return 1;
#else
    return 0;
#endif
}

/* A listening IPv4 socket with SO_REUSEPORT (Linux/macOS/BSD). */
LEAN_EXPORT uint32_t lanes_loop_listen_reuseport(uint32_t ipv4, uint16_t port, uint32_t backlog) {
#ifdef SO_REUSEPORT
    struct sockaddr_in a = loop_address(ipv4, port);
    int fd = loop_socket(AF_INET);
    if (fd < 0) return LOOP_FAILED;
    int one = 1;
    if (setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one) != 0
        || setsockopt(fd, SOL_SOCKET, SO_REUSEPORT, &one, sizeof one) != 0
        || bind(fd, (const struct sockaddr *)&a, sizeof a) != 0
        || listen(fd, (int)backlog) != 0
        || loop_prepare(fd) != 0) {
        close(fd);
        return LOOP_FAILED;
    }
    return (uint32_t)fd;
#else
    (void)ipv4; (void)port; (void)backlog;
    return LOOP_FAILED;
#endif
}

/* A listening socket on a 4-byte IPv4 or 16-byte IPv6 address (dual-stack on IPv6). */
LEAN_EXPORT uint32_t lanes_loop_listen_addr(b_lean_obj_arg address, uint16_t port, uint32_t backlog) {
    struct sockaddr_storage a;
    socklen_t size;
    memset(&a, 0, sizeof a);
    if (lean_sarray_size(address) == 4) {
        struct sockaddr_in *a4 = (struct sockaddr_in *)&a;
        a4->sin_family = AF_INET;
        memcpy(&a4->sin_addr, lean_sarray_cptr(address), 4);
        a4->sin_port = htons(port);
        size = sizeof *a4;
    } else if (lean_sarray_size(address) == 16) {
        struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)&a;
        a6->sin6_family = AF_INET6;
        memcpy(&a6->sin6_addr, lean_sarray_cptr(address), 16);
        a6->sin6_port = htons(port);
        size = sizeof *a6;
    } else return LOOP_FAILED;
    return loop_listen_sock((const struct sockaddr *)&a, size, a.ss_family, backlog);
}

/* The port a socket is bound to, 0 if it has none. */
LEAN_EXPORT uint16_t lanes_loop_port(uint32_t fd) {
    struct sockaddr_storage a;
    socklen_t size = sizeof a;
    if (getsockname((int)fd, (struct sockaddr *)&a, &size) != 0) return 0;
    if (a.ss_family == AF_INET) return ntohs(((struct sockaddr_in *)&a)->sin_port);
    if (a.ss_family == AF_INET6) return ntohs(((struct sockaddr_in6 *)&a)->sin6_port);
    return 0;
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

/* The next connection waiting on a listening socket, LOOP_FAILED when none is, or
   LOOP_UNACCEPTED when the system could not give one: no file or no memory is left, or the
   listener is not one. */
LEAN_EXPORT uint32_t lanes_loop_accept(uint32_t listener) {
    for (int tries = 0; tries < 16; tries++) {
#if defined(__linux__) || defined(__FreeBSD__) || defined(__NetBSD__) || defined(__OpenBSD__)
        int fd = accept4((int)listener, NULL, NULL, SOCK_NONBLOCK | SOCK_CLOEXEC);
        if (fd >= 0) {
            int one = 1;
            setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
#ifdef SO_NOSIGPIPE
            setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
#endif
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
    loop_init_once();
    int ends[2];
#if defined(__linux__) || defined(__FreeBSD__) || defined(__NetBSD__) || defined(__OpenBSD__)
    if (pipe2(ends, O_NONBLOCK | O_CLOEXEC) != 0) return UINT64_MAX;
#else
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
#endif
    return (uint64_t)(uint32_t)ends[1] << 32 | (uint32_t)ends[0];
}

/* Whether the pipe took `socket`: it does not when it is full or cannot be written. A write
   of 4 bytes to a pipe is whole or not at all (PIPE_BUF), so a reader finds whole numbers. */
LEAN_EXPORT uint8_t lanes_loop_give(uint32_t pipe, uint32_t socket_id) {
    loop_init_once();
    ssize_t n;
    do { n = write((int)pipe, &socket_id, sizeof socket_id); } while (n < 0 && errno == EINTR);
    return (uint8_t)(n == sizeof socket_id);
}

/* The next socket given through the pipe, LOOP_FAILED when none waits, or LOOP_ENDED when none
   waits and the writing end is closed. */
LEAN_EXPORT uint32_t lanes_loop_receive(uint32_t pipe) {
    uint32_t socket_id;
    ssize_t n;
    do { n = read((int)pipe, &socket_id, sizeof socket_id); } while (n < 0 && errno == EINTR);
    if (n == sizeof socket_id) return socket_id;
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
    int fd = loop_socket(to.ss_family);
    if (fd < 0) return LOOP_FAILED;
    if (loop_prepare(fd) != 0) { close(fd); return LOOP_FAILED; }
    int r = connect(fd, (struct sockaddr *)&to, size);
    if (r != 0 && errno != EINPROGRESS && errno != EINTR) { close(fd); return LOOP_FAILED; }
    return (uint32_t)fd;
}

/* From now on the loop reports each time `fd` becomes readable or (for writable sockets) writable. */
LEAN_EXPORT uint8_t lanes_loop_add(uint32_t loop, uint32_t fd) {
    int ro = loop_read_only((int)fd);
#ifdef __linux__
    struct epoll_event e;
    memset(&e, 0, sizeof e);
    e.events = EPOLLIN | EPOLLRDHUP | EPOLLET | (ro ? 0u : EPOLLOUT);
    e.data.u64 = fd;
    return epoll_ctl((int)loop, EPOLL_CTL_ADD, (int)fd, &e) == 0;
#else
    struct kevent changes[2];
    int count = 1;
    EV_SET(&changes[0], fd, EVFILT_READ, EV_ADD | EV_CLEAR, 0, 0, NULL);
    if (!ro) {
        EV_SET(&changes[1], fd, EVFILT_WRITE, EV_ADD | EV_CLEAR, 0, 0, NULL);
        count = 2;
    }
    return kevent((int)loop, changes, count, NULL, 0, NULL) == 0;
#endif
}

/* No more is written to the socket: its peer reads the end after what was written. */
LEAN_EXPORT lean_obj_res lanes_loop_shutdown(uint32_t fd) {
    if (fd == 0 || fd == LOOP_FAILED) return lean_box(0);
    shutdown((int)fd, SHUT_WR);
    return lean_box(0);
}

/* Closing a socket takes it out of its loop. */
LEAN_EXPORT lean_obj_res lanes_loop_close(uint32_t fd) {
    if (fd == 0 || fd == LOOP_FAILED) return lean_box(0);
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
    uint64_t deadline = timeout_ms > 0 ? loop_now_ms() + timeout_ms : 0;
    uint32_t remain = timeout_ms;
    int n = 0;
#ifdef __linux__
    struct epoll_event ready[LOOP_EVENTS];
    for (;;) {
        int wait_ms = remain > 2147483647u ? 2147483647 : (int)remain;
        n = epoll_wait((int)loop, ready, LOOP_EVENTS, wait_ms);
        if (n >= 0 || errno != EINTR) break;
        if (timeout_ms == 0) { n = 0; break; }
        uint64_t now = loop_now_ms();
        if (now >= deadline) { n = 0; break; }
        uint64_t left = deadline - now;
        remain = left > UINT32_MAX ? UINT32_MAX : (uint32_t)left;
    }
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
    for (;;) {
        struct timespec t = { (time_t)(remain / 1000u), (long)(remain % 1000u) * 1000000l };
        n = kevent((int)loop, NULL, 0, ready, LOOP_EVENTS, &t);
        if (n >= 0 || errno != EINTR) break;
        if (timeout_ms == 0) { n = 0; break; }
        uint64_t now = loop_now_ms();
        if (now >= deadline) { n = 0; break; }
        uint64_t left = deadline - now;
        remain = left > UINT32_MAX ? UINT32_MAX : (uint32_t)left;
    }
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
    if (max == 0) {
        lean_object *r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, lean_alloc_sarray(1, 0, 0));
        return r;
    }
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

#endif
