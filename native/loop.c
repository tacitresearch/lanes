/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

What a readiness loop of a thread's own needs of the operating system: non-blocking TCP sockets,
which of them may be read or written (epoll on Linux, kqueue elsewhere, both edge-triggered),
and a pipe one thread gives sockets to another through.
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
#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <lean/lean.h>

typedef enum { WIN_FREE = 0, WIN_SOCKET = 1, WIN_LOOP = 2 } win_kind;
typedef struct { uint32_t id; uint32_t gen; } win_watch;
typedef struct {
    win_watch *items;
    size_t len, cap, cursor;
} win_loop;
typedef struct {
    win_kind kind;
    uint32_t gen;
    SOCKET sock;
    uint8_t want_read;
    uint8_t want_write;
    win_loop *loop;
} win_slot;

static INIT_ONCE lanes_wsa_once = INIT_ONCE_STATIC_INIT;
static SRWLOCK lanes_table_lock = SRWLOCK_INIT;
static SRWLOCK lanes_pipe_lock = SRWLOCK_INIT;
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
        lanes_table[id].want_read = 1;
        lanes_table[id].want_write = want_write;
        lanes_table[id].loop = NULL;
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

static void win_set_want_read(uint32_t id, uint8_t v) {
    AcquireSRWLockExclusive(&lanes_table_lock);
    if (id < lanes_table_cap && lanes_table[id].kind == WIN_SOCKET) lanes_table[id].want_read = v;
    ReleaseSRWLockExclusive(&lanes_table_lock);
}

static void win_set_want_write(uint32_t id, uint8_t v) {
    AcquireSRWLockExclusive(&lanes_table_lock);
    if (id < lanes_table_cap && lanes_table[id].kind == WIN_SOCKET) lanes_table[id].want_write = v;
    ReleaseSRWLockExclusive(&lanes_table_lock);
}

LEAN_EXPORT uint32_t lanes_loop_new(void) {
    lanes_wsa_init();
    win_loop *lp = calloc(1, sizeof *lp);
    if (!lp) return LOOP_FAILED;
    AcquireSRWLockExclusive(&lanes_table_lock);
    uint32_t id = win_alloc_slot_locked();
    if (id != LOOP_FAILED) {
        lanes_table[id].kind = WIN_LOOP;
        lanes_table[id].sock = INVALID_SOCKET;
        lanes_table[id].want_read = 0;
        lanes_table[id].want_write = 0;
        lanes_table[id].loop = lp;
    }
    ReleaseSRWLockExclusive(&lanes_table_lock);
    if (id == LOOP_FAILED) free(lp);
    return id;
}

LEAN_EXPORT uint32_t lanes_loop_cpus(void) {
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    return si.dwNumberOfProcessors > 0 ? (uint32_t)si.dwNumberOfProcessors : 1;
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

LEAN_EXPORT uint32_t lanes_loop_listen(uint32_t ipv4, uint16_t port, uint32_t backlog) {
    lanes_wsa_init();
    SOCKET s = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
    if (s == INVALID_SOCKET) return LOOP_FAILED;
    int one = 1;
    struct sockaddr_in a = loop_address(ipv4, port);
    if (setsockopt(s, SOL_SOCKET, SO_EXCLUSIVEADDRUSE, (const char *)&one, sizeof one) != 0
        || bind(s, (struct sockaddr *)&a, sizeof a) != 0
        || listen(s, (int)backlog) != 0
        || win_prepare(s) != 0) {
        closesocket(s);
        return LOOP_FAILED;
    }
    uint32_t id = win_alloc_socket(s, 0);
    if (id == LOOP_FAILED) closesocket(s);
    return id;
}

LEAN_EXPORT uint16_t lanes_loop_port(uint32_t id) {
    SOCKET s = win_get_sock(id);
    if (s == INVALID_SOCKET) return 0;
    struct sockaddr_in a;
    int size = sizeof a;
    if (getsockname(s, (struct sockaddr *)&a, &size) != 0) return 0;
    return ntohs(a.sin_port);
}

LEAN_EXPORT lean_obj_res lanes_loop_peer(uint32_t id) {
    SOCKET s = win_get_sock(id);
    struct sockaddr_storage a;
    int size = sizeof a;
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
        win_set_want_read(listener, 1);
        return err == WSAEWOULDBLOCK ? LOOP_FAILED : LOOP_UNACCEPTED;
    }
    win_set_want_read(listener, 1);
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
    int len = sizeof a;
    if (setsockopt(ls, SOL_SOCKET, SO_EXCLUSIVEADDRUSE, (const char *)&one, sizeof one) != 0
        || bind(ls, (struct sockaddr *)&a, sizeof a) != 0
        || listen(ls, 1) != 0
        || getsockname(ls, (struct sockaddr *)&a, &len) != 0) {
        closesocket(ls);
        return UINT64_MAX;
    }
    SOCKET w = socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
    if (w == INVALID_SOCKET || connect(w, (struct sockaddr *)&a, sizeof a) != 0) {
        if (w != INVALID_SOCKET) closesocket(w);
        closesocket(ls);
        return UINT64_MAX;
    }
    SOCKET r = accept(ls, NULL, NULL);
    closesocket(ls);
    struct sockaddr_in wname, rpeer;
    memset(&wname, 0, sizeof wname);
    memset(&rpeer, 0, sizeof rpeer);
    int wlen = sizeof wname, rlen = sizeof rpeer;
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
    SOCKET s = win_get_sock(pipe);
    if (s == INVALID_SOCKET) return 0;
    const char *p = (const char *)&socket_id;
    int sent = 0;
    int timeouts = 0;
    AcquireSRWLockExclusive(&lanes_pipe_lock);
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
    ReleaseSRWLockExclusive(&lanes_pipe_lock);
    return sent == (int)sizeof socket_id;
}

LEAN_EXPORT uint32_t lanes_loop_receive(uint32_t pipe) {
    SOCKET s = win_get_sock(pipe);
    if (s == INVALID_SOCKET) return LOOP_FAILED;
    uint32_t val = 0;
    int peek;
    do {
        peek = recv(s, (char *)&val, (int)sizeof val, MSG_PEEK);
    } while (peek < 0 && WSAGetLastError() == WSAEINTR);
    if (peek == 0) return LOOP_ENDED;
    if (peek < (int)sizeof val) {
        win_set_want_read(pipe, 1);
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
        if (n == 0) return LOOP_ENDED;
        int err = WSAGetLastError();
        if (err == WSAEINTR) continue;
        if (err == WSAEWOULDBLOCK) {
            WSAPOLLFD pfd = { s, POLLRDNORM, 0 };
            int pr = WSAPoll(&pfd, 1, 100);
            if (pr <= 0 || (pfd.revents & (POLLERR | POLLHUP | POLLNVAL))) {
                win_set_want_read(pipe, 1);
                return LOOP_FAILED;
            }
            continue;
        }
        win_set_want_read(pipe, 1);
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
        size = sizeof *a;
    } else if (lean_sarray_size(address) == 16) {
        struct sockaddr_in6 *a = (struct sockaddr_in6 *)&to;
        a->sin6_family = AF_INET6;
        memcpy(&a->sin6_addr, lean_sarray_cptr(address), 16);
        a->sin6_port = htons(port);
        size = sizeof *a;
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
    AcquireSRWLockExclusive(&lanes_table_lock);
    uint8_t ok = 0;
    if (loop < lanes_table_cap && lanes_table[loop].kind == WIN_LOOP
        && fd < lanes_table_cap && lanes_table[fd].kind == WIN_SOCKET) {
        win_loop *lp = lanes_table[loop].loop;
        uint32_t gen = lanes_table[fd].gen;
        lanes_table[fd].want_read = 1;
        for (size_t i = 0; i < lp->len; i++) {
            if (lp->items[i].id == fd) {
                lp->items[i].gen = gen;
                ok = 1;
                break;
            }
        }
        if (!ok) {
            if (lp->len == lp->cap) {
                size_t next = lp->cap ? lp->cap * 2 : 64;
                win_watch *grown = realloc(lp->items, next * sizeof *grown);
                if (grown) { lp->items = grown; lp->cap = next; }
            }
            if (lp->len < lp->cap) {
                lp->items[lp->len].id = fd;
                lp->items[lp->len].gen = gen;
                lp->len++;
                ok = 1;
            }
        }
    }
    ReleaseSRWLockExclusive(&lanes_table_lock);
    return ok;
}

LEAN_EXPORT lean_obj_res lanes_loop_shutdown(uint32_t id) {
    SOCKET s = win_get_sock(id);
    if (s != INVALID_SOCKET) shutdown(s, SD_SEND);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res lanes_loop_close(uint32_t id) {
    SOCKET s = INVALID_SOCKET;
    win_loop *lp = NULL;
    AcquireSRWLockExclusive(&lanes_table_lock);
    if (id < lanes_table_cap) {
        if (lanes_table[id].kind == WIN_SOCKET) {
            s = lanes_table[id].sock;
            lanes_table[id].kind = WIN_FREE;
            lanes_table[id].sock = INVALID_SOCKET;
            lanes_table[id].want_read = 0;
            lanes_table[id].want_write = 0;
            lanes_table[id].gen++;
        } else if (lanes_table[id].kind == WIN_LOOP) {
            lp = lanes_table[id].loop;
            lanes_table[id].kind = WIN_FREE;
            lanes_table[id].loop = NULL;
            lanes_table[id].gen++;
        }
    }
    ReleaseSRWLockExclusive(&lanes_table_lock);
    if (s != INVALID_SOCKET) closesocket(s);
    if (lp) { free(lp->items); free(lp); }
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res lanes_loop_wait(uint32_t loop, lean_obj_arg events, uint32_t timeout_ms) {
    if (!lean_is_exclusive(events) || lean_sarray_capacity(events) < 8 * LOOP_EVENTS) {
        lean_dec(events);
        events = lean_alloc_sarray(1, 0, 8 * LOOP_EVENTS);
    }
    WSAPOLLFD stack_pfds[256];
    uint32_t stack_ids[256], stack_gens[256];
    uint8_t stack_ww[256];
    WSAPOLLFD *pfds = stack_pfds;
    uint32_t *ids = stack_ids, *gens = stack_gens;
    uint8_t *ww = stack_ww;
    int heap = 0;
    size_t count = 0;

    AcquireSRWLockExclusive(&lanes_table_lock);
    if (loop < lanes_table_cap && lanes_table[loop].kind == WIN_LOOP) {
        win_loop *lp = lanes_table[loop].loop;
        size_t i = 0;
        while (i < lp->len) {
            uint32_t id = lp->items[i].id;
            uint32_t gen = lp->items[i].gen;
            if (id >= lanes_table_cap || lanes_table[id].kind != WIN_SOCKET
                || lanes_table[id].gen != gen) {
                lp->items[i] = lp->items[--lp->len];
                continue;
            }
            i++;
        }
        if (lp->len > 256) {
            pfds = malloc(lp->len * sizeof *pfds);
            ids = malloc(lp->len * sizeof *ids);
            gens = malloc(lp->len * sizeof *gens);
            ww = malloc(lp->len * sizeof *ww);
            heap = 1;
        }
        if (pfds && ids && gens && ww && lp->len > 0) {
            size_t start = lp->cursor % lp->len;
            for (size_t k = 0; k < lp->len; k++) {
                size_t idx = (start + k) % lp->len;
                uint32_t id = lp->items[idx].id;
                uint32_t gen = lp->items[idx].gen;
                uint8_t wr = lanes_table[id].want_read;
                uint8_t want_w = lanes_table[id].want_write;
                if (!wr && !want_w) continue;
                pfds[count].fd = lanes_table[id].sock;
                pfds[count].events = (wr ? POLLRDNORM : 0) | (want_w ? POLLWRNORM : 0);
                pfds[count].revents = 0;
                ids[count] = id;
                gens[count] = gen;
                ww[count] = want_w;
                count++;
            }
            lp->cursor = (start + 1) % lp->len;
        }
    }
    ReleaseSRWLockExclusive(&lanes_table_lock);

    size_t written = 0;
    if (count == 0) {
        if (timeout_ms > 0) Sleep(timeout_ms);
    } else {
        int wait_ms = timeout_ms > 2147483647u ? 2147483647 : (int)timeout_ms;
        int n = WSAPoll(pfds, (ULONG)count, wait_ms);
        if (n > 0) {
            size_t need = (size_t)n > LOOP_EVENTS ? (size_t)n : LOOP_EVENTS;
            if (!lean_is_exclusive(events) || lean_sarray_capacity(events) < 8 * need) {
                lean_dec(events);
                events = lean_alloc_sarray(1, 0, 8 * need);
            }
            size_t cap = lean_sarray_capacity(events) / 8;
            uint8_t *out = lean_sarray_cptr(events);
            AcquireSRWLockExclusive(&lanes_table_lock);
            for (size_t i = 0; i < count && written < cap; i++) {
                SHORT rev = pfds[i].revents;
                if (rev == 0) continue;
                uint64_t flags = 0;
                int live = ids[i] < lanes_table_cap && lanes_table[ids[i]].kind == WIN_SOCKET
                    && lanes_table[ids[i]].gen == gens[i];
                if (rev & (POLLIN | POLLRDNORM)) {
                    flags |= LOOP_READABLE;
                    if (live) lanes_table[ids[i]].want_read = 0;
                }
                if (rev & (POLLOUT | POLLWRNORM)) {
                    flags |= LOOP_WRITABLE;
                    if (live) lanes_table[ids[i]].want_write = 0;
                }
                if (rev & (POLLHUP | POLLERR | POLLNVAL)) {
                    flags |= LOOP_READABLE | LOOP_HUNG_UP;
                    if (live) lanes_table[ids[i]].want_read = 0;
                    if (ww[i]) {
                        flags |= LOOP_WRITABLE;
                        if (live) lanes_table[ids[i]].want_write = 0;
                    }
                }
                if (flags == 0) continue;
                uint64_t val = ((uint64_t)ids[i] << 8) | flags;
                memcpy(out + 8 * written, &val, sizeof val);
                written++;
            }
            ReleaseSRWLockExclusive(&lanes_table_lock);
        }
    }
    if (heap) { free(pfds); free(ids); free(gens); free(ww); }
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
        if ((size_t)n < max) win_set_want_read(id, 1);
        lean_object *bytes = lean_alloc_sarray(1, (size_t)n, (size_t)n);
        memcpy(lean_sarray_cptr(bytes), loop_buffer, (size_t)n);
        lean_object *r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, bytes);
        return r;
    }
    if (n < 0) {
        if (WSAGetLastError() == WSAEWOULDBLOCK) {
            win_set_want_read(id, 1);
            return lean_box(1);
        }
        return lean_box(3);
    }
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
        win_set_want_write(id, (size_t)n < rem ? 1 : 0);
        return (uint64_t)n;
    }
    if (WSAGetLastError() == WSAEWOULDBLOCK) {
        win_set_want_write(id, 1);
        return 0;
    }
    return UINT64_MAX;
}

#else

#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <signal.h>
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
    loop_init_once();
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
    loop_init_once();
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
    loop_init_once();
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
    int r = connect(fd, (struct sockaddr *)&to, size);
    if (r != 0 && errno != EINPROGRESS && errno != EINTR) { close(fd); return LOOP_FAILED; }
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
