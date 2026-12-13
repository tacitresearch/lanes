/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

SQLite's connections and statements, declared in `Lanes/Services/Sqlite/IO/Binding.lean`, over
the amalgamation vendored in `native/sqlite/` (`TRUSTED.md`). A connection and a statement are
Lean objects, closed and finalized when Lean drops them. A statement retains a reference to its
owning connection so the connection cannot be closed into `SQLITE_STATE_ZOMBIE` while the
statement is still live. A statement is run whole: its parameters bound, stepped to its end, its
rows read. Lean decides what is sent and what an answer means; here nothing is chosen but where a
reply stops: past `rows_max` rows or `bytes_max` bytes of values, the answer is `SQLITE_TOOBIG`.
Arguments are borrowed.
*/
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <pthread.h>
#endif
#include <lean/lean.h>
#include "sqlite3.h"

static lean_external_class *lanes_sqlite_conn_class;
static lean_external_class *lanes_sqlite_stmt_class;

typedef struct {
    sqlite3_stmt *stmt;
    lean_object *conn;
} lanes_sqlite_stmt;

static void lanes_sqlite_conn_free(void *db) { sqlite3_close_v2(db); }

static void lanes_sqlite_conn_each(void *p, b_lean_obj_arg f) { (void)p; (void)f; }

static void lanes_sqlite_stmt_free(void *p) {
    lanes_sqlite_stmt *s = p;
    sqlite3_finalize(s->stmt);
    lean_dec_ref(s->conn);
    free(s);
}

static void lanes_sqlite_stmt_each(void *p, b_lean_obj_arg f) {
    lanes_sqlite_stmt *s = p;
    lean_inc(f);
    lean_inc_ref(s->conn);
    lean_dec(lean_apply_1(f, s->conn));
}

static void lanes_sqlite_register(void) {
    lanes_sqlite_conn_class = lean_register_external_class(lanes_sqlite_conn_free, lanes_sqlite_conn_each);
    lanes_sqlite_stmt_class = lean_register_external_class(lanes_sqlite_stmt_free, lanes_sqlite_stmt_each);
}

#ifdef _WIN32
static INIT_ONCE lanes_sqlite_once = INIT_ONCE_STATIC_INIT;
static BOOL CALLBACK lanes_sqlite_register_win(PINIT_ONCE o, PVOID p, PVOID *c) {
    (void)o; (void)p; (void)c;
    lanes_sqlite_register();
    return TRUE;
}
static void lanes_sqlite_init_once(void) {
    InitOnceExecuteOnce(&lanes_sqlite_once, lanes_sqlite_register_win, NULL, NULL);
}
#else
static pthread_once_t lanes_sqlite_once = PTHREAD_ONCE_INIT;
static void lanes_sqlite_init_once(void) {
    pthread_once(&lanes_sqlite_once, lanes_sqlite_register);
}
#endif

static int lanes_sqlite_has_nul(b_lean_obj_arg s) {
    size_t size = lean_string_size(s);
    return size == 0 || memchr(lean_string_cstr(s), '\0', size - 1) != NULL;
}

static lean_obj_res lanes_sqlite_io_error(const char *why) {
    lean_object *reason = lean_mk_string(why);
    lean_object *message = lean_string_append(lean_mk_string("sqlite: cannot open: "), reason);
    lean_dec(reason);
    return lean_io_result_mk_error(lean_mk_io_user_error(message));
}

/* `Answer.error code message` and `Prepared.error code message`: tag 1, the message, the code. */
static lean_obj_res lanes_sqlite_failure(int code, const char *message) {
    lean_object *r = lean_alloc_ctor(1, 1, sizeof(uint32_t));
    lean_ctor_set(r, 0, lean_mk_string(message ? message : ""));
    lean_ctor_set_uint32(r, sizeof(void *), (uint32_t)code);
    return r;
}

static lean_obj_res lanes_sqlite_ok(lean_obj_arg x) {
    lean_object *r = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(r, 0, x);
    return r;
}

/* The connection to the file `path`, made if it is not there, or a database in memory for
   `:memory:`; result codes extended, a lock waited for up to `busy_ms`. */
LEAN_EXPORT lean_obj_res lanes_sqlite_open(b_lean_obj_arg path, uint32_t busy_ms) {
    lanes_sqlite_init_once();
    if (lanes_sqlite_has_nul(path))
        return lanes_sqlite_io_error("path contains NUL byte");
    sqlite3 *db = NULL;
    int rc = sqlite3_open_v2(lean_string_cstr(path), &db,
                             SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE | SQLITE_OPEN_FULLMUTEX, NULL);
    if (rc != SQLITE_OK) {
        lean_object *e = lanes_sqlite_io_error(db ? sqlite3_errmsg(db) : sqlite3_errstr(rc));
        sqlite3_close_v2(db);
        return e;
    }
    sqlite3_extended_result_codes(db, 1);
    sqlite3_busy_timeout(db, busy_ms > INT32_MAX ? INT32_MAX : (int)busy_ms);
    return lean_io_result_mk_ok(lean_alloc_external(lanes_sqlite_conn_class, db));
}

/* `Prepared.ok stmt`, or `Prepared.error` with SQLite's code and message. Text past the first
   statement is an error: it would not be run. */
LEAN_EXPORT lean_obj_res lanes_sqlite_prepare(b_lean_obj_arg conn, b_lean_obj_arg sql) {
    sqlite3 *db = lean_get_external_data(conn);
    sqlite3_stmt *stmt = NULL;
    const char *text = lean_string_cstr(sql);
    size_t size = lean_string_size(sql) - 1;
    /* SQLite reads a statement up to a NUL: what follows one would be dropped unseen. */
    if (memchr(text, '\0', size) != NULL)
        return lean_io_result_mk_ok(lanes_sqlite_failure(SQLITE_MISUSE, "NUL in statement"));
    /* Held until the error is copied: another thread's call would replace it. */
    sqlite3_mutex_enter(sqlite3_db_mutex(db));
    const char *tail = NULL;
    int rc = sqlite3_prepare_v3(db, text, size > INT32_MAX ? -1 : (int)size, SQLITE_PREPARE_PERSISTENT,
                                &stmt, &tail);
    if (rc != SQLITE_OK) {
        lean_object *r = lanes_sqlite_failure(rc, sqlite3_errmsg(db));
        sqlite3_finalize(stmt);
        sqlite3_mutex_leave(sqlite3_db_mutex(db));
        return lean_io_result_mk_ok(r);
    }
    sqlite3_mutex_leave(sqlite3_db_mutex(db));
    if (stmt == NULL) return lean_io_result_mk_ok(lanes_sqlite_failure(SQLITE_MISUSE, "no statement"));
    while (tail) {
        while (*tail == ' ' || *tail == '\n' || *tail == '\t' || *tail == '\r' || *tail == ';') tail++;
        if (tail[0] == '-' && tail[1] == '-') {
            tail += 2;
            while (*tail != '\0' && *tail != '\n') tail++;
        } else if (tail[0] == '/' && tail[1] == '*') {
            tail += 2;
            while (*tail != '\0' && !(tail[0] == '*' && tail[1] == '/')) tail++;
            if (!(tail[0] == '*' && tail[1] == '/')) {
                sqlite3_finalize(stmt);
                return lean_io_result_mk_ok(lanes_sqlite_failure(SQLITE_MISUSE, "unterminated comment"));
            }
            tail += 2;
        } else {
            break;
        }
    }
    if (tail && *tail != '\0') {
        sqlite3_finalize(stmt);
        return lean_io_result_mk_ok(lanes_sqlite_failure(SQLITE_MISUSE, "more than one statement"));
    }
    lanes_sqlite_stmt *wrap = malloc(sizeof *wrap);
    if (!wrap) {
        sqlite3_finalize(stmt);
        return lean_io_result_mk_ok(lanes_sqlite_failure(SQLITE_NOMEM, "out of memory"));
    }
    lean_inc_ref(conn);
    wrap->stmt = stmt;
    wrap->conn = conn;
    return lean_io_result_mk_ok(lanes_sqlite_ok(lean_alloc_external(lanes_sqlite_stmt_class, wrap)));
}

/* Bind `Value`s: `null` is a scalar; `int` (tag 1) holds 8 bytes; `text` (2) and `blob` (3) an
   object. */
static int lanes_sqlite_bind(sqlite3_stmt *stmt, int i, b_lean_obj_arg v) {
    if (lean_is_scalar(v)) return sqlite3_bind_null(stmt, i);
    switch (lean_ptr_tag(v)) {
    case 1: return sqlite3_bind_int64(stmt, i, (sqlite3_int64)lean_ctor_get_uint64(v, 0));
    case 2: {
        lean_object *s = lean_ctor_get(v, 0);
        return sqlite3_bind_text64(stmt, i, lean_string_cstr(s), lean_string_size(s) - 1, SQLITE_TRANSIENT,
                                   SQLITE_UTF8);
    }
    case 3: {
        lean_object *b = lean_ctor_get(v, 0);
        return sqlite3_bind_blob64(stmt, i, lean_sarray_cptr(b), lean_sarray_size(b), SQLITE_TRANSIENT);
    }
    default: return SQLITE_MISUSE;
    }
}

static int lanes_utf8_valid(const unsigned char *s, size_t n) {
    size_t i = 0;
    while (i < n) {
        unsigned char c = s[i];
        if (c <= 0x7F) {
            i++;
        } else if (c >= 0xC2 && c <= 0xDF) {
            if (i + 1 >= n || (s[i + 1] & 0xC0) != 0x80) return 0;
            i += 2;
        } else if (c == 0xE0) {
            if (i + 2 >= n || s[i + 1] < 0xA0 || s[i + 1] > 0xBF || (s[i + 2] & 0xC0) != 0x80) return 0;
            i += 3;
        } else if ((c >= 0xE1 && c <= 0xEC) || (c >= 0xEE && c <= 0xEF)) {
            if (i + 2 >= n || (s[i + 1] & 0xC0) != 0x80 || (s[i + 2] & 0xC0) != 0x80) return 0;
            i += 3;
        } else if (c == 0xED) {
            if (i + 2 >= n || s[i + 1] < 0x80 || s[i + 1] > 0x9F || (s[i + 2] & 0xC0) != 0x80) return 0;
            i += 3;
        } else if (c == 0xF0) {
            if (i + 3 >= n || s[i + 1] < 0x90 || s[i + 1] > 0xBF
                || (s[i + 2] & 0xC0) != 0x80 || (s[i + 3] & 0xC0) != 0x80) return 0;
            i += 4;
        } else if (c >= 0xF1 && c <= 0xF3) {
            if (i + 3 >= n || (s[i + 1] & 0xC0) != 0x80
                || (s[i + 2] & 0xC0) != 0x80 || (s[i + 3] & 0xC0) != 0x80) return 0;
            i += 4;
        } else if (c == 0xF4) {
            if (i + 3 >= n || s[i + 1] < 0x80 || s[i + 1] > 0x8F
                || (s[i + 2] & 0xC0) != 0x80 || (s[i + 3] & 0xC0) != 0x80) return 0;
            i += 4;
        } else {
            return 0;
        }
    }
    return 1;
}

static int lanes_sqlite_take_bytes(size_t *total, size_t n, size_t bytes_max, lean_object **failure) {
    if (n > bytes_max - *total) { *failure = lanes_sqlite_failure(SQLITE_TOOBIG, "more bytes than bytes_max"); return 0; }
    *total += n;
    return 1;
}

static lean_obj_res lanes_sqlite_text(sqlite3 *db, sqlite3_stmt *stmt, int i, size_t *total,
                                      size_t bytes_max, lean_object **failure) {
    const unsigned char *t = sqlite3_column_text(stmt, i);
    int raw_n = sqlite3_column_bytes(stmt, i);
    if (!t) {
        if (sqlite3_errcode(db) == SQLITE_NOMEM) {
            *failure = lanes_sqlite_failure(SQLITE_NOMEM, sqlite3_errmsg(db));
            return NULL;
        }
        if (raw_n > 0) {
            *failure = lanes_sqlite_failure(SQLITE_NOMEM, "null text column");
            return NULL;
        }
    }
    size_t n = raw_n > 0 ? (size_t)raw_n : 0;
    if (!lanes_sqlite_take_bytes(total, n, bytes_max, failure)) return NULL;
    if (n && !lanes_utf8_valid(t, n)) {
        *failure = lanes_sqlite_failure(SQLITE_MISMATCH, "invalid UTF-8 in text column");
        return NULL;
    }
    lean_object *r = lean_alloc_ctor(2, 1, 0);
    lean_ctor_set(r, 0, lean_mk_string_from_bytes((const char *)(n ? t : (const unsigned char *)""), n));
    return r;
}

/* The value of column `i` of the row the statement is at, checking `bytes_max` before allocation. */
static lean_obj_res lanes_sqlite_column(sqlite3 *db, sqlite3_stmt *stmt, int i, size_t *total,
                                        size_t bytes_max, lean_object **failure) {
    switch (sqlite3_column_type(stmt, i)) {
    case SQLITE_INTEGER: {
        if (!lanes_sqlite_take_bytes(total, 8, bytes_max, failure)) return NULL;
        lean_object *r = lean_alloc_ctor(1, 0, sizeof(uint64_t));
        lean_ctor_set_uint64(r, 0, (uint64_t)sqlite3_column_int64(stmt, i));
        return r;
    }
    case SQLITE_TEXT:
    case SQLITE_FLOAT:
        /* No column Lanes declares holds a float: one is read as its text. */
        return lanes_sqlite_text(db, stmt, i, total, bytes_max, failure);
    case SQLITE_BLOB: {
        const void *b = sqlite3_column_blob(stmt, i);
        int raw_n = sqlite3_column_bytes(stmt, i);
        if (!b) {
            if (sqlite3_errcode(db) == SQLITE_NOMEM) {
                *failure = lanes_sqlite_failure(SQLITE_NOMEM, sqlite3_errmsg(db));
                return NULL;
            }
            if (raw_n > 0) {
                *failure = lanes_sqlite_failure(SQLITE_NOMEM, "null blob column");
                return NULL;
            }
        }
        size_t n = raw_n > 0 ? (size_t)raw_n : 0;
        if (!lanes_sqlite_take_bytes(total, n, bytes_max, failure)) return NULL;
        lean_object *arr = lean_alloc_sarray(1, n, n);
        if (n) memcpy(lean_sarray_cptr(arr), b, n);
        lean_object *r = lean_alloc_ctor(3, 1, 0);
        lean_ctor_set(r, 0, arr);
        return r;
    }
    default:
        return lean_box(0);
    }
}

/* The run itself, with the connection's mutex held, so that its error is not another thread's. */
static lean_obj_res lanes_sqlite_run_held(sqlite3_stmt *stmt, sqlite3 *db, b_lean_obj_arg params,
                                          size_t rows_max, size_t bytes_max) {
    sqlite3_reset(stmt);
    sqlite3_clear_bindings(stmt);
    size_t n = lean_array_size(params);
    if (n > (size_t)sqlite3_bind_parameter_count(stmt))
        return lanes_sqlite_failure(SQLITE_RANGE, "more parameters than the statement takes");
    for (size_t i = 0; i < n; i++) {
        int rc = lanes_sqlite_bind(stmt, (int)i + 1, lean_array_get_core(params, i));
        if (rc != SQLITE_OK) {
            sqlite3_clear_bindings(stmt);
            return lanes_sqlite_failure(rc, sqlite3_errstr(rc));
        }
    }
    int columns = sqlite3_column_count(stmt);
    lean_object *rows = lean_mk_empty_array();
    lean_object *failure = NULL;
    size_t count = 0, total = 0;
    for (;;) {
        int rc = sqlite3_step(stmt);
        if (rc == SQLITE_DONE) break;
        if (rc != SQLITE_ROW) { failure = lanes_sqlite_failure(rc, sqlite3_errmsg(db)); break; }
        if (count == rows_max) { failure = lanes_sqlite_failure(SQLITE_TOOBIG, "more rows than rows_max"); break; }
        lean_object *row = lean_alloc_array(0, (size_t)columns);
        for (int i = 0; i < columns; i++) {
            lean_object *v = lanes_sqlite_column(db, stmt, i, &total, bytes_max, &failure);
            if (!v) break;
            row = lean_array_push(row, v);
        }
        if (failure) { lean_dec(row); break; }
        rows = lean_array_push(rows, row);
        count++;
    }
    sqlite3_reset(stmt);
    sqlite3_clear_bindings(stmt);
    if (failure) { lean_dec(rows); return failure; }
    return lanes_sqlite_ok(rows);
}

/* Run the statement with the parameters: `Answer.rows`, or `Answer.error` with SQLite's extended
   code and message. The statement is reset first and after, so that it holds no lock between
   runs. */
LEAN_EXPORT lean_obj_res lanes_sqlite_run(b_lean_obj_arg st, b_lean_obj_arg params, size_t rows_max,
                                          size_t bytes_max) {
    lanes_sqlite_stmt *wrap = lean_get_external_data(st);
    sqlite3_stmt *stmt = wrap->stmt;
    sqlite3 *db = sqlite3_db_handle(stmt);
    sqlite3_mutex_enter(sqlite3_db_mutex(db));
    lean_object *r = lanes_sqlite_run_held(stmt, db, params, rows_max, bytes_max);
    sqlite3_mutex_leave(sqlite3_db_mutex(db));
    return lean_io_result_mk_ok(r);
}

/* Whether no transaction is open on the connection. */
LEAN_EXPORT lean_obj_res lanes_sqlite_autocommit(b_lean_obj_arg conn) {
    return lean_io_result_mk_ok(lean_box(sqlite3_get_autocommit(lean_get_external_data(conn)) != 0));
}

LEAN_EXPORT lean_obj_res lanes_sqlite_version(lean_obj_arg u) {
    (void)u;
    return lean_mk_string(sqlite3_libversion());
}
