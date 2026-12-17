#!/usr/bin/env python3
"""Compiles all C bindings of `native/` with `-fsanitize=address,undefined` and strict warnings,
links them into a native C test harness against Lean's runtime and bundled OpenSSL, and executes
the harness to exercise `lanes.c`, `aead.c`, `verify.c`, `tls.c`, `sqlite.c`, and `loop.c`.

Run from the repository root.
"""
import os
import pathlib
import subprocess
import sys
import tempfile

NATIVE_SOURCES = [
    "native/lanes.c",
    "native/tls.c",
    "native/verify.c",
    "native/loop.c",
    "native/aead.c",
    "native/sqlite.c",
]

HARNESS_C = r"""
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <lean/lean.h>

void lean_initialize_runtime_module(void);

/* native/lanes.c */
extern lean_obj_res lanes_sha256(b_lean_obj_arg msg);
extern lean_obj_res lanes_hmac_sha256(b_lean_obj_arg key, b_lean_obj_arg msg);
extern uint8_t lanes_same(b_lean_obj_arg a, b_lean_obj_arg b);
extern lean_obj_res lanes_pbkdf2_sha256(b_lean_obj_arg password, b_lean_obj_arg salt,
                                        uint32_t iterations, uint32_t length);
extern lean_obj_res lanes_argon2id(b_lean_obj_arg password, b_lean_obj_arg salt,
                                   b_lean_obj_arg secret, b_lean_obj_arg ad,
                                   uint32_t ops, uint32_t mem_kib, uint32_t lanes);

/* native/aead.c */
extern lean_obj_res lanes_aes_256_gcm_seal(b_lean_obj_arg key, b_lean_obj_arg nonce,
                                           b_lean_obj_arg ad, b_lean_obj_arg msg);
extern lean_obj_res lanes_aes_256_gcm_open(b_lean_obj_arg key, b_lean_obj_arg nonce,
                                           b_lean_obj_arg ad, b_lean_obj_arg sealed);
extern lean_obj_res lanes_chacha20_poly1305_seal(b_lean_obj_arg key, b_lean_obj_arg nonce,
                                                 b_lean_obj_arg ad, b_lean_obj_arg msg);
extern lean_obj_res lanes_chacha20_poly1305_open(b_lean_obj_arg key, b_lean_obj_arg nonce,
                                                 b_lean_obj_arg ad, b_lean_obj_arg sealed);

/* native/verify.c */
extern uint8_t lanes_verify_sha256(b_lean_obj_arg spki, b_lean_obj_arg msg, b_lean_obj_arg sig);
extern uint8_t lanes_verify_pss_sha256(b_lean_obj_arg spki, b_lean_obj_arg msg, b_lean_obj_arg sig);
extern uint8_t lanes_verify_ed25519(b_lean_obj_arg spki, b_lean_obj_arg msg, b_lean_obj_arg sig);

/* native/tls.c */
extern lean_obj_res lanes_tls_file_stamp(b_lean_obj_arg path);
extern lean_obj_res lanes_file_mode(b_lean_obj_arg path);
extern lean_obj_res lanes_tls_trusted(b_lean_obj_arg trust);
extern lean_obj_res lanes_tls_trusted_same(b_lean_obj_arg a, b_lean_obj_arg b);
extern lean_obj_res lanes_tls_new(b_lean_obj_arg trusted, b_lean_obj_arg host, uint8_t ip,
                                  uint8_t check, b_lean_obj_arg alpn);
extern lean_obj_res lanes_tls_identity(b_lean_obj_arg chain, b_lean_obj_arg key);
extern lean_obj_res lanes_tls_accept(b_lean_obj_arg identity);
extern lean_obj_res lanes_tls_feed(b_lean_obj_arg tls, b_lean_obj_arg bytes);
extern lean_obj_res lanes_tls_take(b_lean_obj_arg tls);
extern lean_obj_res lanes_tls_handshake(b_lean_obj_arg tls);
extern lean_obj_res lanes_tls_write(b_lean_obj_arg tls, b_lean_obj_arg bytes);
extern lean_obj_res lanes_tls_read(b_lean_obj_arg tls, uint32_t max);
extern lean_obj_res lanes_tls_closed(b_lean_obj_arg tls);
extern lean_obj_res lanes_tls_shutdown(b_lean_obj_arg tls);
extern lean_obj_res lanes_tls_peer(b_lean_obj_arg tls);
extern lean_obj_res lanes_tls_alpn(b_lean_obj_arg tls);

/* native/sqlite.c */
extern lean_obj_res lanes_sqlite_open(b_lean_obj_arg path, uint32_t busy_ms);
extern lean_obj_res lanes_sqlite_prepare(b_lean_obj_arg conn, b_lean_obj_arg sql);
extern lean_obj_res lanes_sqlite_run(b_lean_obj_arg st, b_lean_obj_arg params, size_t rows_max,
                                     size_t bytes_max);
extern lean_obj_res lanes_sqlite_autocommit(b_lean_obj_arg conn);
extern lean_obj_res lanes_sqlite_version(lean_obj_arg u);

/* native/loop.c */
extern uint32_t lanes_loop_new(void);
extern uint32_t lanes_loop_cpus(void);
extern uint32_t lanes_loop_thread_cpus(void);
extern lean_obj_res lanes_loop_unpin(void);
extern lean_obj_res lanes_loop_files(void);
extern uint8_t lanes_loop_supports_reuseport(void);
extern uint32_t lanes_loop_listen(uint32_t ipv4, uint16_t port, uint32_t backlog);
extern uint32_t lanes_loop_listen_addr(b_lean_obj_arg address, uint16_t port, uint32_t backlog);
extern uint16_t lanes_loop_port(uint32_t fd);
extern lean_obj_res lanes_loop_peer(uint32_t fd);
extern uint32_t lanes_loop_accept(uint32_t listener);
extern uint64_t lanes_loop_pipe(void);
extern uint8_t lanes_loop_give(uint32_t pipe, uint32_t socket);
extern uint32_t lanes_loop_receive(uint32_t pipe);
extern uint32_t lanes_loop_connect(b_lean_obj_arg address, uint16_t port);
extern uint8_t lanes_loop_add(uint32_t loop, uint32_t fd);
extern lean_obj_res lanes_loop_shutdown(uint32_t fd);
extern lean_obj_res lanes_loop_close(uint32_t fd);
extern lean_obj_res lanes_loop_wait(uint32_t loop, lean_obj_arg events, uint32_t timeout_ms);
extern uint64_t lanes_loop_event(b_lean_obj_arg events, size_t index);
extern lean_obj_res lanes_loop_read(uint32_t fd, size_t max);
extern uint64_t lanes_loop_write(uint32_t fd, b_lean_obj_arg bytes, size_t from);

static lean_object *mk_bytes(const void *data, size_t n) {
    lean_object *b = lean_alloc_sarray(1, n, n);
    if (n) memcpy(lean_sarray_cptr(b), data, n);
    return b;
}

static lean_object *read_file_bytes(const char *path) {
    FILE *f = fopen(path, "rb");
    assert(f != NULL);
    assert(fseek(f, 0, SEEK_END) == 0);
    long len = ftell(f);
    assert(len >= 0);
    assert(fseek(f, 0, SEEK_SET) == 0);
    lean_object *b = lean_alloc_sarray(1, (size_t)len, (size_t)len);
    if (len > 0) assert(fread(lean_sarray_cptr(b), 1, (size_t)len, f) == (size_t)len);
    fclose(f);
    return b;
}

static lean_object *unwrap_io_ok(lean_object *res) {
    assert(lean_io_result_is_ok(res));
    lean_object *val = lean_io_result_get_value(res);
    lean_inc(val);
    lean_dec(res);
    return val;
}

static lean_object *unwrap_some(lean_object *opt) {
    assert(lean_is_ctor(opt) && lean_obj_tag(opt) == 1);
    lean_object *val = lean_ctor_get(opt, 0);
    lean_inc(val);
    lean_dec(opt);
    return val;
}

static void test_lanes_crypto(void) {
    lean_object *abc = mk_bytes("abc", 3);
    lean_object *empty = mk_bytes("", 0);
    lean_object *digest = unwrap_some(lanes_sha256(abc));
    assert(lean_sarray_size(digest) == 32);
    assert(lean_sarray_cptr(digest)[0] == 0xba && lean_sarray_cptr(digest)[1] == 0x78);
    assert(lanes_same(digest, digest) == 1);
    assert(lanes_same(digest, abc) == 0);

    lean_object *mac = unwrap_some(lanes_hmac_sha256(abc, abc));
    assert(lean_sarray_size(mac) == 32);
    assert(lanes_same(mac, digest) == 0);

    lean_object *pw = mk_bytes("password", 8);
    lean_object *psalt = mk_bytes("salt", 4);
    assert(lean_is_scalar(lanes_pbkdf2_sha256(pw, psalt, 0, 32)));
    lean_object *dk = unwrap_some(lanes_pbkdf2_sha256(pw, psalt, 1, 32));
    assert(lean_sarray_size(dk) == 32);
    lean_object *dk0 = unwrap_some(lanes_pbkdf2_sha256(pw, psalt, 1, 0));
    assert(lean_sarray_size(dk0) == 0);

    lean_object *salt = mk_bytes("0123456789abcdef", 16);
    lean_object *kdf = lanes_argon2id(abc, salt, empty, empty, 1, 64, 1);
    assert(lean_is_ctor(kdf) && lean_obj_tag(kdf) == 1);
    assert(lean_sarray_size(lean_ctor_get(kdf, 0)) == 32);

    lean_object *bad_kdf = lanes_argon2id(abc, empty, empty, empty, 0, 0, 0);
    assert(lean_is_scalar(bad_kdf));

    lean_dec(kdf);
    lean_dec(salt);
    lean_dec(dk0);
    lean_dec(dk);
    lean_dec(psalt);
    lean_dec(pw);
    lean_dec(mac);
    lean_dec(digest);
    lean_dec(empty);
    lean_dec(abc);
}

static void test_aead(void) {
    unsigned char kbuf[32];
    unsigned char nbuf[12];
    for (size_t i = 0; i < 32; i++) kbuf[i] = (unsigned char)(i + 1);
    for (size_t i = 0; i < 12; i++) nbuf[i] = (unsigned char)(i + 0x20);
    lean_object *key = mk_bytes(kbuf, 32);
    lean_object *nonce = mk_bytes(nbuf, 12);
    lean_object *bad_key = mk_bytes(kbuf, 16);
    lean_object *bad_nonce = mk_bytes(nbuf, 8);
    lean_object *ad = mk_bytes("header", 6);
    lean_object *msg = mk_bytes("hello aead", 10);
    lean_object *short_ct = mk_bytes("short", 5);

    assert(lean_is_scalar(lanes_aes_256_gcm_seal(bad_key, nonce, ad, msg)));
    assert(lean_is_scalar(lanes_aes_256_gcm_seal(key, bad_nonce, ad, msg)));
    assert(lean_is_scalar(lanes_chacha20_poly1305_seal(bad_key, nonce, ad, msg)));
    assert(lean_is_scalar(lanes_chacha20_poly1305_seal(key, bad_nonce, ad, msg)));

    lean_object *empty = mk_bytes("", 0);
    lean_object *wrong_ad = mk_bytes("other!", 6);

    lean_object *gcm_ct = unwrap_some(lanes_aes_256_gcm_seal(key, nonce, ad, msg));
    assert(lean_sarray_size(gcm_ct) == 26);
    assert(lean_is_scalar(lanes_aes_256_gcm_open(bad_key, nonce, ad, gcm_ct)));
    assert(lean_is_scalar(lanes_aes_256_gcm_open(key, bad_nonce, ad, gcm_ct)));
    assert(lean_is_scalar(lanes_aes_256_gcm_open(key, nonce, wrong_ad, gcm_ct)));
    lean_object *gcm_pt = lanes_aes_256_gcm_open(key, nonce, ad, gcm_ct);
    assert(lean_is_ctor(gcm_pt) && lean_obj_tag(gcm_pt) == 1);
    assert(lanes_same(lean_ctor_get(gcm_pt, 0), msg) == 1);
    lean_sarray_cptr(gcm_ct)[0] ^= 1;
    lean_object *gcm_bad = lanes_aes_256_gcm_open(key, nonce, ad, gcm_ct);
    assert(lean_is_scalar(gcm_bad));
    assert(lean_is_scalar(lanes_aes_256_gcm_open(key, nonce, ad, short_ct)));

    /* Empty plaintext + empty AAD -> exact 16-byte tag */
    lean_object *gcm_empty_ct = unwrap_some(lanes_aes_256_gcm_seal(key, nonce, empty, empty));
    assert(lean_sarray_size(gcm_empty_ct) == 16);
    lean_object *gcm_empty_pt = unwrap_some(lanes_aes_256_gcm_open(key, nonce, empty, gcm_empty_ct));
    assert(lean_sarray_size(gcm_empty_pt) == 0);
    assert(lean_is_scalar(lanes_aes_256_gcm_open(key, nonce, ad, gcm_empty_ct)));

    lean_object *cc_ct = unwrap_some(lanes_chacha20_poly1305_seal(key, nonce, ad, msg));
    assert(lean_sarray_size(cc_ct) == 26);
    assert(lean_is_scalar(lanes_chacha20_poly1305_open(key, nonce, wrong_ad, cc_ct)));
    lean_object *cc_pt = lanes_chacha20_poly1305_open(key, nonce, ad, cc_ct);
    assert(lean_is_ctor(cc_pt) && lean_obj_tag(cc_pt) == 1);
    assert(lanes_same(lean_ctor_get(cc_pt, 0), msg) == 1);
    lean_sarray_cptr(cc_ct)[25] ^= 1;
    lean_object *cc_bad = lanes_chacha20_poly1305_open(key, nonce, ad, cc_ct);
    assert(lean_is_scalar(cc_bad));
    assert(lean_is_scalar(lanes_chacha20_poly1305_open(key, nonce, ad, short_ct)));

    lean_object *cc_empty_ct = unwrap_some(lanes_chacha20_poly1305_seal(key, nonce, empty, empty));
    assert(lean_sarray_size(cc_empty_ct) == 16);
    lean_object *cc_empty_pt = unwrap_some(lanes_chacha20_poly1305_open(key, nonce, empty, cc_empty_ct));
    assert(lean_sarray_size(cc_empty_pt) == 0);
    assert(lean_is_scalar(lanes_chacha20_poly1305_open(key, nonce, ad, cc_empty_ct)));

    lean_dec(cc_empty_pt);
    lean_dec(cc_empty_ct);
    lean_dec(cc_pt);
    lean_dec(cc_ct);
    lean_dec(gcm_empty_pt);
    lean_dec(gcm_empty_ct);
    lean_dec(gcm_pt);
    lean_dec(gcm_ct);
    lean_dec(wrong_ad);
    lean_dec(empty);
    lean_dec(short_ct);
    lean_dec(msg);
    lean_dec(ad);
    lean_dec(bad_nonce);
    lean_dec(bad_key);
    lean_dec(nonce);
    lean_dec(key);
}

static void test_verify(const char *spki_path, const char *sig_path,
                        const char *rsa_spki_path, const char *pss_sig_path,
                        const char *pss_bad_salt_path,
                        const char *ed_spki_path, const char *ed_sig_path) {
    lean_object *spki = read_file_bytes(spki_path);
    lean_object *sig = read_file_bytes(sig_path);
    lean_object *rsa_spki = read_file_bytes(rsa_spki_path);
    lean_object *pss_sig = read_file_bytes(pss_sig_path);
    lean_object *pss_bad_salt = read_file_bytes(pss_bad_salt_path);
    lean_object *ed_spki = read_file_bytes(ed_spki_path);
    lean_object *ed_sig = read_file_bytes(ed_sig_path);
    lean_object *msg = mk_bytes("lanes-verify-test", 17);
    lean_object *wrong = mk_bytes("lanes-verify-nope", 17);
    lean_object *bad_spki = mk_bytes("not-der", 7);
    lean_object *empty = mk_bytes("", 0);

    /* Trailing DER garbage must be rejected */
    size_t spki_n = lean_sarray_size(spki);
    lean_object *spki_trailing = lean_alloc_sarray(1, spki_n + 1, spki_n + 1);
    memcpy(lean_sarray_cptr(spki_trailing), lean_sarray_cptr(spki), spki_n);
    lean_sarray_cptr(spki_trailing)[spki_n] = 0x00;

    assert(lanes_verify_sha256(spki, msg, sig) == 1);
    assert(lanes_verify_sha256(spki, wrong, sig) == 0);
    assert(lanes_verify_sha256(bad_spki, msg, sig) == 0);
    assert(lanes_verify_sha256(spki_trailing, msg, sig) == 0);
    assert(lanes_verify_sha256(empty, msg, sig) == 0);
    assert(lanes_verify_sha256(spki, empty, sig) == 0);
    assert(lanes_verify_sha256(spki, msg, empty) == 0);
    assert(lanes_verify_sha256(empty, empty, empty) == 0);

    /* RSASSA-PSS (PS256) */
    assert(lanes_verify_pss_sha256(rsa_spki, msg, pss_sig) == 1);
    assert(lanes_verify_pss_sha256(rsa_spki, wrong, pss_sig) == 0);
    assert(lanes_verify_pss_sha256(rsa_spki, msg, pss_bad_salt) == 0);
    assert(lanes_verify_pss_sha256(spki, msg, pss_sig) == 0);
    assert(lanes_verify_pss_sha256(bad_spki, msg, pss_sig) == 0);
    lean_sarray_cptr(pss_sig)[0] ^= 1;
    assert(lanes_verify_pss_sha256(rsa_spki, msg, pss_sig) == 0);

    /* Ed25519 */
    assert(lanes_verify_ed25519(ed_spki, msg, ed_sig) == 1);
    assert(lanes_verify_ed25519(ed_spki, wrong, ed_sig) == 0);
    assert(lanes_verify_ed25519(bad_spki, msg, ed_sig) == 0);
    assert(lanes_verify_ed25519(spki, msg, ed_sig) == 0);
    lean_sarray_cptr(ed_sig)[0] ^= 1;
    assert(lanes_verify_ed25519(ed_spki, msg, ed_sig) == 0);

    lean_dec(spki_trailing);
    lean_dec(empty);
    lean_dec(bad_spki);
    lean_dec(wrong);
    lean_dec(msg);
    lean_dec(ed_sig);
    lean_dec(ed_spki);
    lean_dec(pss_bad_salt);
    lean_dec(pss_sig);
    lean_dec(rsa_spki);
    lean_dec(sig);
    lean_dec(spki);
}

static void pump_tls(lean_object *from, lean_object *to) {
    lean_object *out = unwrap_io_ok(lanes_tls_take(from));
    if (lean_sarray_size(out) > 0) {
        lean_object *fed = lanes_tls_feed(to, out);
        assert(lean_io_result_is_ok(fed));
        lean_dec(fed);
    }
    lean_dec(out);
}

static int run_handshake(lean_object *cli, lean_object *srv) {
    int c_done = 0, s_done = 0;
    for (int i = 0; i < 32 && !(c_done && s_done); i++) {
        if (!c_done) {
            lean_object *r = lanes_tls_handshake(cli);
            if (lean_io_result_is_error(r)) { lean_dec(r); return 0; }
            c_done = (int)lean_unbox(lean_io_result_get_value(r));
            lean_dec(r);
            pump_tls(cli, srv);
        }
        if (!s_done) {
            lean_object *r = lanes_tls_handshake(srv);
            if (lean_io_result_is_error(r)) { lean_dec(r); return 0; }
            s_done = (int)lean_unbox(lean_io_result_get_value(r));
            lean_dec(r);
            pump_tls(srv, cli);
        }
    }
    return c_done && s_done;
}

static void test_tls(const char *cert_path, const char *key_path,
                     const char *wrong_key_path, const char *enc_key_path) {
    lean_object *cert_s = lean_mk_string(cert_path);
    lean_object *key_s = lean_mk_string(key_path);
    lean_object *wrong_key_s = lean_mk_string(wrong_key_path);
    lean_object *enc_key_s = lean_mk_string(enc_key_path);
    lean_object *host = lean_mk_string("localhost");
    lean_object *alpn = mk_bytes("\x08http/1.1", 9);
    lean_object *empty = mk_bytes("", 0);

    /* file_mode and file_stamp helpers + embedded NUL rejection */
    lean_object *mode_opt = unwrap_io_ok(lanes_file_mode(cert_s));
    assert(lean_is_ctor(mode_opt) && lean_obj_tag(mode_opt) == 1);
    lean_dec(mode_opt);
    lean_object *stamp_opt = unwrap_io_ok(lanes_tls_file_stamp(cert_s));
    assert(lean_is_ctor(stamp_opt) && lean_obj_tag(stamp_opt) == 1);
    lean_dec(stamp_opt);

    lean_object *nul_s = lean_mk_string_from_bytes("a\0b", 3);
    lean_object *nul_mode = unwrap_io_ok(lanes_file_mode(nul_s));
    assert(lean_is_scalar(nul_mode));
    lean_object *nul_stamp = unwrap_io_ok(lanes_tls_file_stamp(nul_s));
    assert(lean_is_scalar(nul_stamp));
    lean_object *nul_trust = lanes_tls_trusted(nul_s);
    assert(lean_io_result_is_error(nul_trust));
    lean_dec(nul_trust);
    lean_object *nul_id1 = lanes_tls_identity(nul_s, key_s);
    assert(lean_io_result_is_error(nul_id1));
    lean_dec(nul_id1);
    lean_object *nul_id2 = lanes_tls_identity(cert_s, nul_s);
    assert(lean_io_result_is_error(nul_id2));
    lean_dec(nul_id2);

    /* Mismatched cert/key and encrypted key must fail at load time */
    lean_object *bad_id = lanes_tls_identity(cert_s, wrong_key_s);
    assert(lean_io_result_is_error(bad_id));
    lean_dec(bad_id);
    lean_object *enc_id = lanes_tls_identity(cert_s, enc_key_s);
    assert(lean_io_result_is_error(enc_id));
    lean_dec(enc_id);

    lean_object *t1 = unwrap_io_ok(lanes_tls_trusted(cert_s));
    lean_object *t2 = unwrap_io_ok(lanes_tls_trusted(cert_s));
    lean_object *same_self = unwrap_io_ok(lanes_tls_trusted_same(t1, t1));
    assert(lean_unbox(same_self) == 1);
    lean_object *same_fresh = unwrap_io_ok(lanes_tls_trusted_same(t1, t2));
    assert(lean_unbox(same_fresh) == 0);

    /* Embedded NUL and leading-dot host rejection */
    lean_object *nul_cli = lanes_tls_new(t1, nul_s, 0, 1, alpn);
    assert(lean_io_result_is_error(nul_cli));
    lean_dec(nul_cli);
    lean_object *dot_host = lean_mk_string(".localhost");
    lean_object *dot_cli = lanes_tls_new(t1, dot_host, 0, 1, alpn);
    assert(lean_io_result_is_error(dot_cli));
    lean_dec(dot_cli);
    lean_dec(dot_host);
    lean_dec(nul_s);

    lean_object *id = unwrap_io_ok(lanes_tls_identity(cert_s, key_s));
    lean_object *srv = unwrap_io_ok(lanes_tls_accept(id));
    lean_object *cli = unwrap_io_ok(lanes_tls_new(t1, host, 0, 1, alpn));
    assert(run_handshake(cli, srv) == 1);

    lean_object *chosen = unwrap_io_ok(lanes_tls_alpn(cli));
    assert(lean_sarray_size(chosen) == 8 && memcmp(lean_sarray_cptr(chosen), "http/1.1", 8) == 0);
    lean_object *peer = unwrap_io_ok(lanes_tls_peer(cli));
    assert(lean_sarray_size(peer) > 0);

    /* Zero-length feed / write / read */
    lean_object *z_feed = lanes_tls_feed(cli, empty);
    assert(lean_io_result_is_ok(z_feed));
    lean_dec(z_feed);
    lean_object *z_write = lanes_tls_write(cli, empty);
    assert(lean_io_result_is_ok(z_write));
    lean_dec(z_write);
    lean_object *z_read = unwrap_io_ok(lanes_tls_read(srv, 0));
    assert(lean_sarray_size(z_read) == 0);
    lean_dec(z_read);

    lean_object *ping = mk_bytes("ping-tls", 8);
    lean_object *w = lanes_tls_write(cli, ping);
    assert(lean_io_result_is_ok(w));
    lean_dec(w);
    pump_tls(cli, srv);

    lean_object *got = unwrap_io_ok(lanes_tls_read(srv, 64));
    assert(lanes_same(got, ping) == 1);

    lean_object *sh = lanes_tls_shutdown(cli);
    assert(lean_io_result_is_ok(sh));
    lean_dec(sh);
    pump_tls(cli, srv);
    lean_object *eof_read = unwrap_io_ok(lanes_tls_read(srv, 64));
    assert(lean_sarray_size(eof_read) == 0);
    lean_object *closed = unwrap_io_ok(lanes_tls_closed(srv));
    assert(lean_unbox(closed) == 1);

    /* IP SAN verification: 127.0.0.1 succeeds, 127.0.0.2 fails */
    lean_object *ip_ok = lean_mk_string("127.0.0.1");
    lean_object *srv_ip = unwrap_io_ok(lanes_tls_accept(id));
    lean_object *cli_ip = unwrap_io_ok(lanes_tls_new(t1, ip_ok, 1, 1, alpn));
    assert(run_handshake(cli_ip, srv_ip) == 1);
    lean_dec(cli_ip);
    lean_dec(srv_ip);
    lean_dec(ip_ok);

    lean_object *ip_bad = lean_mk_string("127.0.0.2");
    lean_object *srv_ip2 = unwrap_io_ok(lanes_tls_accept(id));
    lean_object *cli_ip2 = unwrap_io_ok(lanes_tls_new(t1, ip_bad, 1, 1, alpn));
    assert(run_handshake(cli_ip2, srv_ip2) == 0);
    lean_dec(cli_ip2);
    lean_dec(srv_ip2);
    lean_dec(ip_bad);

    /* ALPN mismatch: offering only h2 fails against http/1.1-only server */
    lean_object *h2_alpn = mk_bytes("\x02h2", 3);
    lean_object *srv_alpn = unwrap_io_ok(lanes_tls_accept(id));
    lean_object *cli_alpn = unwrap_io_ok(lanes_tls_new(t1, host, 0, 1, h2_alpn));
    assert(run_handshake(cli_alpn, srv_alpn) == 0);
    lean_dec(cli_alpn);
    lean_dec(srv_alpn);
    lean_dec(h2_alpn);

    /* LANES_TLS_BIO_MAX (4 MiB) cap enforcement on lanes_tls_feed */
    size_t bio_max = 4u * 1024u * 1024u;
    lean_object *srv_cap = unwrap_io_ok(lanes_tls_accept(id));
    lean_object *full_buf = lean_alloc_sarray(1, bio_max, bio_max);
    memset(lean_sarray_cptr(full_buf), 0x41, bio_max);
    lean_object *one_byte = mk_bytes("x", 1);
    lean_object *cap_ok = lanes_tls_feed(srv_cap, full_buf);
    assert(lean_io_result_is_ok(cap_ok));
    lean_dec(cap_ok);
    lean_object *cap_over = lanes_tls_feed(srv_cap, one_byte);
    assert(lean_io_result_is_error(cap_over));
    lean_dec(cap_over);
    lean_dec(srv_cap);

    lean_object *srv_cap2 = unwrap_io_ok(lanes_tls_accept(id));
    lean_object *over_buf = lean_alloc_sarray(1, bio_max + 1, bio_max + 1);
    memset(lean_sarray_cptr(over_buf), 0x42, bio_max + 1);
    lean_object *cap_over2 = lanes_tls_feed(srv_cap2, over_buf);
    assert(lean_io_result_is_error(cap_over2));
    lean_dec(cap_over2);
    lean_dec(srv_cap2);
    lean_dec(over_buf);
    lean_dec(one_byte);
    lean_dec(full_buf);

    lean_dec(eof_read);
    lean_dec(got);
    lean_dec(ping);
    lean_dec(peer);
    lean_dec(chosen);
    lean_dec(cli);
    lean_dec(srv);
    lean_dec(id);
    lean_dec(t2);
    lean_dec(t1);
    lean_dec(empty);
    lean_dec(alpn);
    lean_dec(host);
    lean_dec(enc_key_s);
    lean_dec(wrong_key_s);
    lean_dec(key_s);
    lean_dec(cert_s);
}

static lean_object *sqlite_val_int(int64_t v) {
    lean_object *r = lean_alloc_ctor(1, 0, sizeof(uint64_t));
    lean_ctor_set_uint64(r, 0, (uint64_t)v);
    return r;
}

static lean_object *sqlite_val_text(const char *s) {
    lean_object *r = lean_alloc_ctor(2, 1, 0);
    lean_ctor_set(r, 0, lean_mk_string(s));
    return r;
}

static lean_object *sqlite_val_blob(const void *p, size_t n) {
    lean_object *r = lean_alloc_ctor(3, 1, 0);
    lean_ctor_set(r, 0, mk_bytes(p, n));
    return r;
}

static void test_sqlite(void) {
    lean_object *ver = lanes_sqlite_version(lean_box(0));
    assert(strlen(lean_string_cstr(ver)) > 0);
    lean_dec(ver);

    /* Embedded NUL in path must be rejected */
    lean_object *nul_path = lean_mk_string_from_bytes("a\0b.db", 6);
    lean_object *nul_res = lanes_sqlite_open(nul_path, 0);
    assert(lean_io_result_is_error(nul_res));
    lean_dec(nul_res);
    lean_dec(nul_path);

    lean_object *mem = lean_mk_string(":memory:");
    lean_object *conn = unwrap_io_ok(lanes_sqlite_open(mem, 1000));
    lean_object *ac = unwrap_io_ok(lanes_sqlite_autocommit(conn));
    assert(lean_unbox(ac) == 1);

    lean_object *empty_params = lean_mk_empty_array();
    lean_object *ddl_sql = lean_mk_string("CREATE TABLE t (id INTEGER PRIMARY KEY, name TEXT, raw BLOB)");
    lean_object *ddl_p = unwrap_io_ok(lanes_sqlite_prepare(conn, ddl_sql));
    assert(lean_obj_tag(ddl_p) == 0);
    lean_object *ddl_res = unwrap_io_ok(lanes_sqlite_run(lean_ctor_get(ddl_p, 0), empty_params, 10, 1024));
    assert(lean_obj_tag(ddl_res) == 0);

    lean_object *ins_sql = lean_mk_string("INSERT INTO t (id, name, raw) VALUES (?, ?, ?)");
    lean_object *ins_p = unwrap_io_ok(lanes_sqlite_prepare(conn, ins_sql));
    assert(lean_obj_tag(ins_p) == 0);
    lean_object *params = lean_alloc_array(0, 3);
    params = lean_array_push(params, sqlite_val_int(42));
    params = lean_array_push(params, sqlite_val_text("alice"));
    params = lean_array_push(params, sqlite_val_blob("\x01\x02\x03", 3));
    lean_object *ins_res = unwrap_io_ok(lanes_sqlite_run(lean_ctor_get(ins_p, 0), params, 10, 1024));
    assert(lean_obj_tag(ins_res) == 0);

    lean_object *sel_sql = lean_mk_string("SELECT id, name, raw FROM t");
    lean_object *sel_p = unwrap_io_ok(lanes_sqlite_prepare(conn, sel_sql));
    assert(lean_obj_tag(sel_p) == 0);
    lean_object *sel_res = unwrap_io_ok(lanes_sqlite_run(lean_ctor_get(sel_p, 0), empty_params, 10, 1024));
    assert(lean_obj_tag(sel_res) == 0);
    assert(lean_array_size(lean_ctor_get(sel_res, 0)) == 1);

    /* Limit check: rows_max = 0 must return error tag 1 */
    lean_object *lim_res = unwrap_io_ok(lanes_sqlite_run(lean_ctor_get(sel_p, 0), empty_params, 0, 1024));
    assert(lean_obj_tag(lim_res) == 1);

    /* Multi-statement prepare must be rejected */
    lean_object *multi_sql = lean_mk_string("SELECT 1; SELECT 2");
    lean_object *multi_p = unwrap_io_ok(lanes_sqlite_prepare(conn, multi_sql));
    assert(lean_obj_tag(multi_p) == 1);

    /* Zombie-DB lifetime check: dropping Conn before running prepared Stmt keeps DB live */
    lean_object *z_conn = unwrap_io_ok(lanes_sqlite_open(mem, 0));
    lean_object *z_sql = lean_mk_string("SELECT 99");
    lean_object *z_p = unwrap_io_ok(lanes_sqlite_prepare(z_conn, z_sql));
    assert(lean_obj_tag(z_p) == 0);
    lean_dec(z_conn);
    lean_object *z_res = unwrap_io_ok(lanes_sqlite_run(lean_ctor_get(z_p, 0), empty_params, 10, 1024));
    assert(lean_obj_tag(z_res) == 0);
    lean_dec(z_res);
    lean_dec(z_p);
    lean_dec(z_sql);

    lean_dec(multi_p);
    lean_dec(multi_sql);
    lean_dec(lim_res);
    lean_dec(sel_res);
    lean_dec(sel_p);
    lean_dec(sel_sql);
    lean_dec(ins_res);
    lean_dec(params);
    lean_dec(ins_p);
    lean_dec(ins_sql);
    lean_dec(ddl_res);
    lean_dec(ddl_p);
    lean_dec(ddl_sql);
    lean_dec(empty_params);
    lean_dec(conn);
    lean_dec(mem);
}

static void test_loop(void) {
    assert(lanes_loop_cpus() >= 1);
    assert(lanes_loop_thread_cpus() >= 1);
    lean_dec(lanes_loop_unpin());
    lean_dec(lanes_loop_files());
    uint8_t rp = lanes_loop_supports_reuseport();
    assert(rp == 0 || rp == 1);

    uint32_t loop = lanes_loop_new();
    assert(loop != UINT32_MAX);

    uint32_t listener = lanes_loop_listen(0x7f000001u, 0, 16);
    assert(listener != UINT32_MAX);
    uint16_t port = lanes_loop_port(listener);
    assert(port > 0);
    assert(lanes_loop_add(loop, listener) == 1);

    lean_object *events = lean_alloc_sarray(1, 0, 8 * 16);
    /* Exercise non-exclusive events reallocation branch (!lean_is_exclusive) */
    lean_inc(events);
    lean_object *shared_ref = events;
    events = lanes_loop_wait(loop, events, 0);
    lean_dec(shared_ref);
    /* OOB event index must return 0 */
    assert(lanes_loop_event(events, 9999) == 0);
    /* Invalid loop fd must return empty cleanly */
    events = lanes_loop_wait(UINT32_MAX, events, 0);
    assert(lean_sarray_size(events) == 0);

    unsigned char lo4[4] = {127, 0, 0, 1};
    lean_object *addr = mk_bytes(lo4, 4);
    uint32_t client = lanes_loop_connect(addr, port);
    assert(client != UINT32_MAX);

    uint32_t server = UINT32_MAX;
    for (int i = 0; i < 20 && server == UINT32_MAX; i++) {
        events = lanes_loop_wait(loop, events, 100);
        if (lean_sarray_size(events) > 0) {
            (void)lanes_loop_event(events, 0);
            server = lanes_loop_accept(listener);
        }
    }
    assert(server != UINT32_MAX);
    lean_object *peer = lanes_loop_peer(server);
    assert(lean_sarray_size(peer) == 4);
    lean_dec(peer);

    /* Zero-length read and out-of-range write offset */
    lean_object *rd0 = lanes_loop_read(server, 0);
    assert(lean_is_ctor(rd0) && lean_obj_tag(rd0) == 0);
    assert(lean_sarray_size(lean_ctor_get(rd0, 0)) == 0);
    lean_dec(rd0);

    lean_object *payload = mk_bytes("hello-loop", 10);
    assert(lanes_loop_write(client, payload, 10) == 0);
    assert(lanes_loop_write(client, payload, 100) == 0);
    uint64_t wrote = 0;
    for (int i = 0; i < 20 && wrote == 0; i++) {
        wrote = lanes_loop_write(client, payload, 0);
    }
    assert(wrote == 10);

    assert(lanes_loop_add(loop, server) == 1);
    lean_object *rd = NULL;
    for (int i = 0; i < 20; i++) {
        events = lanes_loop_wait(loop, events, 100);
        rd = lanes_loop_read(server, 64);
        if (lean_is_ctor(rd) && lean_obj_tag(rd) == 0) break;
        lean_dec(rd);
        rd = NULL;
    }
    assert(rd != NULL && lean_is_ctor(rd) && lean_obj_tag(rd) == 0);
    assert(lanes_same(lean_ctor_get(rd, 0), payload) == 1);
    lean_dec(rd);
    lean_dec(payload);

    /* Exercise IPv6 listening and sockaddr_in6 port lookup when IPv6 loopback is available */
    unsigned char lo6[16] = {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1};
    lean_object *addr6 = mk_bytes(lo6, 16);
    uint32_t ls6 = lanes_loop_listen_addr(addr6, 0, 8);
    if (ls6 != UINT32_MAX) {
        assert(lanes_loop_port(ls6) > 0);
        lean_dec(lanes_loop_close(ls6));
    }
    lean_dec(addr6);

    /* Exercise fd passing over loop pipe (read end in low 32 bits, write end in high 32 bits) */
    uint64_t pipe = lanes_loop_pipe();
    assert(pipe != UINT64_MAX);
    uint32_t p_read = (uint32_t)(pipe & 0xffffffffu);
    uint32_t p_write = (uint32_t)(pipe >> 32);
    assert(lanes_loop_give(p_write, server) == 1);
    uint32_t received = lanes_loop_receive(p_read);
    assert(received == server);

    /* Sentinel FDs (> INT_MAX) must be no-ops in close and shutdown */
    lean_dec(lanes_loop_shutdown(UINT32_MAX));
    lean_dec(lanes_loop_close(UINT32_MAX));
    lean_dec(lanes_loop_close(0xFFFFFFFEu));
    lean_dec(lanes_loop_close(0x80000000u));

    lean_dec(lanes_loop_shutdown(client));
    lean_dec(lanes_loop_close(client));
    lean_dec(lanes_loop_close(server));
    lean_dec(lanes_loop_close(p_read));
    lean_dec(lanes_loop_close(p_write));
    lean_dec(lanes_loop_close(listener));
    lean_dec(lanes_loop_close(loop));
    lean_dec(events);
    lean_dec(addr);
}

int main(int argc, char **argv) {
    assert(argc == 12);
    lean_initialize_runtime_module();
    test_lanes_crypto();
    test_aead();
    test_verify(argv[3], argv[4], argv[7], argv[8], argv[9], argv[10], argv[11]);
    test_tls(argv[1], argv[2], argv[5], argv[6]);
    test_sqlite();
    test_loop();
    printf("native-asan: all 6 C modules passed under ASan+UBSan\n");
    return 0;
}
"""


def main() -> None:
    prefix = pathlib.Path(
        subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True).stdout.strip()
    )
    lean_inc = str(prefix / "include")
    lean_lib = str(prefix / "lib")
    lean_rt_lib = str(prefix / "lib" / "lean")

    with tempfile.TemporaryDirectory(prefix="lanes-asan-") as tmp_str:
        tmp = pathlib.Path(tmp_str)

        # Generate temporary keys, certs, SPKI DERs, and signatures.
        key_pem = tmp / "key.pem"
        wrong_key_pem = tmp / "wrong_key.pem"
        enc_key_pem = tmp / "enc_key.pem"
        cert_pem = tmp / "cert.pem"
        spki_der = tmp / "spki.der"
        rsa_spki_der = tmp / "rsa_spki.der"
        ed_key_pem = tmp / "ed_key.pem"
        ed_spki_der = tmp / "ed_spki.der"
        msg_bin = tmp / "msg.bin"
        sig_der = tmp / "sig.der"
        pss_sig = tmp / "pss_sig.bin"
        pss_bad_salt_sig = tmp / "pss_bad_salt.bin"
        ed_sig = tmp / "ed_sig.bin"
        msg_bin.write_bytes(b"lanes-verify-test")

        subprocess.run(
            ["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1",
             "-nodes", "-keyout", str(key_pem), "-out", str(cert_pem), "-days", "1",
             "-subj", "/CN=localhost", "-addext", "subjectAltName=DNS:localhost,IP:127.0.0.1"],
            check=True, capture_output=True,
        )
        subprocess.run(
            ["openssl", "genrsa", "-out", str(wrong_key_pem), "2048"],
            check=True, capture_output=True,
        )
        subprocess.run(
            ["openssl", "pkey", "-in", str(key_pem), "-aes128", "-passout", "pass:testpass",
             "-out", str(enc_key_pem)],
            check=True, capture_output=True,
        )
        subprocess.run(
            ["openssl", "pkey", "-in", str(key_pem), "-pubout", "-outform", "DER", "-out", str(spki_der)],
            check=True, capture_output=True,
        )
        subprocess.run(
            ["openssl", "dgst", "-sha256", "-sign", str(key_pem), "-out", str(sig_der), str(msg_bin)],
            check=True, capture_output=True,
        )
        subprocess.run(
            ["openssl", "pkey", "-in", str(wrong_key_pem), "-pubout", "-outform", "DER",
             "-out", str(rsa_spki_der)],
            check=True, capture_output=True,
        )
        subprocess.run(
            ["openssl", "dgst", "-sha256", "-sigopt", "rsa_padding_mode:pss",
             "-sigopt", "rsa_pss_saltlen:32", "-sigopt", "rsa_mgf1_md:sha256",
             "-sign", str(wrong_key_pem), "-out", str(pss_sig), str(msg_bin)],
            check=True, capture_output=True,
        )
        subprocess.run(
            ["openssl", "dgst", "-sha256", "-sigopt", "rsa_padding_mode:pss",
             "-sigopt", "rsa_pss_saltlen:20", "-sigopt", "rsa_mgf1_md:sha256",
             "-sign", str(wrong_key_pem), "-out", str(pss_bad_salt_sig), str(msg_bin)],
            check=True, capture_output=True,
        )
        subprocess.run(
            ["openssl", "genpkey", "-algorithm", "ED25519", "-out", str(ed_key_pem)],
            check=True, capture_output=True,
        )
        subprocess.run(
            ["openssl", "pkey", "-in", str(ed_key_pem), "-pubout", "-outform", "DER",
             "-out", str(ed_spki_der)],
            check=True, capture_output=True,
        )
        subprocess.run(
            ["openssl", "pkeyutl", "-sign", "-inkey", str(ed_key_pem), "-rawin",
             "-in", str(msg_bin), "-out", str(ed_sig)],
            check=True, capture_output=True,
        )

        objs: list[str] = []
        san_flags = ["-O1", "-g", "-fPIC", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"]
        warn_flags = ["-Wall", "-Wextra", "-Werror", "-Wstrict-prototypes", "-Wshadow"]

        for src in NATIVE_SOURCES:
            obj = str(tmp / (pathlib.Path(src).name + ".o"))
            subprocess.run(
                ["cc", "-c", *san_flags, *warn_flags,
                 "-isystem", lean_inc, "-I", "native", "-isystem", "native/sqlite",
                 src, "-o", obj],
                check=True,
            )
            objs.append(obj)

        sqlite_obj = str(tmp / "sqlite3.o")
        subprocess.run(
            ["cc", "-c", "-O1", "-g", "-fPIC", "-I", "native/sqlite",
             "-DSQLITE_THREADSAFE=1", "native/sqlite/sqlite3.c", "-o", sqlite_obj],
            check=True,
        )
        objs.append(sqlite_obj)

        harness_c = tmp / "harness.c"
        harness_c.write_text(HARNESS_C)
        harness_obj = str(tmp / "harness.o")
        subprocess.run(
            ["cc", "-c", *san_flags, *warn_flags,
             "-isystem", lean_inc, str(harness_c), "-o", harness_obj],
            check=True,
        )
        objs.append(harness_obj)

        exe = str(tmp / "native_asan_test")
        subprocess.run(
            ["cc", "-fsanitize=address,undefined", "-fno-omit-frame-pointer", *objs,
             "-L", lean_rt_lib, "-L", lean_lib,
             f"-Wl,-rpath,{lean_rt_lib}", f"-Wl,-rpath,{lean_lib}",
             "-lleanshared", str(prefix / "lib" / "libssl.a"), str(prefix / "lib" / "libcrypto.a"),
             "-lpthread", "-ldl", "-lm", "-o", exe],
            check=True,
        )

        env = os.environ.copy()
        env["ASAN_OPTIONS"] = "detect_leaks=0:halt_on_error=1"
        env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
        subprocess.run(
            [exe, str(cert_pem), str(key_pem), str(spki_der), str(sig_der),
             str(wrong_key_pem), str(enc_key_pem), str(rsa_spki_der),
             str(pss_sig), str(pss_bad_salt_sig), str(ed_spki_der), str(ed_sig)],
            env=env, check=True,
        )


if __name__ == "__main__":
    main()
