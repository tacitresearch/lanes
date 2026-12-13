/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

TLS sessions from OpenSSL, declared in `Lanes/Lib/Net/IO/Tls.lean`. They do no IO: the caller hands
them the bytes that arrived and sends the bytes they give back, so they sit on any socket. A
client verifies the server's certificate, always, against the certificates of a file the caller
names, and the name or address it is for unless the caller asks for the chain only. It gives the
server's certificate, for channel binding, and offers and reports ALPN protocols. A server
presents a certificate chain and its key read from PEM files once, into an identity its
sessions share; it speaks TLS 1.2 with forward-secret AEAD suites only, or TLS 1.3, and answers
ALPN with `http/1.1` alone. Nothing here writes a key, or anything else, anywhere but into
OpenSSL. Arguments are borrowed.
*/
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <wincrypt.h>
#else
#include <pthread.h>
#include <sys/stat.h>
#endif
#include <lean/lean.h>
#include "ossl_abi.h"

static lean_external_class *lanes_tls_class;
static lean_external_class *lanes_tls_identity_class;

static void lanes_tls_free(void *ssl) { SSL_free(ssl); }

static void lanes_tls_identity_free(void *ctx) { SSL_CTX_free(ctx); }

static void lanes_tls_each(void *ssl, b_lean_obj_arg f) { (void)ssl; (void)f; }

static void lanes_tls_register(void) {
    lanes_tls_class = lean_register_external_class(lanes_tls_free, lanes_tls_each);
    lanes_tls_identity_class = lean_register_external_class(lanes_tls_identity_free, lanes_tls_each);
}

#ifdef _WIN32
static INIT_ONCE lanes_tls_once = INIT_ONCE_STATIC_INIT;
static BOOL CALLBACK lanes_tls_register_win(PINIT_ONCE o, PVOID p, PVOID *c) {
    (void)o; (void)p; (void)c;
    lanes_tls_register();
    return TRUE;
}
static void lanes_tls_init_once(void) {
    InitOnceExecuteOnce(&lanes_tls_once, lanes_tls_register_win, NULL, NULL);
}

static int lanes_tls_windows_root_usable(PCCERT_CONTEXT cert) {
    if (!cert || !cert->pCertInfo || !(cert->dwCertEncodingType & X509_ASN_ENCODING)) return 0;
    if (CertVerifyTimeValidity(NULL, cert->pCertInfo) != 0) return 0;
#ifdef CERT_DISALLOWED_FILETIME_PROP_ID
    DWORD disallowed_cb = 0;
    if (CertGetCertificateContextProperty(cert, CERT_DISALLOWED_FILETIME_PROP_ID, NULL, &disallowed_cb))
        return 0;
#endif
    DWORD cb = 0;
    SetLastError(0);
    if (!CertGetEnhancedKeyUsage(cert, 0, NULL, &cb))
        return GetLastError() == (DWORD)CRYPT_E_NOT_FOUND;
    if (cb < sizeof(CERT_ENHKEY_USAGE)) return 0;
    unsigned char stack_buf[1024];
    unsigned char *buf = cb <= sizeof stack_buf ? stack_buf : malloc(cb);
    if (!buf) return 0;
    PCERT_ENHKEY_USAGE usage = (PCERT_ENHKEY_USAGE)buf;
    int usable = 0;
    SetLastError(0);
    if (CertGetEnhancedKeyUsage(cert, 0, usage, &cb)) {
        if (usage->cUsageIdentifier == 0) {
            usable = GetLastError() == (DWORD)CRYPT_E_NOT_FOUND;
        } else {
            for (DWORD i = 0; i < usage->cUsageIdentifier; i++) {
                const char *oid = usage->rgpszUsageIdentifier[i];
                if (oid && (strcmp(oid, szOID_PKIX_KP_SERVER_AUTH) == 0
                            || strcmp(oid, "2.5.29.37.0") == 0)) {
                    usable = 1;
                    break;
                }
            }
        }
    }
    if (buf != stack_buf) free(buf);
    return usable;
}

static int lanes_tls_load_windows_roots(SSL_CTX *ctx) {
    X509_STORE *store = SSL_CTX_get_cert_store(ctx);
    if (!store) return 0;
    HCERTSTORE sys = CertOpenSystemStoreA(0, "ROOT");
    if (!sys) return 0;
    PCCERT_CONTEXT cert = NULL;
    int loaded = 0;
    while ((cert = CertEnumCertificatesInStore(sys, cert)) != NULL) {
        if (!lanes_tls_windows_root_usable(cert)) continue;
        const unsigned char *p = cert->pbCertEncoded;
        X509 *x = d2i_X509(NULL, &p, (long)cert->cbCertEncoded);
        if (x) {
            if (X509_STORE_add_cert(store, x) == 1) loaded++;
            else ERR_clear_error();
            X509_free(x);
        }
    }
    CertCloseStore(sys, 0);
    return loaded > 0;
}
#else
static pthread_once_t lanes_tls_once = PTHREAD_ONCE_INIT;
static void lanes_tls_init_once(void) {
    pthread_once(&lanes_tls_once, lanes_tls_register);
}
#endif

static int lanes_tls_has_nul(b_lean_obj_arg s) {
    size_t size = lean_string_size(s);
    return size == 0 || memchr(lean_string_cstr(s), '\0', size - 1) != NULL;
}

static lean_obj_res lanes_tls_some(lean_obj_arg val) {
    lean_object *opt = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(opt, 0, val);
    return lean_io_result_mk_ok(opt);
}

/* File stamp for client trust-store cache invalidation (`none` if missing or invalid path). */
LEAN_EXPORT lean_obj_res lanes_tls_file_stamp(b_lean_obj_arg path_obj) {
    if (lanes_tls_has_nul(path_obj)) return lean_io_result_mk_ok(lean_box(0));
    const char *path = lean_string_cstr(path_obj);
    uint64_t fields[5] = { 0, 0, 0, 0, 0 };
#ifdef _WIN32
    if (path[0] == '\0')
        return lanes_tls_some(lean_alloc_sarray(1, 0, 0));
    WIN32_FILE_ATTRIBUTE_DATA info;
    if (!GetFileAttributesExA(path, GetFileExInfoStandard, &info))
        return lean_io_result_mk_ok(lean_box(0));
    fields[0] = ((uint64_t)info.nFileSizeHigh << 32) | (uint64_t)info.nFileSizeLow;
    fields[1] = ((uint64_t)info.ftLastWriteTime.dwHighDateTime << 32)
              | (uint64_t)info.ftLastWriteTime.dwLowDateTime;
#else
    struct stat st;
    if (stat(path, &st) != 0)
        return lean_io_result_mk_ok(lean_box(0));
    fields[0] = (uint64_t)st.st_size;
#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__NetBSD__) || defined(__OpenBSD__)
    fields[1] = (uint64_t)st.st_mtimespec.tv_sec;
    fields[2] = (uint64_t)st.st_mtimespec.tv_nsec;
#else
    fields[1] = (uint64_t)st.st_mtim.tv_sec;
    fields[2] = (uint64_t)st.st_mtim.tv_nsec;
#endif
    fields[3] = (uint64_t)st.st_dev;
    fields[4] = (uint64_t)st.st_ino;
#endif
    lean_object *bytes = lean_alloc_sarray(1, sizeof fields, sizeof fields);
    memcpy(lean_sarray_cptr(bytes), fields, sizeof fields);
    return lanes_tls_some(bytes);
}

/* POSIX `stat(2)` file mode (`st_mode`, following symlinks); `none` on Windows or failure. */
LEAN_EXPORT lean_obj_res lanes_file_mode(b_lean_obj_arg path_obj) {
#ifdef _WIN32
    (void)path_obj;
    return lean_io_result_mk_ok(lean_box(0));
#else
    if (lanes_tls_has_nul(path_obj)) return lean_io_result_mk_ok(lean_box(0));
    struct stat st;
    if (stat(lean_string_cstr(path_obj), &st) != 0)
        return lean_io_result_mk_ok(lean_box(0));
    return lanes_tls_some(lean_box_uint32((uint32_t)st.st_mode));
#endif
}

/* OpenSSL's reason, and why the certificate was refused if it was. */
static lean_obj_res lanes_tls_error(SSL *ssl, const char *what) {
    char text[512];
    const char *reason = ERR_reason_error_string(ERR_get_error());
    long verified = ssl ? SSL_get_verify_result(ssl) : X509_V_OK;
    snprintf(text, sizeof text, "tls: %s: %s%s%s", what, reason ? reason : "failed",
             verified == X509_V_OK ? "" : ": ",
             verified == X509_V_OK ? "" : X509_verify_cert_error_string(verified));
    ERR_clear_error();
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(text)));
}

static lean_obj_res lanes_tls_unit(void) { return lean_io_result_mk_ok(lean_box(0)); }

/* The certificates of the PEM file `trust` (or Windows' ROOT store when `trust` is empty on
   Windows), for client sessions to share. Caching lives in Lean (`Lanes/Lib/Net/IO/Tls.lean`). */
LEAN_EXPORT lean_obj_res lanes_tls_trusted(b_lean_obj_arg trust) {
    lanes_tls_init_once();
    ERR_clear_error();
    if (lanes_tls_has_nul(trust)) return lanes_tls_error(NULL, "trust store");
    const char *path = lean_string_cstr(trust);
    SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
    int loaded = 0;
    if (ctx && SSL_CTX_ctrl(ctx, SSL_CTRL_SET_MIN_PROTO_VERSION, TLS1_2_VERSION, NULL)) {
        SSL_CTX_set_options(ctx, SSL_OP_NO_RENEGOTIATION);
#ifdef _WIN32
        loaded = path[0] == '\0' ? lanes_tls_load_windows_roots(ctx)
                                 : SSL_CTX_load_verify_locations(ctx, path, NULL) == 1;
#else
        loaded = SSL_CTX_load_verify_locations(ctx, path, NULL) == 1;
#endif
    }
    if (!loaded) {
        if (ctx) SSL_CTX_free(ctx);
        return lanes_tls_error(NULL, "trust store");
    }
    return lean_io_result_mk_ok(lean_alloc_external(lanes_tls_identity_class, ctx));
}

/* Whether two trusted handles share the same OpenSSL context. */
LEAN_EXPORT lean_obj_res lanes_tls_trusted_same(b_lean_obj_arg a, b_lean_obj_arg b) {
    return lean_io_result_mk_ok(lean_box(lean_get_external_data(a) == lean_get_external_data(b)));
}

/* A session with the server `host`, an IP address when `ip`, whose certificate must chain to
   one of `trusted`, and be for `host` when `check`; offering the ALPN protocols `alpn`, in the
   form TLS sends them, if there are any. It reads no file. A name that starts with a dot is
   refused: OpenSSL would take it for every name under that suffix. */
LEAN_EXPORT lean_obj_res lanes_tls_new(b_lean_obj_arg trusted, b_lean_obj_arg host, uint8_t ip,
                                       uint8_t check, b_lean_obj_arg alpn) {
    ERR_clear_error();
    if (lanes_tls_has_nul(host) || lean_string_cstr(host)[0] == '.')
        return lanes_tls_error(NULL, "server name");
    const char *name = lean_string_cstr(host);
    SSL *ssl = SSL_new(lean_get_external_data(trusted));
    if (!ssl) return lanes_tls_error(NULL, "session");
    SSL_set_verify(ssl, SSL_VERIFY_PEER, NULL);
    X509_VERIFY_PARAM *param = SSL_get0_param(ssl);
    X509_VERIFY_PARAM_set_hostflags(param, X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS);
    int named = ip ? !check || X509_VERIFY_PARAM_set1_ip_asc(param, name)
                   : (!check || SSL_set1_host(ssl, name))
                     && SSL_ctrl(ssl, SSL_CTRL_SET_TLSEXT_HOSTNAME, TLSEXT_NAMETYPE_host_name,
                                 (void *)name);
    size_t protos = lean_sarray_size(alpn);
    if (named && protos != 0)
        named = protos <= UINT_MAX
            && SSL_set_alpn_protos(ssl, lean_sarray_cptr(alpn), (unsigned int)protos) == 0;
    BIO *in = BIO_new(BIO_s_mem()), *out = BIO_new(BIO_s_mem());
    if (!named || !in || !out) {
        if (in) BIO_free(in);
        if (out) BIO_free(out);
        lean_obj_res error = lanes_tls_error(ssl, "server name");
        SSL_free(ssl);
        return error;
    }
    SSL_set_bio(ssl, in, out);
    SSL_set_connect_state(ssl);
    return lean_io_result_mk_ok(lean_alloc_external(lanes_tls_class, ssl));
}

/* An encrypted key is refused rather than asked a password for on the terminal. */
static int lanes_tls_no_password(char *buf, int size, int rwflag, void *u) {
    (void)buf; (void)size; (void)rwflag; (void)u;
    return -1;
}

/* `http/1.1` if the client offers it, else the handshake ends with `no_application_protocol`
   (RFC 7301, section 3.2). Not called when the client offers no protocol. */
static int lanes_tls_select(SSL *ssl, const unsigned char **out, unsigned char *outlen,
                            const unsigned char *in, unsigned int inlen, void *arg) {
    static const unsigned char http11[] = "\x08http/1.1";
    unsigned char *chosen = NULL;
    (void)ssl; (void)arg;
    if (SSL_select_next_proto(&chosen, outlen, http11, sizeof http11 - 1, in, inlen)
            != OPENSSL_NPN_NEGOTIATED)
        return SSL_TLSEXT_ERR_ALERT_FATAL;
    *out = chosen;
    return SSL_TLSEXT_ERR_OK;
}

/* A server's identity: the certificate chain of the PEM file `chain`, its own first, and the
   unencrypted private key of the PEM file `key`, which must be the certificate's. TLS 1.2 is
   offered with ECDHE and AES-GCM or ChaCha20-Poly1305 only; TLS 1.3 with OpenSSL's suites,
   which are all AEAD. */
LEAN_EXPORT lean_obj_res lanes_tls_identity(b_lean_obj_arg chain, b_lean_obj_arg key) {
    lanes_tls_init_once();
    ERR_clear_error();
    if (lanes_tls_has_nul(chain) || lanes_tls_has_nul(key))
        return lanes_tls_error(NULL, "certificate or key");
    SSL_CTX *ctx = SSL_CTX_new(TLS_server_method());
    if (ctx) SSL_CTX_set_default_passwd_cb(ctx, lanes_tls_no_password);
    if (!ctx || !SSL_CTX_ctrl(ctx, SSL_CTRL_SET_MIN_PROTO_VERSION, TLS1_2_VERSION, NULL)
        || SSL_CTX_set_cipher_list(ctx,
               "ECDHE-ECDSA-AES128-GCM-SHA256:ECDHE-RSA-AES128-GCM-SHA256:"
               "ECDHE-ECDSA-AES256-GCM-SHA384:ECDHE-RSA-AES256-GCM-SHA384:"
               "ECDHE-ECDSA-CHACHA20-POLY1305:ECDHE-RSA-CHACHA20-POLY1305") != 1
        || SSL_CTX_use_certificate_chain_file(ctx, lean_string_cstr(chain)) != 1
        || SSL_CTX_use_PrivateKey_file(ctx, lean_string_cstr(key), SSL_FILETYPE_PEM) != 1
        || SSL_CTX_check_private_key(ctx) != 1) {
        if (ctx) SSL_CTX_free(ctx);
        return lanes_tls_error(NULL, "certificate or key");
    }
    SSL_CTX_set_options(ctx, SSL_OP_NO_RENEGOTIATION);
    SSL_CTX_set_alpn_select_cb(ctx, lanes_tls_select, NULL);
    return lean_io_result_mk_ok(lean_alloc_external(lanes_tls_identity_class, ctx));
}

/* A session with a client, as the server `identity`. */
LEAN_EXPORT lean_obj_res lanes_tls_accept(b_lean_obj_arg identity) {
    ERR_clear_error();
    SSL *ssl = SSL_new(lean_get_external_data(identity));
    BIO *in = ssl ? BIO_new(BIO_s_mem()) : NULL, *out = ssl ? BIO_new(BIO_s_mem()) : NULL;
    if (!in || !out) {
        if (in) BIO_free(in);
        if (out) BIO_free(out);
        if (ssl) SSL_free(ssl);
        return lanes_tls_error(NULL, "session");
    }
    SSL_set_bio(ssl, in, out);
    SSL_set_accept_state(ssl);
    return lean_io_result_mk_ok(lean_alloc_external(lanes_tls_class, ssl));
}

/* Bytes that arrived from the peer. */
LEAN_EXPORT lean_obj_res lanes_tls_feed(b_lean_obj_arg tls, b_lean_obj_arg bytes) {
    SSL *ssl = lean_get_external_data(tls);
    size_t size = lean_sarray_size(bytes);
    ERR_clear_error();
    if (size > INT_MAX || (size != 0
            && BIO_write(SSL_get_rbio(ssl), lean_sarray_cptr(bytes), (int)size) != (int)size))
        return lanes_tls_error(ssl, "feed");
    return lanes_tls_unit();
}

/* Every byte to send to the peer, once. */
LEAN_EXPORT lean_obj_res lanes_tls_take(b_lean_obj_arg tls) {
    BIO *out = SSL_get_wbio(lean_get_external_data(tls));
    size_t size = BIO_ctrl_pending(out);
    if (size > INT_MAX) size = INT_MAX;
    lean_object *bytes = lean_alloc_sarray(1, 0, size);
    int got = size == 0 ? 0 : BIO_read(out, lean_sarray_cptr(bytes), (int)size);
    lean_to_sarray(bytes)->m_size = got > 0 ? (size_t)got : 0;
    return lean_io_result_mk_ok(bytes);
}

/* Whether the handshake is done; it is not while it waits for bytes from the peer. */
LEAN_EXPORT lean_obj_res lanes_tls_handshake(b_lean_obj_arg tls) {
    SSL *ssl = lean_get_external_data(tls);
    ERR_clear_error();
    int done = SSL_do_handshake(ssl);
    if (done == 1 || SSL_get_error(ssl, done) == SSL_ERROR_WANT_READ)
        return lean_io_result_mk_ok(lean_box(done == 1));
    return lanes_tls_error(ssl, "handshake");
}

/* Bytes to send, encrypted into what `take` gives next. Only after the handshake. */
LEAN_EXPORT lean_obj_res lanes_tls_write(b_lean_obj_arg tls, b_lean_obj_arg bytes) {
    SSL *ssl = lean_get_external_data(tls);
    size_t size = lean_sarray_size(bytes);
    ERR_clear_error();
    if (size > INT_MAX
        || (size != 0 && SSL_write(ssl, lean_sarray_cptr(bytes), (int)size) != (int)size))
        return lanes_tls_error(ssl, "write");
    return lanes_tls_unit();
}

static _Thread_local unsigned char lanes_tls_buf[65536];

/* At most `max` bytes of what the peer sent, decrypted: none while it waits for more bytes
   and once the peer has closed. A server's session does its handshake here. */
LEAN_EXPORT lean_obj_res lanes_tls_read(b_lean_obj_arg tls, uint32_t max) {
    if (max == 0) return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
    SSL *ssl = lean_get_external_data(tls);
    int room = max > sizeof lanes_tls_buf ? (int)sizeof lanes_tls_buf : (int)max;
    ERR_clear_error();
    int got = SSL_read(ssl, lanes_tls_buf, room);
    if (got <= 0) {
        int why = SSL_get_error(ssl, got);
        if (why != SSL_ERROR_WANT_READ && why != SSL_ERROR_ZERO_RETURN)
            return lanes_tls_error(ssl, "read");
        return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
    }
    lean_object *bytes = lean_alloc_sarray(1, (size_t)got, (size_t)got);
    memcpy(lean_sarray_cptr(bytes), lanes_tls_buf, (size_t)got);
    return lean_io_result_mk_ok(bytes);
}

/* Whether the peer has said it closes (`close_notify`): what it sent before is all of it. */
LEAN_EXPORT lean_obj_res lanes_tls_closed(b_lean_obj_arg tls) {
    SSL *ssl = lean_get_external_data(tls);
    return lean_io_result_mk_ok(lean_box((SSL_get_shutdown(ssl) & SSL_RECEIVED_SHUTDOWN) != 0));
}

/* Says this side closes, in what `take` gives next. */
LEAN_EXPORT lean_obj_res lanes_tls_shutdown(b_lean_obj_arg tls) {
    ERR_clear_error();
    SSL_shutdown(lean_get_external_data(tls));
    ERR_clear_error();
    return lanes_tls_unit();
}

/* The server's certificate, as DER: none before the handshake. */
LEAN_EXPORT lean_obj_res lanes_tls_peer(b_lean_obj_arg tls) {
    X509 *cert = SSL_get1_peer_certificate(lean_get_external_data(tls));
    int size = cert ? i2d_X509(cert, NULL) : 0;
    lean_object *bytes = lean_alloc_sarray(1, 0, size > 0 ? (size_t)size : 0);
    unsigned char *out = lean_sarray_cptr(bytes);
    if (size > 0 && i2d_X509(cert, &out) == size) lean_to_sarray(bytes)->m_size = (size_t)size;
    if (cert) X509_free(cert);
    return lean_io_result_mk_ok(bytes);
}

/* The ALPN protocol the server chose: none if it chose none. */
LEAN_EXPORT lean_obj_res lanes_tls_alpn(b_lean_obj_arg tls) {
    const unsigned char *data = NULL;
    unsigned int size = 0;
    SSL_get0_alpn_selected(lean_get_external_data(tls), &data, &size);
    lean_object *bytes = lean_alloc_sarray(1, data ? size : 0, data ? size : 0);
    if (data && size) memcpy(lean_sarray_cptr(bytes), data, size);
    return lean_io_result_mk_ok(bytes);
}
