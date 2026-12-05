/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

What Lean cannot express or check, bound from C: OpenSSL's libcrypto for cryptography whose time
must not depend on secrets and for random bytes. Each function is declared in
`Lanes/Lib/Crypto/Native.lean`; arguments are borrowed.

The OpenSSL is the one Lean's toolchain ships, as for `native/tls.c`: the functions below are
declared as OpenSSL 3 and 4 declare them (`scripts/tls-declarations.py` checks it). Argon2id
needs OpenSSL 3.2 or later.
*/
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <lean/lean.h>

typedef struct evp_md_st EVP_MD;
typedef struct evp_kdf_st EVP_KDF;
typedef struct evp_kdf_ctx_st EVP_KDF_CTX;
typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;
typedef struct ossl_param_st OSSL_PARAM;
typedef struct ossl_param_bld_st OSSL_PARAM_BLD;
unsigned char *SHA256(const unsigned char *d, size_t n, unsigned char *md);
const EVP_MD *EVP_sha256(void);
unsigned char *HMAC(const EVP_MD *evp_md, const void *key, int key_len,
                    const unsigned char *data, size_t data_len,
                    unsigned char *md, unsigned int *md_len);
int CRYPTO_memcmp(const void *in_a, const void *in_b, size_t len);
int RAND_bytes(unsigned char *buf, int num);
OSSL_PARAM_BLD *OSSL_PARAM_BLD_new(void);
void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD *bld);
int OSSL_PARAM_BLD_push_uint32(OSSL_PARAM_BLD *bld, const char *key, uint32_t val);
int OSSL_PARAM_BLD_push_octet_string(OSSL_PARAM_BLD *bld, const char *key, const void *buf,
                                     size_t bsize);
OSSL_PARAM *OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD *bld);
void OSSL_PARAM_clear_free(OSSL_PARAM *params);
EVP_KDF *EVP_KDF_fetch(OSSL_LIB_CTX *libctx, const char *algorithm, const char *properties);
void EVP_KDF_free(EVP_KDF *kdf);
EVP_KDF_CTX *EVP_KDF_CTX_new(EVP_KDF *kdf);
void EVP_KDF_CTX_free(EVP_KDF_CTX *ctx);
int EVP_KDF_derive(EVP_KDF_CTX *ctx, unsigned char *key, size_t keylen,
                   const OSSL_PARAM *params);
void ERR_clear_error(void);

static lean_obj_res lanes_bytes(size_t size) {
    return lean_alloc_sarray(1, size, size);
}

LEAN_EXPORT lean_obj_res lanes_sha256(b_lean_obj_arg msg) {
    lean_object *out = lanes_bytes(32);
    if (!SHA256(lean_sarray_cptr(msg), lean_sarray_size(msg), lean_sarray_cptr(out)))
        lean_internal_panic("lanes: SHA-256 failed");
    return out;
}

/* OpenSSL clears its own state when it frees it. */
LEAN_EXPORT lean_obj_res lanes_hmac_sha256(b_lean_obj_arg key, b_lean_obj_arg msg) {
    lean_object *out = lanes_bytes(32);
    size_t size = lean_sarray_size(key);
    if (size > INT_MAX || !HMAC(EVP_sha256(), lean_sarray_cptr(key), (int)size,
                                lean_sarray_cptr(msg), lean_sarray_size(msg),
                                lean_sarray_cptr(out), NULL))
        lean_internal_panic("lanes: HMAC-SHA-256 failed");
    return out;
}

LEAN_EXPORT uint8_t lanes_same(b_lean_obj_arg a, b_lean_obj_arg b) {
    size_t size = lean_sarray_size(a);
    return size == lean_sarray_size(b)
        && CRYPTO_memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), size) == 0;
}

/* OpenSSL's CSPRNG, which seeds itself from the operating system. */
LEAN_EXPORT lean_obj_res lanes_random_bytes(size_t size) {
    if (size > INT_MAX)
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("lanes: too many random bytes")));
    lean_object *out = lanes_bytes(size);
    if (RAND_bytes(lean_sarray_cptr(out), (int)size) != 1) {
        ERR_clear_error();
        lean_dec(out);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("lanes: RAND_bytes failed")));
    }
    return lean_io_result_mk_ok(out);
}

static int lanes_push(OSSL_PARAM_BLD *bld, const char *key, b_lean_obj_arg bytes) {
    size_t size = lean_sarray_size(bytes);
    if (size > UINT32_MAX) return 0;
    return OSSL_PARAM_BLD_push_octet_string(bld, key, lean_sarray_cptr(bytes), size);
}

/* A 32-byte Argon2id tag, version 19, in one thread. */
LEAN_EXPORT lean_obj_res lanes_argon2id(b_lean_obj_arg password, b_lean_obj_arg salt,
                                        b_lean_obj_arg secret, b_lean_obj_arg ad,
                                        uint32_t ops, uint32_t mem_kib, uint32_t lanes) {
    lean_object *out = lanes_bytes(32);
    OSSL_PARAM_BLD *bld = OSSL_PARAM_BLD_new();
    OSSL_PARAM *params = NULL;
    if (bld && lanes_push(bld, "pass", password) && lanes_push(bld, "salt", salt)
        && lanes_push(bld, "secret", secret) && lanes_push(bld, "ad", ad)
        && OSSL_PARAM_BLD_push_uint32(bld, "iter", ops)
        && OSSL_PARAM_BLD_push_uint32(bld, "memcost", mem_kib)
        && OSSL_PARAM_BLD_push_uint32(bld, "lanes", lanes)
        && OSSL_PARAM_BLD_push_uint32(bld, "threads", 1)
        && OSSL_PARAM_BLD_push_uint32(bld, "version", 19))
        params = OSSL_PARAM_BLD_to_param(bld);
    OSSL_PARAM_BLD_free(bld);
    EVP_KDF *kdf = params ? EVP_KDF_fetch(NULL, "ARGON2ID", NULL) : NULL;
    EVP_KDF_CTX *ctx = kdf ? EVP_KDF_CTX_new(kdf) : NULL;
    EVP_KDF_free(kdf);
    int ok = params && ctx && EVP_KDF_derive(ctx, lean_sarray_cptr(out), 32, params) == 1;
    EVP_KDF_CTX_free(ctx);
    OSSL_PARAM_clear_free(params);
    if (!ok) {
        ERR_clear_error();
        lean_dec(out);
        return lean_box(0);
    }
    lean_object *res = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(res, 0, out);
    return res;
}
