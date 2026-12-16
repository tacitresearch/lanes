/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

What Lean cannot express or check, bound from C: OpenSSL's libcrypto for cryptography whose time
must not depend on secrets (SHA-256, HMAC-SHA-256, PBKDF2-HMAC-SHA-256, Argon2id, constant-time
comparison). Declared in `Lanes/Lib/Crypto/Native.lean`; arguments are borrowed.
*/
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <lean/lean.h>
#include "ossl_abi.h"

static lean_obj_res lanes_bytes(size_t size) {
    return lean_alloc_sarray(1, size, size);
}

static lean_obj_res lanes_some(lean_obj_arg val) {
    lean_object *res = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(res, 0, val);
    return res;
}

/* Fail closed on unexpected OpenSSL error rather than running a timing-unsafe Lean reference. */
LEAN_EXPORT lean_obj_res lanes_crypto_fatal(b_lean_obj_arg msg) {
    lean_internal_panic(lean_string_cstr(msg));
}

LEAN_EXPORT lean_obj_res lanes_sha256(b_lean_obj_arg msg) {
    lean_object *out = lanes_bytes(32);
    if (!SHA256(lean_sarray_cptr(msg), lean_sarray_size(msg), lean_sarray_cptr(out))) {
        ERR_clear_error();
        lean_dec(out);
        return lean_box(0);
    }
    return lanes_some(out);
}

/* OpenSSL clears its own state when it frees it. */
LEAN_EXPORT lean_obj_res lanes_hmac_sha256(b_lean_obj_arg key, b_lean_obj_arg msg) {
    size_t size = lean_sarray_size(key);
    if (size > (size_t)INT_MAX) return lean_box(0);
    lean_object *out = lanes_bytes(32);
    if (!HMAC(EVP_sha256(), lean_sarray_cptr(key), (int)size,
              lean_sarray_cptr(msg), lean_sarray_size(msg),
              lean_sarray_cptr(out), NULL)) {
        ERR_clear_error();
        lean_dec(out);
        return lean_box(0);
    }
    return lanes_some(out);
}

LEAN_EXPORT uint8_t lanes_same(b_lean_obj_arg a, b_lean_obj_arg b) {
    size_t size = lean_sarray_size(a);
    return (uint8_t)(size == lean_sarray_size(b)
        && CRYPTO_memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), size) == 0);
}

LEAN_EXPORT lean_obj_res lanes_pbkdf2_sha256(b_lean_obj_arg password, b_lean_obj_arg salt,
                                             uint32_t iterations, uint32_t length) {
    size_t pass_len = lean_sarray_size(password);
    size_t salt_len = lean_sarray_size(salt);
    if (iterations == 0 || iterations > (uint32_t)INT_MAX || length > (uint32_t)INT_MAX
        || pass_len > (size_t)INT_MAX || salt_len > (size_t)INT_MAX)
        return lean_box(0);
    lean_object *out = lanes_bytes(length);
    if (length > 0 && PKCS5_PBKDF2_HMAC((const char *)lean_sarray_cptr(password), (int)pass_len,
                                        lean_sarray_cptr(salt), (int)salt_len,
                                        (int)iterations, EVP_sha256(),
                                        (int)length, lean_sarray_cptr(out)) != 1) {
        ERR_clear_error();
        lean_dec(out);
        return lean_box(0);
    }
    return lanes_some(out);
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
    return lanes_some(out);
}
