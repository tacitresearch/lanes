/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A signature checked with SHA-256 under a public key, from OpenSSL's libcrypto, declared in
`Lanes/Lib/Crypto/Verify.lean`. The key is a DER SubjectPublicKeyInfo and an ECDSA signature
is DER, both written in Lean (`Lanes/Lib/Crypto/PublicKey.lean`), which also decides which key
may check which signature: here nothing is chosen. Arguments are borrowed; nothing is kept.
*/
#include <limits.h>
#include <stddef.h>
#include <lean/lean.h>
#include "ossl_abi.h"

/* Whether `sig` signs `msg` under the key `spki`, which must be read whole. RSA verifies with
   PKCS #1 v1.5 padding, OpenSSL's default for it. */
LEAN_EXPORT uint8_t lanes_verify_sha256(b_lean_obj_arg spki, b_lean_obj_arg msg,
                                        b_lean_obj_arg sig) {
    const unsigned char *start = lean_sarray_cptr(spki), *end = start;
    size_t size = lean_sarray_size(spki);
    EVP_PKEY *key = size <= LONG_MAX ? d2i_PUBKEY(NULL, &end, (long)size) : NULL;
    int ok = 0;
    if (key && end == start + size) {
        EVP_MD_CTX *ctx = EVP_MD_CTX_new();
        ok = ctx && EVP_DigestVerifyInit_ex(ctx, NULL, "SHA256", NULL, NULL, key, NULL) == 1
             && EVP_DigestVerify(ctx, lean_sarray_cptr(sig), lean_sarray_size(sig),
                                 lean_sarray_cptr(msg), lean_sarray_size(msg)) == 1;
        EVP_MD_CTX_free(ctx);
    }
    EVP_PKEY_free(key);
    ERR_clear_error();
    return (uint8_t)ok;
}

/* Whether `sig` signs `msg` under RSA key `spki` with RSASSA-PSS, SHA-256, MGF1-SHA256, and a
   32-byte salt (RFC 7518 §3.5, PS256). */
LEAN_EXPORT uint8_t lanes_verify_pss_sha256(b_lean_obj_arg spki, b_lean_obj_arg msg,
                                            b_lean_obj_arg sig) {
    const unsigned char *start = lean_sarray_cptr(spki), *end = start;
    size_t size = lean_sarray_size(spki);
    EVP_PKEY *key = size <= LONG_MAX ? d2i_PUBKEY(NULL, &end, (long)size) : NULL;
    int ok = 0;
    if (key && end == start + size) {
        OSSL_PARAM_BLD *bld = OSSL_PARAM_BLD_new();
        OSSL_PARAM *params = NULL;
        if (bld && OSSL_PARAM_BLD_push_utf8_string(bld, "pad-mode", "pss", 0) == 1
            && OSSL_PARAM_BLD_push_utf8_string(bld, "mgf1-digest", "SHA256", 0) == 1
            && OSSL_PARAM_BLD_push_int(bld, "saltlen", 32) == 1) {
            params = OSSL_PARAM_BLD_to_param(bld);
        }
        OSSL_PARAM_BLD_free(bld);
        if (params) {
            EVP_MD_CTX *ctx = EVP_MD_CTX_new();
            ok = ctx && EVP_DigestVerifyInit_ex(ctx, NULL, "SHA256", NULL, NULL, key, params) == 1
                 && EVP_DigestVerify(ctx, lean_sarray_cptr(sig), lean_sarray_size(sig),
                                     lean_sarray_cptr(msg), lean_sarray_size(msg)) == 1;
            EVP_MD_CTX_free(ctx);
            OSSL_PARAM_clear_free(params);
        }
    }
    EVP_PKEY_free(key);
    ERR_clear_error();
    return (uint8_t)ok;
}

/* Whether `sig` signs `msg` under Ed25519 key `spki` (RFC 8032 / RFC 8037, EdDSA). */
LEAN_EXPORT uint8_t lanes_verify_ed25519(b_lean_obj_arg spki, b_lean_obj_arg msg,
                                         b_lean_obj_arg sig) {
    const unsigned char *start = lean_sarray_cptr(spki), *end = start;
    size_t size = lean_sarray_size(spki);
    EVP_PKEY *key = size <= LONG_MAX ? d2i_PUBKEY(NULL, &end, (long)size) : NULL;
    int ok = 0;
    if (key && end == start + size) {
        EVP_MD_CTX *ctx = EVP_MD_CTX_new();
        ok = ctx && EVP_DigestVerifyInit_ex(ctx, NULL, NULL, NULL, NULL, key, NULL) == 1
             && EVP_DigestVerify(ctx, lean_sarray_cptr(sig), lean_sarray_size(sig),
                                 lean_sarray_cptr(msg), lean_sarray_size(msg)) == 1;
        EVP_MD_CTX_free(ctx);
    }
    EVP_PKEY_free(key);
    ERR_clear_error();
    return (uint8_t)ok;
}
