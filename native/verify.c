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
