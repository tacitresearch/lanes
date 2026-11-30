/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Ed25519 signatures (RFC 8032), X25519 key agreement (RFC 7748) and ECDH on P-256 (SEC 1) from
OpenSSL's libcrypto, declared in `Lanes/Lib/Crypto/Ed25519.lean`,
`Lanes/Lib/Crypto/X25519.lean` and `Lanes/Lib/Crypto/P256.lean`, whose types give every key as
32 bytes and a point of P-256 as 65. Arguments are borrowed; nothing is kept, and OpenSSL
clears a key when it frees it.

The OpenSSL is the one Lean's toolchain ships, as for `native/tls.c`: the functions below are
declared as OpenSSL 3 and 4 declare them (`scripts/tls-declarations.py` checks it).
*/
#include <stddef.h>
#include <string.h>
#include <lean/lean.h>

typedef struct evp_pkey_st EVP_PKEY;
typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;
typedef struct evp_md_st EVP_MD;
typedef struct evp_md_ctx_st EVP_MD_CTX;
typedef struct engine_st ENGINE;
typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;
enum { EVP_PKEY_EC = 408 };
EVP_PKEY *EVP_PKEY_new_raw_private_key_ex(OSSL_LIB_CTX *libctx, const char *keytype,
                                          const char *propq, const unsigned char *priv,
                                          size_t len);
EVP_PKEY *EVP_PKEY_new_raw_public_key_ex(OSSL_LIB_CTX *libctx, const char *keytype,
                                         const char *propq, const unsigned char *pub, size_t len);
int EVP_PKEY_get_raw_public_key(const EVP_PKEY *pkey, unsigned char *pub, size_t *len);
void EVP_PKEY_free(EVP_PKEY *pkey);
EVP_MD_CTX *EVP_MD_CTX_new(void);
void EVP_MD_CTX_free(EVP_MD_CTX *ctx);
int EVP_DigestSignInit(EVP_MD_CTX *ctx, EVP_PKEY_CTX **pctx, const EVP_MD *type, ENGINE *e,
                       EVP_PKEY *pkey);
int EVP_DigestSign(EVP_MD_CTX *ctx, unsigned char *sigret, size_t *siglen,
                   const unsigned char *tbs, size_t tbslen);
int EVP_DigestVerifyInit(EVP_MD_CTX *ctx, EVP_PKEY_CTX **pctx, const EVP_MD *type, ENGINE *e,
                         EVP_PKEY *pkey);
int EVP_DigestVerify(EVP_MD_CTX *ctx, const unsigned char *sigret, size_t siglen,
                     const unsigned char *tbs, size_t tbslen);
EVP_PKEY_CTX *EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX *libctx, EVP_PKEY *pkey,
                                         const char *propquery);
void EVP_PKEY_CTX_free(EVP_PKEY_CTX *ctx);
int EVP_PKEY_derive_init(EVP_PKEY_CTX *ctx);
int EVP_PKEY_derive_set_peer(EVP_PKEY_CTX *ctx, EVP_PKEY *peer);
int EVP_PKEY_derive(EVP_PKEY_CTX *ctx, unsigned char *key, size_t *keylen);
EVP_PKEY *d2i_PrivateKey(int type, EVP_PKEY **a, const unsigned char **pp, long length);
EVP_PKEY *d2i_PUBKEY(EVP_PKEY **a, const unsigned char **pp, long length);
int EVP_PKEY_get_octet_string_param(const EVP_PKEY *pkey, const char *key_name,
                                    unsigned char *buf, size_t max_buf_sz, size_t *out_sz);
void OPENSSL_cleanse(void *ptr, size_t len);
void ERR_clear_error(void);

#define LANES_KEY 32
#define LANES_SIGNATURE 64
#define LANES_POINT 65

static EVP_PKEY *lanes_secret(const char *type, b_lean_obj_arg key) {
    return EVP_PKEY_new_raw_private_key_ex(NULL, type, NULL, lean_sarray_cptr(key), LANES_KEY);
}

static lean_obj_res lanes_public(const char *type, b_lean_obj_arg secret) {
    lean_object *out = lean_alloc_sarray(1, LANES_KEY, LANES_KEY);
    size_t size = LANES_KEY;
    EVP_PKEY *key = lanes_secret(type, secret);
    int ok = key && EVP_PKEY_get_raw_public_key(key, lean_sarray_cptr(out), &size) == 1
             && size == LANES_KEY;
    EVP_PKEY_free(key);
    if (!ok) lean_internal_panic("lanes: a public key cannot be computed");
    return out;
}

LEAN_EXPORT lean_obj_res lanes_ed25519_public(b_lean_obj_arg secret) {
    return lanes_public("ED25519", secret);
}

LEAN_EXPORT lean_obj_res lanes_x25519_public(b_lean_obj_arg secret) {
    return lanes_public("X25519", secret);
}

LEAN_EXPORT lean_obj_res lanes_ed25519_sign(b_lean_obj_arg secret, b_lean_obj_arg msg) {
    lean_object *out = lean_alloc_sarray(1, LANES_SIGNATURE, LANES_SIGNATURE);
    size_t size = LANES_SIGNATURE;
    EVP_PKEY *key = lanes_secret("ED25519", secret);
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    int ok = key && ctx && EVP_DigestSignInit(ctx, NULL, NULL, NULL, key) == 1
             && EVP_DigestSign(ctx, lean_sarray_cptr(out), &size, lean_sarray_cptr(msg),
                               lean_sarray_size(msg)) == 1
             && size == LANES_SIGNATURE;
    EVP_MD_CTX_free(ctx);
    EVP_PKEY_free(key);
    if (!ok) lean_internal_panic("lanes: Ed25519 cannot sign");
    return out;
}

LEAN_EXPORT uint8_t lanes_ed25519_verify(b_lean_obj_arg public, b_lean_obj_arg msg,
                                         b_lean_obj_arg sig) {
    EVP_PKEY *key = EVP_PKEY_new_raw_public_key_ex(NULL, "ED25519", NULL,
                                                   lean_sarray_cptr(public), LANES_KEY);
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    int ok = key && ctx && EVP_DigestVerifyInit(ctx, NULL, NULL, NULL, key) == 1
             && EVP_DigestVerify(ctx, lean_sarray_cptr(sig), lean_sarray_size(sig),
                                 lean_sarray_cptr(msg), lean_sarray_size(msg)) == 1;
    EVP_MD_CTX_free(ctx);
    EVP_PKEY_free(key);
    ERR_clear_error();
    return ok;
}

/* Whether `out` is the 32 bytes `key` and `peer` share. Both are freed. */
static int lanes_derive(EVP_PKEY *key, EVP_PKEY *peer, unsigned char *out) {
    size_t size = LANES_KEY;
    EVP_PKEY_CTX *ctx = key ? EVP_PKEY_CTX_new_from_pkey(NULL, key, NULL) : NULL;
    int ok = ctx && peer && EVP_PKEY_derive_init(ctx) == 1
             && EVP_PKEY_derive_set_peer(ctx, peer) == 1
             && EVP_PKEY_derive(ctx, out, &size) == 1 && size == LANES_KEY;
    EVP_PKEY_CTX_free(ctx);
    EVP_PKEY_free(peer);
    EVP_PKEY_free(key);
    ERR_clear_error();
    return ok;
}

/* `none` when OpenSSL refuses the secret it computed: the one of all zeros, which a peer's key
   of small order gives. */
LEAN_EXPORT lean_obj_res lanes_x25519_shared(b_lean_obj_arg secret, b_lean_obj_arg public) {
    lean_object *out = lean_alloc_sarray(1, LANES_KEY, LANES_KEY);
    EVP_PKEY *peer = EVP_PKEY_new_raw_public_key_ex(NULL, "X25519", NULL,
                                                    lean_sarray_cptr(public), LANES_KEY);
    if (!lanes_derive(lanes_secret("X25519", secret), peer, lean_sarray_cptr(out))) {
        OPENSSL_cleanse(lean_sarray_cptr(out), LANES_KEY);
        lean_dec(out);
        return lean_box(0);
    }
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, out);
    return some;
}

/* The key as RFC 5915's ECPrivateKey on prime256v1, from which OpenSSL computes the public
   key too. */
static EVP_PKEY *lanes_p256_secret(b_lean_obj_arg secret) {
    static const unsigned char curve[] = {0xa0, 0x0a, 0x06, 0x08, 0x2a, 0x86,
                                          0x48, 0xce, 0x3d, 0x03, 0x01, 0x07};
    unsigned char der[7 + LANES_KEY + sizeof curve] = {0x30, 0x31, 0x02, 0x01, 0x01, 0x04, 0x20};
    const unsigned char *at = der;
    memcpy(der + 7, lean_sarray_cptr(secret), LANES_KEY);
    memcpy(der + 7 + LANES_KEY, curve, sizeof curve);
    EVP_PKEY *key = d2i_PrivateKey(EVP_PKEY_EC, NULL, &at, sizeof der);
    OPENSSL_cleanse(der, sizeof der);
    return key;
}

LEAN_EXPORT lean_obj_res lanes_p256_public(b_lean_obj_arg secret) {
    lean_object *out = lean_alloc_sarray(1, LANES_POINT, LANES_POINT);
    size_t size = 0;
    EVP_PKEY *key = lanes_p256_secret(secret);
    int ok = key && EVP_PKEY_get_octet_string_param(key, "encoded-pub-key", lean_sarray_cptr(out),
                                                    LANES_POINT, &size) == 1
             && size == LANES_POINT;
    EVP_PKEY_free(key);
    ERR_clear_error();
    if (!ok) lean_internal_panic("lanes: a public key cannot be computed");
    return out;
}

/* The peer's point goes to OpenSSL as a SubjectPublicKeyInfo on prime256v1 (RFC 5480). */
LEAN_EXPORT lean_obj_res lanes_p256_shared(b_lean_obj_arg secret, b_lean_obj_arg public) {
    unsigned char der[26 + LANES_POINT] = {
        0x30, 0x59, 0x30, 0x13, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01,
        0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07, 0x03, 0x42, 0x00};
    const unsigned char *at = der;
    memcpy(der + 26, lean_sarray_cptr(public), LANES_POINT);
    lean_object *out = lean_alloc_sarray(1, LANES_KEY, LANES_KEY);
    if (!lanes_derive(lanes_p256_secret(secret), d2i_PUBKEY(NULL, &at, sizeof der),
                      lean_sarray_cptr(out)))
        lean_internal_panic("lanes: P-256 cannot share a secret");
    return out;
}
