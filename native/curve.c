/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Ed25519 signatures (RFC 8032) and X25519 key agreement (RFC 7748) from OpenSSL's libcrypto,
declared in `Lanes/Lib/Crypto/Ed25519.lean` and `Lanes/Lib/Crypto/X25519.lean`, whose types
give every key as 32 bytes. Arguments are borrowed; nothing is kept, and OpenSSL clears a key
when it frees it.

The OpenSSL is the one Lean's toolchain ships, as for `native/tls.c`: the functions below are
declared as OpenSSL 3 and 4 declare them (`scripts/tls-declarations.py` checks it).
*/
#include <stddef.h>
#include <lean/lean.h>

typedef struct evp_pkey_st EVP_PKEY;
typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;
typedef struct evp_md_st EVP_MD;
typedef struct evp_md_ctx_st EVP_MD_CTX;
typedef struct engine_st ENGINE;
typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;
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
void ERR_clear_error(void);

#define LANES_KEY 32
#define LANES_SIGNATURE 64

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

/* `none` when OpenSSL refuses the secret it computed: the one of all zeros, which a peer's key
   of small order gives. */
LEAN_EXPORT lean_obj_res lanes_x25519_shared(b_lean_obj_arg secret, b_lean_obj_arg public) {
    lean_object *out = lean_alloc_sarray(1, LANES_KEY, LANES_KEY);
    size_t size = LANES_KEY;
    EVP_PKEY *key = lanes_secret("X25519", secret);
    EVP_PKEY *peer = EVP_PKEY_new_raw_public_key_ex(NULL, "X25519", NULL,
                                                    lean_sarray_cptr(public), LANES_KEY);
    EVP_PKEY_CTX *ctx = key ? EVP_PKEY_CTX_new_from_pkey(NULL, key, NULL) : NULL;
    int ok = ctx && peer && EVP_PKEY_derive_init(ctx) == 1
             && EVP_PKEY_derive_set_peer(ctx, peer) == 1
             && EVP_PKEY_derive(ctx, lean_sarray_cptr(out), &size) == 1 && size == LANES_KEY;
    EVP_PKEY_CTX_free(ctx);
    EVP_PKEY_free(peer);
    EVP_PKEY_free(key);
    ERR_clear_error();
    if (!ok) {
        lean_dec(out);
        return lean_box(0);
    }
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, out);
    return some;
}
