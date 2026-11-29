/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

AES-256-GCM and ChaCha20-Poly1305 from OpenSSL's libcrypto, declared in
`Lanes/Lib/Crypto/Aead.lean`, whose types give a key of 32 bytes and a nonce of 12. A sealed
message is the ciphertext and then the 16-byte tag, as RFC 5116 writes it. Arguments are
borrowed; nothing is kept.

The OpenSSL is the one Lean's toolchain ships, as for `native/tls.c`: the functions below are
declared as OpenSSL 3 and 4 declare them (`scripts/tls-declarations.py` checks it).
*/
#include <stddef.h>
#include <lean/lean.h>

typedef struct evp_cipher_st EVP_CIPHER;
typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;
typedef struct engine_st ENGINE;
enum { EVP_CTRL_AEAD_GET_TAG = 0x10, EVP_CTRL_AEAD_SET_TAG = 0x11 };
const EVP_CIPHER *EVP_aes_256_gcm(void);
const EVP_CIPHER *EVP_chacha20_poly1305(void);
EVP_CIPHER_CTX *EVP_CIPHER_CTX_new(void);
void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX *c);
int EVP_CipherInit_ex(EVP_CIPHER_CTX *ctx, const EVP_CIPHER *cipher, ENGINE *impl,
                      const unsigned char *key, const unsigned char *iv, int enc);
int EVP_CipherUpdate(EVP_CIPHER_CTX *ctx, unsigned char *out, int *outl,
                     const unsigned char *in, int inl);
int EVP_CipherFinal_ex(EVP_CIPHER_CTX *ctx, unsigned char *outm, int *outl);
int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX *ctx, int type, int arg, void *ptr);
void OPENSSL_cleanse(void *ptr, size_t len);
void ERR_clear_error(void);

#define LANES_TAG 16
#define LANES_PIECE (1 << 30)

/* `in` through the cipher to `out`, or as associated data when `out` is NULL. OpenSSL counts in
   `int`, so a long input goes in pieces. */
static int lanes_update(EVP_CIPHER_CTX *ctx, unsigned char *out, const unsigned char *in,
                        size_t size) {
    while (size > 0) {
        int piece = size > LANES_PIECE ? LANES_PIECE : (int)size, done;
        if (EVP_CipherUpdate(ctx, out, &done, in, piece) != 1) return 0;
        if (out) out += piece;
        in += piece;
        size -= (size_t)piece;
    }
    return 1;
}

static lean_obj_res lanes_seal(const EVP_CIPHER *cipher, b_lean_obj_arg key, b_lean_obj_arg nonce,
                               b_lean_obj_arg ad, b_lean_obj_arg msg) {
    size_t size = lean_sarray_size(msg);
    lean_object *out = lean_alloc_sarray(1, size + LANES_TAG, size + LANES_TAG);
    unsigned char *at = lean_sarray_cptr(out);
    int last;
    EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
    int ok = ctx
        && EVP_CipherInit_ex(ctx, cipher, NULL, lean_sarray_cptr(key), lean_sarray_cptr(nonce), 1) == 1
        && lanes_update(ctx, NULL, lean_sarray_cptr(ad), lean_sarray_size(ad))
        && lanes_update(ctx, at, lean_sarray_cptr(msg), size)
        && EVP_CipherFinal_ex(ctx, at + size, &last) == 1
        && EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_GET_TAG, LANES_TAG, at + size) == 1;
    EVP_CIPHER_CTX_free(ctx);
    if (!ok) lean_internal_panic("lanes: an AEAD cannot seal");
    return out;
}

/* `none` for a message shorter than a tag, and for one whose tag is not the one computed. */
static lean_obj_res lanes_open(const EVP_CIPHER *cipher, b_lean_obj_arg key, b_lean_obj_arg nonce,
                               b_lean_obj_arg ad, b_lean_obj_arg sealed) {
    size_t size = lean_sarray_size(sealed);
    if (size < LANES_TAG) return lean_box(0);
    size -= LANES_TAG;
    unsigned char *in = lean_sarray_cptr(sealed);
    lean_object *out = lean_alloc_sarray(1, size, size);
    int last;
    EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
    int ok = ctx
        && EVP_CipherInit_ex(ctx, cipher, NULL, lean_sarray_cptr(key), lean_sarray_cptr(nonce), 0) == 1
        && EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_SET_TAG, LANES_TAG, in + size) == 1
        && lanes_update(ctx, NULL, lean_sarray_cptr(ad), lean_sarray_size(ad))
        && lanes_update(ctx, lean_sarray_cptr(out), in, size)
        && EVP_CipherFinal_ex(ctx, lean_sarray_cptr(out) + size, &last) == 1;
    EVP_CIPHER_CTX_free(ctx);
    ERR_clear_error();
    if (!ok) {
        OPENSSL_cleanse(lean_sarray_cptr(out), size);
        lean_dec(out);
        return lean_box(0);
    }
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, out);
    return some;
}

LEAN_EXPORT lean_obj_res lanes_aes_256_gcm_seal(b_lean_obj_arg key, b_lean_obj_arg nonce,
                                                b_lean_obj_arg ad, b_lean_obj_arg msg) {
    return lanes_seal(EVP_aes_256_gcm(), key, nonce, ad, msg);
}

LEAN_EXPORT lean_obj_res lanes_aes_256_gcm_open(b_lean_obj_arg key, b_lean_obj_arg nonce,
                                                b_lean_obj_arg ad, b_lean_obj_arg sealed) {
    return lanes_open(EVP_aes_256_gcm(), key, nonce, ad, sealed);
}

LEAN_EXPORT lean_obj_res lanes_chacha20_poly1305_seal(b_lean_obj_arg key, b_lean_obj_arg nonce,
                                                      b_lean_obj_arg ad, b_lean_obj_arg msg) {
    return lanes_seal(EVP_chacha20_poly1305(), key, nonce, ad, msg);
}

LEAN_EXPORT lean_obj_res lanes_chacha20_poly1305_open(b_lean_obj_arg key, b_lean_obj_arg nonce,
                                                      b_lean_obj_arg ad, b_lean_obj_arg sealed) {
    return lanes_open(EVP_chacha20_poly1305(), key, nonce, ad, sealed);
}
