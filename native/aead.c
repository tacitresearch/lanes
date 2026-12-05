/*
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

AES-256-GCM and ChaCha20-Poly1305 from OpenSSL's libcrypto, declared in
`Lanes/Lib/Crypto/Aead.lean`, whose types give a key of 32 bytes and a nonce of 12. A sealed
message is the ciphertext and then the 16-byte tag, as RFC 5116 writes it. Arguments are
borrowed; nothing is kept.
*/
#include <stddef.h>
#include <stdint.h>
#include <lean/lean.h>
#include "ossl_abi.h"

#define LANES_KEY 32
#define LANES_NONCE 12
#define LANES_TAG 16
#define LANES_PIECE (1 << 30)

/* `in` through the cipher to `out`, or as associated data when `out` is NULL. OpenSSL counts in
   `int`, so a long input goes in pieces. */
static int lanes_update(EVP_CIPHER_CTX *ctx, unsigned char *out, size_t out_cap,
                        size_t *out_written, const unsigned char *in, size_t size) {
    size_t written = 0;
    while (size > 0) {
        int piece = size > LANES_PIECE ? LANES_PIECE : (int)size, done = 0;
        if (EVP_CipherUpdate(ctx, out ? out + written : NULL, &done, in, piece) != 1) return 0;
        if (out) {
            if (done < 0 || (size_t)done > out_cap - written) return 0;
            written += (size_t)done;
        }
        in += piece;
        size -= (size_t)piece;
    }
    if (out_written) *out_written = written;
    return 1;
}

static lean_obj_res lanes_seal(const EVP_CIPHER *cipher, b_lean_obj_arg key, b_lean_obj_arg nonce,
                               b_lean_obj_arg ad, b_lean_obj_arg msg) {
    if (lean_sarray_size(key) != LANES_KEY || lean_sarray_size(nonce) != LANES_NONCE)
        return lean_box(0);
    size_t size = lean_sarray_size(msg);
    if (size > SIZE_MAX - LANES_TAG) return lean_box(0);
    lean_object *out = lean_alloc_sarray(1, size + LANES_TAG, size + LANES_TAG);
    unsigned char *at = lean_sarray_cptr(out);
    size_t written = 0;
    int last = 0;
    EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
    int ok = ctx
        && EVP_CipherInit_ex2(ctx, cipher, lean_sarray_cptr(key), lean_sarray_cptr(nonce), 1, NULL) == 1
        && lanes_update(ctx, NULL, 0, NULL, lean_sarray_cptr(ad), lean_sarray_size(ad))
        && lanes_update(ctx, at, size, &written, lean_sarray_cptr(msg), size)
        && EVP_CipherFinal_ex(ctx, at + written, &last) == 1
        && last >= 0 && (size_t)last == size - written
        && EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_GET_TAG, LANES_TAG, at + size) == 1;
    EVP_CIPHER_CTX_free(ctx);
    if (!ok) {
        ERR_clear_error();
        OPENSSL_cleanse(at, size + LANES_TAG);
        lean_dec(out);
        return lean_box(0);
    }
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, out);
    return some;
}

/* `none` for a message shorter than a tag, wrong key/nonce length, or a bad tag. */
static lean_obj_res lanes_open(const EVP_CIPHER *cipher, b_lean_obj_arg key, b_lean_obj_arg nonce,
                               b_lean_obj_arg ad, b_lean_obj_arg sealed) {
    if (lean_sarray_size(key) != LANES_KEY || lean_sarray_size(nonce) != LANES_NONCE)
        return lean_box(0);
    size_t size = lean_sarray_size(sealed);
    if (size < LANES_TAG) return lean_box(0);
    size -= LANES_TAG;
    unsigned char *in = lean_sarray_cptr(sealed);
    lean_object *out = lean_alloc_sarray(1, size, size);
    unsigned char *out_ptr = lean_sarray_cptr(out);
    size_t written = 0;
    int last = 0;
    EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
    int ok = ctx
        && EVP_CipherInit_ex2(ctx, cipher, lean_sarray_cptr(key), lean_sarray_cptr(nonce), 0, NULL) == 1
        && EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_SET_TAG, LANES_TAG, in + size) == 1
        && lanes_update(ctx, NULL, 0, NULL, lean_sarray_cptr(ad), lean_sarray_size(ad))
        && lanes_update(ctx, out_ptr, size, &written, in, size)
        && EVP_CipherFinal_ex(ctx, out_ptr + written, &last) == 1
        && last >= 0 && (size_t)last == size - written;
    EVP_CIPHER_CTX_free(ctx);
    ERR_clear_error();
    if (!ok) {
        OPENSSL_cleanse(out_ptr, size);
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
