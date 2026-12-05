import importlib.util
import pathlib
import unittest

SCRIPT = pathlib.Path(__file__).resolve().parent / "tls-declarations.py"
SPEC = importlib.util.spec_from_file_location("tls_declarations", SCRIPT)
MOD = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MOD)


class TlsDeclarationsTests(unittest.TestCase):
    def test_rewrite_enums_checks_every_enum_block_and_keeps_lanes_internal(self):
        src = (
            "enum { SSL_VERIFY_PEER = 1, SSL_ERROR_WANT_READ = 2 };\n"
            "enum { LANES_TLS_TRUST_CACHE_MAX = 32 };\n"
            "enum { X509_V_OK = 0, LANES_INTERNAL = 7, EVP_CTRL_AEAD_GET_TAG = 0x10 };\n"
        )
        rewritten, pairs = MOD.rewrite_enums(src)
        self.assertEqual(
            pairs,
            [
                ("SSL_VERIFY_PEER", "1"),
                ("SSL_ERROR_WANT_READ", "2"),
                ("X509_V_OK", "0"),
                ("EVP_CTRL_AEAD_GET_TAG", "0x10"),
            ],
        )
        self.assertIn('_Static_assert(SSL_VERIFY_PEER == 1, "SSL_VERIFY_PEER");', rewritten)
        self.assertIn('_Static_assert(EVP_CTRL_AEAD_GET_TAG == 0x10, "EVP_CTRL_AEAD_GET_TAG");', rewritten)
        self.assertIn("enum { LANES_TLS_TRUST_CACHE_MAX = 32 };", rewritten)
        self.assertIn("enum { LANES_INTERNAL = 7 };", rewritten)
        self.assertNotIn('_Static_assert(LANES_TLS_TRUST_CACHE_MAX', rewritten)

    def test_declared_symbols_ignores_typedef_static_and_lean_export(self):
        src = """
        #include <lean/lean.h>
        typedef struct ssl_st SSL;
        typedef int pem_password_cb(char *buf, int size, int rwflag, void *userdata);
        const SSL_METHOD *TLS_client_method(void);
        void SSL_CTX_set_alpn_select_cb(SSL_CTX *ctx,
            int (*cb)(SSL *ssl, const unsigned char **out, unsigned char *outlen,
                      const unsigned char *in, unsigned int inlen, void *arg), void *arg);
        enum { SSL_VERIFY_PEER = 1 };
        static void lanes_tls_free(void *ssl) { SSL_free(ssl); }
        LEAN_EXPORT lean_obj_res lanes_tls_new(b_lean_obj_arg x) { return x; }
        """
        self.assertEqual(
            MOD.declared_symbols(src),
            ["TLS_client_method", "SSL_CTX_set_alpn_select_cb"],
        )

    def test_parse_nm_symbols_handles_elf_and_macho(self):
        nm_out = (
            "libssl.o:\n"
            "0000000000000110 T TLS_client_method\n"
            "0000000000000220 W _SSL_new\n"
            "                 U malloc\n"
            "0000000000000000 t internal_helper\n"
        )
        syms = MOD.parse_nm_symbols(nm_out)
        self.assertIn("TLS_client_method", syms)
        self.assertIn("SSL_new", syms)
        self.assertNotIn("malloc", syms)
        self.assertNotIn("internal_helper", syms)

    def test_check_symbols_reports_missing(self):
        src = "int SSL_new(void);\nint ENGINE_by_id(const char *id);\n"
        self.assertEqual(MOD.check_symbols("native/tls.c", src, {"SSL_new"}), ["ENGINE_by_id"])
        self.assertEqual(MOD.check_symbols("native/tls.c", src, {"SSL_new", "ENGINE_by_id"}), [])


if __name__ == "__main__":
    unittest.main()
