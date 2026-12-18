"""Exercise the real C++ terminate path in a disposable child, without crashing the test runner."""
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]

HARNESS = r"""
#include "resources.cpp"
#include <cassert>

#ifdef __linux__
static void check_readings() {
    struct Values { int count; uint64_t last; } values{};
    auto save = [](void *ctx, const char *, const char *, uint64_t n) {
        auto *v = static_cast<Values *>(ctx);
        ++v->count;
        v->last = n;
    };
    number(save, &values, "\t123 kB\nThreads:\t6\n", "", "", 1024);
    assert(values.count == 1 && values.last == 123 * 1024);
    number(save, &values, "0\n", "", "");
    assert(values.count == 2 && values.last == 0);
    number(save, &values, "2048\n", "", "");
    assert(values.count == 3 && values.last == 2048);
    number(save, &values, "max\n", "", "");
    number(save, &values, "-1", "", "");
    number(save, &values, "123junk", "", "");
    number(save, &values, "123 MB", "", "", 1024);
    number(save, &values, "18446744073709551616", "", "");
    number(save, &values, "18446744073709551615 kB", "", "", 1024);
    assert(values.count == 3);

    number(save, &values, "18446744073709551615", "", "");
    assert(values.count == 4 && values.last == UINT64_MAX);

    char buf[4];
    assert(!read_small("/proc/self/status", buf, sizeof buf));
}
#endif

int main() {
#ifdef __linux__
    check_readings();
#endif
    std::set_terminate([]() { _Exit(42); });
    lanes_install_terminate_report();
    lanes_install_terminate_report();
    std::terminate();
}
"""


class ResourcesTest(unittest.TestCase):
    def test_termination(self):
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
        with tempfile.TemporaryDirectory() as work:
            src = Path(work) / "test.cpp"
            obj = src.with_suffix(".o")
            exe = src.with_suffix("")
            src.write_text(HARNESS)
            subprocess.run([
                "c++", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-Wshadow",
                "-isystem", str(Path(prefix) / "include"), "-I", str(ROOT / "native"),
                "-c", str(src), "-o", str(obj),
            ], cwd=ROOT, check=True)
            subprocess.run(["leanc", str(obj), "-o", str(exe)], cwd=ROOT, check=True)
            with tempfile.TemporaryFile() as log:
                result = subprocess.run([str(exe)], stderr=log, timeout=30)
                log.seek(0)
                report = log.read().decode()
            reader, writer = os.pipe()
            with os.fdopen(reader, "rb", buffering=0) as pipe:
                with os.fdopen(writer, "wb", buffering=0) as log:
                    # Only Linux can independently reopen blocking pipes via procfs.
                    blocking = sys.platform == "linux"
                    os.set_blocking(writer, blocking)
                    normal = subprocess.run([str(exe)], stderr=log, timeout=5)
                    self.assertEqual(normal.returncode, 42)
                    self.assertEqual(os.get_blocking(writer), blocking)
                self.assertIn(b"lanes: native termination", pipe.read(512))
            # The prior handler must run even if the log consumer stalls or exits.
            reader, writer = os.pipe()
            try:
                os.set_blocking(writer, False)
                for chunk in (b"x" * 4096, b"x"):
                    try:
                        while True:
                            os.write(writer, chunk)
                    except BlockingIOError:
                        pass
                os.set_blocking(writer, True)
                full = subprocess.run([str(exe)], stderr=writer, timeout=5)
                self.assertEqual(full.returncode, 42)
                self.assertTrue(os.get_blocking(writer))
            finally:
                os.close(reader)
                os.close(writer)
            reader, writer = os.pipe()
            os.close(reader)
            try:
                closed = subprocess.run([str(exe)], stderr=writer, timeout=5)
                self.assertEqual(closed.returncode, 42)
            finally:
                os.close(writer)
        self.assertEqual(result.returncode, 42, report)
        self.assertEqual(report.count("lanes: native termination"), 1)
        self.assertRegex(report, r"lanes: process_threads=[1-9][0-9]*")
        self.assertRegex(report, r"lanes: process_virtual_memory_bytes=[1-9][0-9]*")
        if sys.platform == "darwin" or platform.libc_ver()[0] == "glibc":
            self.assertIn("lanes: frame=0 ", report)
        self.assertNotIn(work, report)
