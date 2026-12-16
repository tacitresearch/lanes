"""End-to-end tests for scripts/install.sh using a local mock curl."""

import hashlib
import io
import json
import os
import platform
import stat
import subprocess
import tarfile
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INSTALL_SH = ROOT / "scripts" / "install.sh"


def host_archive_name() -> str:
    sys_name = platform.system()
    machine = platform.machine()
    if sys_name == "Linux" and machine in ("x86_64", "amd64"):
        return "lanes-x86_64-unknown-linux-gnu.tar.gz"
    if sys_name == "Linux" and machine in ("aarch64", "arm64"):
        return "lanes-aarch64-unknown-linux-gnu.tar.gz"
    if sys_name == "Darwin" and machine in ("arm64", "aarch64"):
        return "lanes-arm64-apple-darwin24.6.0.tar.gz"
    if sys_name == "Darwin" and machine == "x86_64":
        return "lanes-x86_64-apple-darwin24.6.0.tar.gz"
    raise unittest.SkipTest(f"unsupported host platform: {sys_name}/{machine}")


def make_archive(path: Path, payload: bytes) -> str:
    with tarfile.open(path, "w:gz") as tf:
        info = tarfile.TarInfo(name="./bin/lanes")
        info.size = len(payload)
        info.mode = 0o755
        tf.addfile(info, io.BytesIO(payload))
    return hashlib.sha256(path.read_bytes()).hexdigest()


def make_mock_curl(bin_dir: Path, url_map: dict[str, Path]) -> None:
    map_path = bin_dir / "url_map.json"
    map_path.write_text(json.dumps({k: str(v) for k, v in url_map.items()}), encoding="utf-8")
    curl_path = bin_dir / "curl"
    curl_path.write_text(
        "#!/usr/bin/env python3\n"
        "import json, shutil, sys\n"
        f"url_map = json.loads(open({str(map_path)!r}).read())\n"
        "out_file = None\n"
        "url = None\n"
        "args = sys.argv[1:]\n"
        "i = 0\n"
        "while i < len(args):\n"
        "    if args[i] == '-o':\n"
        "        out_file = args[i + 1]\n"
        "        i += 2\n"
        "    elif args[i] in ('-H', '--header'):\n"
        "        i += 2\n"
        "    elif args[i].startswith('-'):\n"
        "        i += 1\n"
        "    else:\n"
        "        url = args[i]\n"
        "        i += 1\n"
        "src = url_map.get(url)\n"
        "if not src:\n"
        "    sys.stderr.write(f'mock curl: unexpected url {url}\\n')\n"
        "    sys.exit(22)\n"
        "if out_file:\n"
        "    shutil.copyfile(src, out_file)\n"
        "else:\n"
        "    sys.stdout.buffer.write(open(src, 'rb').read())\n",
        encoding="utf-8",
    )
    curl_path.chmod(curl_path.stat().st_mode | stat.S_IXUSR)


class InstallScriptTest(unittest.TestCase):
    def _run_install(self, release_json: dict, archive_path: Path, sidecar_path: Path | None = None):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            mock_bin = tmp_path / "mock-bin"
            mock_bin.mkdir()
            install_dir = tmp_path / "install-bin"
            rel_file = tmp_path / "release.json"
            rel_file.write_text(json.dumps(release_json), encoding="utf-8")

            archive_name = release_json["assets"][0]["name"]
            archive_url = release_json["assets"][0]["browser_download_url"]
            url_map = {
                "https://api.github.com/repos/tacitresearch/lanes/releases/latest": rel_file,
                archive_url: archive_path,
            }
            if sidecar_path is not None:
                url_map[archive_url + ".sha256"] = sidecar_path
            make_mock_curl(mock_bin, url_map)

            env = os.environ.copy()
            env["PATH"] = f"{mock_bin}:{env['PATH']}"
            env["LANES_INSTALL_DIR"] = str(install_dir)
            env.pop("LANES_VERSION", None)

            proc = subprocess.run(
                ["bash", str(INSTALL_SH)],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            installed = install_dir / "lanes"
            installed_bytes = installed.read_bytes() if installed.exists() else None
            return proc, installed_bytes

    def test_without_sidecar_uses_github_digest(self) -> None:
        archive_name = host_archive_name()
        payload = b"#!/bin/sh\necho lanes-v0.1.0\n"
        with tempfile.TemporaryDirectory() as tmp:
            archive_path = Path(tmp) / archive_name
            digest = make_archive(archive_path, payload)
            release = {
                "tag_name": "v0.1.0",
                "assets": [
                    {
                        "name": archive_name,
                        "digest": f"sha256:{digest}",
                        "browser_download_url": f"https://github.com/tacitresearch/lanes/releases/download/v0.1.0/{archive_name}",
                    }
                ],
            }
            proc, installed = self._run_install(release, archive_path)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(installed, payload)
            self.assertIn("Verified SHA-256 checksum.", proc.stdout)
            self.assertIn("lanes new my-app --rev v0.1.0", proc.stdout)

    def test_with_sha256_sidecar(self) -> None:
        archive_name = host_archive_name()
        payload = b"#!/bin/sh\necho lanes-v0.2.0\n"
        with tempfile.TemporaryDirectory() as tmp:
            archive_path = Path(tmp) / archive_name
            digest = make_archive(archive_path, payload)
            sidecar_path = Path(tmp) / (archive_name + ".sha256")
            sidecar_path.write_text(f"{digest}  {archive_name}\n", encoding="utf-8")
            url = f"https://github.com/tacitresearch/lanes/releases/download/v0.2.0/{archive_name}"
            release = {
                "tag_name": "v0.2.0",
                "assets": [
                    {"name": archive_name, "browser_download_url": url},
                    {"name": archive_name + ".sha256", "browser_download_url": url + ".sha256"},
                ],
            }
            proc, installed = self._run_install(release, archive_path, sidecar_path)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(installed, payload)
            self.assertIn("Verified SHA-256 checksum.", proc.stdout)

    def test_without_digest_or_sidecar(self) -> None:
        archive_name = host_archive_name()
        payload = b"#!/bin/sh\necho lanes-nochecksum\n"
        with tempfile.TemporaryDirectory() as tmp:
            archive_path = Path(tmp) / archive_name
            make_archive(archive_path, payload)
            release = {
                "tag_name": "v0.1.0",
                "assets": [
                    {
                        "name": archive_name,
                        "browser_download_url": f"https://github.com/tacitresearch/lanes/releases/download/v0.1.0/{archive_name}",
                    }
                ],
            }
            proc, installed = self._run_install(release, archive_path)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(installed, payload)

    def test_checksum_mismatch_fails_closed(self) -> None:
        archive_name = host_archive_name()
        payload = b"#!/bin/sh\necho tampered\n"
        with tempfile.TemporaryDirectory() as tmp:
            archive_path = Path(tmp) / archive_name
            make_archive(archive_path, payload)
            release = {
                "tag_name": "v0.1.0",
                "assets": [
                    {
                        "name": archive_name,
                        "digest": "sha256:" + "0" * 64,
                        "browser_download_url": f"https://github.com/tacitresearch/lanes/releases/download/v0.1.0/{archive_name}",
                    }
                ],
            }
            proc, installed = self._run_install(release, archive_path)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIsNone(installed)
            self.assertIn("SHA-256 mismatch", proc.stderr)


if __name__ == "__main__":
    unittest.main()
