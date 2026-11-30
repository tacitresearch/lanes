#!/usr/bin/env python3
"""Writes `oracles/wycheproof/` from Project Wycheproof's test vectors (C2SP/wycheproof, Apache
2.0) at the commit pinned below: the files `Tests/Wycheproof.lean` embeds, as upstream has them.

    python3 scripts/wycheproof.py            # fetch the pinned commit and write the files
    python3 scripts/wycheproof.py --check    # fail if a file differs from what it writes

To move to newer vectors, set COMMIT and the digests to the new commit's, run it, and run
`lake test`, which names the number of vectors of each class it expects.

Run from the repository root.
"""
import hashlib
import sys
import urllib.request

COMMIT = "65ca494727a52944c204441c860b039e6786b99b"
FILES = {
    "aes_gcm_test.json": "985e5ecc172e181eaf49e89508b9470dcf478002eb7e8559c707eb42dc97dfe7",
    "chacha20_poly1305_test.json": "fe61d25f90e1bde4461d00eafe61049e5f29bd999f36b766df9cda90906ad53d",
    "ecdh_secp256r1_ecpoint_test.json": "648f16d077caf2400d02331ca51f44744c72c799830c8d0595d0b18b6dd9f886",
    "ed25519_test.json": "ea80ffebac085e21cb9d3e903e7fa2b448d96702da5b31f061d0b83b430b74b3",
    "hkdf_sha256_test.json": "bb2b462a38b251cb52a2aede706d6d4b62b26864f4e80c95497507ddb07c5f1e",
    "x25519_test.json": "35c3f5231cf25cc640b524d403461deee9e49441d5d915a3a25b2c8ff5adbe7d",
}
BASE = f"https://raw.githubusercontent.com/C2SP/wycheproof/{COMMIT}/testvectors_v1/"

for name, sha256 in FILES.items():
    data = urllib.request.urlopen(BASE + name, timeout=60).read()
    digest = hashlib.sha256(data).hexdigest()
    if digest != sha256:
        sys.exit(f"{name} at {COMMIT} has SHA-256 {digest}, not {sha256}")
    path = "oracles/wycheproof/" + name
    if "--check" in sys.argv:
        if open(path, "rb").read() != data:
            sys.exit(f"{path} is not {name} at {COMMIT}")
    else:
        open(path, "wb").write(data)
    print(f"{path}: {name} at {COMMIT[:12]}")
