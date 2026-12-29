"""Check the package, CLI and docs together, optionally against an independent release tag."""
import argparse
import re
from pathlib import Path

NUMBER = r'(?:0|[1-9][0-9]*)'
VERSION = rf'{NUMBER}\.{NUMBER}\.{NUMBER}'
STANDALONE = r'release tag \(`([^`]+)`\)'
PINS = {
    "LanesCli/New.lean": [r'^def defaultRev : String := "([^"]+)"$'],
    "README.md": [r'\*\*Status \(`([^`]+)`', STANDALONE, r'`rev = "([^"]+)"`'],
    "docs/TUTORIAL.md": [STANDALONE],
}


def check(files, tag=None):
    versions = re.findall(r'^\s*version := v!"([^"]+)"$', files["lakefile.lean"], re.M)
    if len(versions) != 1 or not re.fullmatch(VERSION, versions[0]):
        return ["lakefile.lean must declare one package version in X.Y.Z form"]
    expected = "v" + versions[0]
    errors = []
    if tag is not None and tag != expected:
        errors.append(f"Tag {tag!r} differs from lakefile.lean ({expected})")
    for path, patterns in PINS.items():
        for pattern in patterns:
            pins = re.findall(pattern, files[path], re.M)
            if pins != [expected]:
                errors.append(f"{path} should name {expected} once for {pattern}, found {pins}")
    return errors


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tag", nargs="?")
    args = parser.parse_args()
    files = {path: Path(path).read_text(encoding="utf-8") for path in ("lakefile.lean", *PINS)}
    errors = check(files, args.tag)
    if errors:
        raise SystemExit("\n".join(errors))
