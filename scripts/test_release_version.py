"""A patch tag can be wrong even when every internal version agrees."""
import unittest

from release_version import check


class ReleaseVersion(unittest.TestCase):
    def setUp(self):
        self.files = {
            "lakefile.lean": '  version := v!"0.2.0"',
            "LanesCli/New.lean": 'def defaultRev : String := "v0.2.0"',
            "README.md": '> **Status (`v0.2.0` — early)**\nrelease tag (`v0.2.0`)\n`rev = "v0.2.0"`',
            "docs/TUTORIAL.md": 'release tag (`v0.2.0`)',
        }

    def test_tag_is_an_independent_check(self):
        self.assertEqual(check(self.files), [])
        self.assertEqual(check(self.files, "v0.2.0"), [])
        for tag in ("v0.2.1", "v0.2.2", "v0.2.3", "0.2.0", "", "refs/heads/main"):
            with self.subTest(tag=tag):
                self.assertTrue(check(self.files, tag))

    def test_each_pin_is_required_and_checked(self):
        for path, source in self.files.items():
            for i, line in enumerate(source.splitlines()):
                with self.subTest(path=path, pin=i):
                    for replacement in ("0.2.3", ""):
                        changed = source.replace(line, line.replace("0.2.0", replacement))
                        self.assertTrue(check({**self.files, path: changed}))
            with self.subTest(path=path):
                self.assertTrue(check({**self.files, path: ""}))
                self.assertTrue(check({**self.files, path: source + "\n" + source}))
