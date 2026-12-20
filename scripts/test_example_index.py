"""Every standalone example has an entry in the application layout and tutorial."""
import pathlib
import unittest


class ExampleIndex(unittest.TestCase):
    def test_all_packages_are_listed(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        layout = (root / "docs/APP_LAYOUT.md").read_text()
        tutorial = (root / "docs/TUTORIAL.md").read_text()
        index = (root / "examples/README.md").read_text()
        for package in (root / "examples").iterdir():
            if not any(package.glob("lakefile.*")):
                continue
            with self.subTest(package=package.name):
                self.assertIn(f"| `{package.name}` |", layout)
                self.assertIn(f"`examples/{package.name}`", tutorial)
                self.assertIn(f"`{package.name}`", index)
