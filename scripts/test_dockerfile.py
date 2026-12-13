"""The libraries of Lanes that the Dockerfile `lanes new` writes builds in its own layer are
libraries of Lanes, so that renaming one fails here rather than in an app's `docker build`:
`python3 -m unittest discover -s scripts -p 'test_*.py'`."""
import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEMPLATE = ROOT / "LanesCli" / "templates" / "app" / "Dockerfile.tmpl"
LAKEFILE = ROOT / "lakefile.lean"


def named(dockerfile: str) -> list[str]:
    """The libraries of Lanes a Dockerfile builds, as `lanes/<Lib>:static`."""
    return re.findall(r"\blanes/(\w+):static\b", dockerfile)


def missing(dockerfile: str, lakefile: str) -> list[str]:
    """Those of them that the lakefile declares no `lean_lib` of."""
    libs = set(re.findall(r"^lean_lib\s+(\w+)", lakefile, re.MULTILINE))
    return [lib for lib in named(dockerfile) if lib not in libs]


class DependencyLayer(unittest.TestCase):
    def test_the_template_names_only_libraries_of_lanes(self):
        dockerfile = TEMPLATE.read_text()
        self.assertIn("Lanes", named(dockerfile))
        self.assertEqual(missing(dockerfile, LAKEFILE.read_text()), [])

    def test_a_renamed_library_is_found(self):
        lakefile = "lean_lib Lanes where\nlean_lib LanesWeb where\n"
        self.assertEqual(
            missing("RUN lake build lanes/Lanes:static lanes/LanesHttp:static", lakefile),
            ["LanesHttp"])


if __name__ == "__main__":
    unittest.main()
