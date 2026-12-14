"""The routine change `routine_change.py` makes to an application `lanes new` writes still applies
to the template, so that a template edit that moves its lines fails here rather than in CI's `app`
job: `python3 -m unittest discover -s scripts -p 'test_*.py'`."""
import pathlib
import unittest

import routine_change

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEMPLATE = ROOT / "LanesCli" / "templates" / "app" / "Web.lean.tmpl"
COUNTER = ROOT / "examples" / "counter" / "Counter" / "Web.lean"


class RoutineChange(unittest.TestCase):
    def test_the_change_applies_to_the_app_the_template_writes(self):
        changed = routine_change.change(COUNTER.read_text())
        for added in ('def about : Http.Route Unit := .get (.seg "about")',
                      'def bump : Http.Route Unit := .post (.seg "bump")',
                      "def about : Http.ReadHandlerM CounterDb CounterError Http.Response",
                      '.read "about" Routes.about .anon fun _ => about,',
                      '.write "bump" Routes.bump .anon fun r => bump r.request,'):
            self.assertIn(added, changed)
        # `bump` answers into the element htmx swaps, as `increment` does.
        self.assertEqual(changed.count('Page <div id="counter">{v}</div>) view status'), 2)

    def test_the_change_applies_to_the_template(self):
        template = TEMPLATE.read_text().replace("{{Name}}", "Demo").replace("{{name}}", "demo")
        changed = routine_change.change(template)
        self.assertIn("def about : Http.ReadHandlerM DemoDb DemoError Http.Response", changed)
        # What the added handlers call is the template's own.
        for name in ("def Page ", "def incrementView ", "| increment"):
            self.assertIn(name, template + (ROOT / "LanesCli" / "templates" / "app" /
                                            "Domain.lean.tmpl").read_text(), name)

    def test_the_change_is_made_once(self):
        with self.assertRaises(SystemExit):
            routine_change.change(routine_change.change(COUNTER.read_text()))

    def test_a_moved_line_is_named(self):
        with self.assertRaises(SystemExit):
            routine_change.change(COUNTER.read_text().replace("abbrev Router :=\n", ""))


if __name__ == "__main__":
    unittest.main()
