"""Tests of `scripts/pr_issue.py`, offline: `python3 -m unittest discover -s scripts -p 'test_*.py'`."""
import contextlib
import io
import json
import os
import tempfile
import unittest
from unittest import mock

import pr_issue
from pr_issue import check, numbers, parse

ISSUES = {1: "issue", 2: "issue", 3: "issue", 7: "pull request", 9: None}
TRACKERS = {3}


def errors(body):
    return check(body, ISSUES, TRACKERS)


class Parse(unittest.TestCase):
    def test_each_keyword(self):
        for word in ("Fixes", "Closes", "Resolves"):
            self.assertEqual(parse(f"{word} #1\n\nmore"), ([(word.lower(), 1)], []))
        self.assertEqual(parse("Part of #3"), ([("part of", 3)], []))

    def test_case_spaces_and_a_full_stop(self):
        self.assertEqual(parse("fixes #1."), ([("fixes", 1)], []))
        self.assertEqual(parse("PART  OF #3"), ([("part of", 3)], []))

    def test_several(self):
        self.assertEqual(parse("Fixes #1, Fixes #2 and Part of #3, #4")[0],
                         [("fixes", 1), ("fixes", 2), ("part of", 3), ("part of", 4)])
        self.assertEqual(numbers("Fixes #1, Part of #1, #2"), [1, 2])

    def test_leading_blank_lines_and_crlf(self):
        self.assertEqual(parse("\r\n  Fixes #2\r\nmore"), ([("fixes", 2)], []))

    def test_bare_number_after_a_closing_keyword(self):
        refs, errs = parse("Fixes #1, #2")
        self.assertEqual(refs, [])
        self.assertIn("its own keyword", errs[0])

    def test_refused(self):
        for body in ("", None, "   \n", "Fixes #n", "Fixes 12", "#1", "Fixes #1 and more",
                     "See #1", "Fixes owner/repo#1", "Fixes #1 x", "Related to #3",
                     "Implements the parser. Fixes #1"):
            refs, errs = parse(body)
            self.assertEqual(refs, [], body)
            self.assertEqual(len(errs), 1, body)


class Check(unittest.TestCase):
    def test_passes(self):
        self.assertEqual(errors("Fixes #1"), [])
        self.assertEqual(errors("Part of #3"), [])
        self.assertEqual(errors("Fixes #1, Fixes #2, Part of #3"), [])

    def test_part_of_an_issue_that_is_not_a_tracker(self):
        (error,) = errors("Part of #1")
        self.assertIn("Write `Fixes #1`", error)

    def test_a_fix_of_a_tracker_is_allowed(self):
        self.assertEqual(errors("Fixes #3"), [])

    def test_pull_request(self):
        (error,) = errors("Fixes #7")
        self.assertIn("pull request", error)
        (error,) = errors("Part of #7")
        self.assertIn("pull request", error)

    def test_missing(self):
        self.assertEqual(errors("Fixes #9"), ["#9 is not an issue of this repository."])
        self.assertEqual(len(errors("Fixes #404")), 1)

    def test_every_error_is_reported(self):
        self.assertEqual(len(errors("Fixes #7, Part of #1, Fixes #9")), 3)


API = "https://api.github.com/repos/o/r"
ANSWERS = {
    "/repos/o/r/issues/1": {"number": 1, "repository_url": API, "labels": []},
    "/repos/o/r/issues/1/sub_issues?per_page=1": [],
    "/repos/o/r/issues/3": {"number": 3, "repository_url": API, "labels": []},
    "/repos/o/r/issues/3/sub_issues?per_page=1": [{"number": 1}],
    "/repos/o/r/issues/4": {"number": 4, "repository_url": API, "labels": [{"name": "tracker"}]},
    "/repos/o/r/issues/7": {"number": 7, "repository_url": API, "labels": [], "pull_request": {}},
    # Transferred to another repository.
    "/repos/o/r/issues/8": {"number": 2, "repository_url": "https://api.github.com/repos/o/s"},
}


class Main(unittest.TestCase):
    """`main` against answers the API would give, with no network."""

    def run_main(self, body):
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as event:
            json.dump({"pull_request": {"body": body}}, event)
        env = {"GITHUB_EVENT_PATH": event.name, "GITHUB_REPOSITORY": "o/r", "GITHUB_TOKEN": "x"}
        out = io.StringIO()
        try:
            with mock.patch.dict(os.environ, env), contextlib.redirect_stdout(out), \
                    mock.patch.object(pr_issue, "get", ANSWERS.get):
                return pr_issue.main(), out.getvalue()
        finally:
            os.unlink(event.name)

    def test_passes(self):
        self.assertEqual(self.run_main("Fixes #1, Part of #3, Part of #4")[0], 0)

    def test_fails(self):
        for body in ("Part of #1", "Fixes #7", "Fixes #8", "Fixes #5", "Fixes #n", None):
            code, out = self.run_main(body)
            self.assertEqual(code, 1, body)
            self.assertTrue(out.startswith("::error "), body)


if __name__ == "__main__":
    unittest.main()
