"""Unit tests for `scripts/autobahn.py` report evaluation and config generation."""

from __future__ import annotations

import unittest

import autobahn


class AutobahnTests(unittest.TestCase):
    def test_evaluate_report_all_ok(self) -> None:
        index = {
            "Lanes": {
                "1.1.1": {"behavior": "OK", "behaviorClose": "OK", "reportfile": "lanes_case_1_1_1.json"},
                "9.1.1": {
                    "behavior": "INFORMATIONAL",
                    "behaviorClose": "INFORMATIONAL",
                    "reportfile": "lanes_case_9_1_1.json",
                },
            }
        }
        summary = autobahn.evaluate_report(index)
        self.assertTrue(summary.ok)
        self.assertEqual(summary.total, 2)
        self.assertEqual(summary.counts, {"OK": 1, "INFORMATIONAL": 1})
        self.assertEqual(summary.failures, [])

    def test_evaluate_report_allows_known_non_strict_and_flags_unexpected(self) -> None:
        index = {
            "Lanes": {
                "1.1.1": {"behavior": "OK", "behaviorClose": "OK", "reportfile": "a.json"},
                "6.4.1": {"behavior": "NON-STRICT", "behaviorClose": "OK", "reportfile": "b.json"},
                "1.2.1": {"behavior": "NON-STRICT", "behaviorClose": "OK", "reportfile": "u.json"},
                "7.9.1": {"behavior": "OK", "behaviorClose": "FAILED", "reportfile": "c.json"},
                "2.10": {"behavior": "FAILED", "behaviorClose": "FAILED", "reportfile": "d.json"},
            }
        }
        summary = autobahn.evaluate_report(index)
        self.assertFalse(summary.ok)
        self.assertEqual(summary.known_non_strict, ["6.4.1"])
        self.assertEqual([f.case_id for f in summary.failures], ["1.2.1", "2.10", "7.9.1"])

    def test_evaluate_report_rejects_known_non_strict_with_bad_close(self) -> None:
        index = {
            "Lanes": {
                "6.4.1": {"behavior": "NON-STRICT", "behaviorClose": "FAILED", "reportfile": "b.json"},
            }
        }
        summary = autobahn.evaluate_report(index)
        self.assertFalse(summary.ok)
        self.assertEqual([f.case_id for f in summary.failures], ["6.4.1"])

    def test_evaluate_report_rejects_empty_and_missing_agent(self) -> None:
        self.assertFalse(autobahn.evaluate_report({"Lanes": {}}).ok)
        with self.assertRaises(ValueError):
            autobahn.evaluate_report({"Other": {}})

    def test_evaluate_report_rejects_incomplete_default_suite(self) -> None:
        partial = {
            "Lanes": {
                "1.1.1": {"behavior": "OK", "behaviorClose": "OK", "reportfile": "a.json"},
            }
        }
        full_min = autobahn.expected_min_cases(["*"], list(autobahn.DEFAULT_EXCLUDE_CASES))
        self.assertEqual(full_min, autobahn.DEFAULT_EXPECTED_CASE_COUNT)
        summary = autobahn.evaluate_report(partial, min_cases=full_min)
        self.assertTrue(summary.incomplete)
        self.assertFalse(summary.ok)
        self.assertEqual(summary.failures, [])

        # Explicitly filtered runs omit the full-suite minimum case count.
        filtered_min = autobahn.expected_min_cases(["1.1.*"], list(autobahn.DEFAULT_EXCLUDE_CASES))
        self.assertIsNone(filtered_min)
        filtered_summary = autobahn.evaluate_report(partial, min_cases=filtered_min)
        self.assertFalse(filtered_summary.incomplete)
        self.assertTrue(filtered_summary.ok)

    def test_build_fuzzingclient_config_excludes_permessage_deflate(self) -> None:
        cfg = autobahn.build_fuzzingclient_config("ws://127.0.0.1:9001/")
        self.assertEqual(cfg["servers"], [{"agent": "Lanes", "url": "ws://127.0.0.1:9001/"}])
        self.assertEqual(cfg["cases"], ["*"])
        self.assertEqual(cfg["exclude-cases"], ["12.*", "13.*"])


if __name__ == "__main__":
    unittest.main()
