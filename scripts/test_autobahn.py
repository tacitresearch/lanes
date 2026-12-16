"""Unit tests for `scripts/autobahn.py` report evaluation and config generation."""

from __future__ import annotations

import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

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

    def test_run_suite_rejects_stale_index_json_in_report_dir(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lanes-autobahn-test-") as td:
            root = Path(td)
            fake_bin = root / "lanesAutobahnEcho"
            fake_bin.write_text("#!/bin/sh\n", encoding="utf-8")
            report_dir = root / "reports"
            report_dir.mkdir()
            stale = report_dir / "index.json"
            stale.write_text(
                json.dumps(
                    {
                        "Lanes": {
                            f"1.1.{i}": {"behavior": "OK", "behaviorClose": "OK", "reportfile": ""}
                            for i in range(autobahn.DEFAULT_EXPECTED_CASE_COUNT)
                        }
                    }
                ),
                encoding="utf-8",
            )

            fake_proc = mock.MagicMock()
            fake_completed = subprocess.CompletedProcess(args=["docker"], returncode=0, stdout="", stderr="")
            with (
                mock.patch.object(autobahn.shutil, "which", return_value="/usr/bin/docker"),
                mock.patch.object(autobahn.subprocess, "Popen", return_value=fake_proc),
                mock.patch.object(autobahn, "wait_for_tcp", return_value=None),
                mock.patch.object(autobahn.subprocess, "run", return_value=fake_completed),
            ):
                rc = autobahn.run_suite(
                    binary=fake_bin,
                    image=autobahn.DEFAULT_IMAGE,
                    port=0,
                    cases=["*"],
                    exclude_cases=list(autobahn.DEFAULT_EXCLUDE_CASES),
                    report_dir=report_dir,
                    verbose=False,
                )

            self.assertEqual(rc, 1)
            self.assertFalse(stale.exists())


if __name__ == "__main__":
    unittest.main()
