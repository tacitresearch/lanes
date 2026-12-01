"""CI's oracle matrix names each shard of `lanesOracle --shard I/N` once: `python3 -m unittest discover -s scripts -p 'test_*.py'`."""
import pathlib
import re
import unittest

CI = pathlib.Path(__file__).resolve().parent.parent / ".github" / "workflows" / "ci.yml"


class OracleShards(unittest.TestCase):
    def test_matrix_names_every_shard(self):
        text = CI.read_text()
        job = text[text.index("\n  oracle:\n"):]
        job = job[:re.search(r"\n  \S", job[1:]).start() + 1]
        counts = re.findall(r"--shard \$\{\{ matrix\.shard \}\}/(\d+)", job)
        shards = re.search(r"^\s+shard: \[([\d, ]+)\]$", job, re.M)
        self.assertEqual(len(counts), 1, "one lanesOracle --shard command")
        self.assertIsNotNone(shards, "a shard list in the matrix")
        listed = [int(s) for s in shards.group(1).split(",")]
        self.assertEqual(listed, list(range(1, int(counts[0]) + 1)))


if __name__ == "__main__":
    unittest.main()
