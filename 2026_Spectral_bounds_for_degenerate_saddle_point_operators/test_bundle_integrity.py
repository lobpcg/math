"""Check the SHA-256 manifest with the same test discovery as the examples."""
import hashlib
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parent


class BundleIntegrity(unittest.TestCase):
    def test_manifest(self):
        seen = set()
        manifest = (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8")
        for line in manifest.splitlines():
            digest, name = line.split("  ", 1)
            with self.subTest(path=name):
                self.assertNotIn(name, seen)
                path = (ROOT / name).resolve()
                self.assertTrue(path.is_relative_to(ROOT))
                self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), digest)
                seen.add(name)
        self.assertTrue({"saddle_point_spectral_bounds.tex", "saddle_point_spectral_bounds.pdf",
                         "lean_certificate/Saddle.lean", "test_spectral_bounds.py"} <= seen)
