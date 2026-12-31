"""Self-contained consistency, checksum, bibliography, PDF, and live numerical tests
for the Stein_horizon_growth bundle.

Run with:
    python -m unittest discover -v
"""
import hashlib
import json
import re
import unittest
from pathlib import Path

import verify_stein_horizon_growth as vsh

ROOT = Path(__file__).resolve().parent


class TestSteinHorizonGrowthBundle(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.saved = json.loads(
            (ROOT / "stein_horizon_growth_verification.json").read_text(encoding="utf-8")
        )

    def test_data_files_present_and_match_provenance(self):
        prov = self.saved["verification"]["data_provenance"]
        for key, filename in [
            ("benchmark_24step", "lanczos_recorded_run.npz"),
            ("strakos_N16_k128", "strakos_n16_k128_recorded_run.npz"),
        ]:
            p = ROOT / "data" / filename
            self.assertTrue(p.is_file(), f"Missing {p}")
            got = hashlib.sha256(p.read_bytes()).hexdigest()
            self.assertEqual(got, prov[key]["npz_sha256"])

    def test_sha256_manifest(self):
        manifest = ROOT / "SHA256SUMS.txt"
        self.assertTrue(manifest.is_file())
        recorded = {}
        for line in manifest.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line:
                digest, rel = line.split("  ", 1)
                recorded[rel] = digest
        actual = sorted(
            p.relative_to(ROOT).as_posix()
            for p in ROOT.rglob("*")
            if p.is_file()
            and p.name != "SHA256SUMS.txt"
            and "__pycache__" not in p.parts
            and not p.name.endswith((".pyc", ".pyo", ".aux", ".bbl", ".blg", ".log", ".out", ".thm"))
        )
        self.assertEqual(sorted(recorded.keys()), actual)
        for rel, expected in recorded.items():
            self.assertEqual(hashlib.sha256((ROOT / rel).read_bytes()).hexdigest(), expected)

    def test_tex_and_bib_consistency(self):
        tex = (ROOT / "stein_horizon_growth.tex").read_text(encoding="utf-8")
        bib = (ROOT / "stein_horizon_growth.bib").read_text(encoding="utf-8")
        cited = {
            key.strip()
            for m in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex)
            for key in m.split(",")
        }
        bib_keys = set(re.findall(r"@\w+\{([^,\s]+)\s*,", bib))
        self.assertEqual(cited, bib_keys)
        self.assertEqual(len(cited), 5)

    def test_pdf_structure(self):
        try:
            import fitz
        except ImportError:
            self.skipTest("PyMuPDF (fitz) not installed")
        with fitz.open(ROOT / "stein_horizon_growth.pdf") as doc:
            self.assertEqual(doc.page_count, 5)
            for page in doc:
                self.assertEqual(len(page.get_images(full=True)), 0)

    def test_live_verification_matches_saved_json(self):
        live = vsh.verify_stein_horizon_growth()
        saved = self.saved["verification"]
        self.assertEqual(len(live["benchmarks"]), 5)
        for lb, sb in zip(live["benchmarks"], saved["benchmarks"]):
            self.assertEqual(lb["label"], sb["label"])
            for field in ("norm_Qk_sq", "L_K", "alpha_opt", "stein_ub", "GH_over_eta_inf", "max_TV_sv"):
                self.assertAlmostEqual(
                    lb[field], sb[field], delta=1e-10 * max(1.0, abs(sb[field]))
                )


if __name__ == "__main__":
    unittest.main()
