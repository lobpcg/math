"""Self-contained consistency, checksum, bibliography, PDF, saved-SDP, and fast live tests
for the Stiefel_tighter_lifts bundle.

Run with:
    python -m unittest discover -v
"""
import hashlib
import json
import re
import unittest
from pathlib import Path

import verify_stiefel_tighter_lifts as vsl

ROOT = Path(__file__).resolve().parent


class TestStiefelTighterLiftsBundle(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.saved = json.loads(
            (ROOT / "stiefel_tighter_lifts_verification.json").read_text(encoding="utf-8")
        )

    def test_data_file_present_and_matches_provenance(self):
        prov = self.saved["verification"]["benchmark_24step_provenance"]
        p = ROOT / "data" / "lanczos_recorded_run.npz"
        self.assertTrue(p.is_file())
        self.assertEqual(hashlib.sha256(p.read_bytes()).hexdigest(), prov["npz_sha256"])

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
        tex = (ROOT / "stiefel_tighter_lifts.tex").read_text(encoding="utf-8")
        bib = (ROOT / "stiefel_tighter_lifts.bib").read_text(encoding="utf-8")
        cited = {
            key.strip()
            for m in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex)
            for key in m.split(",")
        }
        bib_keys = set(re.findall(r"@\w+\{([^,\s]+)\s*,", bib))
        self.assertEqual(cited, bib_keys)
        self.assertEqual(len(cited), 4)

    def test_pdf_structure(self):
        try:
            import fitz
        except ImportError:
            self.skipTest("PyMuPDF (fitz) not installed")
        with fitz.open(ROOT / "stiefel_tighter_lifts.pdf") as doc:
            self.assertEqual(doc.page_count, 10)
            for page in doc:
                self.assertEqual(len(page.get_images(full=True)), 0)

    def test_saved_sdp_certificates_strict_inequalities(self):
        v = self.saved["verification"]
        self.assertEqual(len(v["closed_form_2x2"]["kappa_grid"]), 5)
        self.assertEqual(len(v["witness_r2_3x3"]["kappa_grid"]), 4)
        self.assertEqual(len(v["benchmarks"]), 2)
        for b in v["benchmarks"]:
            self.assertLess(b["alpha_sv"], b["alpha_sdp_tri_L"])
            self.assertLess(b["alpha_sdp_tri_U"], b["alpha_sdp_kappa_L"])
            self.assertLessEqual(b["alpha_sdp_kappa_L"], b["alpha_sdp_kappa_U"])
            self.assertLess(b["alpha_sdp_kappa_U"], b["alpha_stiefel_lbfgs"])
            self.assertLess(b["alpha_stiefel_lbfgs"], b["alpha_pc"])
            self.assertTrue(b["sdp_kappa"]["mp_cert"]["cholesky_verified"])
            self.assertTrue(b["sdp_tri"]["mp_cert"]["cholesky_verified"])
            self.assertLess(b["sdp_kappa"]["mp_cert"]["primal_sum_err_mp"], 1e-30)

    def test_live_fast_verification_matches_saved_json(self):
        live = vsl.verify_stiefel_fast()
        saved_b = self.saved["verification"]["benchmarks"]
        self.assertAlmostEqual(
            live["N6_k10"]["alpha_stiefel"], saved_b[0]["alpha_stiefel_lbfgs"], places=11
        )
        self.assertAlmostEqual(
            live["benchmark_24step"]["alpha_stiefel"], saved_b[1]["alpha_stiefel_lbfgs"], places=11
        )


if __name__ == "__main__":
    unittest.main()
