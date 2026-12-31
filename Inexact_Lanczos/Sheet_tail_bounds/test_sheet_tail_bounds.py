"""Self-contained consistency, checksum, bibliography, PDF, and live numerical tests
for the Sheet_tail_bounds bundle.

Run with:
    python -m unittest discover -v
"""
import hashlib
import json
import re
import unittest
from pathlib import Path

import verify_sheet_tail_bounds as vsb

ROOT = Path(__file__).resolve().parent


class TestSheetTailBoundsBundle(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.saved = json.loads(
            (ROOT / "sheet_tail_bounds_verification.json").read_text(encoding="utf-8")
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
        tex = (ROOT / "sheet_tail_bounds.tex").read_text(encoding="utf-8")
        bib = (ROOT / "sheet_tail_bounds.bib").read_text(encoding="utf-8")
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
        with fitz.open(ROOT / "sheet_tail_bounds.pdf") as doc:
            self.assertEqual(doc.page_count, 7)
            for page in doc:
                self.assertEqual(len(page.get_images(full=True)), 0)

    def test_live_verification_matches_saved_json(self):
        live = vsb.verify_sheet_tail_bounds()
        saved = self.saved["verification"]
        self.assertEqual(len(live["scalar_clusters"]), 7)
        for lc, sc in zip(live["scalar_clusters"], saved["scalar_clusters"]):
            self.assertEqual(lc["label"], sc["label"])
            for field in ("ZC_frob", "ZC_nuc", "abs_tr_RC", "tr_RC_bnd_min", "tau_r", "taur_bnd_exact_ZC", "taur_bnd_closed"):
                self.assertAlmostEqual(
                    lc[field], sc[field], delta=1e-10 * max(1.0, abs(sc[field]))
                )
        self.assertAlmostEqual(
            live["block_cluster"]["ZC_frob"],
            saved["block_cluster"]["ZC_frob"],
            delta=1e-10 * max(1.0, abs(saved["block_cluster"]["ZC_frob"])),
        )


if __name__ == "__main__":
    unittest.main()
