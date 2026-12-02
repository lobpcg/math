"""Self-contained consistency, strict local data, checksum, bibliography, PDF,
saved interval-SDP witness replay, and cross-BLAS live tests for the
Stiefel_tighter_lifts bundle.

Run with:
    python -m unittest discover -v
"""
import hashlib
import json
import re
import tempfile
import unittest
from pathlib import Path

import numpy as np

import verify_stiefel_tighter_lifts as vsl

ROOT = Path(__file__).resolve().parent


class TestStiefelTighterLiftsBundle(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.saved = json.loads(
            (ROOT / "stiefel_tighter_lifts_verification.json").read_text(encoding="utf-8")
        )

    def test_data_files_present_and_strict_resolution(self):
        v = self.saved["verification"]
        for fname, prov_key in (
            ("lanczos_recorded_run.npz", "benchmark_24step_provenance"),
            ("n6_k10_recorded_run.npz", "benchmark_n6_k10_provenance"),
            ("sdp_witnesses.npz", "sdp_witnesses_provenance"),
        ):
            prov = v[prov_key]
            p = ROOT / "data" / fname
            self.assertTrue(p.is_file(), f"Missing preserved data file {fname}")
            self.assertEqual(hashlib.sha256(p.read_bytes()).hexdigest(), prov["npz_sha256"])

        # Both preserved trajectory archives must store raw stored_vectors for exact normalization
        for fname in ("lanczos_recorded_run.npz", "n6_k10_recorded_run.npz"):
            raw = vsl.load_recorded_run_raw_vectors(fname)
            self.assertEqual(raw.ndim, 2)

        orig_data_dir = vsl.DATA_DIR
        try:
            with tempfile.TemporaryDirectory() as empty_dir:
                vsl.DATA_DIR = Path(empty_dir)
                with self.assertRaises(FileNotFoundError):
                    vsl.load_24step_benchmark_with_meta()
                with self.assertRaises(FileNotFoundError):
                    vsl.load_n6_k10_benchmark_with_meta()
                with self.assertRaises(FileNotFoundError):
                    vsl.verify_saved_witnesses()
        finally:
            vsl.DATA_DIR = orig_data_dir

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
        self.assertEqual(len(cited), 6)

    def test_pdf_structure(self):
        try:
            import fitz
        except ImportError:
            self.skipTest("PyMuPDF (fitz) not installed")
        with fitz.open(ROOT / "stiefel_tighter_lifts.pdf") as doc:
            self.assertEqual(doc.page_count, 12)
            for page in doc:
                self.assertEqual(len(page.get_images(full=True)), 0)

    def test_saved_sdp_certificates_and_witness_replay(self):
        self.assertIsInstance(self.saved["environment"]["blas_backend"], dict)
        v = self.saved["verification"]
        self.assertEqual(len(v["closed_form_2x2"]["kappa_grid"]), 5)
        self.assertEqual(len(v["witness_r2_3x3"]["kappa_grid"]), 4)
        self.assertTrue(v["witness_r2_3x3"]["exact_radical_F0_verified"])
        self.assertEqual(len(v["benchmarks"]), 2)

        # Analytic examples & counterexamples
        self.assertAlmostEqual(
            v["fixed_start_3d"]["alpha_fixed_start_tight"], float(np.sqrt(2.0 - np.sqrt(2.0))), places=15
        )
        self.assertAlmostEqual(
            v["fixed_start_sdp_3d"]["fixed_start_sdp_alpha_sqrt2"],
            float(np.sqrt(2.0 - np.sqrt(2.0))),
            places=8,
        )
        self.assertAlmostEqual(
            v["variable_D_shift_preserving_4d"]["ratio"], 1.0 / np.sqrt(2.0), places=14
        )
        self.assertAlmostEqual(
            v["block_counterexample"]["unrestricted_kappa_sqrt2"],
            float(np.sqrt(2.0 - np.sqrt(2.0))),
            places=15,
        )
        self.assertAlmostEqual(
            v["block_counterexample"]["obs_free_unrestricted"],
            float(np.sqrt(2.0) - 1.0),
            places=15,
        )
        self.assertEqual(
            v["boundary_singular_R_test"]["primal_regime"], "singular_R_range_projected"
        )

        # Benchmark interval certificates (strict inequalities + rank-preserving m-sheet flags)
        for b in v["benchmarks"]:
            self.assertLess(b["alpha_sv_cert"]["sv_hi"], b["alpha_sdp_tri_L"])
            self.assertLess(b["alpha_sdp_tri_U"], b["alpha_sdp_kappa_L"])
            self.assertLessEqual(b["alpha_sdp_kappa_L"], b["alpha_sdp_kappa_U"])
            self.assertLess(b["alpha_sdp_kappa_U"], b["alpha_stiefel_lbfgs"])
            self.assertLess(b["alpha_stiefel_lbfgs"], b["alpha_pc_cert"]["pc_lo"])
            self.assertGreater(b["guaranteed_reduction_pct_lb"], 53.0)
            for key in ("sdp_kappa", "sdp_tri"):
                mc = b[key]["mp_cert"]
                self.assertEqual(mc["input_convention"], "exact_unit_norm_of_archived_stored_vectors")
                self.assertEqual(mc["primal_regime"], "spd_sylvester_rank_preserving")
                self.assertTrue(mc["cholesky_verified"])
                self.assertTrue(mc["interval_cholesky_verified"])
                self.assertTrue(mc["rank_preserving_m_sheet_certified"])
                self.assertTrue(mc["outward_rounded_f64_verified"])
                self.assertGreaterEqual(mc["dps"], 60)
                self.assertGreater(mc["dual_min_slack_iv_lb"], 0.0)
                self.assertLess(mc["primal_sum_err_mp"], 1e-30)
                eos = mc["exact_outward_strings"]
                self.assertEqual(
                    sorted(eos.keys()),
                    ["alpha_L_lb", "alpha_U_ub", "t_L_lb", "t_U_ub"],
                )
                for val_str in eos.values():
                    self.assertFalse(val_str.startswith("["))

        # Independent directional replay of archived witnesses on N=6, k=10 (~2.5 s)
        replayed = vsl.verify_saved_witnesses(subset={"n6_k10_kappa", "n6_k10_tri"}, dps=60)
        self.assertEqual(sorted(replayed.keys()), ["n6_k10_kappa", "n6_k10_tri"])

    def test_live_fast_verification_cross_blas(self):
        live = vsl.verify_stiefel_fast()
        saved_b = self.saved["verification"]["benchmarks"]
        self.assertAlmostEqual(
            live["fixed_start_3d"]["alpha_fixed_start_tight"],
            float(np.sqrt(2.0 - np.sqrt(2.0))),
            places=15,
        )
        self.assertAlmostEqual(
            live["variable_D_shift_preserving_4d"]["ratio"], 1.0 / np.sqrt(2.0), places=14
        )
        self.assertAlmostEqual(
            live["block_counterexample"]["unrestricted_kappa_sqrt2"],
            float(np.sqrt(2.0 - np.sqrt(2.0))),
            places=15,
        )
        # Cross-BLAS L-BFGS-B feasibility and improvement checks (stopping at maxiter=400
        # varies slightly across OpenBLAS kernels while remaining feasible and cutting >50%)
        for live_key, idx, upper_cap in (
            ("N6_k10", 0, 2.25e-6),
            ("benchmark_24step", 1, 9.20e-6),
        ):
            st = live[live_key]
            sb = saved_b[idx]
            self.assertLess(st["orth_diag"], 1e-13)
            self.assertLess(st["obs_diag"], 1e-13)
            self.assertLess(st["sym_G_diag"], 1e-12)
            self.assertGreaterEqual(st["alpha_stiefel"], sb["alpha_sdp_kappa_L"])
            self.assertLess(st["alpha_stiefel"], upper_cap)
            self.assertGreater(st["reduction_pct"], 50.0)
        self.assertLess(live["N6_k10_live"]["alpha_stiefel"], live["N6_k10_live"]["alpha_pc"])


if __name__ == "__main__":
    unittest.main()
