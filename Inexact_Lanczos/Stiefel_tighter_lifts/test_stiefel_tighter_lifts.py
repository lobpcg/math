"""Self-contained consistency, strict local data, checksum, bibliography, PDF,
saved interval-SDP witness replay, and cross-BLAS live tests for the
Stiefel_tighter_lifts bundle.

Run with:
    python -m unittest discover -v
"""
import hashlib
import json
import re
import shutil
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
        self.assertEqual(len(cited), 7)

    def test_pdf_structure(self):
        try:
            import fitz
        except ImportError:
            self.skipTest("PyMuPDF (fitz) not installed")
        with fitz.open(ROOT / "stiefel_tighter_lifts.pdf") as doc:
            self.assertEqual(doc.page_count, 15)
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
            v["fixed_start_sdp_3d"]["fixed_start_m_sheet_realized_sqrt2"],
            float(np.sqrt(2.0 - np.sqrt(2.0))),
            places=8,
        )
        self.assertAlmostEqual(
            v["fixed_start_sdp_3d"]["fixed_start_m_sheet_realized_kappa2"],
            float(np.sqrt((5.0 - 3.0 * np.sqrt(2.0)) / 2.0)),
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
        self.assertEqual(v["block_counterexample"]["general_K5_r2_L_free"], 3)
        self.assertEqual(v["block_counterexample"]["general_K5_r2_L_obs"], 4)
        self.assertEqual(
            v["boundary_singular_R_test"]["primal_regime"], "exact_kernel_singular_R"
        )
        self.assertTrue(v["adversarial_singular_budgets"]["infeasible_2_minus_1e40_rejected"])
        self.assertTrue(v["adversarial_singular_budgets"]["singular_2_without_kernel_unresolved"])
        self.assertEqual(
            v["adversarial_singular_budgets"]["singular_2_with_exact_kernel_regime"],
            "exact_kernel_singular_R",
        )
        self.assertEqual(
            v["adversarial_singular_budgets"]["spd_2_plus_1e40_regime"],
            "spd_sylvester_rank_preserving",
        )
        for row in v["witness_r2_3x3"]["kappa_grid"]:
            self.assertEqual(row["input_convention"], "exact_radical_remark42")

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

    def test_adversarial_singular_budgets(self):
        res = vsl._verify_adversarial_singular_budgets(dps=60)
        self.assertTrue(res["infeasible_2_minus_1e40_rejected"])
        self.assertTrue(res["singular_2_without_kernel_unresolved"])
        self.assertEqual(res["singular_2_with_exact_kernel_regime"], "exact_kernel_singular_R")
        self.assertEqual(res["spd_2_plus_1e40_regime"], "spd_sylvester_rank_preserving")

    def test_dual_margin_loop_exhaustion_fault_injection(self):
        # Reject all shifted dual-margin SPD checks after the initial Z and s=2 slack checks pass;
        # verifier must raise AssertionError instead of returning a positive uncertified margin.
        A2 = np.diag([0.0, 1.0])
        lam2 = np.array([0.0, 1.0], dtype=np.float64)
        Q2 = np.eye(2, dtype=np.float64)
        al2 = np.array([0.0], dtype=np.float64)
        be2 = np.array([1.0], dtype=np.float64)
        cert = vsl.solve_certified_sdp(
            lam2, A2, Q2, al2, be2, float(np.sqrt(2.0)),
            tau_mults=(1.0,), mp_dps=60, build_lift=False, kappa_sq_exact=2, return_witnesses=True,
        )
        w = cert["_witnesses"]
        Fs = [w["Fs"][i] for i in range(w["Fs"].shape[0])]

        orig_cert = vsl._iv_certify_spd
        call_count = {"n": 0}

        def _fault_cert(M_iv, M_pt=None):
            call_count["n"] += 1
            # Call 1: R_kappa SPD check (Step 0b); Call 2: Z SPD check; Calls 3..4: S_0, S_1 unshifted checks;
            # Calls 5+: shifted margin checks -> inject failure!
            if call_count["n"] >= 5:
                return False, -1
            return orig_cert(M_iv, M_pt)

        try:
            vsl._iv_certify_spd = _fault_cert
            with self.assertRaises(AssertionError):
                vsl._mp_certify_sdp(
                    lam2, A2, Q2, al2, be2, float(np.sqrt(2.0)),
                    w["Z"], w["Y"], Fs, dps=60, kappa_sq_exact=2,
                )
        finally:
            vsl._iv_certify_spd = orig_cert

    def test_saved_witness_replay_catches_squared_endpoint_mutation(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            (tmp_path / "data").mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / "data" / "sdp_witnesses.npz", tmp_path / "data" / "sdp_witnesses.npz")
            orig_json = json.loads(
                (ROOT / "stiefel_tighter_lifts_verification.json").read_text(encoding="utf-8")
            )
            # First verify unmodified copy replays cleanly via out_dir
            (tmp_path / "stiefel_tighter_lifts_verification.json").write_text(
                json.dumps(orig_json), encoding="utf-8"
            )
            rep = vsl.verify_saved_witnesses(subset={"n6_k10_kappa"}, dps=60, out_dir=tmp_path)
            self.assertIn("n6_k10_kappa", rep)

            # Mutating any squared binary64 endpoint (t_L, t_U, t_L_cert, t_U_cert) must fail replay
            for loc in ("sdp_t_L", "mc_t_L_cert", "sdp_t_U", "mc_t_U_cert"):
                mut = json.loads(json.dumps(orig_json))
                sdp_obj = mut["verification"]["benchmarks"][0]["sdp_kappa"]
                if loc == "sdp_t_L":
                    sdp_obj["t_L"] = 1.0
                elif loc == "mc_t_L_cert":
                    sdp_obj["mp_cert"]["t_L_cert"] = 1.0
                elif loc == "sdp_t_U":
                    sdp_obj["t_U"] = 0.0
                elif loc == "mc_t_U_cert":
                    sdp_obj["mp_cert"]["t_U_cert"] = 0.0
                (tmp_path / "stiefel_tighter_lifts_verification.json").write_text(
                    json.dumps(mut), encoding="utf-8"
                )
                with self.assertRaises(AssertionError, msg=f"Mutation {loc} unexpectedly passed replay"):
                    vsl.verify_saved_witnesses(subset={"n6_k10_kappa"}, dps=60, out_dir=tmp_path)


if __name__ == "__main__":
    unittest.main()
