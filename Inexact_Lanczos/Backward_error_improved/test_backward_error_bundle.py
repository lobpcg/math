"""Self-contained consistency, artifact, and fast numerical verification tests
for the Backward_error_improved bundle.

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

import verify_backward_error_lanczos as vbl

ROOT = Path(__file__).resolve().parent


class TestBackwardErrorBundle(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.saved = json.loads(
            (ROOT / "backward_error_verification.json").read_text(encoding="utf-8")
        )

    def test_data_files_present_and_readable(self):
        bench = vbl._data_path("lanczos_recorded_run.npz")
        self.assertEqual(bench.parent, ROOT / "data")
        with np.load(bench) as d:
            self.assertEqual(d["stored_vectors"].shape, (12, 25))
            self.assertEqual(d["alpha"].shape, (24,))
            self.assertEqual(d["beta"].shape, (24,))

        comp_json = vbl._data_path("comparison_data", "comparison_results.json")
        self.assertEqual(comp_json.parent, ROOT / "data")
        meta = json.loads(comp_json.read_text(encoding="utf-8"))
        self.assertIn("intervals", meta)

        count = 0
        for fam in ["diagonal", "hadamard"]:
            for n_val in [8, 16, 32]:
                for p_bits in [11, 24, 53]:
                    for exp_a in [0, -20, 20]:
                        fname = f"{fam}_n{n_val}_p{p_bits}_e{exp_a}.npz"
                        p = vbl._data_path("comparison_data", fname)
                        self.assertEqual(p.parent, ROOT / "data")
                        self.assertTrue(p.is_file())
                        count += 1
        self.assertEqual(count, 54)

        # Verify strict local data resolution (must fail on missing file without parent fallback)
        with self.assertRaises(FileNotFoundError):
            vbl._data_path("nonexistent_file_must_fail.npz")

        # Verify Suite 5 fails loudly when its preserved reference is missing
        orig_data_dir = vbl.DATA_DIR
        try:
            with tempfile.TemporaryDirectory() as empty_dir:
                vbl.DATA_DIR = Path(empty_dir)
                with self.assertRaises(FileNotFoundError):
                    vbl.run_suite5_large_sparse()
        finally:
            vbl.DATA_DIR = orig_data_dir

        # Verify preserved Suite 5 reference trajectory
        s5_ref = vbl._data_path("suite5_sparse_ref.npz")
        self.assertEqual(s5_ref.parent, ROOT / "data")
        with np.load(s5_ref) as sd5:
            self.assertEqual(sd5["Qhat"].shape, (2000, 61))
            self.assertEqual(sd5["alpha"].shape, (60,))
            self.assertEqual(sd5["beta"].shape, (60,))

        # Verify all 36 rescaled Suite 2 arrays match unit-scale A, eigenvalues, raw, alpha, beta
        for fam in ["diagonal", "hadamard"]:
            for n_val in [8, 16, 32]:
                for p_bits in [11, 24, 53]:
                    with np.load(vbl._data_path("comparison_data", f"{fam}_n{n_val}_p{p_bits}_e0.npz")) as b0:
                        A0 = b0["A"].astype(np.float64)
                        lam0 = b0["eigenvalues"].astype(np.float64)
                        raw0 = b0["raw"].astype(np.float64)
                        al0 = b0["alpha"].astype(np.float64)
                        be0 = b0["beta"].astype(np.float64)
                    for exp_a in [-20, 20]:
                        sc = float(2.0**exp_a)
                        with np.load(vbl._data_path("comparison_data", f"{fam}_n{n_val}_p{p_bits}_e{exp_a}.npz")) as bs:
                            self.assertTrue(np.array_equal(bs["A"].astype(np.float64) / sc, A0))
                            self.assertTrue(np.array_equal(bs["eigenvalues"].astype(np.float64) / sc, lam0))
                            self.assertTrue(np.array_equal(bs["raw"].astype(np.float64), raw0))
                            self.assertTrue(np.array_equal(bs["alpha"].astype(np.float64) / sc, al0))
                            self.assertTrue(np.array_equal(bs["beta"].astype(np.float64) / sc, be0))

    def test_sha256_manifest(self):
        manifest = ROOT / "SHA256SUMS.txt"
        self.assertTrue(manifest.is_file(), "SHA256SUMS.txt missing")
        recorded = {}
        for line in manifest.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            digest, rel = line.split("  ", 1)
            recorded[rel] = digest

        actual_files = sorted(
            p.relative_to(ROOT).as_posix()
            for p in ROOT.rglob("*")
            if p.is_file()
            and p.name != "SHA256SUMS.txt"
            and "__pycache__" not in p.relative_to(ROOT).parts
            and ".lake" not in p.relative_to(ROOT).parts
            and not p.name.endswith((".pyc", ".pyo", ".aux", ".bbl", ".blg", ".log", ".out", ".thm"))
        )
        self.assertEqual(sorted(recorded.keys()), actual_files)
        for rel, expected in recorded.items():
            got = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
            self.assertEqual(got, expected, f"SHA-256 mismatch for {rel}")

    def test_tex_and_bib_consistency(self):
        tex = (ROOT / "simax_backward_error_lanczos.tex").read_text(encoding="utf-8")
        bib = (ROOT / "references.bib").read_text(encoding="utf-8")

        cited = set()
        for m in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
            for key in m.split(","):
                cited.add(key.strip())
        bib_keys = set(re.findall(r"@\w+\{([^,\s]+)\s*,", bib))

        self.assertEqual(cited, bib_keys)
        self.assertEqual(len(cited), 17)

        figs = sorted(set(re.findall(r"\\includegraphics[^{]*\{([^}]+)\}", tex)))
        self.assertEqual(figs, ["ghost_sheet_structure.pdf", "horizon_and_spectra.pdf"])
        for fig in figs:
            self.assertTrue((ROOT / fig).is_file(), f"Missing figure {fig}")

    def test_pdf_and_vector_figures(self):
        try:
            import fitz
        except ImportError:
            self.skipTest("PyMuPDF (fitz) not installed")

        with fitz.open(ROOT / "simax_backward_error_lanczos.pdf") as doc:
            self.assertEqual(doc.page_count, 23)

        for fig in ("horizon_and_spectra.pdf", "ghost_sheet_structure.pdf"):
            with fitz.open(ROOT / fig) as doc:
                self.assertEqual(doc.page_count, 1)
                self.assertEqual(
                    len(doc[0].get_images(full=True)),
                    0,
                    f"{fig} must be pure vector (0 embedded raster images)",
                )

    def test_saved_json_self_consistency(self):
        expected_suites = [
            "suite1_benchmark",
            "suite2_full_54_sweep",
            "suite3_100digit_balanced_operators",
            "suite4_ghost_vs_doublet",
            "suite5_large_sparse_matrix_free",
            "suite6_challenging_and_horizon",
            "suite7_ghost_structure",
            "suite8_block_lanczos",
        ]
        for key in expected_suites:
            self.assertIn(key, self.saved)

        s1 = self.saved["suite1_benchmark"]
        self.assertLess(s1["E_norm2"], s1["Delta0_norm2"])
        self.assertEqual(
            s1["necessary_lower_bounds"]["P_min_certified_rational_lb"],
            "11/10000000",
        )
        self.assertLess(s1["cor33_exact_alpha_coupling"]["norm_N0T_phim"], 1.0)
        bc = s1["ball_certificates"]
        self.assertTrue(bc["outward_rounded_f64_verified"])
        self.assertGreater(bc["norm_N0T_phim_lo"], 0.36)
        self.assertLess(bc["norm_N0T_phim_hi"], 0.38)
        self.assertGreater(bc["norm_N0T_phim_hi"], 0.369270508545406853)
        self.assertGreater(bc["alpha_star_gap20_35_lb"], 8.08e-6)
        self.assertLess(bc["alpha_opt_hi"], 2.019e-5)
        self.assertLess(bc["ratio_alpha_opt_over_alpha_star_ub"], 2.50)
        self.assertEqual(
            sorted(bc["exact_outward_strings"].keys()),
            [
                "alpha_opt_hi",
                "alpha_opt_lo",
                "alpha_star_gap20_35_lb",
                "norm_N0T_phim_hi",
                "norm_N0T_phim_lo",
                "ratio_alpha_opt_over_alpha_star_ub",
            ],
        )
        self.assertIsInstance(
            self.saved["suite5_large_sparse_matrix_free"]["blas_backend"], dict
        )

        s2 = self.saved["suite2_full_54_sweep"]
        self.assertEqual(s2["total_runs"], 54)
        self.assertEqual(len(s2["rows_a1"]), 18)
        self.assertEqual(s2["max_scale_invariance_rel_diff"], 0.0)

        s3 = self.saved["suite3_100digit_balanced_operators"]
        self.assertEqual(sorted(s3.keys()), ["diagonal", "hadamard"])

        s7_simple = [
            c
            for grp in ("benchmark_24", "repeated_s12_k40", "strakos_N16_k128")
            for c in self.saved["suite7_ghost_structure"][grp]["clusters"]
            if c["m_i"] == 1
        ]
        self.assertGreaterEqual(len(s7_simple), 7)
        for c in s7_simple:
            self.assertGreater(c["bright_unif_overlap"], 0.99999)
            self.assertLessEqual(c["sin_w1_cC"], c["sin_w1_cC_bnd"] + 1e-13)

        s8_k15 = self.saved["suite8_block_lanczos"]["repeated_p2_k15"]
        self.assertEqual(s8_k15["alpha_pmin_certified_rational"], "7/10000000")
        self.assertLess(s8_k15["alpha_opt"], s8_k15["norm_Delta0"])
        s8_vw = self.saved["suite8_block_lanczos"]["variable_width_3_2_1_1"]
        self.assertTrue(s8_vw["exact_rational_identities_verified"])
        self.assertEqual(s8_vw["terminal_block_B3_B2_B1"], ["1/500", "1/125", "1/50"])

    def test_live_fast_suites_match_saved_json(self):
        s1 = vbl.run_suite1_benchmark()
        s4 = vbl.run_suite4_ghost_vs_doublet()
        s5 = vbl.run_suite5_large_sparse()
        s6 = vbl.run_suite6_challenging_and_horizon()
        s7 = vbl.run_suite7_ghost_structure(s1, s6)
        s8 = vbl.run_suite8_block_lanczos()

        self.assertAlmostEqual(
            s1["E_norm2"], self.saved["suite1_benchmark"]["E_norm2"], places=12
        )
        self.assertEqual(
            s1["necessary_lower_bounds"]["P_min_certified_rational_lb"],
            self.saved["suite1_benchmark"]["necessary_lower_bounds"]["P_min_certified_rational_lb"],
        )
        self.assertAlmostEqual(
            s4["alpha_b"], self.saved["suite4_ghost_vs_doublet"]["alpha_b"], places=12
        )
        self.assertAlmostEqual(
            s5["alpha_opt"], self.saved["suite5_large_sparse_matrix_free"]["alpha_opt"], places=12
        )
        self.assertTrue(s5["live_run_identities_verified"])
        self.assertTrue(s8["variable_width_3_2_1_1"]["exact_rational_identities_verified"])

        # Verify 3D fixed-start, fixed-observation tighter-lift example in Section 8
        A3 = np.array([[0.0, 1.0, 1.0], [1.0, 0.0, 0.0], [1.0, 0.0, 0.0]])
        A0_3 = np.kron(np.eye(2), A3)
        e1, e2, e3 = np.eye(3)
        phi1 = np.concatenate([e1, np.zeros(3)])
        w = (e2 + e3) / np.sqrt(2.0)
        phi2 = np.concatenate([0.5 * (e2 + w), 0.5 * (e2 - w)])
        self.assertAlmostEqual(float(np.linalg.norm(phi2)), 1.0, places=15)
        self.assertAlmostEqual(float(phi1 @ phi2), 0.0, places=15)
        self.assertAlmostEqual(float(np.linalg.norm((phi2[:3] + phi2[3:]) - e2)), 0.0, places=15)
        d3 = phi2 - A0_3 @ phi1
        Delta3 = np.outer(d3, phi1) + np.outer(phi1, d3)
        self.assertAlmostEqual(float(np.linalg.norm((A0_3 + Delta3) @ phi1 - phi2)), 0.0, places=15)
        self.assertAlmostEqual(float(np.linalg.norm(Delta3, 2)), np.sqrt(2.0 - np.sqrt(2.0)), places=15)
        self.assertAlmostEqual(
            s6["strakos_N24_k48"]["alpha_opt"],
            self.saved["suite6_challenging_and_horizon"]["strakos_N24_k48"]["alpha_opt"],
            places=12,
        )
        self.assertEqual(
            len(s7["benchmark_24"]["clusters"]),
            len(self.saved["suite7_ghost_structure"]["benchmark_24"]["clusters"]),
        )
        for live_c, saved_c in zip(
            s7["benchmark_24"]["clusters"],
            self.saved["suite7_ghost_structure"]["benchmark_24"]["clusters"],
        ):
            self.assertAlmostEqual(live_c["eps_C_bnd"], saved_c["eps_C_bnd"], places=12)
            self.assertAlmostEqual(live_c["sum_norm_sq"], saved_c["sum_norm_sq"], places=12)
        self.assertAlmostEqual(
            s8["repeated_p2_k22"]["alpha_opt"],
            self.saved["suite8_block_lanczos"]["repeated_p2_k22"]["alpha_opt"],
            places=12,
        )

    def test_replot_figures_to_temp_dir(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            vbl.plot_figure3_horizon_and_spectra(
                self.saved["suite6_challenging_and_horizon"], tmp_dir
            )
            vbl.plot_figure4_ghost_sheets(
                self.saved["suite7_ghost_structure"], tmp_dir
            )
            for fig in ("horizon_and_spectra.pdf", "ghost_sheet_structure.pdf"):
                out = tmp_dir / fig
                self.assertTrue(out.is_file())
                self.assertGreater(out.stat().st_size, 10_000)
                try:
                    import fitz
                    with fitz.open(out) as doc:
                        self.assertEqual(doc.page_count, 1)
                        self.assertEqual(len(doc[0].get_images(full=True)), 0)
                except ImportError:
                    pass


if __name__ == "__main__":
    unittest.main()
