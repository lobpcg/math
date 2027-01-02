#!/usr/bin/env python3
"""Unit test suite for:

M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr,
"Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers,"
SIAM Journal on Matrix Analysis and Applications (SIMAX), Vol. 44, No. 4,
pp. 1852-1878, 2023, https://epubs.siam.org/doi/10.1137/23M1551729
(doi:10.1137/23M1551729; preprint arXiv:2201.04517).
"""

from __future__ import annotations

import hashlib
from pathlib import Path
import unittest

import numpy as np

import verify_majorization_bounds as vmb


ROOT = Path(__file__).resolve().parent


class TestMajorizationClusterRobustBounds(unittest.TestCase):
    def setUp(self) -> None:
        self.rng = np.random.default_rng(202304517)

    def test_lemma_2_1_tangent_singular_values(self) -> None:
        res = vmb.verify_lemma_2_1(self.rng, trials=30)
        self.assertLess(res["max_rel_err"], 1e-11)
        self.assertLess(res["max_norm_err"], 1e-11)

    def test_lemma_2_2_product_and_quotient_majorization(self) -> None:
        res = vmb.verify_lemma_2_2(self.rng, trials=30)
        self.assertLessEqual(res["worst_prod_excess"], 1e-10)
        self.assertLessEqual(res["worst_quot_excess"], 1e-10)

    def test_lemma_3_1_biorthogonality(self) -> None:
        res = vmb.verify_lemma_3_1(self.rng, trials=30)
        self.assertLess(res["max_biorth_err"], 1e-11)

    def test_lemmas_3_2_to_3_4_single_angle_and_ritz(self) -> None:
        res = vmb.verify_lemmas_3_2_to_3_4(self.rng, trials=30)
        self.assertLessEqual(res["max_excess_3_2"], 1e-10)
        self.assertLessEqual(res["max_excess_3_3"], 1e-10)
        self.assertLessEqual(res["max_excess_3_4"], 1e-10)

    def test_theorem_3_5_and_remark_3_1(self) -> None:
        res = vmb.verify_theorem_3_5_and_remark_3_1(self.rng, trials=100)
        self.assertLessEqual(res["worst_excess_3_7"], 1e-10)
        self.assertLessEqual(res["worst_excess_3_9"], 1e-10)
        self.assertLessEqual(res["worst_excess_3_8"], 1e-10)

    def test_theorem_3_8_and_remark_3_2(self) -> None:
        res = vmb.verify_theorem_3_8_and_remark_3_2(self.rng, trials=100)
        self.assertLessEqual(res["worst_excess_3_10"], 1e-10)
        self.assertLessEqual(res["worst_excess_3_11"], 1e-10)
        self.assertLessEqual(res["worst_excess_3_8_aux"], 1e-10)
        self.assertLessEqual(res["worst_excess_3_8_elim"], 1e-10)
        self.assertLessEqual(res["worst_excess_3_13"], 1e-10)

    def test_lemma_4_1_chebyshev_optimality(self) -> None:
        res = vmb.verify_lemma_4_1(self.rng)
        self.assertLess(res["max_xi_gamma_err"], 1e-13)
        self.assertGreaterEqual(res["min_competitor_over_cheb_ratio"], 1.0 - 1e-9)

    def test_theorem_4_2_and_examples_1_and_2(self) -> None:
        res = vmb.verify_theorem_4_2_and_examples(self.rng)
        for key in ("example1", "example2"):
            ex = res[key]
            self.assertLessEqual(ex["worst_44_excess"], 1e-10)
            self.assertLessEqual(ex["worst_45_excess"], 1e-10)
            # Strict improvement over Li-Zhang (4.6) and (4.7)
            self.assertLess(ex["final_k_angle_bound_4_4"], ex["final_k_angle_bound_4_6"])
            self.assertLess(ex["final_k_ritz_bound_4_5"], ex["final_k_ritz_bound_4_7"])
            # Actual Lanczos curves stay below our certified bounds
            self.assertLessEqual(
                ex["final_k_angle_lanczos"],
                ex["final_k_angle_bound_4_4"] * (1.0 + 1e-9),
            )
            self.assertLessEqual(
                ex["final_k_ritz_lanczos"],
                ex["final_k_ritz_bound_4_5"] * (1.0 + 1e-9),
            )

    def test_subsection_4_2_shift_and_invert(self) -> None:
        res = vmb.verify_shift_and_invert(self.rng, trials=20)
        self.assertLess(res["max_eig_err"], 1e-10)
        self.assertLess(res["max_krylov_err"], 1e-10)

    def test_sharpness_witnesses_and_exact_controls(self) -> None:
        res = vmb.verify_sharpness_and_controls()
        self.assertLess(res["sharpness_3_5_max_err"], 1e-13)
        self.assertLess(res["sharpness_3_8_max_err"], 1e-13)
        self.assertEqual(res["exact_rational_4_4"], "8/15")
        self.assertEqual(res["exact_rational_4_6"], "2/3")
        self.assertEqual(res["exact_rational_4_5"], "34/225")
        self.assertEqual(res["exact_rational_4_7"], "2/9")

    def test_negative_controls(self) -> None:
        # Control 1: [2, 2] <_w [3, 1] without componentwise <=
        ok, _ = vmb.weak_majorizes(np.array([2.0, 2.0]), np.array([3.0, 1.0]))
        self.assertTrue(ok)
        self.assertGreater(2.0, 1.0)
        # Control 3: Reversed ordering [6, 1] NOT <_w [2, 3]
        ok_rev, _ = vmb.weak_majorizes(np.array([6.0, 1.0]), np.array([2.0, 3.0]))
        self.assertFalse(ok_rev)
        # Control 4: Orthogonal subspaces yield singular X^H Yt
        X = np.array([[1.0], [0.0]])
        Yt = np.array([[0.0], [1.0]])
        self.assertEqual(float(np.linalg.det(X.T @ Yt)), 0.0)
        # Control 5: Vanishing filter value drops rank of F * Y
        F = np.diag([0.0, 1.0])
        self.assertEqual(int(np.linalg.matrix_rank(F @ X)), 0)
        # Control 6: Zero gap yields sigma = 1 for all k >= 1
        for k in (1, 2, 5, 10):
            self.assertAlmostEqual(vmb.cheb_sigma(k, 0.0, 1.0, 1.0), 1.0, delta=1e-14)

    def test_sha256_manifest_integrity(self) -> None:
        manifest = ROOT / "SHA256SUMS.txt"
        self.assertTrue(manifest.exists(), "SHA256SUMS.txt is missing")
        entries = 0
        for line in manifest.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            expected_hash, rel_path = line.split(None, 1)
            rel_path = rel_path.lstrip("*")
            target = ROOT / rel_path
            self.assertTrue(target.exists(), f"Manifest entry missing: {rel_path}")
            digest = hashlib.sha256(target.read_bytes()).hexdigest()
            self.assertEqual(digest, expected_hash, f"SHA-256 mismatch for {rel_path}")
            entries += 1
        self.assertGreaterEqual(entries, 10)


if __name__ == "__main__":
    unittest.main()
