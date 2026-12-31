"""Exact and numerical regressions. Run with python -m unittest discover -v."""
import hashlib
import math
import pathlib
import tempfile
import unittest
from collections import defaultdict
from fractions import Fraction

import verify_examples as examples

import numpy as np
import scipy.linalg as la
import run_experiments as driver


class SpectralBoundsTest(unittest.TestCase):
    def test_one_angle_characteristic_polynomial(self):
        examples.one_angle_witness()

    def test_all_caps_and_three_level_resolvent(self):
        examples.strict_comparison()

    def test_two_sided_galerkin_constants(self):
        examples.galerkin_constants()

    def test_primary_load_and_published_comparisons(self):
        examples.discussion_comparisons()

    def test_normalized_sharp_coefficient_and_strict_bracket(self):
        examples.sharp_normalized_coefficient()

    def test_uniformity_concerns_the_certificate(self):
        # A=diag(1,2), B=(0,delta). The characteristic polynomial is
        # (s-1)(s^2-2s-delta^2). One quadratic root is negative, the other exceeds 2.
        for delta in (Fraction(1), Fraction(1, 10), Fraction(1, 10**8)):
            matrix = [[1, 0, 0], [0, 2, delta], [0, delta, 0]]
            for s in map(Fraction, [-2, 0, 1, 3]):
                shifted = [[s * (i == j) - matrix[i][j] for j in range(3)] for i in range(3)]
                self.assertEqual(examples.determinant(shifted), (s - 1) * (s*s - 2*s - delta*delta))
            self.assertLess(-delta**2, 0)
            self.assertEqual(matrix[2][1], delta)

    def test_zero_angular_data_have_no_positive_uniform_bound(self):
        # For diag(0,1), b=1, k>0 the least positive root of the sharp witness
        # is smaller than any prescribed trial s in (0,1) when k=s/2.
        for s in (Fraction(1, 2), Fraction(1, 100), Fraction(1, 10**8)):
            k = s / 2
            self.assertGreater(examples.cubic(0, 1, k*k), 0)
            self.assertLess(examples.cubic(s, 1, k*k), 0)

    def test_opening_two_by_two_uniform_gap(self):
        # A_eps = diag(eps, 1), B = (1,-1)/sqrt(2): det(sI - K) = s^3 - (1+eps)s^2 - (1-eps)s + (1+eps)/2.
        # At s = 2/5, value is 1/250 + (37/50)*eps > 0 for every 0 <= eps < 1.
        s = Fraction(2, 5)
        for eps in (Fraction(0), Fraction(1, 1000), Fraction(1, 10), Fraction(1, 2)):
            val = s**3 - (1 + eps) * s**2 - (1 - eps) * s + (1 + eps) / 2
            self.assertEqual(val, Fraction(1, 250) + Fraction(37, 50) * eps)
            self.assertGreater(val, 0)

    def test_rescaled_pseudoinverse_strict_separation(self):
        # A = diag(0, 1, 4), v = (1,1,1)^T/sqrt(3), B = 2*sqrt(3) P_{v^perp} (b^2 = 12).
        # Classical d_- = 24 / (sqrt(16 + 48) + 4) = 2 exactly.
        # At s = 4/3, p_{u,(1+u)/3}(4/3) = (20/9)u - 260/27 <= -20/27 < 0 for u in [1, 4],
        # while F_4(4/3) = 20817/20930 < 1, certifying ||K^+|| < 3/4.
        b2 = Fraction(12)
        s = Fraction(4, 3)
        for u in (Fraction(1), Fraction(2), Fraction(3), Fraction(4)):
            alpha_u = (1 + u) / 3
            p_val = s**3 - u * s**2 - b2 * s + b2 * alpha_u
            self.assertEqual(p_val, Fraction(20, 9) * u - Fraction(260, 27))
            self.assertLessEqual(p_val, Fraction(-20, 27))
        f4 = Fraction(1, 3) * (b2 / (b2 - s**2) + b2 / (b2 + s - s**2) + b2 / (b2 + 4 * s - s**2))
        self.assertEqual(f4, Fraction(20817, 20930))
        self.assertLess(f4, 1)

    def test_negative_threshold_witness_determinant(self):
        # 3x3 witness A = diag(t, M), B = b (nu, sqrt(1-nu^2)):
        # det(-sI - K) = -(t+s)(M+s) [s - b^2(nu^2/(t+s) + (1-nu^2)/(M+s))].
        for t, M, b2, nu2, s in (
            (Fraction(1), Fraction(100), Fraction(1), Fraction(1, 4), Fraction(1, 5)),
            (Fraction(0), Fraction(1000), Fraction(4), Fraction(1, 2), Fraction(1)),
        ):
            lhs = -(t + s) * (M + s) * s + b2 * nu2 * (M + s) + b2 * (1 - nu2) * (t + s)
            rhs = -(t + s) * (M + s) * (s - b2 * (nu2 / (t + s) + (1 - nu2) / (M + s)))
            self.assertEqual(lhs, rhs)

    def test_darcy_stiff_witness_exact(self):
        # Exact 1D RT0 mass-stencil verification for the 4x4 stiff-inclusion witness
        # p = (1, 5, 5, 1) with interior flux weights w_1d = (+6/h, 0, -6/h):
        # M_1d w_1d = (h^2/6) * [w_left + 4 w_mid + w_right] equals B_1d^T p = h * (p_{i+1} - p_i).
        h = Fraction(1, 12)
        p = [Fraction(0), Fraction(1), Fraction(5), Fraction(5), Fraction(1), Fraction(0)]
        # Five edges crossing the 4 stiff cells: boundary left (0), 3 interior (1,2,3), boundary right (4)
        w = [Fraction(0), Fraction(6) / h, Fraction(0), Fraction(-6) / h, Fraction(0)]
        for e in range(5):
            mw = (h * h / 6) * (
                (w[e - 1] if e > 0 else 0) + 4 * w[e] + (w[e + 1] if e < 4 else 0)
            )
            btu = h * (p[e + 1] - p[e])
            self.assertEqual(mw, btu)
        # Exterior edges receive zero coupling since w vanishes on both boundary edges e=0 and e=4.
        self.assertEqual(w[0], 0)
        self.assertEqual(w[4], 0)

    def test_uniform_profile_example(self):
        # Uniform profile gamma(u) = 1 - u/Lambda on (0, Lambda], unit case Lambda = b = 1:
        # 1. Exact cap-cubic identity at r = sqrt(2) - 1 (via (r + 1)^2 = 2, so r^2 = 3 - 2*sqrt(2)):
        #    for alpha_t = t - t^2/2, p_{t,alpha_t}(r) = -(t - 2*r)^2/2 <= 0 for all t.
        #    Verify symbolically over Q[r]/(r^2 + 2r - 1): r^2 = 1 - 2r, r^3 = 5r - 2.
        for t in (Fraction(0), Fraction(1, 2), Fraction(4, 5), Fraction(1)):
            # Write p(r) = a + b*r and -(t - 2r)^2/2 = c + d*r using r^2 = 1 - 2r, r^3 = 5r - 2:
            lhs_const = -2 - t * 1 + (t - t * t / 2)
            lhs_r = 5 - t * (-2) - 1
            # -(t^2 - 4tr + 4r^2)/2 = -t^2/2 + 2tr - 2(1 - 2r) = (-t^2/2 - 2) + (2t + 4)r
            rhs_const = -t * t / 2 - 2
            rhs_r = 2 * t + 4
            self.assertEqual((lhs_const, lhs_r), (rhs_const, rhs_r))
        # 2. Exact rational Taylor bracket 0.4616 < ell < 0.4617 for F_mu(s) = (1/s) log(1 + s/(1-s^2)):
        s1 = Fraction(4616, 10000)
        s2 = Fraction(4617, 10000)
        exp_lb = sum(s1**k / Fraction(1 if k == 0 else __import__("math").factorial(k)) for k in range(6))
        exp_ub = (
            sum(s2**k / Fraction(1 if k == 0 else __import__("math").factorial(k)) for k in range(7))
            + s2**7 * Fraction(8, 35280)
        )
        self.assertLess(1 + s1 / (1 - s1 * s1), exp_lb)
        self.assertLess(exp_ub, 1 + s2 / (1 - s2 * s2))
        self.assertGreater((1 + s1) ** 2, 2)

    def test_rst_equality_at_z_zero(self):
        # Appendix A equality case: A = diag(1/4, 1, 1, 1), B = [e_3^T; e_2^T], b = 1, m = 1/4, t = 1.
        # On ker(B) = span{e_1, e_4}, e_1 lies in the 1/4-eigenspace so c_1 = kappa_1 = 0,
        # while the full positive projection on ker(B) has kappa = 1.
        # Both the RST bound (m + 0) and the two-threshold bound r(m, m) equal 1/4 identically.
        m = Fraction(1, 4)
        # Characteristic polynomial p_{m,m}(s) = s^3 - m*s^2 - s + m = (s - m)(s^2 - 1).
        self.assertEqual(examples.cubic(m, m, m), 0)
        for s in (Fraction(0), Fraction(1, 8), Fraction(1, 5)):
            self.assertGreater(examples.cubic(s, m, m), 0)
        # Check exact equality at z = 5/12 sharpness point: linear 4/5 bound and two-level F_1(1/2) both yield 1/2.
        z_sharp = Fraction(5, 12)
        self.assertEqual(Fraction(1, 4) + Fraction(3, 5) * z_sharp, Fraction(1, 2))
        s = Fraction(1, 2)
        d = 1 - s * s
        f1_sharp = (1 - z_sharp) / (d + s * m) + z_sharp / (d + s * 1)
        self.assertEqual(f1_sharp, Fraction(1))

    def test_darcy_full_grid_stiff_witness_and_constants(self):
        # Exact full-grid integer verification of the (1, 5, 5, 1) stiff-inclusion pressure witness
        # on both N = 12 and N = 16 meshes, confirming M_sigma w = B^T u, zero exterior flux,
        # and the exact decay constants C_12 = 1404/5 and C_16 = 1277952/2623.
        expected = {
            12: (4992, Fraction(2560), Fraction(1404, 5)),
            16: (4992, Fraction(2623), Fraction(1277952, 2623)),
        }
        for n, (exp_wm, exp_usq, exp_c) in expected.items():
            band = [i for i in range(n) if 5 * n <= 4 * (2 * i + 1) <= 7 * n]
            self.assertEqual(len(band), 4)
            p = dict(zip(band, (1, 5, 5, 1)))
            P = lambda i, j: p.get(i, 0) * p.get(j, 0)
            U = [P(i, j) for i in range(n) for j in range(n)]
            mass = defaultdict(int)
            weight = defaultdict(int)
            jump = {}
            v = {}
            for a in (0, 1):
                for i in range(n - 1):
                    for j in range(n):
                        key = (a, i, j)
                        v[key] = dict(zip(band[:-1], (1, 0, -1))).get(i, 0) * p.get(j, 0)
                        jump[key] = P(i + 1, j) - P(i, j)
            for a in (0, 1):
                for i in range(n):
                    for j in range(n):
                        left, right = (a, i - 1, j), (a, i, j)
                        for e, f in ((left, right), (right, left)):
                            if e in v:
                                mv = 2 * v[e] + v.get(f, 0)
                                mass[e] += mv
                                weight[e] += mv * int(i in band and j in band)
            self.assertEqual(mass, jump)
            self.assertEqual(weight, jump)
            wm = 6 * sum(v[k] * mass[k] for k in v)
            usq = sum(z * z for z in U) - Fraction(sum(U) ** 2, n * n)
            c_n = Fraction(n * n * wm, usq)
            self.assertEqual(wm, exp_wm)
            self.assertEqual(usq, exp_usq)
            self.assertEqual(c_n, exp_c)

    def test_combined_caps_exact_three_level_recovery(self):
        # On A = diag(0, 1, 4), v = (1,1,1)^T/sqrt(3), cap coercivities at t1=1, t2=4 are a1=2/3, a2=5/3.
        # Slopes q1 = 2/3, q2 = 1/3 give sum q_j (phi_s(t_j) - phi_s(t_{j-1})) = (b^2/s) - ((b^2-s^2)/s)*F_4(s).
        for b2, s in ((Fraction(1), Fraction(6824, 10000)), (Fraction(12), Fraction(4, 3))):
            d = b2 - s * s
            phi = lambda t: b2 * t / (d + s * t)
            q1, q2 = Fraction(2, 3), Fraction(1, 3)
            comb = q1 * (phi(Fraction(1)) - phi(Fraction(0))) + q2 * (phi(Fraction(4)) - phi(Fraction(1)))
            f4 = Fraction(1, 3) * (b2 / d + b2 / (d + s) + b2 / (d + 4 * s))
            self.assertEqual(comb - s, (d / s) * (1 - f4))
            self.assertGreater(comb, s)

    def test_sec43_hm_direct_universal_and_noncap_comparison(self):
        # Section 4.3 direct rational verification of universal Herzog-Mach separation
        # and explicit rational non-cap comparison matrix C = diag(0, [[1/2, 3/4], [3/4, 11/4]]).
        def g_hm(b2, t, c, s):
            return t * t * s * s + 2 * (s**3) * (c - s) + (s * s - b2) * (c - s) ** 2

        # At b = 1, s0 = 3/5: replacing t by c yields concave quadratic > 0 on (0, 16/15].
        for c in (Fraction(3, 5) + Fraction(1, 100), Fraction(1), Fraction(4, 3), Fraction(5, 3)):
            x = c - Fraction(3, 5)
            quad = Fraction(-7, 25) * x * x + Fraction(108, 125) * x + Fraction(81, 625)
            self.assertEqual(g_hm(Fraction(1), c, c, Fraction(3, 5)), quad)
            self.assertGreater(quad, 0)
        # At b^2 = 12, s0 = 4/3: concave quadratic > 0 on (0, 1/3].
        for c in (Fraction(4, 3) + Fraction(1, 100), Fraction(3, 2), Fraction(5, 3)):
            x = c - Fraction(4, 3)
            quad = Fraction(-76, 9) * x * x + Fraction(256, 27) * x + Fraction(256, 81)
            self.assertEqual(g_hm(Fraction(12), c, c, Fraction(4, 3)), quad)
            self.assertGreater(quad, 0)

        # Non-cap matrix C = diag(0, C0) with C0 = [[1/2, 3/4], [3/4, 11/4]]:
        # 2x2 determinants of C0, diag(1,4)-C0, and 3I-C0 are 13/16, 1/16, 1/16 > 0.
        self.assertEqual(Fraction(1, 2) * Fraction(11, 4) - Fraction(3, 4) ** 2, Fraction(13, 16))
        self.assertEqual(Fraction(1, 2) * Fraction(5, 4) - Fraction(3, 4) ** 2, Fraction(1, 16))
        self.assertEqual(Fraction(5, 2) * Fraction(1, 4) - Fraction(3, 4) ** 2, Fraction(1, 16))
        # (C v, v) = (1/2 + 2*(3/4) + 11/4) / 3 = 19/12 > 4/3 = alpha_3.
        c_val = (Fraction(1, 2) + 2 * Fraction(3, 4) + Fraction(11, 4)) / 3
        self.assertEqual(c_val, Fraction(19, 12))
        self.assertGreater(c_val, Fraction(4, 3))
        # Lemma 3.1 cubic evaluations beat 3/5 (at b=1) and 4/3 (at b^2=12).
        s1 = Fraction(3, 5)
        self.assertEqual(s1**3 - 3 * s1**2 - s1 + c_val, Fraction(179, 1500))
        s2 = Fraction(4, 3)
        self.assertEqual(s2**3 - 3 * s2**2 - 12 * s2 + 12 * c_val, Fraction(1, 27))


class NumericalDriverRegressionTest(unittest.TestCase):
    def test_benchmark_L_all_regimes(self):
        P = np.diag([0.0, 1.0])
        b = 1.0
        for lam, expected in ((0.5, 0.5), (1.0, 1.0), (2.0, 2.0)):
            A = lam * np.eye(2)
            L_val = driver.benchmark_L(A, P, b)
            self.assertAlmostEqual(L_val, expected, places=10)
            # Check strict sign change across the computed root.
            eps = 1e-4
            h_lo = float(la.eigvalsh(A + (b * b / (L_val - eps)) * P - (L_val - eps) * np.eye(2))[0])
            h_hi = float(la.eigvalsh(A + (b * b / (L_val + eps)) * P - (L_val + eps) * np.eye(2))[0])
            self.assertGreater(h_lo, 0.0)
            self.assertLess(h_hi, 0.0)

    def test_small_positive_roots(self):
        for c in (1e-15, 1e-16):
            r = driver.cubic_root(1.0, c, 1.0)
            self.assertGreater(r, 0.0)
            self.assertAlmostEqual(r / c, 1.0, places=12)
            ell = driver.multi_threshold_root([1.0], [math.sqrt(c)], 1.0)
            self.assertAlmostEqual(ell / r, 1.0, places=12)

    def test_projection_and_scalar_edge_cases(self):
        # Rectangular map with structural nullspace: row [1, 0] has infimum 0 over unit inputs.
        V_sub = np.array([[1.0], [0.0]])
        V_in = np.eye(2)
        self.assertEqual(driver.projection_infimum(V_sub, V_in), 0.0)
        # Empty target subspace returns 0.0 cleanly.
        self.assertEqual(driver.projection_infimum(np.zeros((2, 0)), V_in), 0.0)
        # Repeated or non-increasing thresholds raise ValueError.
        with self.assertRaises(ValueError):
            driver.multi_threshold_root([1.0, 1.0], [0.8, 0.5], 1.0)
        with self.assertRaises(ValueError):
            driver.multi_threshold_root([1.0, 2.0], [0.5, 0.8], 1.0)
        # Tiny dual negative root (b = 1e-9): positive and matches analytic leading term 6.25e-19.
        tiny = driver.neg_threshold_root(1.0, 2.0, 0.5, 1e-9)
        self.assertGreater(tiny, 0.0)
        self.assertAlmostEqual(tiny / 6.25e-19, 1.0, places=5)
        # Boundary / no-interior-root cases for dual negative threshold.
        self.assertAlmostEqual(driver.neg_threshold_root(1.0, 100.0, 0.0, 2.0), driver.neg_classical(100.0, 2.0), places=12)
        self.assertAlmostEqual(driver.neg_threshold_root(1.0, 100.0, 1.0, 2.0), driver.neg_classical(1.0, 2.0), places=12)
        self.assertAlmostEqual(driver.neg_threshold_root(5.0, 5.0, 1.0, 2.0), driver.neg_classical(5.0, 2.0), places=12)
        self.assertAlmostEqual(driver.neg_threshold_root(0.0, 10.0, 1.0, 2.0), 2.0, places=12)
        # Near-b positive threshold root.
        near_b = driver.multi_threshold_root([2.0], [math.nextafter(1.0, 0.0)], 1.0)
        self.assertGreater(near_b, 0.999999)
        self.assertLessEqual(near_b, 1.0)

    def test_darcy_cap_grid_avoids_near_duplicate_anchors(self):
        for n in (8, 12, 16):
            for J, count in ((1.0, 53), (1.5, 54), (2.0, 55)):
                with self.subTest(n=n, J=J):
                    q = driver.analyze_darcy(n, 0.0, J)
                    self.assertEqual(q["n_cap_grid"], count)
                    self.assertLessEqual(q["r_cap"], q["r_comb"] + 1e-10)
                    self.assertLessEqual(q["r_comb"], q["L"] + 1e-10)

    def test_darcy_nullities_ordering_and_combined_caps(self):
        # Section 4.3 combined-cap recovery.
        r_comb_43 = driver.combined_cap_root([1.0, 4.0], [2.0 / 3.0, 5.0 / 3.0], 1.0)
        self.assertAlmostEqual(r_comb_43, 0.6824510968, places=8)

        # Darcy nullities and strict positive ordering for N = 8, 12, 16 at J = 1e4.
        expected_ref = {
            8: (1, 2, 0.339760, 0.362329, 0.365559, 0.365624, 0.370781),
            12: (4, 5, 0.325055, 0.352753, 0.355792, 0.355944, 0.361654),
            16: (9, 10, 0.299443, 0.342720, 0.344662, 0.344811, 0.350599),
        }
        for N, (ds, dk, ell2_e, rcap_e, rcomb_e, L_e, lp_e) in expected_ref.items():
            q = driver.analyze_darcy(N, 0.0, 1e4)
            self.assertEqual(q["n_cap_grid"], 56)
            self.assertEqual(q["dim_S"], ds)
            self.assertEqual(q["dim_kerK"], dk)
            self.assertLess(q["r_ksz"], q["r_one"])
            self.assertLess(q["r_one"], q["ell2"])
            self.assertLess(q["ell2"], q["r_cap"])
            self.assertLess(q["r_cap"], q["r_comb"])
            self.assertLessEqual(q["r_comb"], q["L"] + 1e-12)
            self.assertLess(q["L"], q["lam_pos"])
            self.assertAlmostEqual(q["ell2"], ell2_e, places=5)
            self.assertAlmostEqual(q["r_cap"], rcap_e, places=5)
            self.assertAlmostEqual(q["r_comb"], rcomb_e, places=5)
            self.assertAlmostEqual(q["L"], L_e, places=5)
            self.assertAlmostEqual(q["lam_pos"], lp_e, places=5)
            if N == 12:
                # High cutoff t=5000 has fewer rows than columns -> exact 0.0 via projection_infimum.
                V_hi = q["VA0"][:, q["lamA0"] >= 5000.0]
                self.assertLess(V_hi.shape[1], q["VN0_H0"].shape[1])
                self.assertEqual(driver.projection_infimum(V_hi, q["VN0_H0"]), 0.0)

        # High-contrast J = 1e6 reduction robustness and negative decay bound.
        q6 = driver.analyze_darcy(12, 0.0, 1e6)
        self.assertEqual(q6["dim_S"], 4)
        self.assertEqual(q6["dim_kerK"], 5)
        self.assertLessEqual(abs(q6["lam_neg"]), (1404.0 / 5.0) / 1e6)

        # Stiff witness numerical eigenvector residual on N = 12, 16.
        for n in (12, 16):
            U = np.zeros((n, n))
            band = [i for i in range(n) if 5 * n <= 4 * (2 * i + 1) <= 7 * n]
            u = np.array([1.0, 5.0, 5.0, 1.0])
            U[np.ix_(band, band)] = np.outer(u, u)
            A, B = driver.build_inclusion_darcy(n, 0.0, 1e4)
            z = B.T @ U.ravel()
            rel = la.norm(A @ z - 1e4 * z) / (1e4 * la.norm(z))
            self.assertLess(rel, 1e-13)

    def test_clean_outdir_leaves_checked_in_figures_unchanged(self):
        root = pathlib.Path(__file__).resolve().parent
        figs = ["fig_mixed_darcy.pdf", "fig_neg_threshold.pdf", "fig_rst_comparison.pdf"]
        before = {
            f: hashlib.sha256((root / f).read_bytes()).hexdigest()
            for f in figs if (root / f).exists()
        }
        with tempfile.TemporaryDirectory() as tmp:
            outdir = pathlib.Path(tmp)
            p1 = driver.make_figure_neg_threshold(outdir)
            summary = driver.make_figure_rst(outdir)
            p2 = outdir / "fig_rst_comparison.pdf"
            self.assertTrue(p1.exists() and p1.stat().st_size > 1000)
            self.assertTrue(p2.exists() and p2.stat().st_size > 1000)
            self.assertAlmostEqual(summary["rst_z_half"]["ell"], summary["rst_z_half"]["true"], places=12)
        after = {
            f: hashlib.sha256((root / f).read_bytes()).hexdigest()
            for f in figs if (root / f).exists()
        }
        self.assertEqual(before, after)

    def test_positive_resistance_does_not_create_spurious_null_modes(self):
        with self.assertRaisesRegex(RuntimeError, "Unresolved positive-resistance"):
            driver.analyze_darcy(12, 1e-9, 1e4)
        q = driver.analyze_darcy(12, 0.01, 1e4)
        self.assertEqual((q["dim_S"], q["dim_kerK"]), (0, 1))

    def test_single_atom_cap_separation_and_darcy_monotonicity(self):
        # Single-atom separation witness (Section 4.1 remark): A = diag(1, 2), B = (0, 2).
        A = np.diag([1.0, 2.0])
        B = np.array([[0.0, 2.0]])
        K = np.block([[A, B.T], [B, np.zeros((1, 1))]])
        eigs = la.eigvalsh(K)
        pos_edge = float(np.min(eigs[eigs > 1e-12]))
        self.assertAlmostEqual(pos_edge, 1.0, places=12)
        # Single cap at t_1 = 2 gives alpha_2 = 1, slope q_1 = 1/2 > 0 = kappa_2^2, and r(2, 1) < 1.
        r_single = driver.combined_cap_root([2.0], [1.0], 2.0)
        self.assertLess(r_single, 1.0)
        # Projector at t = 1 gives kappa_1 = 1 and r(1, 1) = 1 = exact positive edge.
        self.assertAlmostEqual(driver.cubic_root(1.0, 1.0, 2.0), 1.0, places=12)

        # Darcy positive-edge monotonicity delta_+(1) <= delta_+(J) and quadratic-form witness.
        q1 = driver.analyze_darcy(12, 0.0, 1.0)
        q4 = driver.analyze_darcy(12, 0.0, 1e4)
        self.assertGreater(q1["lam_pos"], 0.0)
        self.assertLessEqual(q1["lam_pos"], q4["lam_pos"])
        # Quadratic-form test on N=12, J=1e4 with C_12 = 1404/5.
        J = 1e4
        C12 = 1404.0 / 5.0
        t = 2.0 * C12 / (J + math.sqrt(J * J + 4.0 * C12))
        Ah, Bh = driver.build_inclusion_darcy(12, 0.0, J)
        Umat = np.zeros((12, 12))
        band = [i for i in range(12) if 5 * 12 <= 4 * (2 * i + 1) <= 7 * 12]
        u1 = np.array([1.0, 5.0, 5.0, 1.0])
        Umat[np.ix_(band, band)] = np.outer(u1, u1)
        y = Umat.ravel()
        y = y - np.mean(y)
        Kh = np.block([[Ah, Bh.T], [Bh, np.zeros((144, 144))]])
        rhs = np.concatenate([np.zeros(Ah.shape[0]), y])
        sol, *_ = la.lstsq(Kh, rhs)
        x, p = sol[: Ah.shape[0]], sol[Ah.shape[0] :]
        Uvec = np.concatenate([C12 * x, C12 * p - t * y])
        KU = Kh @ Uvec
        self.assertGreater(la.norm(KU), 0.0)
        self.assertLessEqual(float(KU @ KU + t * (KU @ Uvec)), 1e-6 * float(KU @ KU))

    def test_darcy_cap_peak_at_unit_kink_and_ell_j_independence(self):
        # Verify J-independence of ell_{0.99} across Table 3 contrasts on N = 12.
        vals = [driver.analyze_darcy(12, 0.0, J)["ell2"] for J in (1.0, 1e2, 1e4, 1e6)]
        for v in vals:
            self.assertAlmostEqual(v, vals[0], places=6)
        # Compare the value at t = 1.0 with the full sample grid and a numerical search
        # on N = 8, 12, 16 (matching continuous optimization to < 1e-9).
        from scipy.optimize import minimize_scalar
        for N in (8, 12, 16):
            d = driver.analyze_darcy(N, 0.0, 1e4)
            X_proj = d["VA0"].T @ d["VN0_H0"]
            lamA0 = d["lamA0"]
            b = d["b"]

            def r_of_t(t_val: float) -> float:
                ac = float(la.eigvalsh(X_proj.T @ (np.minimum(lamA0, t_val)[:, None] * X_proj))[0])
                return driver.cubic_root(t_val, ac, b)

            r_at_1 = r_of_t(1.0)
            res = minimize_scalar(
                lambda x: -r_of_t(x), bounds=(d["mA"], d["normA"]), method="bounded", options={"xatol": 1e-12}
            )
            self.assertTrue(res.success)
            self.assertAlmostEqual(d["r_cap"], r_at_1, places=12)
            self.assertLess(abs(-res.fun - r_at_1), 1e-9)
            self.assertLess(r_of_t(1.0 - 1e-4), r_at_1)
            self.assertLess(r_of_t(1.0 + 1e-4), r_at_1)



