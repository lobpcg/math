"""Regression checks for the historical diagnostic and the data sent to its plot."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import numpy as np

import verify_lanczos_model as benchmark


class BenchmarkFigureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with np.load(Path(benchmark.__file__).with_name("lanczos_recorded_run.npz")) as run:
            cls.lam = run["eigenvalues"]
            cls.raw = run["stored_vectors"]
            cls.alpha = run["alpha"]
            cls.beta = run["beta"]
        cls.Q = cls.raw / np.linalg.norm(cls.raw, axis=0)

    def check_completion(self, U, E):
        delta = benchmark.norm_preserving_correction(U, E)
        norm_E = np.linalg.norm(E, 2)
        self.assertLess(np.linalg.norm(delta @ U + E, 2), 1e-8 * norm_E)
        self.assertAlmostEqual(np.linalg.norm(delta, 2) / norm_E, 1, places=8)
        np.testing.assert_array_equal(delta, delta.T)
        return delta

    def test_signed_historical_recurrence_and_optimal_norm(self):
        _, Tb, _, Uplus, A0, E = benchmark.benchmark_lift(self.lam, self.Q, self.alpha, self.beta)
        U = Uplus[:, :-1]
        delta = self.check_completion(U, E)
        self.assertLess(np.linalg.norm((A0 + delta) @ U - Uplus @ Tb, 2), 2e-13)
        spectrum = np.linalg.eigvalsh(A0 + delta)
        near_20 = spectrum[np.abs(spectrum - 20) < 1e-3]
        self.assertAlmostEqual((near_20.min() - 20) * 1e6, -4.63994, places=4)

    def test_singular_and_zero_defects(self):
        # This column contraction has a singular defect and a non-diagonal G.
        U = np.eye(4)[:, :2]
        V = np.array([[0.6, -0.8], [0.8, 0.6]])
        E = np.vstack([V @ np.diag([0.5, 1]) @ V.T, 0.3 * V[:, 0], np.zeros(2)])
        with np.errstate(divide="raise", invalid="raise"):
            self.check_completion(U, E)
            np.testing.assert_array_equal(benchmark.norm_preserving_correction(U, 0 * E), np.zeros((4, 4)))

    def test_nearly_parallel_and_antiparallel_angles(self):
        angle = 1e-10
        x = np.array([1., 0.])
        y = np.array([np.cos(angle), np.sin(angle)])
        sines = benchmark.pairwise_sines(np.column_stack([x, y, -y, [0., 1.]]))
        np.testing.assert_allclose(sines[0], [0, np.sin(angle), np.sin(angle), 1], rtol=1e-12, atol=0)

    def test_plotted_spectrum_counts_and_residual_classes(self):
        # Changing beta_k leaves T_k, its Ritz shifts and the prefix counts
        # fixed, but puts two in-window Ritz residuals between 0.01 and 0.05.
        T = np.diag(self.alpha) + np.diag(self.beta[:-1], 1) + np.diag(self.beta[:-1], -1)
        theta, Y = np.linalg.eigh(T)
        for scale in (1, 25):
            beta = self.beta.copy()
            beta[-1] *= scale
            zeta = beta[-1] * np.abs(Y[-1])
            with tempfile.TemporaryDirectory() as temp:
                with patch.object(benchmark.plt, "close") as close:
                    benchmark.plot_benchmark_figure(
                        self.lam, self.raw, self.Q, self.alpha, beta, theta, Y, 3.66e-5, Path(temp)
                    )
                fig = close.call_args.args[0]
                self.addCleanup(benchmark.plt.close, fig)
                self.assertEqual({f.suffix for f in Path(temp).iterdir()}, {".pdf", ".svg"})
            cluster_panel, angle_panel = fig.axes[1:3]
            count_curve, = [line for ax in fig.axes for line in ax.lines
                            if line.get_label() == "Extra Ritz values in bands"]
            expected_counts = [0] * 11 + [1] * 5 + [3] + [4] * 7
            np.testing.assert_array_equal(count_curve.get_ydata(), expected_counts)
            if scale == 1:
                # Panel (b) takes its blue diamonds from this exact completion.
                diamonds, = [c for c in cluster_panel.collections if "spec" in c.get_label()]
                self.assertAlmostEqual(diamonds.get_offsets()[:, 0].min(), -4.63994, places=4)
            # There are four nearby Ritz values at 100, three inside the zoom.
            near_100 = np.flatnonzero(np.abs(theta - 100) < 0.01)
            labels = [tick.get_text() for tick in angle_panel.get_xticklabels()]
            self.assertEqual(labels[-4:], ["100*" if zeta[r] > 0.05 else "100" for r in near_100])
            for r in near_100:
                shift = (theta[r] - 100) * 1e6
                if abs(shift) <= 12.2:
                    marker, = [c for c in cluster_panel.collections
                               if c.get_offsets().shape == (1, 2)
                               and np.allclose(c.get_offsets()[0], [shift, 3.15])]
                    expected = "#b5382a" if zeta[r] < 1e-3 else "#d97706"
                    self.assertEqual(benchmark.mcolors.to_hex(marker.get_facecolor()[0]), expected)


if __name__ == "__main__":
    unittest.main()
