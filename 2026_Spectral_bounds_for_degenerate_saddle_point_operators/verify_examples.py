"""Exact arithmetic checks for the finite examples in Section 4 and Appendix A."""
from fractions import Fraction as F
from itertools import permutations
from math import prod


def determinant(matrix):
    n = len(matrix)
    total = F(0)
    for order in permutations(range(n)):
        inversions = sum(order[i] > order[j] for i in range(n) for j in range(i + 1, n))
        term = prod(matrix[i][j] for i, j in enumerate(order))
        total += (-1) ** inversions * term
    return total


def cubic(s, cap, coercivity, b=1):
    return s**3 - cap * s**2 - b**2 * s + b**2 * coercivity


def one_angle_witness():
    # kappa=3/5, sqrt(1-kappa^2)=4/5
    m, b, kappa = F(7, 4), F(2), F(3, 5)
    saddle = [[m, 0, b*F(4, 5)], [0, 0, b*kappa], [b*F(4, 5), b*kappa, 0]]
    for s in (F(-2), F(0), F(1, 3), F(5)):
        pencil = [[s * (i == j) - saddle[i][j] for j in range(3)] for i in range(3)]
        assert determinant(pencil) == cubic(s, m, m*kappa**2, b)
    print("One-angle witness: characteristic cubic agrees at four distinct points.")


def three_level_resolvent(s):
    levels = (0, 1, 4)
    diagonals = [1 - s*s + s*level for level in levels]
    weighted = sum(1 / value for value in diagonals) / 3
    schur = [[(diagonals[i] if i == j else 0) - F(1, 3) for j in range(3)] for i in range(3)]
    assert determinant(schur) == prod(diagonals) * (1 - weighted)
    return weighted


def strict_comparison():
    s = F(3, 5)
    # Both expressions are affine in the cap, so two checks characterize the identity.
    for cap in (F(1), F(4)):
        assert cubic(s, cap, (1 + cap)/3) == -F(19, 375) - F(2, 75)*cap
    assert three_level_resolvent(s) == F(8475, 9424) < 1
    lo, hi = F(5661, 10000), F(5662, 10000)
    assert cubic(lo, 4, F(5, 3)) > 0 > cubic(hi, 4, F(5, 3))
    lo, hi = F(6824, 10000), F(6825, 10000)
    assert three_level_resolvent(lo) < 1 < three_level_resolvent(hi)
    print("Best cap is in (0.5661,0.5662); sharp two-angle endpoint is in (0.6824,0.6825).")


def galerkin_constants():
    s = F(2, 5)
    assert cubic(s, 1, F(1, 2)) == F(1, 250)
    assert s * (1 + s) < 1  # hence s < (sqrt(5)-1)/2
    assert 1 / s == F(5, 2)
    print("Galerkin uniform positive and negative gap tests hold at 2/5.")


def discussion_comparisons():
    # Three-level load sensitivity and the one-angle augmentation comparison.
    m, t = F(1), F(4)
    gap_squared, high_gap_squared = F(2, 3), F(1, 3)
    old_coercivity = m * gap_squared
    new_coercivity = old_coercivity + (t - m) * high_gap_squared
    assert 1 / old_coercivity == F(3, 2)
    assert 1 / new_coercivity == F(3, 5)
    assert cubic(F(1, 2), m, old_coercivity) == F(1, 24)

    # RST (4.1) and the explicit lower bound on the same normalized matrix.
    m, t, cosine_squared = F(1, 4), F(1), F(1, 2)
    factor = F(4, 5) * cosine_squared
    old_bound = min(t / 2, (m + factor * t) / (1 + factor))
    new_bound = m + factor * (t - m)
    assert old_bound == F(13, 28) < F(11, 20) == new_bound
    envelope = ((1 - cosine_squared) / (1 + new_bound * (m - new_bound))
                + cosine_squared / (1 + new_bound * (t - new_bound)))
    assert envelope < 1
    print("Section 4 load sensitivities and Appendix A normalized comparison verified.")


def sharp_normalized_coefficient():
    # Determinant of the arrowhead block, using the squared row entries.
    def characteristic(s, z):
        return ((s - F(1, 4)) * (s - 1) * s
                - z * (s - 1) - (1 - z) * (s - F(1, 4)))

    z = F(5, 12)
    edge = F(1, 2)
    best_coefficient = (edge - F(1, 4)) / (z * (1 - F(1, 4)))
    assert best_coefficient == F(4, 5)
    for s in (F(-3, 4), edge, F(3, 2)):
        assert characteristic(s, z) == 0
    lo, hi = F(55061614, 10**8), F(55061615, 10**8)
    assert F(11, 20) < lo < hi < 1
    assert characteristic(lo, F(1, 2)) > 0 > characteristic(hi, F(1, 2))
    print("Sharp coefficient 4/5 and strict rational root bracket verified.")


if __name__ == "__main__":
    one_angle_witness()
    strict_comparison()
    galerkin_constants()
    discussion_comparisons()
    sharp_normalized_coefficient()
