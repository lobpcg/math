# Lean 4 Formal Certificate Suite for *Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers*

This directory contains a self-contained, zero-`sorry`, zero-custom-axiom **Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`)** formalization of the analytical theorems, lemmas, remarks, exact sharpness witnesses, and hypothesis-necessity controls in:

> M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr, *Sharp Majorization-Type Cluster Robust Bounds for Block Filters and Eigensolvers*, SIAM Journal on Matrix Analysis and Applications (SIMAX), Vol. 44, No. 4, pp. 1852–1878, 2023, https://epubs.siam.org/doi/10.1137/23M1551729 (`doi:10.1137/23M1551729`; preprint [arXiv:2201.04517](https://arxiv.org/abs/2201.04517)).

Every module compiles with **0 errors and 0 warnings**, and the automated transitive kernel axiom audit (`checks/Audit.lean`) certifies all **553 declarations across 6 library modules (464 theorem declarations, including auxiliary lemmas; all 43 named headline declarations present and verified)** using only Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external dependencies beyond stock Mathlib `v4.36.0`.

## Quick Verification

Prerequisites: [Elan](https://github.com/leanprover/elan) (which automatically installs the pinned toolchain `leanprover/lean4:v4.36.0` specified in `lean-toolchain`).

### Linux / macOS

```bash
lake exe cache get
lake build
lake env lean checks/Audit.lean
lake env lean checks/Negative.lean
```

Or run `bash verify.sh`.

### Windows PowerShell

```powershell
lake exe cache get
lake build
lake env lean checks/Audit.lean
lake env lean checks/Negative.lean
```

Or run `.\verify.ps1`.

Expected audit output:

```text
AUDIT PASS. 553 declarations in 6 modules; 464 theorem declarations (including auxiliary lemmas); all 43 headline theorems verified. Transitive axioms: [propext, Classical.choice, Quot.sound].
```

## Module Map and Paper Correspondence

Section, theorem, lemma, remark, and equation numbering follows M. Zhou, M. E. Argentati, A. V. Knyazev, and K. Neymeyr, *SIAM J. Matrix Anal. Appl.* 44(4), 1852–1878, 2023 (`doi:10.1137/23M1551729`; `arXiv:2201.04517`):

| Paper Result | Paper Location | Lean Module | Main Formal Declarations |
|---|---|---|---|
| Weak/strong/log majorization ($\prec_w$, $\prec_s$), Ky Fan subset-sum/product bounds, Abel summation, Karamata/Tomić–Weyl convex-increasing transfer, Weyl multiplicative-to-additive transfer (handling zeros), and $\alpha \mapsto \alpha/(1-\alpha)$ transfer | §2, §3.2 | `MajorizationBounds/Majorization.lean` | `weakMajorizes_comp_of_convex_monotone`, `weakMajorizes_of_weakLogMajorizes`, `weakMajorizes_pow_of_weakLogMajorizes`, `weakMajorizes_div_one_sub` |
| Complex Hermitian Courant–Fischer, Cauchy interlacing, Weyl PSD monotonicity, unitary invariance, singular values, Flag Intersection Lemma, Gel'fand–Naimark / Horn multiplicative singular-value bounds, and **Lemma 2.2** (product and quotient singular-value majorization) | §2 (`Lemma 2.2`) | `MajorizationBounds/SingularValues.lean` | `exists_subspace_flag_inter`, `prod_singVal_mul_le`, `prod_singVal_mul_le_right`, `prod_singVal_mul_mul_le`, `lemma_2_2_product`, `lemma_2_2_quotient` |
| Full-column-rank pseudoinverse, principal cosines/tangents, subspace-enlargement monotonicity, and **Lemma 2.1** ($\tan\Theta(\mathcal{X},\mathcal{Y}) = \Sigma((X_\perp^* Y)(X^* Y)^\dagger)$ and $\tan\angle(\mathcal{X},\mathcal{Y}) = \lVert (X_\perp^* Y)(X^* Y)^\dagger \rVert_2$) | §2 (`Lemma 2.1`) | `MajorizationBounds/PrincipalAngles.lean` | `lemma_2_1_tangent_singular_values`, `lemma_2_1_opNorm` |
| **Lemma 3.1**: Biorthogonal representation $X^* Y = I_p$ when $\angle(\mathcal{X},\mathcal{Y}) < \pi/2$ | §3.1 (`Lemma 3.1`) | `MajorizationBounds/AbstractBlockIteration.lean` | `lemma_3_1_biorthogonal` |
| **Lemmas 3.2, 3.3, 3.4**: Single-vector tangent bound eq. (3.2), auxiliary-subspace angle bound eq. (3.4), and single Ritz-value quotient bound eq. (3.5) | §3.1 (`Lemmas 3.2–3.4`), eqs. (3.2), (3.4), (3.5) | `MajorizationBounds/AbstractBlockIteration.lean` | `lemma_3_2_single_angle`, `lemma_3_3_aux_subspace`, `lemma_3_4_single_ritz` |
| **Theorem 3.5 & Remark 3.1**: Multi-angle majorization for normal filters eq. (3.7), auxiliary-subspace elimination eq. (3.9), and abstract $F$-invariant subspace generalization eq. (3.8) | §3.1 (`Theorem 3.5`, `Remark 3.1`), eqs. (3.7)–(3.9) | `MajorizationBounds/AbstractBlockIteration.lean` | `theorem_3_5_multi_angle_majorization`, `theorem_3_5_elim_aux`, `remark_3_1_abstract_invariant` |
| **Lemmas 3.6–3.7, Theorem 3.8 & Remark 3.2**: Squared tangent majorization eq. (3.10), Ritz-to-tangent majorization eq. (3.11), cluster-robust Ritz-value majorization (`Theorem 3.8`), abstract Hermitian subspace generalization eq. (3.12), and interior-eigenvalue sine-to-tangent reduction eq. (3.13) | §3.2 (`Lemmas 3.6–3.7`, `Theorem 3.8`, `Remark 3.2`), eqs. (3.10)–(3.13) | `MajorizationBounds/AbstractBlockIteration.lean` | `lemma_3_6_squared_majorization`, `lemma_3_7_ritz_tangent_majorization`, `theorem_3_8_ritz_majorization`, `remark_3_2_abstract_ritz`, `remark_3_2_interior_sine_to_tangent` |
| **Lemma 4.1**: Gap-ratio identity $(1+\xi)/(1-\xi) = 1 + 2\gamma$ and simultaneous Chebyshev polynomial optimality over degree $k-1$ real polynomials | §4.1 (`Lemma 4.1`), eqs. (4.1)–(4.3) | `MajorizationBounds/ChebyshevLanczos.lean` | `lemma_4_1_xi_gamma_identity`, `lemma_4_1_chebyshev_optimality` |
| **Theorem 4.2 & Li–Zhang Dominance**: Concrete block Krylov polynomial containment, tuplewise Chebyshev angle majorization eq. (4.4), Ritz-value majorization eq. (4.5), and formal dominance over the scalar-factor Li–Zhang bounds eqs. (4.6)–(4.7) | §4.1 (`Theorem 4.2`), eqs. (4.4)–(4.7) | `MajorizationBounds/ChebyshevLanczos.lean` | `krylov_contains_poly_eval`, `theorem_4_2_block_lanczos_angles`, `theorem_4_2_block_lanczos_ritz`, `theorem_4_2_dominates_li_zhang_angles`, `theorem_4_2_dominates_li_zhang_ritz` |
| **Subsection 4.2 (Shift-and-Invert)**: Positive definiteness of $M = L_\beta S^{-1} L_\beta$, generalized-to-standard eigenpair equivalence for $(L, S) \leftrightarrow A = M^{-1/2}\tilde{L}M^{-1/2}$, and block Krylov power transformation $M^{-1/2} A^j = (M^{-1}\tilde{L})^j M^{-1/2}$ | §4.2 | `MajorizationBounds/ChebyshevLanczos.lean` | `shift_and_invert_posDef`, `shift_and_invert_eigenpair_equiv`, `shift_and_invert_krylov_pow` |
| **Sharpness Witnesses & Hypothesis-Necessity Controls**: Constructive $2p \times 2p$ exact-equality witnesses for Theorems 3.5 & 3.8 (certifying the "Sharp" property), exact rational strict improvement over Li–Zhang ($8/15 < 2/3$ and $34/225 < 2/9$), and 6 boundary/qualification controls | Title, §2–§4 | `MajorizationBounds/SharpnessAndControls.lean` | `sharpness_witness_theorem_3_5`, `sharpness_witness_theorem_3_8`, `strict_improvement_over_li_zhang`, `control_weak_majorizes_not_componentwise`, `control_weak_majorizes_not_strong`, `control_reversed_order_breaks_majorization`, `control_orthogonal_subspaces_singular`, `control_zero_filter_rank_drop`, `control_zero_gap_cheb_no_decay` |
| **Verification scripts**: Transitive kernel axiom audit (553 declarations, 43 named headline declarations) and 9 concrete sharpness/qualification controls | All sections | `checks/Audit.lean`, `checks/Negative.lean` | Transitive axiom whitelist & concrete witness/control checks |

## Scope Notes and Formalization Boundaries

Every declaration in `MajorizationBounds.*` compiles without proof placeholders, has zero external dependencies beyond stock Mathlib `v4.36.0`, and depends solely on Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`). The audit script `checks/Audit.lean` verifies declaration presence and transitive axiom purity across all 553 declarations and 43 required headline names; it does not mechanically compare Lean types against paper prose.

- **Exact finite-dimensional complex linear algebra:** All matrix operators act on finite-dimensional complex inner-product spaces $\mathbb{C}^n$ (`Matrix (Fin n) (Fin n) ℂ`), matching the paper's normal (`NormalFilter`) and Hermitian (`HermitianFilter`) settings in Sections 2–4.
- **Theorem 4.2 containment interface:** `krylov_contains_poly_eval` formally proves that for any real polynomial $P$ of degree $\le k - 1$, every column of $P(A) Y$ lies in `blockKrylovSubspace A Y k`; `theorem_4_2_block_lanczos_angles` and `theorem_4_2_block_lanczos_ritz` take the resulting basis factorization $P(A) Y = K C$ for an orthonormal basis $K \in \mathbb{C}^{n \times m}$ of any subspace $\mathcal{K} \supseteq \mathcal{R}(P(A) Y)$ (hence applying directly to block Chebyshev, block Lanczos, and any subspace containing the block Krylov subspace).
- **Numerical examples (Section 5):** The floating-point MATLAB/Octave experiments (`../example1.m`, `../example2.m`, `../thm3_5.m`, `../thm3_8.m`) and the companion Python verification and unit test suite (`../verify_majorization_bounds.py`, `../test_majorization_bounds.py`) are verified independently from the parent directory (`..`).
