# Lean 4 Formal Certificate Suite for *Repeated Lanczos Eigenvectors as Reflections in Plato's Cave*

This directory contains a complete, self-contained, zero-`sorry`, zero-custom-axiom **Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`)** formalization of every theorem, proposition, lemma, corollary, remark, and appendix result in:

> A. V. Knyazev, *Repeated Lanczos eigenvectors as reflections in Plato's cave*, preprint [arXiv:2612.00429](https://arxiv.org/abs/2612.00429) `[math.NA]` (SIMAX manuscript `../simax_platos_cave_lanczos.tex`).

Every module compiles with **0 errors and 0 warnings**, and the automated transitive kernel axiom audit (`checks/Audit.lean`) certifies all **714 declarations across 11 modules (596 theorems and lemmas)** using only Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Quick Verification

Prerequisites: [Elan](https://github.com/leanprover/elan) (which automatically installs the pinned toolchain `leanprover/lean4:v4.36.0` specified in `lean-toolchain`).

### Linux / macOS

```bash
lake exe cache get
lake build
lake env lean checks/Audit.lean
lake env lean checks/Negative.lean
```

Or run `./verify.sh`.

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
AUDIT PASS. 714 declarations in 11 modules; 596 theorem declarations (including auxiliary lemmas). Transitive axioms: [propext, Classical.choice, Quot.sound].
```

## Module Map and Manuscript Correspondence

Numbering below matches the compiled SIAM article PDF (`../simax_platos_cave_lanczos.pdf`, shared theorem counter):

| Manuscript Result | Paper Location | Lean Module | Main Formal Declarations |
|---|---|---|---|
| Euclidean $\ell^2$ operator norm, spectral decomposition & Weyl enclosure | §3, App. B | `PlatosCave/MatrixNormHelpers.lean` | `l2_opNorm_le_iff_dotProduct`, `l2_opNorm_le_iff_posSemidef`, `l2_opNorm_le_of_rayleigh`, `abs_eigenvalue_le_l2_opNorm`, `weyl_eigenvalue_enclosure` |
| **Prop. 3.2 (Part 1)** & App. B: Paige Gram identity, Chen stacked lift $U_+$, $D_{\mathrm{sum}}U_+=Q$, commutator & local certificate eq. (3.5) | §3 (`prop:finite-known`), App. B | `PlatosCave/GramLift.lean` | `paige_gram_identity`, `paige_universal_bounds`, `blockSumMap_l2_opNorm`, `stackedLift_isometry`, `stackedLift_blockSum_recovery`, `stackedLift_first_col`, `compressedResidual_isHermitian`, `commutator_exchange_identity`, `local_certificate_from_block_norms` |
| **Prop. 3.2 (Part 2)**: Davis completion $\Delta_{\mathrm{opt}}$, $\Delta_d$, optimality $\min\lVert\Delta'\rVert=\lVert E\rVert$, $\operatorname{rank}\le 2k$, Weyl containment | §3 (`prop:finite-known`), eq. (3.4), App. B | `PlatosCave/DavisCompletion.lean` | `davisDelta_properties`, `davisDelta_optimal`, `davisDelta_interior_corner`, `coreLift_add_eigenvalue_enclosure` |
| **Remark 3.3**: Chen zero-block perturbation $\Delta_0$, sharp $(\lVert G\rVert+\sqrt{\lVert G\rVert^2+4\lVert E_\perp\rVert^2})/2$ and $(2/\sqrt{3})\lVert E\rVert$ bounds, $k=1$ sharpness witness | §3 (`rem:reduced-zero-block`), App. B | `PlatosCave/DavisCompletion.lean` | `zeroBlockDelta_norm_bounds`, `zeroBlockDelta_sharpness_witness` |
| **Prop. 3.2 (*a priori*)** & App. B: Floating-point kernel error & normalization bounds, $\delta_k = 64k^2(1+4\sqrt{2/3}\,k(k+1))\varepsilon a$ | §3 (`prop:finite-known`), App. B | `PlatosCave/ArithmeticCertificates.lean` | `norm_upper_poly`, `norm_lower_poly`, `norm_sq_six_g_enclosure`, `kernel_coefficient_growth`, `normalization_ratio_bound`, `apriori_certificate_constant` |
| **Def. 3.1 & Prop. 3.4**: Admissible spectral certificate & constructive smooth positive moment-matching density $w \in C^\infty(\Lambda)$, $w > 0$ (via Hahn–Banach cone separation + bump functions), plus end-to-end bridges to Thm. 5.1 & Prop. A.3 | §3 (`def:certificate`, `prop:moments-known`) | `PlatosCave/MomentDensity.lean` | `AdmissibleCertificate`, `lanczosPoly`, `lanczosPoly_rec`, `lanczosPoly_aeval_B`, `admissible_support_card_ge`, `prop_moments_known`, `platos_cave_from_admissible`, `continuous_smearing_from_admissible` |
| **Theorem 4.1**: Balanced controlled-leakage dilation $B_{\mathrm{b}}, J_{\mathrm{b}}, U_{\mathrm{b}}, D_{\mathrm{b}}$, exact compression, incoming & outgoing band leakage | §4 (`thm:balanced`), eqs. (4.1)–(4.4) | `PlatosCave/BalancedDilation.lean` | `balanced_dilation_core`, `balanced_dilation_leakage` |
| **Remark 4.2**: Idempotent oblique projection extension $\widetilde{P}_{\mathrm{b}} = L_{\mathrm{b}}\widetilde{D}_{\mathrm{b}}$ with zero extra leakage | §4 (`rem:balanced-oblique`) | `PlatosCave/BalancedDilation.lean` | `balanced_oblique_extension` |
| **Unequal balancing weights** $B_t, J_t, U_t, D_t$ ($t=\delta/(\delta+\bar{h})$) | §4 paragraph | `PlatosCave/BalancedDilation.lean` | `weighted_balanced_dilation` |
| **Theorem 4.3**: Ritz containment $\operatorname{dist}(\theta,\operatorname{spec} A)\le\delta+\zeta$, lifted & direct residual bounds, acute-angle bound | §4 (`thm:ritz-transfer`), eqs. (4.5)–(4.7) | `PlatosCave/RitzTransfer.lean` | `sinAngle_le_residual_div_gap`, `ritz_transfer` |
| **Raw-column Ritz angle bound** | §4, eq. (4.8) | `PlatosCave/RitzTransfer.lean` | `raw_ritz_angle_bound` |
| **Corollary 4.4**: Ghost Ritz-vector collinearity $\lvert z_1^T z_2\rvert\ge\sqrt{1-t_1^2}\sqrt{1-t_2^2}-t_1 t_2$ and $1-2t^2$ | §4 (`cor:overlap`), eq. (4.9) | `PlatosCave/RitzTransfer.lean` | `ghost_collinearity` |
| **Lemma A.1**: Scalar four-subinterval band interpolation on $L^2(I_i,dt)$ (and general bounded $\Lambda\supseteq I_i$) | App. A (`lem:subinterval`) | `PlatosCave/PlatoCaveCore.lean` | `four_subinterval_band_interpolation`, `scalar_four_subinterval_interpolation` |
| **Theorem 5.1**: Plato's Cave Theorem — universal scalar $L^2(\Lambda,dt)$ realization with $\lVert\mathcal{A}_*\rVert=\lVert A\rVert+r$, $G_i\succ 0$, and all 12 identities eqs. (5.4)–(5.7) | §5 (`thm:plato`), eqs. (5.1)–(5.7) | `PlatosCave/PlatoCaveCore.lean` | `caveOp_norm_eq`, `bandGram_posDef`, `platos_cave_theorem`, `platos_cave_from_admissible` |
| **Corollary 5.2**: Intertwining residual bounds, local residual identity $(AD-D\mathcal{A}_*)\phi_j=\widehat{f}_j$, band collinearity, and zero-leak Ritz shadow bound eq. (5.9) | §5 (`cor:plato-props`), eq. (5.9) | `PlatosCave/PlatoCaveCore.lean` | `platos_cave_intertwining_and_ritz` |
| **Remark 5.3**: Fixed-density $\sqrt{5}$ observation-norm optimality $M\le\kappa_*\le\sqrt{5}\,M$ | §5 (`rem:plato-optimality`), eq. (5.10) | `PlatosCave/PlatoCaveCore.lean` | `platos_cave_sqrt5_optimality` |
| **Theorem 6.1**: Single-band polynomial/monomial/Chebyshev bounds eq. (6.1), multi-band $\ell^2$ Chebyshev zero-leak obstruction eq. (6.3), and signed scaling transfer to $1/\lvert c\rvert$ ($c \neq 0$) | §6 (`thm:obstruction`), eqs. (6.1)–(6.3) | `PlatosCave/Obstruction.lean` | `obstruction_single_band`, `obstruction_multiband_chebyshev`, `obstruction_norm_transfer`, `obstruction_signed_c_necessity` |
| **Theorem 6.2**: Exact local-error defect identity eq. (6.4), incoming-leakage relaxation eq. (6.5), and infinite-multiplicity point-spectrum invariance | §6 (`thm:leak-point`), eqs. (6.4)–(6.5) | `PlatosCave/Obstruction.lean` | `local_error_defect_identity`, `incoming_leakage_relaxation`, `point_spectrum_invariance`, `point_spectrum_krylov_dim_le` |
| **Proposition A.2**: Explicit $k=2$ counterexample on $A=\operatorname{diag}(-1,1)$ forcing $\lVert D\rVert r^2\ge\max(\lvert 2\tau-r^2\rvert,\tau)$ | App. A (`prop:twostep`) | `PlatosCave/Obstruction.lean` | `twostep_counterexample` |
| **Proposition A.3**: Continuous smearing completion on purely absolutely continuous $\mathcal{H}_{\mathrm{ac}}$ avoiding $(a/r)^k$ moment inversion | App. A (`prop:continuous-balanced`) | `PlatosCave/ContinuousSmearing.lean` | `continuous_smearing_completion`, `continuous_smearing_from_admissible` |
| **Conclusions single-band witness**: $N=1$, $A=[1]$ nonzero-perturbation run admitting an exact zero-leak scalar $L^2$ realization of polynomial norm $\sqrt{5(k+1)}$ (justifying the multi-band / nonzero-polynomial-defect qualification) | §8 (Conclusions) | `PlatosCave/OneBandCheck.lean` | `one_band_noisy_zero_leak` |
| **Verification scripts**: Transitive kernel axiom audit and negative/sharpness controls | All sections | `checks/Audit.lean`, `checks/Negative.lean` | Transitive axiom whitelist & negative controls (`c < 0`, `2/√3 > 1`, `N = 1` witness) |

## Scope Note on Numerical Experiments

Every analytical statement from Definition 3.1 through Proposition A.3 (including the smooth moment-matching density existence in Proposition 3.4, derived constructively via finite-dimensional Hahn–Banach separation on the smooth moment cone without external assumptions) is formally proved in Lean 4 above. The floating-point trajectories, interval enclosures, and exact-rational lower bounds reported in Section 7 and Table 1 are independently verified by the Python exact-rational and outward-interval scripts in the parent directory (`../certify_lanczos_geometry.py`, `../validate_updated_artifacts.py`, and `../test_lanczos_experiments.py`).
