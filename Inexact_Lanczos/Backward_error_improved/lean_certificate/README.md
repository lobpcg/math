# Lean 4 Formal Certificate Suite for *Two-Sided Bounds on Minimal Lifted Backward Errors and Bright–Dark Geometry of Lanczos Ghost Clusters*

This directory contains a self-contained, zero-`sorry`, zero-custom-axiom **Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`)** formalization of the analytical theorems, lemmas, corollaries, remarks, and exact counterexamples in:

> A. V. Knyazev, *Two-sided bounds on minimal lifted backward errors and bright–dark geometry of Lanczos ghost clusters*, SIMAX manuscript (`../simax_backward_error_lanczos.tex`, `../simax_backward_error_lanczos.pdf`).

Every module compiles with **0 errors and 0 warnings**, and the automated transitive kernel axiom audit (`checks/Audit.lean`) certifies all **1,269 declarations across 10 library modules (1,124 theorem declarations, including auxiliary lemmas; all 67 headline theorems explicitly verified)** using only Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).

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
AUDIT PASS. 1269 declarations in 10 modules; 1124 theorem declarations (including auxiliary lemmas); all 67 headline theorems verified. Transitive axioms: [propext, Classical.choice, Quot.sound].
```

## Module Map and Manuscript Correspondence

Numbering below matches the compiled 23-page SIAM article PDF (`../simax_backward_error_lanczos.pdf`, shared section counter):

| Manuscript Result | Paper Location | Lean Module | Main Formal Declarations |
|---|---|---|---|
| Euclidean $\ell^2$ operator norm, spectral decomposition, Courant–Fischer, and sorted Weyl inequalities for eigenvalues & singular values | §2–§6, App. A | `BackwardError/MatrixHelpers.lean` | `l2_opNorm_le_iff_dotProduct`, `l2_opNorm_le_iff_posSemidef`, `weyl_sorted_eigenvalues`, `weyl_sorted_singVal`, `singVal_le_l2_opNorm_of_rank_le` |
| **Def. 2.1 & Lem. 2.2**: Lifted self-adjoint backward-error realization, core intertwining equivalence, exact residual identity eq. (2.1), and spectral/Rayleigh containment | §2 (`def:lifted-be`, `lem:core-id`), eq. (2.1) | `BackwardError/CoreFramework.lean` | `SpectralData`, `LiftedRealization`, `core_alignment_iff_intertwine`, `lemma_core_identities` |
| **Core Spectrum & Functional Split**: Exact repeated-sheet core spectrum $\operatorname{spec}(A_0)=\operatorname{spec}(A)$ with infinite eigenspace multiplicity, and exact spectral-function intertwining / two-term matrix-function error split | §1 eq. (1.1), §8 Open Problem 4 (p. 18) | `BackwardError/SpectralExtensions.lean` | `coreOp_spectrum_eq_physical`, `coreOp_eigenspace_infinite_mult`, `core_func_intertwining`, `matrix_function_error_split` |
| **Lem. A.1**: Paige Gram identity, Chen stacked lift $U_+$, $D_{\mathrm{sum}}U_+ = Q$, Davis completion $\Delta_{\mathrm{opt}}$ eq. (A.1), norm optimality $\min\lVert\Delta'\rVert=\lVert E\rVert$, $\operatorname{rank}\le 2k$, and sorted Weyl containment | App. A (`lem:finite-known`), eq. (A.1) | `BackwardError/MinimalLift.lean` | `paige_gram_identity`, `stackedLift_isometry`, `stackedLift_blockSum_recovery`, `compressedResidual_isHermitian`, `davisDelta_properties`, `davisDelta_optimal`, `davis_slack_quad`, `coreMatrix_add_sorted_weyl` |
| **Theorem 3.1**: Fixed-frame minimal-norm lifted realization on $\mathcal{H}_0$, $\alpha_{\mathrm{opt}}=\lVert E\rVert$, $\kappa_{\mathrm{opt}}=\sqrt{m}$, rank $\le 2M_k$, and $\operatorname{spec}(A_0+\Delta_{\mathrm{opt}})\subseteq\operatorname{spec}(A)+[-\alpha_{\mathrm{opt}},\alpha_{\mathrm{opt}}]$ | §3 (`thm:minimal-Q`), eqs. (3.1)–(3.2) | `BackwardError/MinimalLift.lean` | `theorem_minimal_Q` |
| **Remark 3.2**: Davis completion vs. Chen's zero-block $\Delta_0$, sharp bounds $(\lVert G\rVert+\sqrt{\lVert G\rVert^2+4\lVert E_\perp\rVert^2})/2 \le (2/\sqrt{3})\lVert E\rVert$, and $k=1$ sharpness witness | §3 (`rem:chen-davis-u`) | `BackwardError/MinimalLift.lean` | `zeroBlockDelta_norm_bounds`, `zeroBlockDelta_sharpness_witness` |
| **Corollary 3.3(i)–(ii)**: Uncoupled & coupled exact-$\alpha_{\mathrm{opt}}$ continuous-spectrum tail realizations eq. (3.3), Schur-complement saturation necessity ($K_0\not\subseteq S_{\mathrm{sat}}$), coupled resolvent identity, transformed AC density positivity, strict-slack $\alpha>\alpha_{\mathrm{opt}}$ coupling, exact free-tail spectrum $[-1,1]$, semicircle moments, endpoint inverse moment $C_\mu=2$, full uncoupled spectrum equality $\operatorname{spec}(\mathcal{A}_{\mathrm{cont}})=\Lambda_{\alpha_{\mathrm{opt}}}$, and uniform Legendre full-width converse obstruction | §3 (`cor:cont-spec`), eq. (3.3) | `BackwardError/ContinuousTail.lean`, `BackwardError/SpectralExtensions.lean` | `corollary_cont_spec_uncoupled`, `corollary_cont_spec_necessity`, `corollary_cont_spec_coupled`, `coupled_resolvent_identity`, `stieltjes_ac_density_pos`, `corollary_cont_spec_strict_alpha`, `freeTailOp_norm_eq_one`, `freeTailOp_spectrum_eq_Icc`, `freeTailOp_semicircle_moments`, `freeTailOp_endpoint_inverse_moment`, `uncoupled_freeTail_spectrum_eq_Lambda`, `legendre_endpoint_inverse_moment_eq`, `legendre_endpoint_inverse_moment_diverges`, `legendre_full_width_obstruction` |
| **Theorem 4.1**: Model-independent residual ($\lVert F\rVert/\lVert D\rVert$), Ritz-distance ($\underline{\alpha}_{\mathrm{Ritz}}$), and Krylov singular-value ($\underline{\alpha}_{\mathrm{sv}}$) lower bounds on $\alpha$ | §4 (`thm:necessary-alpha`), eq. (4.1) | `BackwardError/LowerBounds.lean` | `theorem_necessary_alpha` |
| **Theorem 4.2**: Minimal-polynomial lower bound eq. (4.2) for $k\ge s$ (and general rectangular block form) via self-adjoint polynomial calculus | §4 (`thm:minpoly-lb`), eq. (4.2) | `BackwardError/LowerBounds.lean` | `selfAdj_poly_opNorm_le`, `theorem_minpoly_lb`, `theorem_minpoly_lb_general` |
| **Remark 4.3**: Separation from Greenbaum's tridiagonal-only cluster model | §4 (`rem:greenbaum-cluster`) | `BackwardError/LowerBounds.lean` | `remark_greenbaum_cluster` |
| **Lemma 5.1**: Ritz localization eq. (5.1) and norm-independent lifted core trapping eqs. (5.2)–(5.3) | §5.1 (`lem:lifted-trapping`), eqs. (5.1)–(5.3) | `BackwardError/GhostGeometry.lean` | `lemma_lifted_trapping` |
| **Theorem 5.2**: Simultaneous cluster rank-$m_i$ collapse $X_C = P_i X_C + \Delta X_C$ and $\sigma_{m_i+1}(X_C) \le \lVert\Delta X_C\rVert$ | §5.1 (`thm:rank-collapse`), eqs. (5.4)–(5.5) | `BackwardError/GhostGeometry.lean` | `theorem_rank_collapse` |
| **Theorem 5.3**: Bright/dark lifted subspace decomposition $\mathcal{L}_C = \mathcal{L}_{\mathrm{bright}}\oplus\mathcal{L}_{\mathrm{dark}}$, $\dim\mathcal{L}_{\mathrm{bright}}\le m_i$, $\dim\mathcal{L}_{\mathrm{dark}}\ge r-m_i$ | §5.1 (`thm:bright-dark`) | `BackwardError/GhostGeometry.lean` | `theorem_bright_dark` |
| **Corollary 5.4**: Computable bright SVD eigenspace extraction $\lVert(I-P_i)U_p\rVert \le \lVert\Delta X_C\rVert/\sigma_p(X_C)$ (general & simple $m_i=1$) | §5.1 (`cor:svd-extract`), eq. (5.6) | `BackwardError/GhostGeometry.lean` | `corollary_svd_extract_general`, `corollary_svd_extract_simple` |
| **Remark 5.5**: Degenerate perturbation and sequential ghost arrival alignment bounds | §5.1 (`rem:ghost-birth`) | `BackwardError/GhostGeometry.lean` | `remark_ghost_birth` |
| **Theorem 5.6**: Exact sheet-shift intertwining $S_N\Phi_+ = \Phi_+ K$ eqs. (5.7)–(5.8), commutator identity $[K,T_j]$ eq. (5.9), and sheet-shift rigidity | §5.2 (`thm:sheet-shift`), eqs. (5.7)–(5.9) | `BackwardError/SheetShift.lean` | `sheet_shift_rigidity`, `theorem_sheet_shift` |
| **Corollary 5.7**: Off-cluster invariance $K_{21}$ bound and exact sheet-tail norm eq. (5.10) | §5.2 (`cor:off-cluster`), eq. (5.10) | `BackwardError/SheetShift.lean` | `corollary_off_cluster` |
| **Theorem 5.8**: Orthogonal $r$-sheet saturation $0\preceq I_r - W_C^\top W_C, I_r - W_C W_C^\top \preceq \delta_{\mathrm{sheet}} I_r$ eq. (5.11) and sheet-interference formula eq. (5.12) | §5.2 (`thm:sheet-saturation`), eqs. (5.11)–(5.12) | `BackwardError/SheetShift.lean` | `theorem_sheet_saturation` |
| **Theorem 5.9 & Corollary 5.10**: Universal squared-norm conservation eq. (5.14), $\sqrt{r}$ bright-state amplification eq. (5.13), and no-total-cancellation floor | §5.2 (`thm:energy-conservation`, `cor:no-cancel`), eqs. (5.13)–(5.14) | `BackwardError/SheetShift.lean` | `theorem_energy_conservation_and_no_cancel` |
| **Theorem 5.11**: Explicit bright uniform state $\lvert\langle\psi_{\mathrm{unif}},\psi_{\mathrm{bright}}\rangle\rvert$ eq. (5.15) and zero-sum dark subspace identification | §5.2 (`thm:bright-dark-sheets`), eq. (5.15) | `BackwardError/SheetShift.lean` | `theorem_bright_dark_sheets` |
| **Remark 5.12**: Right singular vector alignment $\sin\angle(w_1, c_C)$ bound | §5.2 (`rem:svd-role`) | `BackwardError/SheetShift.lean` | `remark_right_sv_alignment` |
| **Remark 5.13**: Arbitrary multiplicity $m_i\ge 1$ Gram trace identity eq. (5.16) and excited-rank detection | §5.2 (`rem:mult-energy`), eq. (5.16) | `BackwardError/SheetShift.lean` | `remark_gram_trace_identity`, `remark_excited_rank_detection` |
| **Theorem 6.1(i)–(iii)**: Variable-block partition nilpotency $R^m=0$, Gram splitting, prefix invariance, first-block preservation, block Krylov reach, block $P_{\min}$ lower bound eq. (6.2), and block Ritz/sheet-shift extensions eqs. (6.1), (6.3) | §6 (`thm:block-lift`), eqs. (6.1)–(6.3) | `BackwardError/BlockLanczos.lean` (plus `MinimalLift`, `LowerBounds`, `SheetShift`) | `strictBlockUpper_pow_eq_zero`, `blockGramSplit`, `isStrictBlockUpper_paigeK`, `paigeK_block_prefix_invariance`, `stackedLift_first_block_blockPartition`, `theorem_block_lift_krylov_reach`, `theorem_block_minpoly_lb` |
| **Theorem 6.2(i)–(iii)**: Balanced $q$-sheet saturation for arbitrary multiplicity $m_i\ge 1$, $r=q m_i$: bilateral near-orthogonality, per-sheet energies, $\sqrt{q}$ singular-value amplification eq. (6.5), energy conservation eq. (6.6), SVD bound, exact dimensions, and simultaneous projection gap eq. (6.7) | §6 (`thm:block-saturation`), eqs. (6.4)–(6.7) | `BackwardError/BlockLanczos.lean` | `singVal_bounds_of_rowGram`, `equal_dim_orthProj_gap_le`, `theorem_block_saturation` |
| **Counterexamples, Sharpness Witnesses & Qualification Controls**: §3 fixed-frame non-minimality ($\alpha_*=0 < 1/\sqrt{2}$), Cor. 3.3(ii) saturation sharpness ($K_0\subseteq S_{\mathrm{sat}}$), §8 Open Problem 1 $q=1$ tail obstruction ($\lVert E\rVert = h(1+\sqrt{5})/2$, $\lVert K_3 y\rVert = 1/\sqrt{2}$), §8 Open Problem 3(a)–(b) tighter lifts ($\sqrt{2-\sqrt{2}}<1$ and $\sqrt{(5-\sqrt{5})/4}<1$), plus boundary qualification controls for Thm. 6.1(i) ($\alpha_{\mathrm{opt}}=0$), Rem. 3.2 (signed weights), and §6 $m_i=1$ specialization ($\rho_{\mathrm{cons}}>\sqrt{r}$ vs. Thm. 5.11) | §3 (p. 5), §6 (pp. 13–14), App. A (p. 19), §8 (p. 18) | `BackwardError/Counterexamples.lean` | `liftedRealization_of_frame`, `example_sec3_nonminimality`, `example_cor33_saturation_sharp`, `example_sec8_tail_obstruction`, `example_sec8_fixed_start_tighter`, `example_sec8_hidden_start_tighter`, `example_thm61_zero_radius_control`, `example_rem32_signed_weights_control`, `example_thm62_specialization_control` |
| **Verification scripts**: Transitive kernel axiom audit (all 1,269 declarations, 67 headline theorems) and 9 negative/sharpness/qualification controls | All sections | `checks/Audit.lean`, `checks/Negative.lean` | Transitive axiom whitelist & sharpness/qualification controls |

## Scope and Partial-Formalization Notes

All finite- and infinite-dimensional Hilbert-space operator identities, core spectrum and infinite multiplicity, fixed-frame minimal Davis completions, sorted Weyl eigenvalue/singular-value enclosures, free-tail Jacobi spectrum/semicircle moments/endpoint inverse moments, uncoupled $\Lambda_{\alpha_{\mathrm{opt}}}$ full spectral equality, uniform Legendre full-width converse obstruction, model-independent lower bounds, bright/dark cluster geometry, sheet-shift commutator and saturation theorems (both simple $m_i=1$ and arbitrary multiplicity $m_i\ge 1$), variable-block Lanczos extensions, matrix-function error splitting, all five exact algebraic counterexamples, and all three boundary qualification controls are formally proved with zero `sorry` and standard axioms only. Several manuscript discussions and general spectral-measure statements remain partial relative to the full prose:

- **Corollary 3.3 (`ContinuousTail.lean` & `SpectralExtensions.lean`):** The suite formally proves the exact Hilbert-space perturbation/recurrence/observation realizations (uncoupled and coupled for any bounded self-adjoint tail operator $A_{\mathrm{tail}}$ on $\mathcal{H}_{\mathrm{tail}}$), the exact free-tail operator norm $\lVert T_{\mathrm{tail}}\rVert=1$, spectrum $\operatorname{spec}(T_{\mathrm{tail}})=[-1,1]$, Chebyshev-II/semicircle moments, endpoint inverse moment $C_\mu=2$, full uncoupled spectrum equality $\operatorname{spec}(\mathcal{A}_{\mathrm{cont}})=\Lambda_{\alpha_{\mathrm{opt}}}$, the uniform Legendre diverging endpoint inverse moment / full-width converse obstruction, the Schur-complement saturation necessity criterion ($K_0 \subseteq S_{\mathrm{sat}}$ traps all norm-$\alpha_{\mathrm{opt}}$ completions on $\Phi_{\mathrm{opt}}$), the exact coupled resolvent identity, and positivity of the transformed AC density formula (`stieltjes_ac_density_pos`). It does not formalize Weyl's general essential-spectrum invariance theorem for coupled finite-rank perturbations ($\sigma_{\mathrm{ess}}(A_{\mathrm{coup}})=\sigma_{\mathrm{ess}}(A_{\mathrm{tail}})$), general Borel spectral-measure Stieltjes boundary limits, or the explicit Lebesgue multiplication space $L^2(\Lambda_{\mathrm{tail}}, w(t)\,dt)$ on $\mathcal{H}_{\mathrm{tail}}$.
- **Remark 3.2 (`MinimalLift.lean`):** The sharp operator-norm inequalities $\lVert\Delta_0\rVert\le (\lVert G\rVert+\sqrt{\lVert G\rVert^2+4\lVert E_\perp\rVert^2})/2 \le (2/\sqrt{3})\lVert E\rVert$ and the $k=1$ sharpness witness are formally proved; the remark's floating-point scaling discussion ($O(u\lVert A\rVert)$) relies on Paige's classical backward-error model rather than an operational IEEE-754 arithmetic semantics.
- **Theorem 4.2 (`LowerBounds.lean`) and Theorem 6.1(ii) (`BlockLanczos.lean`):** The minimal-polynomial lower bounds eq. (4.2) and eq. (6.2) are formally proved for every monic annihilating polynomial $p_A(A)=0$; strict positivity of the numerator $\lVert p_A(T_k)e_1\rVert > 0$ (or block numerator) is a run-specific hypothesis certified in exact rational arithmetic by the Python suite for the benchmark trajectories.
- **Remark 5.5 (`GhostGeometry.lean`):** The perturbation and alignment bounds are formally proved for any bounded contraction $E_i^{\mathcal{A}}$ ($\lVert E_i^{\mathcal{A}}\rVert\le 1$) satisfying the band-localization inequality $\lVert(\mathcal{A}-\lambda_i I)E_i^{\mathcal{A}}\psi\rVert\le\alpha\lVert E_i^{\mathcal{A}}\psi\rVert$, without constructing general Borel spectral projections $\mathbf{1}_{[\lambda_i-\alpha,\lambda_i+\alpha]}(\mathcal{A})$ in Mathlib.
- **Theorem 6.1 (`BlockLanczos.lean`):** The variable-block partition algebra, strict block-upper nilpotency, block Gram splitting, prefix invariance, first-block recovery, block Krylov reach, and block $P_{\min}$ lower bound are proved directly in `BlockLanczos.lean`, while the fixed-frame minimal lift, Ritz/SV lower bounds, and sheet-shift intertwining already hold at arbitrary rectangular dimensions $(M_k, M)$ via `theorem_minimal_Q`, `theorem_necessary_alpha`, and `theorem_sheet_shift` without duplicating code.
- **Numerical experiments, ball-arithmetic certificates, and plots (§7, Table 1, Figures 1–2):** Verified independently from the parent directory (`..`) via `python -m unittest discover -v` and `python verify_backward_error_lanczos.py`.
