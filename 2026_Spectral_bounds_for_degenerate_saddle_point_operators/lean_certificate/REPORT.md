# Formal certification report

**Manuscript.** *Sharp two-sided spectral bounds for degenerate saddle point problems*, Andrew V. Knyazev, *Mathematics of Computation* revision, December 13, 2026.

The clean build and independent kernel replays passed for **63 Lean proof modules** (plus the import root `Saddle.lean`, 64 compiled files in `build.log`). They include 1103 explicitly named declarations, of which 851 are theorems or lemmas. The environment-level audit covers 2612 project constants, including private declarations and generated helpers. Every transitive axiom is among `propext`, `Classical.choice` and `Quot.sound`. The verifier rejected a proof placeholder, an ill-typed proof and a dependency on a nonstandard axiom. A valid proof passed the same controls.

## Mathematical coverage

| Printed result | Status | Scope |
|---|---|---|
| 2.1 | PROVED | Common kernel, reducing split, nonzero real-shift spectrum, bijectivity/coercivity and normal least-norm solution. The canonical complexification has precisely the image of the real block spectrum. |
| 3.1 | PROVED | The positive exclusion for the general reduced real block under A>=C is proved, using the scalar chord and an operator argument. |
| 3.2 | PROVED | Original optimal-data complexified spectral enclosure and Hilbert-product Moore–Penrose bound; one five-dimensional matrix realizes both least signed endpoints with those data. The zero-extension theorem preserves nonzero real shifts. |
| 4.1 | PROVED | For the actual Hilbert cap, the attained maximum excludes positive spectrum; both endpoints, the equivalent feasibility inequality and concavity are proved. |
| 4.2 | PROVED | Elementary bandwise chord bound and unconditional Hilbert-space combined-cap exclusion for arbitrary lower bounds a_j <= alpha_{t_j} (combined_caps_exclusion), slope admissibility 1 >= q_1 >= ... >= q_k >= 0 from exact cap concavity (exact_cap_slopes_admissible), (k+1)-primal/k-multiplier sharpness and dominance over all sampled cubics (combined_caps_attained), Section 4.3 recovery (combined_caps_sec43_recovery), full continuous cap-curve left-derivative measure construction and L^2(mu) optimality (cap_curve_representation, whole_curve_optimum), projection-profile dominance (cap_strict_from_projection), and single-atom separation witness (sampled_caps_single_atom_separation). |
| 4.3 | PROVED | Canonical Hilbert cutoff exclusion, dominance over both cubics, five-coordinate attainment, and realization at extra specified ||A|| with independent zero directions. The signed two-angle witness also gives exact Penrose norm. |
| 4.4 | PROVED | Two-threshold coercivity reciprocal 1/c_t, primary normal solution norm bound, fixed-constraint Bott–Duffin load-response estimate, and exact attainment at Delta g = v on the three-level extremizer of Theorem 4.3. |
| 4.5 | PROVED | Sharp k-threshold positive resolvent endpoint ell_{t_1,...,t_k}: Hilbert-space exclusion without closed R(A) via telescoping over canonical cutoffs and exact (k+1)-primal, k-multiplier attainment. |
| 4.6 | PROVED | The positive-coercivity equivalence and single-threshold exclusion concern the intrinsic cutoff of the actual Hilbert operator. For each admissible t,b,kappa_t a single nonclosed witness has precisely the prescribed original infima and prescribed least positive spectral value for the complexified saddle block. |
| 4.7 | PROVED | Unconditional Hilbert-space positive exclusion directly from intrinsic powerThresholdSpace bounds (profile_intrinsic_exclusion, no external spectral-measure input), Lebesgue-Stieltjes measure & root in (0,b] (fallback b), and single extended L^2(mu) extremizer (profile_L2_complete_witness, profile_complete_from_G) simultaneously certifying exact intrinsic profile, exact norm Lambda, exact gap b, exclusion, and nonzero block eigenvector. |
| 5.1 | PROVED | Unique positive root d_-(t,nu_t), square-root lower bound valid at t=nu_t=0 (negThresholdEdge_sqrt_lower), recovery of d_- at nu_t=0, canonical low cutoff G_t via ||A||I-A, Hilbert-space negative exclusion, and 3x3 attainment witness with explicit operator norm, gap, and t=||A|| => nu_t=1 verification (negWitness_data_exact). |
| 6.1 | PROVED | Inexact low-projector perturbation bound kappa_t^2 >= 1 - min(1, zeta+e)^2, clipped nested conservative lower bounds a and a_t, monotonicity substitution for a>0, and zero-input impossibility witness when k<=0 and k_t<=0. |
| 7.1 | PROVED | Extremal fixed-A lower bound and its realization on the prescribed reduced multiplier space via the surjective polar isometry. |
| 8.1 | PROVED | Exact ker(B_h^*) = span{1} and common-kernel span/dimension (N/4-1)^2 for N=8,12,16 (darcy_concrete_exact_dims), stiff-inclusion eigen-witness A_h z = J z forcing nu_t = 0 for t < J (darcy_N12_stiff_obstruction, darcy_N16_stiff_obstruction), exact constants C_12 = 1404/5 and C_16 = 1277952/2623, form monotonicity and fixed kernel (darcy_form_sandwich, darcy_ker_fixed), variational positive-edge monotonicity delta_+(1) <= delta_+(J) (positive_edge_mono), quadratic-form negative-eigenvalue witness (negative_edge_witness), and unconditional N=12,16 endpoint, four-identity Penrose norm, crossover, and linear-growth theorems requiring only J >= 1 (darcy_endpoint_12, darcy_endpoint_16, darcy_growth_12, darcy_growth_16). |

| Group status | Count |
|---|---:|
| PROVED | 109 |
| EXTERNAL | 4 |
| REMOVED | 5 |
| INTERPRETATION | 2 |

The ledgers cover all 120 scoped groups and 578 nonblank lines from the abstract through Appendix A (with four shortened finite-dimensional comparison groups `8.32`, `8.37`, `8.39`, `8.40` marked `REMOVED` while their verified Lean proofs remain archived in `Saddle/`). A group may collect several related assertions. The current status pertains to the scope stated in its row. Page references, dependencies, formal declaration names and remaining implications are recorded in the detailed tables. An independent source-to-statement check accompanies this report. Proof counts do not measure a percentage of prose certified.

## Distinctions that matter

The Hilbert-space upper cutoff `E_t` is constructed from the operator as the maximal closed invariant subspace with the threshold form lower bound, and the dual lower cutoff `G_t` (Theorem 5.1) is constructed symmetrically from `||A||I - A`. For Theorem 4.7, `profile_intrinsic_exclusion` (`Saddle/Profile.lean`) proves Hilbert-space positive exclusion unconditionally from intrinsic `powerThresholdSpace` bounds via uniform-mesh step approximation (zero external spectral-measure hypothesis), and `profile_L2_complete_witness` / `profile_complete_from_G` (`Saddle/ProfileSharpness.lean`) construct a single extended Hilbert-space direct-sum operator simultaneously proving exact intrinsic spectral mass `||E_u x||^2 = mu([u, Lambda])`, exact norm `Lambda`, exact constraint gap `b`, open-interval exclusion, and an explicit nonzero block eigenvector at `ell_{gamma_under}`.

`Saddle/CombinedCaps.lean` (Proposition 4.2) proves the elementary bandwise resolvent chord bound, unconditional Hilbert-space combined-cap exclusion for arbitrary lower bounds `a_j <= alpha_{t_j}`, slope admissibility from exact cap concavity, `(k+1)`-primal/`k`-multiplier attainment and dominance over every sampled cubic, Section 4.3 three-atom recovery, full continuous cap-curve left-derivative measure construction and `L^2(mu)` optimality (`whole_curve_optimum`), dominance over projection profiles (`cap_strict_from_projection`), and the single-atom separation witness (`sampled_caps_single_atom_separation`). `Saddle/NewWitnesses.lean` certifies the Section 4.3 direct universal Herzog–Mach separation (`hmQuartic_ratio_strictMono`, `sec43_hm_universal_lt_three_fifths`, `sec43_hm_universal_lt_four_thirds`) and explicit rational non-cap comparison matrix `C` (`sec43_noncap_matrix_witness`). `Saddle/DarcyWitness.lean` (Proposition 8.1) proves exact `ker(B_h^*) = span{1}`, exact common-kernel span and dimension `(N/4-1)^2` on `N=8,12,16`, the `(1,5,5,1)` stiff-inclusion eigen-witness forcing `nu_t = 0` for `t < J`, exact constants `C_12 = 1404/5` and `C_16 = 1277952/2623`, variational positive-edge monotonicity `delta_+(1) <= delta_+(J)`, the quadratic-form negative-eigenvalue witness, and unconditional `N=12, 16` endpoint, four-identity Moore–Penrose norm, crossover, and linear-growth certificates taking only `J >= 1` (`darcy_endpoint_12`, `darcy_endpoint_16`, `darcy_growth_12`, `darcy_growth_16`). The floating-point finite-element, LOBPCG, and contrast-sweep experiments in Section 8 (`run_experiments.py`) remain classified as `INTERPRETATION` (`NEW14`).

## Remaining grouped implications

Every mathematical group has a matched declaration at the scope stated in the ledger (zero rows in `exceptions.csv`). The independent review specifies any finer proof or representation boundaries.

## Reproduction record

The clean verifier checked the bytes of every proof module in `records/replay/build.log` (63 proof modules plus the import root `Saddle.lean`). All 22 baseline proof files remain byte-identical to the original certificate. The current package adds 41 proof modules, a new import root, and a verifier and audit extended to all namespaces, private results and generated constants. The three accepted axioms, compiler/Mathlib versions and per-kind counts are machine-readable in `records/release-summary.json`.

- TeX SHA-256: `af8f54e9b1cd33358fe9e0c2a0cb23dd4a911c7c81766b8556cd74d02670b996`
- PDF SHA-256: `445c76ff7a58d8e80aff6a34793b22cc33ae8df4f988a48005243504570a04cf`
- Authoritative earlier Lean ZIP SHA-256: `073b5b3bcf772fba3f2114c7ee271686d4d08805ac71a82ed57548b814fa689c`
