# Lean verification of the saddle point bounds

**Version 6.1 · December 31, 2026 · Andrew V. Knyazev**

The release brings the previously separate cap, threshold and negative-edge proofs into one Lean import. A clean build of 107 proof modules and the root checked 1,089 theorems and one lemma among 1,385 named declarations. The external kernel checker replayed every proof module. The transitive axiom audit examined 3,064 constants including generated and private declarations. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The 63 modules from SP6-R1 remain byte-identical.

## Result coverage

The 14 numbered statements have proofs under the domains and representation conventions below. The coverage table also identifies 109 supported mathematical groups, four external attributions, two interpretive or empirical groups and five removed groups. Taken together these give 120 entries. The scopes describe the precise mathematical correspondence. Individual prose sentences, cited publications, software behavior and numerical output do not acquire a kernel proof through this cross-reference.

| Result | Page | Checked formulation |
|---|---:|---|
| 2.1 | 4 | Common kernel, reducing split, nonzero real-shift spectrum, bijectivity/coercivity and normal least-norm solution. The canonical complexification has precisely the image of the real block spectrum. |
| 3.1 | 6 | The positive exclusion for the general reduced real block under A>=C is proved, using the scalar chord and an operator argument. |
| 3.2 | 7 | Original optimal-data complexified spectral enclosure and Hilbert-product Moore–Penrose bound; one five-dimensional matrix realizes both least signed endpoints with those data. The zero-extension theorem preserves nonzero real shifts. |
| 4.1 | 10 | For the actual Hilbert cap, the attained maximum excludes positive spectrum; both endpoints, the equivalent feasibility inequality and concavity are proved. |
| 4.2 | 11 | Lower cap samples suffice for the strict test in (i). For exact data, originalCapsSharp derives the secants, every interior test, exclusion, all sampled cubic comparisons and a single realizing pair with exact cap infima, reciprocal constraint norm and complexified edge. FiniteData proves the grid extension and positivity of all samples. |
| 4.3 | 12 | Canonical Hilbert cutoff exclusion, dominance over both cubics, five-coordinate attainment, and realization at extra specified \|\|A\|\| with independent zero directions. The signed two-angle witness also gives exact Penrose norm. |
| 4.4 | 13 | Two-threshold coercivity reciprocal 1/c_t, primary normal solution norm bound, fixed-constraint Bott–Duffin load-response estimate, and exact attainment at Delta g = v on the three-level extremizer of Theorem 4.3. |
| 4.5 | 15 | For the actual upper projection fractions, originalLevels transfers exclusion to the original operator. exactLevels realizes all intrinsic data and the spectral edge on the same finite matrix, including zero weights. The finite-grid endpoint is invariant under extension. |
| 4.6 | 16 | The positive-coercivity equivalence and single-threshold exclusion concern the intrinsic cutoff of the actual Hilbert operator. For each admissible t,b,kappa_t a single nonclosed witness has precisely the prescribed original infima and prescribed least positive spectral value for the complexified saddle block. |
| 4.7 | 16 | Intrinsic Hilbert-space exclusion in the reduced formulation and one extended L^2(mu) pair with the exact profile, norm, gap and a nonzero edge eigenvector. The endpoint is an interior root if one exists and b otherwise. |
| 5.1 | 17 | Original complex exclusion, zero-fraction and full-cut identities, radical estimate and strict positivity for positive fraction. DualPlus.realize gives the actual reduced fraction, norm, Penrose gap and greatest negative complexified spectral point on the displayed pair under the terminal condition. |
| 6.1 | 19 | Inexact low-projector perturbation bound kappa_t^2 >= 1 - min(1, zeta+e)^2, clipped nested conservative lower bounds a and a_t, monotonicity substitution for a>0, and zero-input impossibility witness when k<=0 and k_t<=0. |
| 7.1 | 19 | Extremal fixed-A lower bound and its realization on the prescribed reduced multiplier space via the surjective polar isometry. |
| 8.1 | 21 | Exact ker(B_h^*) = span{1} and common-kernel span/dimension (N/4-1)^2 for N=8,12,16 (darcy_concrete_exact_dims), stiff-inclusion eigen-witness A_h z = J z forcing nu_t = 0 for t < J (darcy_N12_stiff_obstruction, darcy_N16_stiff_obstruction), exact constants C_12 = 1404/5 and C_16 = 1277952/2623, form monotonicity and fixed kernel (darcy_form_sandwich, darcy_ker_fixed), variational positive-edge monotonicity delta_+(1) <= delta_+(J) (positive_edge_mono), quadratic-form negative-eigenvalue witness (negative_edge_witness), and unconditional N=12,16 endpoint, four-identity Penrose norm, crossover, and linear-growth theorems requiring only J >= 1 (darcy_endpoint_12, darcy_endpoint_16, darcy_growth_12, darcy_growth_16). |

## New evidence

The [individual links](records/coverage/completed-links.csv) give exact names, modules and source lines. The [statement inventory](records/replay/statements.txt) displays the public types produced by the compiler. The [reviewed index](records/coverage/claims.csv) includes repeated uses and scope.

**R08**  The positive leading Rayleigh infimum on the support equals the least positive complexified spectral value and the reciprocal norm of a bounded inverse satisfying all four Penrose equations in the nonzero closed-range case. Closedness is equivalent to existence of the bounded inverse on the stated domain. The constraint and full saddle inverses are distinguished.

**C01**  The root and sign test allow an endpoint root. The uniform bounds use the positive lower inputs and finite upper caps specified in Table 4. The decay test uses the eventual admissibility and vanishing ratio in review_ksz_decay. The combined estimate uses true sample data.

**8.30**  The comparison uses a common finite nonempty admissible family and an eligible maximizing index for strictness. Ties and the zero-parameter equality are checked on the displayed family. The coefficient 4/5 is attained on the same normalized pair.

**NEW11**  Both scalings use the actual diagonal pair with one kernel direction. The HM comparison uses positive kernel coercivity and both operator inequalities. The same example realizes the capped data, the rational non-cap comparison and the strict inverse-norm estimate. The positive-edge, rescaled cap and inverse-norm roundings have rational enclosures. The negative-eigenvalue decimals are numerical observations.

**NEW12**  Finite prefixes extend without changing the endpoint. Exclusion transfers to the original complexified problem. The attaining diagonal pair has the prescribed norm, exact constraint gap, four Penrose relations, all actual cutoff infima, and a least positive eigenvalue including the fallback case.

**NEW13**  The original exclusion uses the inclusive reduced low subspace. One pair realizes the norm, constraint gap, Penrose relations, projection fraction, real eigenvector and complex edge. A full cutoff requires fraction one. Strict positivity of the norm-independent lower estimate requires positive fraction.

**NEW17**  The Borel law for each unit vector is constructed from actual closed spectral cuts. It represents caps and shifted resolvents on the same operator. Tonelli gives the rational-function identity and intrinsic exclusion. Uniqueness, the zero atom, differentiation, strict convexity, the logarithmic limit, interior eigenvalue, best uniform cap and displayed uniform roundings are checked. No general operator-valued measure construction is claimed.

**NEW18**  The same slopes give all strict tests, original complexified exclusion and every cubic comparison. One finite pair realizes all cap infima, the exact constraint gap and the least positive eigenvalue. The two-dimensional example is proved on the printed pair. The full-curve identity and Fubini test use the cap law with no additional closed leading range restriction.


## Verification boundaries

- Nonzero reduced kernels are represented by a unit vector. Positive gains are expressed as infima on unit vectors perpendicular to the kernel. The four Penrose relations identify the inverse-norm interpretation at the stated nondegenerate data.
- Closed high subspaces are characterized by invariant subspaces and quadratic inequalities. The vector laws used for rational functions, spectral cuts and caps are constructed on the original Hilbert spaces. The proof covers the scalar identities used here. It does not build an operator-valued measure for all Borel sets.
- Finite grids use a monotone extension of the measured prefix. The proof checks that the finite endpoint ignores the extension. Atomic data are represented as explicit finite sums. A cutoff at the full norm in the dual example requires low fraction one.
- The compiler and the external checker use the pinned upstream imports. The project sources are rebuilt locally with warnings as errors. The accompanying verification archive records the independent controls, article comparison, occurrence review and a separate check of the compressed norm inequality.
- Numerical experiments, including the diagnostic negative-eigenvalue decimals and timings, have computational evidence. Source attribution and applicability are listed in the citation records. Earlier proof comments can refer to earlier numbering. Use the current named destinations and line index.

## Reproduction

From this directory use `bash verify.sh` or the PowerShell wrapper. See [the instructions](README.md), [release metadata](records/release-summary.json), [build digests](records/replay/build.log) and [kernel transcript](records/replay/kernel-replay.log). Use `make verify` at the paper root to check the examples, identities, citation inventory, release manifest and coverage mapping.
