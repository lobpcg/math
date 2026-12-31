# Real Hilbert-space thresholds and the compressed inverse

The proofs in `Saddle/SpectralBridge.lean` apply directly to a bounded positive operator on a real Hilbert space. The two-threshold result also uses the constraint operator, the positive lower bound for $A$ on its support, the lower bound for $B$ on the orthogonal complement of its kernel, and the nonempty reduced unit sphere specified in the manuscript.

| Mathematical assertion | Lean declaration in the Saddle namespace | Scope |
|---|---|---|
| Closed high subspace at threshold $t$ | `powerThresholdSpace`, `powerThreshold_complete`, `powerThreshold_spec`, `powerThreshold_maximal` | For $t>0$, the subspace lies in the support of $A$, is invariant, has lower form $t$, and contains every invariant subspace with that lower form. |
| Upper estimate on the complementary low space | `positive_part_cut_witness`, `powerThreshold_low_norm`, `powerThreshold_low_form` | For $t\ge0$, every $x\perp E_t$ satisfies $\|Ax\|\le t\|x\|$. The proof constructs the positive part of $A-tI$ by uniform polynomial approximation on the real interval. |
| Threshold nesting | `powerThreshold_antitone` | Higher positive thresholds have smaller high subspaces. |
| Identification in eigenbasis coordinates | `finiteThreshold_projection`, `powerThreshold_eq_finite` | All finite-dimensional real Hilbert spaces. Coordinates at the threshold belong to the high space. |
| Identification with scalar spectral mass | `bounded_moments_iff_ae_le_one`, `powerThreshold_mem_iff_spectralMass` | For a finite scalar measure with the stated spectral support and polynomial moment identities, membership in $E_t$ is equivalent to zero mass on $(-\infty,t)$. |
| Two-threshold exclusion and endpoint envelope | `power_spectral_gap_exclusion`, `power_compressed_resolvent_envelope` | Both projection gaps come from the given operators on the reduced input space. The resolvent is a bounded two-sided inverse and obeys the displayed form inequalities. |
| Comparison-operator inverse chord, C07 | `inverse_chord_compression` | Under the form upper bound $C\le tI$ and compression lower bound $cI\le Q C\vert_N$, the norm of the compression of $(dI+sC)^{-1}$ is at most $(d+st-sc)/(d(d+st))$. The theorem accommodates a closed subspace of any dimension. |
| Least singular value, discussion 8.44 | `singularValues_eq_abs_eigenvalue_range`, `least_singularValue_signed` | For a symmetric operator on a real inner-product space of positive finite dimension, the smallest in-dimension singular value is the minimum of the absolute values of all signed eigenvalues. The proof uses Mathlib's singular values and holds for singular operators as well. |

The construction takes $L=\|A\|+1$, $T=((L+t)I-A)/L$, and defines $E_t$ by boundedness of $\|T^n x\|$. Convexity of the squared orbit norms implies contraction on the subspace of bounded orbits and yields its closedness. The scalar spectral theorem identifies the same subspace as the range of the closed high-interval projection. The Lean comparison with any scalar spectral measure explicitly lists the moment hypotheses. Construction of an entire countably additive, projection-valued Borel measure in arbitrary real Hilbert spaces remains outside this certificate. Both the canonical gap theorem and its low-side estimate construct the high subspace from the operator.

## Attribution of the real polynomial lemmas

`Saddle/RealPolynomialBridge.lean` adapts seven generic polynomial and resolvent facts from Andrew Knyazev's `lobpcg/math` repository at commit `ccafc693e1928ce52b4c688722c650e5da4f2f28`. The header reproduces the full upstream MIT license, including the 2026 copyright notice. Changes comprise imports, namespace, declaration spelling, a simplification needed by the pinned compiler and a documentation clarification. The argument using these facts to prove the low-space bound is in `SpectralBridge.lean`.

| Pinned upstream source | SHA-256 of full downloaded file |
|---|---|
| [BackwardError/CoreFramework.lean, lines 870–928](https://github.com/lobpcg/math/blob/ccafc693e1928ce52b4c688722c650e5da4f2f28/Inexact_Lanczos/Backward_error_improved/lean_certificate/BackwardError/CoreFramework.lean#L870-L928) | `49db9f9ddf0e1f10dc5a998b77aff604300726651978116a9515e25e8bc2aa74` |
| [BackwardError/LowerBounds.lean, lines 658–983](https://github.com/lobpcg/math/blob/ccafc693e1928ce52b4c688722c650e5da4f2f28/Inexact_Lanczos/Backward_error_improved/lean_certificate/BackwardError/LowerBounds.lean#L658-L983) | `e0cac7e7a19e1d09108d352419b509a5904ea707bc6ec0cce75c7d79379c33f7` |
| [BackwardError/BandProjector.lean, lines 199–222 and 249–295](https://github.com/lobpcg/math/blob/ccafc693e1928ce52b4c688722c650e5da4f2f28/Inexact_Lanczos/Backward_error_improved/lean_certificate/BackwardError/BandProjector.lean#L199-L295) | `f809d9c977cb1970321306479b89e8fa2f11bdb11e88737e81b840d68922dc48` |
| [MIT license](https://github.com/lobpcg/math/blob/ccafc693e1928ce52b4c688722c650e5da4f2f28/LICENSE) | `78852e2d5f1c1ace8bef34ac87de08b114091cd2058a9894c580878367e8d00d` |

## Verification

Both modules compile with the pinned Lean 4.36.0 toolchain and warnings treated as errors. The independent kernel checker replays both modules. The 32 public declarations in `SpectralBridge` and 7 in `RealPolynomialBridge` were checked separately with `#print axioms`. Their aggregate axiom inventory is `propext`, `Classical.choice` and `Quot.sound`. The project-wide verifier gives the inventory of private and generated declarations in its machine records.
