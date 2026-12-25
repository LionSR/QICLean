# The assertions of arXiv:1102.5170 against the library

Reeb, Kastoryano and Wolf, *Hilbert's projective metric in quantum information theory*, compared
with QICLean. The first column gives the numbers of the source; propositions, theorems,
corollaries, lemmas and Definition 3 share one counter. Names without a namespace are in
`ProperCone` or in `SemidefiniteProgram.HermitianMatrix`.

**How far this was checked.** The TeX source was read once in full. All numbers of this source cited
in Lean files and in the blueprint were compared with it and are correct. For entries called proved
the signature was read. The results marked "new" were added with this comparison and compiled. For
entries called missing, names and docstrings were searched with several keywords, so an unusual
name can have been overlooked. The arguments of the source were followed by hand; the numerical
entries of Appendix B on Werner states were not recomputed.

| Part | Proved | Narrower | Missing | Wrong or imprecise | Quoted from others |
|---|---|---|---|---|---|
| Section 2, basic concepts | 13 | 1 | 0 | 1 | 0 |
| Sections 3 and 4, base norms and contraction | 14 | 0 | 0 | 0 | 1 |
| Section 5, distinguishability | 6 | 0 | 3 | 1 | 1 |
| Section 6, fidelity and Chernoff exponent | 8 | 0 | 0 | 0 | 0 |
| Section 7, converse of Birkhoff's theorem | 1 | 0 | 0 | 1 | 0 |
| Appendices | 7 | 0 | 3 | 2 | 0 |
| total | 49 | 1 | 6 | 5 | 2 |

## Conventions of the comparison

- The library's distance takes values in \([0,\infty]\). A zero and a nonzero vector are at infinite
  distance, and two zero vectors at distance zero, as in the source.
- The factor \(\tanh(\Delta/4)\) is one at \(\Delta=\infty\).
- \(\Delta(T)\) is `projectiveDiameterNonzeroInputs`, the supremum over all nonzero cone elements.
- The base norm statements are proved for a closed convex cone with nonempty interior and a functional
  that is positive on its nonzero elements. This is the source's proper cone with a base.
- Statements about "all physical measurements" are the case of the positive semidefinite cone.

## Section 2

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| (4)–(7) | sup and inf of two cone elements; sup as an infimum; dual formulas | proved | `lowerRatio`, `upperRatio`, `lowerRatio_eq_sInf_positiveDualRatios`, `upperRatio_eq_sSup_positiveDualRatios`, `upperRatio_eq_inv_lowerRatio` |
| (8) | Hilbert's metric; symmetry, triangle inequality, zero exactly on rays, invariance under scaling | proved | `projectiveEDist` and `BirkhoffProjectiveGeometry` |
| after (8) | additivity on lines | proved | `projectiveEDist_projectiveSegment` |
| example | the positive orthant | proved | `projectiveEDist_nonnegative_pi_le_log_iff`, `lowerRatio_positive_pi_eq_at_min` |
| Prop. 1 | the formulas for the positive semidefinite cone | proved | `lowerRatio_eq_inv_norm_supportInvSqrt_or_zero`, `projectiveEDist_eq_log_norm_supportInvSqrt_or_top` |
| Cor. 2 | additivity on tensor products | proved | `projectiveEDist_reindex_kronecker`, for nonzero matrices, singular ones included (new). For a zero factor the printed sum can be infinite while both products vanish; this degenerate case is not meant |
| Def. 3, (11) | projective diameter | proved | `projectiveDiameterNonzeroInputs`, compared with the interior convention in `ProjectiveDiameterConventions` |
| Thm. 4, (12) | Birkhoff–Hopf theorem for the metric and for the oscillation | proved | `iSup_projectiveEDist_ratio_eq_projectiveContractionFactor`, `iSup_orderOscillation_ratio_eq_projectiveContractionFactor`, `isLeast_projectiveContractionFactor` |
| after Thm. 4 | submultiplicativity and powers | proved | `projectiveContractionFactor_comp_le_mul`, `projectiveContractionFactor_pow_succ_le` |
| after Thm. 4 | a unique fixed ray if a power has finite diameter | proved | `ProjectiveFixedRay` |
| Thm. 5 | spectral bound | proved | `norm_le_diameter_factor_of_complex_eigenpair` |
| after Thm. 5 | if a power has finite diameter, all other eigenvalues have modulus below one, also with algebraic multiplicity | narrower | the bound for the eigenvalues is Thm. 5 applied to the power; the algebraic multiplicity is not stated |
| Thm. 6 | Hilbert's metric is unique up to a monotone function | wrong or imprecise | pointwise strict contraction does not give continuity at zero: `pointwise_strictContraction_not_continuous_at_zero`. With uniform contraction: `exists_continuous_strictMono_edist_eq_projectiveEDist`. See `docs/paper-gaps/wolf_thm819_uniqueness_boundary_and_contraction_gap.tex` |
| Thm. 6, second part | the coefficient for Hilbert's metric is the smallest | proved | `projectiveEDist_contractionCoeff_le` |
| example | Ruskai's contraction of the trace norm | proved | `traceNorm_map_sub_le_projectiveDiameter` contains it, with a better factor |

## Sections 3 and 4

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| (15)–(18) | equivalent forms of the base norm; equality with \(e\) on the cone; negativity | proved | `isLeast_baseNorm`, `baseNorm_le_iff_mem_smul_convexHull`, `baseNorm_eq_iff`, `negativity_eq_zero_iff` (new) |
| example | the trace norm is the base norm of the positive semidefinite cone | proved | `baseNorm_psdCone`, `negativity_psdCone` (new) |
| examples | norms from separable and positive-partial-transpose cones in entanglement theory | quoted | definitions and references only |
| Prop. 7, (21), (22) | base norm and negativity against Hilbert's metric | proved | `negativity_sub_le_of_base`, `negativity_sub_le` (new) |
| (28)–(30) | the intermediate bounds | proved | `negativity_sub_le_of_base` (new); for states also `Matrix.traceDistance_le_sandwich_fraction` |
| Prop. 8 | contraction of negativities | proved | `negativity_map_le` (new) |
| Cor. 9 | contraction of base norm distances | proved | `baseNorm_map_le` (new); for states also `traceDistance_map_le_projectiveDiameter` |
| Prop. 10 | contraction by \(\tanh(\Delta/2)\) outside the cone | proved | `baseNorm_map_le_of_notMem` (new) |
| Cor. 11, (40), (41) | iterates reach the cone | proved | `pow_apply_mem_of_log_le` (new) |
| after Cor. 11 | the factors are optimal | proved | see Appendix C |
| Prop. 12 | the contraction coefficient is reached on pairs of extreme points | proved | `baseNorm_contraction_tfae` (new) |
| after Prop. 12 | second proof of Cor. 9; comparison of coefficients | proved | `baseNorm_map_le` |
| after Prop. 12 | monotonicity of the diameter in each cone | proved | `projectiveDiameterNonzeroInputs_le_of_le` (new) |
| Prop. 13 | negativity under non-deterministic operations | proved | `sum_mul_negativity_le` (new) |
| after Prop. 13 | strictness for a finite diameter | proved | the factor is `projectiveContractionFactor`, which is below one |

## Section 5

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| (47) | a set of measurements generates a proper cone | wrong or imprecise | false if the cone is not closed: `docs/paper-gaps/rkw11_distinguishability_cone.tex` |
| (48), (49) | the distinguishability norm is a norm | quoted | the source refers to the literature; for all effects it is the base norm |
| Thm. 14 | duality with the base norm | proved | `isGreatest_baseNorm`, `distinguishabilityNorm_effectInterval`, `isGreatest_effectInterval_apply` (new) |
| Cor. 15 | bound by Hilbert's metric | proved | `distinguishabilityNorm_sub_le` (new) |
| (64) | bound for the trace distance | proved | `traceDistance_le_projectiveContractionFactor` |
| (54)–(60) | the sets of all, separable, partially transposed and local measurements | missing | only the set of all measurements is treated, by `baseNorm_psdCone` and `distinguishabilityNorm_effectInterval` |
| data hiding example | norms and Hilbert distances of two Werner states for four sets of measurements | missing | only the trace norm part is elementary; the values for restricted measurements are quoted |
| Prop. 16 | contraction of distinguishability norms | proved | `distinguishabilityNorm_map_le`, `distinguishabilityNorm_map_le_of_effectInterval` (new) |
| after Prop. 16 | in (b) the condition \(M=\widetilde M\) cannot be dropped | missing | the source gives no example |
| Lemma 17(a), (c)–(f) | maps and their duals | proved | `map_mem_iff_comp_nonneg`, `comp_eq_iff_forall_eq_one`, `forall_base_map_iff`, `comp_mem_effectInterval` (new); (e) is contained in (a) |
| Lemma 17(b) | equal diameters of a map and its dual | proved | `projectiveDiameter_eq_of_inner_adjoint`, `Matrix.positiveMapProjectiveDiameter_traceAdjointMap` |

## Section 6

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| (66), (67) | the inequalities of Fuchs and van de Graaf | proved | `Matrix.one_sub_rootFidelity_le_traceDistance`, `Matrix.traceDistance_le_sqrt_one_sub_rootFidelity_sq` (new) |
| Prop. 18 | fidelity against Hilbert's metric | proved | `Matrix.sqrt_one_sub_rootFidelity_sq_le` (new) |
| proof of Prop. 18 | the fidelity is reached by measurements | proved | the inequality used is `Matrix.rootFidelity_le_sum_sqrt` (new) |
| (76)–(78) | the norm for grouped measurements | proved | `distinguishabilityNorm_groupedEffects` (new) |
| Prop. 19 | the same chain for restricted measurements | proved | `one_sub_measurementFidelity_le` (new) |
| before Prop. 20 | the quantum Chernoff theorem | proved | `Matrix.tendsto_chernoffErrorRate_iid` |
| Prop. 20 | \(\xi\le\mathfrak h/2\) | proved | `Matrix.neg_log_chernoffOverlapInf_le`, with \(\mathfrak h/4\) (new) |
| remark after Prop. 20 | conjecture \(\sqrt{1-q^2}\le\tanh(\mathfrak h/4)\) for the least overlap \(q\) | proved | `Matrix.sqrt_one_sub_chernoffOverlapInf_sq_le` (new) |

## Section 7

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| Thm. 21 | converse of Birkhoff's theorem for two pairs of states | proved | `Matrix.exists_isCPMap_map_pair_smul_iff_of_supports` (new); equal supports were known before |
| after Thm. 21 | realization of the map by a trace-preserving one with a flag | wrong or imprecise | the printed formula needs equal dimensions: `docs/paper-gaps/rkw11_printed_slips.tex`. Repaired: `Matrix.exists_isCPMap_trace_smul_add_eq` (new) |

## Appendices

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| (A1) | Hilbert distance of qubit states | proved | `Wolf.projectiveEDist_blochHermitian`, `Wolf.projectiveEDist_pauliHermitian` (new) |
| after (A1) | distance from the maximally mixed state; Euclidean trace distance | proved | `Wolf.projectiveEDist_blochHermitian_zero`, `Wolf.traceDistance_blochHermitian` (new) |
| Prop. 22 | equality for qubit maps exactly if unital or constant | proved | `Wolf.opNorm_le_projectiveContractionFactor_and_eq_iff` (new) |
| (A2), (A3), examples (a), (b) | other cones over the Bloch ball | missing | needs the distance for a general base |
| example (c) | a unital channel whose diameter becomes finite on a smaller cone | wrong or imprecise | the map is positive but not completely positive; one sign repairs it: `docs/paper-gaps/rkw11_printed_slips.tex`. The claim itself is not formalized |
| (B1)–(B3) | depolarizing channels: bounds and the case of a degenerate lowest eigenvalue | proved | `positiveMapProjectiveDiameter_le_of_affine_reference_outputs`, `positiveMapProjectiveDiameter_ge_of_affine_reference_diagonals`, `positiveMapProjectiveDiameter_eq_of_affine_reference_repeated_floor`, `DepolarizingProjective` |
| after (B3) | the trace-norm coefficient of a depolarizing channel is \(p\) | proved | immediate from \(T\rho_1-T\rho_2=p(\rho_1-\rho_2)\) |
| (B4) | the diameter for the cone of positive partial transposes is that of the partially transposed fixed point | missing | |
| Werner states | comparison of the two diameters | missing | needs (B4) and the spectra of the Werner states |
| App. C | \(\tanh(\Delta/4)\) is reached for every \(\Delta\) and all cones | proved | `exists_negativity_map_eq_tanh` (new) |
| App. C | \(\tanh(\Delta/2)\) is optimal | proved | `exists_lt_baseNorm_map` (new) |
| App. C, last display | explicit base norm ratio | wrong or imprecise | \(\cosh\Delta\) has to be \(\sinh\Delta\); the conclusion is correct: `docs/paper-gaps/rkw11_printed_slips.tex` |
