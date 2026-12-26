# Audit: declarations without a use

**Date:** 2026-12-25
**Scope:** all declarations of `QICLean/`

## Method

The references of every declaration were read from the compiled library. A declaration is listed when
no other declaration refers to it, when the blueprint, the paper-gap notes and the glossary do not
mention it, and when TNLean, NPTEnt, LGTLean and FTQCLean do not use it. Declarations used only by
listed ones are listed as well.

A theorem stated in a cited source was kept and is now cited in the blueprint: the properties of a
map read from its transfer matrix and the unitary conjugation of a transfer matrix (Wolf, Sections
2.3 and 2.4), the consequences of two local maxima in Yamagami's variables, and the vanishing of
an operator on the Laurent subalgebra. Also kept are the standard companions of a definition
(its value at zero, its transpose, the two sides of a symmetric statement).

## Removed

| Module | Removed | Remark |
|---|---|---|
| `Algebra/Kronecker/PauliString` | `Matrix.bitSign_ne_zero` |  |
| `Algebra/Matrix/MatrixAux` | `Matrix.re_star_dotProduct_mulVec_le_opNorm_sq` |  |
| `Algebra/Matrix/MatrixKernelRigidity` | `Matrix.span_range_gauge_eq_top` |  |
| `Algebra/Matrix/MatrixMulRange` | `Matrix.vecMulVec_mem_range_mulLeft_mulRight` |  |
| `Algebra/Matrix/MatrixRankBaseChange` | `Matrix.rank_add_card_le_of_mulVec_eq_zero`, `Matrix.rank_diagonal_add_two_le` |  |
| `Algebra/MatrixAlgebra/SkolemNoether` | `Matrix.linearMap_ne_zero_of_map_one` |  |
| `Algebra/Module/Subquotient` | `Submodule.subquotMapEquiv`, `Submodule.subquotTopEquiv` |  |
| `Algebra/PerronFrobenius/Idempotent` | `Matrix.IsIrreducible.pow_two_pos_of_pow_two_support_eq_pow_three_support` |  |
| `Algebra/PerronFrobenius/PerronVector` | `Matrix.IsPrimitive.exists_pos_eigenvector_one_of_pow_two_eq_pow_three`, `Matrix.IsPrimitive.exists_rowStochastic_diagonal_conj_of_pow_two_eq_pow_three`, `Matrix.diagonal_inv_mul_mul_diagonal_apply` | the module is deleted |
| `Algebra/PerronFrobenius/Substochastic` | `Matrix.exists_hadamard_self_pow_linfty_opNorm_lt_one`, `Matrix.exists_hadamard_self_pow_sum_row_lt_one`, `Matrix.hadamard_self_pow_apply_tendsto_zero`, `Matrix.hadamard_self_pow_tendsto_zero`, `Matrix.linfty_opNorm_hadamard_self_pow_le_one`, `Matrix.trace_hadamard_self_pow_tendsto_zero`, `Matrix.trace_pow_tendsto_zero_of_nonneg_le_hadamard_self` |  |
| `Algebra/Unitary/IsometricFrameEmbedding` | `Matrix.sigmaBlockRow`, `Matrix.sigmaBlockRow_conjTranspose`, `Matrix.sigmaBlockRow_conjugation`, `Matrix.sigmaBlockRow_isCoisometry`, `Matrix.sigmaBlockRow_mul_conjTranspose` |  |
| `Algebra/Unitary/MatrixGramConjugation` | `Matrix.commute_gram_ratio_of_gram_conj_eq`, `Matrix.gram_conj_eq_gram_conj_of_common_dressed_target`, `Matrix.gram_conj_eq_of_dressed_target`, `Matrix.smul_mul_nonsing_inv_mem_unitaryGroup_of_gram_eq_smul` | the module is deleted |
| `Algebra/Unitary/UnitaryFactorizationComparison` | `Matrix.isHermitian_of_mem_unitaryGroup_of_mul_self_eq_one` |  |
| `Analysis/FunctionalCalculus/PhaseContinuity` | `ConditionalMovement.SpectralPhase.renyi_phase_continuity`, `ConditionalMovement.SpectralPhase.reverse_overlap_moment` |  |
| `Analysis/FunctionalCalculus/SqrtHolder` | `Matrix.norm_polarPos_sub_le_sqrt` |  |
| `Analysis/Isometry/CoisometricCompression` | `Matrix.PosSemidef.trace_mul_mul_conjTranspose_eq_iff_of_mul_conjTranspose_eq_one`, `Matrix.PosSemidef.trace_mul_mul_conjTranspose_le_of_mul_conjTranspose_eq_one`, `Matrix.trace_conjTranspose_mul_mul_of_mul_conjTranspose_eq_one` |  |
| `Analysis/Isometry/SupportedIsometricCompression` | `Matrix.isometry_compression_conj_of_commute` |  |
| `Analysis/Metric/BallNet` | `Metric.segment_inter_closedBall_of_dist_eq_one` |  |
| `Analysis/Projection/Geometry` | `LinearMap.IsSymmetricProjection.re_inner_anticommutator_ge_neg_of_norm_apply_le`, `LinearMap.IsSymmetricProjection.re_inner_apply_apply_ge_neg_of_norm_apply_le`, `ProjectionGeometry.quadraticForm_sum_projections_of_finite_overlap`, `ProjectionGeometry.quadraticForm_sum_projections_of_finite_overlap_norm_bound`, `ProjectionGeometry.quadraticForm_sum_projections_of_finite_overlap_norm_bound_of_le`, `ProjectionGeometry.quadraticForm_sum_projections_of_finite_overlap_norm_bound_of_lt` |  |
| `Analysis/Projection/InjectiveRangeProjector` | `ContinuousLinearMap.injectiveRangeProjector_comp_sub_of_factorizations` |  |
| `Analysis/Projection/OverlapMatrix` | `Submodule.exists_norm_le_preimage_of_mem_iSup_of_lower_gram` |  |
| `Analysis/Projection/TwoProjectionCompression` | `Submodule.norm_starProjection_le_of_friedrichs_bound`, `Submodule.norm_starProjection_starProjection_le_of_friedrichs_bound`, `Submodule.norm_starProjection_starProjection_le_of_friedrichs_bound_of_mem` |  |
| `Analysis/Real/RenyiSlack` | `ConditionalMovement.RenyiSlack.weighted_phase_le` |  |
| `Analysis/Support/MatrixFamilySupportProjection` | `Matrix.exists_familySupport_isometry_of_exists_ne_zero` |  |
| `Analysis/TensorProduct/EuclideanFiberwiseMap` | `ContinuousLinearMap.hasEigenvalue_rightFiberwiseMap_iff` |  |
| `Analysis/TensorProduct/TensorProductContraction` | `ContinuousLinearMap.appendLeft`, `ContinuousLinearMap.appendLeft_apply`, `ContinuousLinearMap.appendRight`, `ContinuousLinearMap.appendRight_apply`, `ContinuousLinearMap.assocL`, `ContinuousLinearMap.assocL_tmul`, `ContinuousLinearMap.leftCommIso`, `ContinuousLinearMap.leftCommIso_tmul`, `ContinuousLinearMap.leftCommL`, `ContinuousLinearMap.leftCommL_tmul` | the module is deleted |
| `Analysis/TraceInequality/WeightedSesquilinear` | `Matrix.PosSemidef.re_trace_mul_conjTranspose_mul_self_nonneg` |  |
| `Channel/FixedPoint/DirectSum/TraceNonincreasingDirectSum` | `IsPositiveMap.tracePreserving_of_traceNonincreasing_of_fixed_product_span`, `Matrix.IsPositiveDirectSumMap.tracePreserving_of_traceNonincreasing_of_fixed_product_span`, `Matrix.IsTraceNonincreasingBetweenDirectSums`, `Matrix.IsTraceNonincreasingBetweenDirectSums.directSumExtension`, `Matrix.IsTracePreservingMap.isTracePreservingDirectSumMap_of_extension`, `Matrix.directSumTraceLinearMap`, `Matrix.isTracePreservingBetweenDirectSums_of_comp_of_traceNonincreasing`, `Matrix.isTracePreservingBetweenDirectSums_of_posSemidef` |  |
| `Channel/FixedPoint/MeanErgodic/LimitingGramMetric` | `Matrix.inverse_gramReshuffle_fixedPointProj_frobeniusEquivEuclidean_apply` |  |
| `Channel/Positive/PositiveSkolemNoether` | `Matrix.exists_unitary_conj_of_positive_bijective_multiplicative_matrix_linearMap` |  |
| `Channel/Semigroup/Basic` | `hasSum_expSemigroup_apply` |  |
| `Channel/Twirl/ComplementaryWeylTwirl` | `Matrix.norm_complementaryWeylTwirl_le`, `Matrix.norm_complementaryWeylTwirl_sub_le` |  |
| `Circuit/Party/Syntax/RestrictMonomial` | `QuantumCircuit.Party.Monomial.sources_restrict` |  |
| `Entropy/Relative/SupportIntegral` | `Matrix.relativeEntropyScalar_mul_overlap_normSq_eq_zero_of_kernel_le` |  |
| `Kraus/MixedMap/GaugeConstruction` | `Kraus.isInjective_conjugate` |  |
| `Kraus/NormalCommutant` | `Kraus.IsNormal.gram_eq_pos_smul_gram_of_common_dressed_target`, `Kraus.IsNormal.gram_eq_pos_smul_gram_of_gram_conj_eq`, `Kraus.IsNormal.gram_eq_pos_smul_one_of_gram_conj_eq` |  |
| `Kraus/Wielandt/ConfusabilityHigherCodim` | `Kraus.finrank_conjKrausSpan` |  |
| `Kraus/Wielandt/RankOne/BoundedWord` | `Kraus.biRectSpan`, `Kraus.biRectSpan_eq_range_of_wordSpan_eq_top`, `Kraus.biRectSpan_le_wordSpan`, `Kraus.exists_word_eigenvector` | the module is deleted |
| `Kraus/Wielandt/RankOne/Construction` | `Kraus.evalWord_pow_mem_wordSpan`, `Kraus.exists_eigenvector_of_wordSpan_eq_top`, `Kraus.exists_nonzero_trace_word_of_wordSpan_eq_top`, `Kraus.exists_rankOne_mem_wordSpan_block`, `Kraus.transposeFamily`, `Kraus.wordSpan_transposeFamily_eq_top_of_wordSpan_eq_top` | the module is deleted; `Kraus.vecMulVec_eigenvector_mem_wordSpan_of_isNormal` gives the matrices of rank one |
| `Kraus/Wielandt/RectangularSpan/Basic` | `Kraus.wielandt_lemma2b_conditional` | `Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue` |
| `Kraus/Wielandt/SpanGrowth/NonzeroTraceProduct` | `Kraus.exists_nonzero_trace_word`, `Kraus.exists_nonzero_trace_word_sharp` | `Kraus.exists_nonzero_trace_word_sharp_pos`, with the same length bound and a word of positive length |
| `ManyBody/Entropy/Filter/BufferedRectangleEntropy` | `ManyBody.exists_condEntropy_le_initialBuffer` |  |
| `ManyBody/Entropy/Filter/Regularized/DiagonalVariation` | `ManyBody.isMinOn_regularizedPatchDiagonalObjective`, `ManyBody.regularizedPatchDiagonalObjective`, `ManyBody.regularizedPatchDiagonalUpdate` | the module is deleted |
| `ManyBody/Entropy/Filter/Regularized/RadiusDerivative` | `ManyBody.absolutelyContinuousOnInterval_log_regularizedPatchMinimum_exp_neg` |  |
| `ManyBody/Entropy/Template/BoundaryEntropyAssembly` | `ManyBody.regionEntropy_le_boundary_of_birth_information_estimates`, `ManyBody.regionEntropy_le_boundary_of_neighborhood_information_estimates` |  |
| `ManyBody/Hamiltonian/InteractionPicture` | `Matrix.norm_interactionAverage_le` |  |
| `ManyBody/Hamiltonian/LocalTermTranslates` | `ManyBody.Interaction.chainTranslates_fin_zero_term` |  |
| `Representation/Bell/LabelDimensionRemainder` | `TensorPower.exists_roughLowerRemainder_threshold` |  |
| `Representation/Partition/Alternant` | `Partition.sum_weylFormula_add` |  |
| `Spectral/Eigenvalue/HermitianExtremalEigenvalues` | `Matrix.PosSemidef.commute_of_commute_pow` |  |
| `Spectral/Eigenvalue/MatrixSpectralDecomp` | `Matrix.PosSemidef.exists_eq_mul_conjTranspose_of_rank_eq` |  |
| `Spectral/Eigenvalue/WordAlgebra` | `WordAlgebra.aug_pow` |  |
| `Spectral/Jordan/FittingRange` | `Matrix.mem_range_toLin'_of_eigenvector`, `Matrix.mem_range_toLin'_pow_of_eigenvector`, `Matrix.mem_range_vecMulLinear_of_transpose_eigenvector`, `Matrix.mem_range_vecMulLinear_pow_of_transpose_eigenvector` |  |
| `Spectral/Projection/TwoForms` | `Matrix.PosSemidef.supportWhiteningInv_mul_supportWhitening`, `Matrix.PosSemidef.supportWhitening_posDef` |  |
