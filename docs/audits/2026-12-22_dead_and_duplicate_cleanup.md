# Audit: unused declarations, duplicated helpers and lint debt

**Date:** 2026-12-22
**Scope:** `QICLean/`, `scripts/`

## Summary

- 216 declarations with no reference in QICLean, TNLean, either blueprint or the
  documentation were deleted. None is cited by a `\lean{}` tag.
- The module `QICLean/Analysis/Order/RationalCertificate.lean`, with 48 declarations on
  weighted Gram and LDL certificates for rational matrices, was deleted as well. No module
  imported it, and no other text named it.
- 75 copies of a helper were merged into one shared declaration each.
- Unused hypotheses, unused local facts, deprecated names and numeric projections flagged
  by the linters were fixed.
- A second pass removed 87 further copies and 100 option lines, split the 21 proofs that switched
  off `linter.longDeclaration`, and gave every module a standard copyright header.
- A third pass emptied the namespace `TNLean`, removed second names of the same theorem and
  the import cycles between directories, and corrected stale references.
- A fourth pass removed 118 further unused declarations and 117 results of the search for zero-error
  capacity that later theorems contain.
- A fifth and a sixth pass replaced long proofs of standard facts by short ones and stated repeated
  arguments once.
- Net change in Lean sources: 761 files, +8,851/−15,884 lines in the first three passes, and 156
  files, +581/−5,761 lines in the fourth: a reduction of 12,213 lines.

Results with independent content that merely lack a user were kept; see the last section.

## Finding unused declarations

A search for the name misses lemmas that a tactic applies through an attribute (`@[simp]`, `@[grind]`,
`@[ext]`), and the constants of a proof term miss simp lemmas that hold by `rfl`. So:

- take the constants of all compiled proofs, and count the generated copies of a lemma, such as
  `isNear_zero._simp_1`, as uses of the lemma;
- also search the text of this library, the blueprint, the documentation and the libraries that
  depend on this one;
- keep a lemma with such an attribute when a dependent library uses the definitions in its
  statement, unless that library has been built without it;
- build the whole library after the deletion.

## Weakened hypotheses

The statements of all surviving declarations were compared with the previous ones: none
gained a hypothesis. These lost one that the proof never used:

- `stationaryCornerAdjointFixed_mul` no longer assumes trace preservation.
- `localRootChannel_commutator_of_forall_commute` and `localRootChannel_commutator` no longer
  assume `0 ≤ k` and `k ≤ 1`.
- `isCPMap_of_krausMapLM` and `transferMap_reindexPhysical_equiv` no longer assume decidable
  equality on `n`.
- `sum_character_inv_mul_character_translate` and
  `sum_character_inv_mul_character_translate_eq_zero` no longer assume that `V` is finite
  dimensional.
- 38 further statements, with ten private lemmas behind them, lose hypotheses that were written with
  a leading underscore because the proof did not use them, or that only served such an argument:
  `cornerCompressionExpand_invFun`, `strip_deriv_le_sinh_integral`, `diag_lieb_integrand_ae_eq`,
  `complementary_slackness`, `complementary_slackness_supports`, `le_of_pow_le_const_mul_pow`,
  `exists_geometric_order_polynomial_bound`, `cfc_rpowIntegrand₁₂_eq_resolvent`,
  `eomKyePairing_haAGamma_choiTypeMap`, `eomKyePairing_haAGamma_choiTypeMapFin`,
  `choiTypeMapFin_haAGamma_omegaVec_quadraticForm`, `tendsto_hiai_petz`,
  `q3_traceNorm_le_rpow_of_logarithmic_time`, `cfc_jensen_of_resolvent_representation`,
  `positiveMap_rpowIntegrand₁₂_jensen`, `heisenberg_dual_multiplicative`,
  `traceAdjointMap_stationarySupportCompression_fixed`, `cesaroMean_telescope`,
  `trace_one_sub_stationaryProj_mul_map_stationaryProj_eq_zero`,
  `mem_weightedCornerFixedPointsStarSubalgebra_iff_inverseSandwich`,
  `exists_instrument_of_isConvexDecomposition`, `compl_eigenvalue_norm_lt_one_of_primitive`,
  `petzOverlap_data_processing`, `petzOverlap_data_processing_nonpos`,
  `ker_conjTranspose_subset_of_schurComplement_posSemidef`,
  `generatorPreservesCompression_of_semigroupPreservesCompression`,
  `re_trace_posPart_map_le_of_scaledTrace`, `traceNorm_map_le_of_positive_of_scaledTrace`,
  `bridgePerm_fwdMid`, `hiai_petz`, `q3_exp_threshold_of_logarithmic_time`, `Steady.step_right`,
  `Steady.shift`, `integrable_and_integral_le_of_sum_le_pow`,
  `integrable_and_integral_le_of_weighted_growth`, `deformedConstraintProjection_comparison`,
  `sum_deformedConstraintProjection_comparison` and `ritzSubspace_isCloseTo_ground_of_trial_energy`.
  `IsPositiveMap.hasBoundedOrbits_of_posSemidef_orbit_bounded` holds for every linear map and is now
  `LinearMap.hasBoundedOrbits_of_posSemidef_orbit_bounded`. Seven blueprint statements were widened
  accordingly; the others still name the hypotheses their source states.

`traceNorm_map_sub_map_le_of_doeblin` (Wolf, Theorem 8.17) keeps its three unused hypotheses,
because they are part of the quoted statement.
`quadraticForm_sum_projections_of_cyclic_knabe` keeps its unused positivity hypothesis on the
numerator, because the statement is quoted from the literature and TNLean passes the argument.

## Removed files

- `QICLean/Analysis/Topology/TraceQuotientCoordinates.lean`: all 16 declarations
  (`traceQuotientProductCoordinates`, `leftIdealFrameAction`,
  `traceQuotientTripleColumns`, `traceQuotientLetterCoordinates` and the lemmas about them)
  were unused in both libraries.
- `scripts/migrate_region_vocabulary.py`, `scripts/migrate_region_vocabulary_modules.txt` and
  `scripts/migrate_region_vocabulary_names.txt`: the finished region-vocabulary migration.

## Unused declarations

The entries that carried a paper citation are proof steps or special cases of a surviving
result: the `three_one` lemmas for the first Choi map are the case `d = 3` of
`choiTypeMap_isPositiveMap_one`, the `rectSpan` and `fitting_nilpotent` lemmas are
intermediate steps of arXiv:0909.5347, Lemma 2(b), superseded by
`rectSpan_nilpIndex_strict_growth_of_isNormal`, and
`mem_specialOrthochronousLorentzGroup_iff` restated a definition.

| File | Removed |
|------|---------|
| `Algebra/Matrix/InvariantBlocks.lean` | `reindex_sigmaFiberEquiv_symm_eq_blockDiagonal'` |
| `Algebra/Matrix/MatrixAux.lean` | `linear_coeff_eq_zero_of_forall_quadratic_nonneg` (private), `not_lt_of_forall_pos_sq_inv_sq_nonneg` (private), `transvection_trace_filter` (private), `diagonal_two_filter_det` (private), `diagonal_two_filter_trace` (private), `ofReal_mul_re` (private), `offdiag_re_eq_zero_of_filtering_min` (private), `offdiag_im_eq_zero_of_filtering_min` (private), `diag_re_eq_of_filtering_min` (private), `scalar_of_filtering_min` |
| `Algebra/Matrix/MinkowskiCanonicalPair.lean` | `signedSipMatrix_isUnit`, `sipBasisTwo`, `sipBasisThree`, `sipBasisFour`, `sipBasisTwo_isUnit`, `sipBasisThree_isUnit`, `sipBasisFour_isUnit`, `sipBasisTwo_congr`, `sipBasisThree_congr`, `sipBasisThree_negative_congr`, `sipBasisFour_congr`, `sipMatrix_two_mul_realConjugatePairBlock`, `minkowskiMetric_isUnit`, `isMinkowskiSelfAdjoint_iff_mul_transpose_eq`, `blockDimensions`, `sum_blockDimensions` |
| `Algebra/StarSubalgebra/FiniteCStarStructure.lean` | `val_algebraMap` (private) |
| `Analysis/Exponential/TraceExpAlternatingSum.lean` | `traceCLM_apply` (private) |
| `Analysis/FunctionalCalculus/NormalizedRows.lean` | `effective_norm_le` |
| `Analysis/FunctionalCalculus/SpectralKronecker.lean` | `spectralFun_congr` |
| `Analysis/Majorization/VectorSubmajorization.lean` | `vectorSubmajorized` |
| `Analysis/Real/RecurrenceAmplification.lean` | `qubitRecurrence_le_one` |
| `Analysis/Real/UnitModulusPowerSum.lean` | `cesaro_geom_sum_one_tendsto_one` |
| `Analysis/Resolvent/Defect.lean` | `resB_mul_opB_add`, `opA_isHermitian` |
| `Analysis/TensorProduct/TensorProductContraction.lean` | `norm_comp_le_of_norm_le_one`, `comp_listSum`, `norm_appendRight_le`, `norm_appendLeft_le`, `norm_appendRight_one_le`, `norm_leftCommL_le`, `norm_assocL_le` |
| `Analysis/TraceInequality/EntropyHolder.lean` | `eigenvalues_unitary_conjugate` |
| `Analysis/TraceInequality/TraceCompression.lean` | `conjTranspose_mul_embedMatrix` |
| `Channel/ChoiTypeMap/Basic.lean` | `choiType_cyclic_reciprocal_three_one_amgm` (private), `choiType_cyclic_reciprocal_three_one_of_nonneg`, `choiTypeRankOneWeight_reciprocal_sum_three_one`, `choiTypeMap_vecMulVec_posSemidef_three_one`, `choiTypeMap_isPositiveMap_three_one` |
| `Channel/ChoiTypeMap/HaBlockTranspose.lean` | `haCyclicSucc_injective` (private) |
| `Channel/Entanglement/BipartiteChoi.lean` | `partialTransposeLeft_bipartiteTensor` |
| `Channel/Entanglement/BipartiteCopies.lean` | `keepCopySepOp_toKrausFamily`, `keepFirstBellPair_map_bellPairTarget` |
| `Channel/Entanglement/ChoiCertificate.lean` | `rectangularChoi_eq_iff`, `conjTranspose_conjVecTensorId_mul_rectangularChoi_mul` |
| `Channel/Entanglement/DistillationWitness.lean` | `partialTransposeRight_omegaProj_two` |
| `Channel/Entanglement/FiniteCopyDistillability.lean` | `quadForm_re_neg_iff_complexOrder_neg`, `isFiniteCopyUndistillable_iff_forall_pos` |
| `Channel/Entanglement/MaxEntangledOverlap.lean` | `maxEntangledOverlap_neg`, `maxEntangledOverlap_one`, `maxEntangledOverlap_le_one_of_posSemidef`, `maxEntangledOverlap_kronecker` |
| `Channel/Entanglement/SeparableOperation.lean` | `map_comp_eq` |
| `Channel/KrausMap/KrausRepresentation.lean` | `kraus_same_map_of_unitaryGroup_combination`, `kraus_same_map_of_exists_unitary_combination` |
| `Channel/LorentzNormalForm/Basic.lean` | `S_isUnit` |
| `Channel/LorentzNormalForm/SpinorCover.lean` | `mem_specialOrthochronousLorentzGroup_iff`, `lorentzRotationBlock_mul`, `boostSpinor_sq` |
| `Channel/LorentzNormalForm/SpinorExponential.lean` | `minkowskiQuadratic_rapidityMinkowski` |
| `Channel/PartialTrace/ConditionalSkewSetup.lean` | `suppPowFun_zero_add_ker`, `ker_mul_id` |
| `Channel/PartialTrace/MarginalPhaseSetup.lean` | `embedF_sub` |
| `Channel/Positive/AmplitudeDamping.lean` | `centeredQubit_trace` (private) |
| `Channel/Recovery/PetzProductReference.lean` | `cfcSqrt_maximallyMixedOn_kronecker` (private) |
| `Channel/Schmidt/SurprisalMoment.lean` | `mul_exp_neg_log_eq_rpow` |
| `Channel/Semigroup/HamiltonianIndependentContractivity.lean` | `A_cube` (private) |
| `Channel/Semigroup/WeightedLoweringContractivity.lean` | `ground_mem_invariant` |
| `Circuit/Model/Distillation.lean` | `isTracePreservingClass_closureClass`, `isTracePreservingClass_isSeparableTPChannelClosure`, `isTracePreservingClass_isBipartiteLOCCClosure`, `minDistillationError_eq_top_of_empty` |
| `Circuit/Model/HashingDistillation.lean` | `card_hashSchedule_pos` (private) |
| `Circuit/Party/Compression/GateExpansion/Transfer.lean` | `norm_transferMatrix_le` |
| `Circuit/Party/Compression/PartialExpansion/Choices.lean` | `choiceAt_gate` |
| `Circuit/Party/Compression/PartialExpansion/SourceOrder.lean` | `sourceVectorAt_gate`, `sourceAt_gate_of_not_isTouched` |
| `Circuit/Party/Compression/PhysicalReadout/Sides.lean` | `norm_exteriorSideReadout_le_one`, `toEuclideanLin_exteriorSideReadout_apply` |
| `Circuit/Party/Compression/SourceReplacement/Density.lean` | `selectedPartialSlots_map_allSourceSlotEquiv` (private) |
| `Circuit/Party/Effect/Replacement.lean` | `replacement_done`, `replacement_localOp`, `replacement_localOps` |
| `Circuit/Party/Effect/Resources.lean` | `participation_replacement` |
| `Circuit/Party/Original/Approximation.lean` | `monomialCount_rescaledOriginal` |
| `Circuit/Party/Original/Basic.lean` | `gateCount_toEffectCircuit` |
| `Circuit/Party/Original/Sequence.lean` | `op_chainStep_zero`, `op_chainStep_succ_self`, `isLocal_chainStep_succ_of_gt`, `chainVec_zero` |
| `Circuit/Party/Source/Inventory.lean` | `ofSlots_bases` |
| `Circuit/Party/Source/Locations.lean` | `endpoints_gate`, `branchCoefficient_gate`, `branchCoefficient_comp_inl`, `branchCoefficient_comp_inr`, `slotCount_frame`, `endpoints_frame`, `branchLabels_frame`, `branchCoefficient_frame`, `leftBasis_gate`, `rightBasis_gate`, `sourceDims_gate`, `leftBasis_frame`, `rightBasis_frame`, `sourceDims_frame` |
| `Circuit/Protocol/WeightedGHZ.lean` | `const_zero_ne_one` (private) |
| `Entropy/Conditional/ConditionalEntropy.lean` | `partialTraceRight_sum` |
| `Entropy/Conditional/MarginalPhaseSingular.lean` | `affF_zero`, `cfcC_hatFun_eq_spectralFun` |
| `Entropy/Conditional/MovementEstimate.lean` | `coefficientVector_eq_zero_iff` |
| `Entropy/Markov/MarkovDilation/Basic.lean` | `blockDilation_fixedEnv_apply_support_complement` |
| `Entropy/Typical/TypicalSet.lean` | `typicalMass_nonneg`, `typicalMass_le_one` |
| `Kraus/Injectivity.lean` | `nonempty_of_isInjective` |
| `Kraus/Wielandt/RankOne/Construction.lean` | `cumulativeSpan_transposeFamily_eq_top_of_cumulativeSpan_eq_top`, `vecMulLinearMap`, `rowSpreadSpan`, `vecMul_evalWord_ofFn_eq_evalWord_transposeFamily_mulVec` (private), `rowSpreadSpan_eq_vectorSpreadSpan_transpose`, `map_wordSpan_eq_rowSpreadSpan`, `exists_wordSpan_vecMul_eq_pi_single`, `rowSpreadSpan_eq_top_of_cumulativeSpan_eq_top_of_eigenvector_transpose`, `vecMulVec_pi_single_mem_wordSpan_of_rankOne`, `wordSpan_eq_top_of_vectorSpreadSpan_eq_top_of_rankOne` |
| `Kraus/Wielandt/RectangularSpan/Growth.lean` | `nilpIndex_toLin'_le_dim` (private), `mulLeft_mem_rectSpan_pow_succ`, `rectSpanLeftStep`, `rectSpanLeftStep_injective`, `rectSpan_finrank_mono`, `rectSpanLeftStep_surjective_of_finrank_eq` |
| `Kraus/Wielandt/RectangularSpan/Universality.lean` | `wielandt_unconditional_sharp_of_strict_growth`, `rectSpan_leftStep_image_eq_of_finrank_eq`, `rectSpan_eq_mulLeft_image_of_finrank_eq` |
| `Kraus/Wielandt/RectangularSpan/UniversalityAux/Basic.lean` | `pow_mem_wordSpan`, `eigenvector_mem_range_toLin_pow`, `vecMulVec_eigenvector_mem_wordSpan` |
| `Kraus/Wielandt/RectangularSpan/UniversalityAux/Sharp.lean` | `range_mulLeft_pow_nilpIndex_eq`, `vecMulVec_eigenvector_sharp_of_rectSpan` |
| `Kraus/Wielandt/SpanGrowth/AlgebraSpan.lean` | `evalWord_mem_algSpan`, `wordSpan_le_algSpan_toSubmodule`, `cumulativeSpan_le_algSpan_toSubmodule` |
| `Kraus/Wielandt/SpanGrowth/CumulativeSpan.lean` | `evalWord_ofFn_succ`, `wordSpan_succ_le_mul` |
| `Kraus/WordSpan.lean` | `wordSpan_eq_of_range_eq` |
| `ManyBody/Entropy/Filter/Chain.lean` | `localLift_update_self` |
| `ManyBody/Replica/BandMetric/OldLeafIntegral.lean` | `oldFourierCoherentIntegral_eq_leafFourierCoherentIntegral` |
| `ManyBody/Replica/BandMetric/SymmetricMetric.lean` | `symBandMetric_mul`, `whiten_symBandMetric` |
| `ManyBody/Replica/BandMetric/Transport.lean` | `transportEntropyExponent_eq`, `transportEnergyExponent_eq` |
| `ManyBody/Replica/Configuration/GoodCopyFactorization.lean` | `card_good_coordinates` (private) |
| `ManyBody/Replica/Metric/MarkedRatioInverse.lean` | `sum_branchWeight_snd` |
| `ManyBody/Replica/Metric/Similarity.lean` | `commute_labelObservable_first_of_disjoint` |
| `ManyBody/Sites/Config.lean` | `complementEquiv_apply` |
| `ManyBody/Sites/Lattice/SnakeOrder.lean` | `snakeEquiv_mem_snakePrefix` |
| `ManyBody/Sites/Relabel.lean` | `sitePermOp_mul_mul_conjTranspose_regionExpectation` |
| `ManyBody/Sites/ReplicaSwap.lean` | `replicaSwap_empty` (private) |
| `Probability/Haar/Projection.lean` | `ofLp_unitaryAction`, `ofLp_starAction` |
| `Representation/Coherent/InjectionPoly.lean` | `placeOp_add`, `injectionAverage_add`, `coherentExpect_add` |
| `Representation/Coherent/Symbol.lean` | `mul_symProj_of_permOp_mul` |
| `Representation/Partition/HookRecursion.lean` | `hookFormula_eq_zero_of_shiftedPart_eq` |
| `Representation/Partition/ReplicaGammaIntegral.lean` | `measurable_monomial` |
| `Representation/Permutation/PermutationRepresentation.lean` | `invStar_add` |
| `Representation/SchurWeyl/BranchingPieri.lean` | `slice_add`, `slice_smul` |
| `Representation/SchurWeyl/ExteriorPieri.lean` | `sliceR_add` |
| `Representation/SchurWeyl/Lift.lean` | `multSpace_ne_bot_of_lift` |
| `Spectral/Eigenvalue/NumericalRange.lean` | `vectorExpectation_zero` (private) |
| `Spectral/Jordan/FittingRange.lean` | `fitting_nilpotent_bound`, `fitting_nilpotent_pow_eq_zero`, `mapsTo_range_pow`, `ker_restrict_range_pow_eq_bot`, `isUnit_restrict_range_pow`, `isUnit_restrict_range_toLin'_pow` |
| `Spectral/Projection/TwoForms.lean` | `mul_eq_self_of_add_eq_isStarProjection_right`, `eq_self_mul_of_add_eq_isStarProjection_right`, `spectralProjectionGE_zero_mul_left_mul_one_sub_eq_zero`, `spectralProjectionGE_zero_mul_right_mul_one_sub_eq_zero`, `supportWhitening_mul_mul_supportWhitening_of_le`, `supportWhitening_eq_inv_sqrt`, `supportWhiteningInv_eq_sqrt`, `sub_kronecker_eq` (private), `twoFormSplit_quad_zero_eq_add`, `twoFormSplit_quad_one_eq_add`, `twoFormSplit_left_le`, `twoFormSplit_right_le` |

## Merged copies

| Kept | Removed copies |
|------|----------------|
| `bot_zero_of_typeI_coord` | `bot_zero_of_typeII_coord` (`ConfusabilitySixDimCodimThirteen`) |
| `discardRightBipartiteCircuit` | `discardRightCircuit` (`OperationalDistillability`) |
| `dyadicNeighborhood_exists_dist_le` | `exists_dist_le_of_mem_closure_dyadicNeighborhood` (`DistanceLayers`) |
| `evalWord_ofFn_one_eq` | `evalWord_ofFn_one` (`Universality`) |
| `exists_block_ker_vec` | `exists_two_block_ker_vec` (`ConfusabilityGramEightFourDimThreeScalar`) |
| `exists_mulVec_ne_zero` | `exists_mulVec_ne_zero_bf` (`ConfusabilityBilinearFlag`), `exists_mulVec_ne_zero_fp` (`ConfusabilityFlagProduct`), `exists_mulVec_ne_zero_fsp` (`ConfusabilityFullSpanProduct`) |
| `exists_unitary_diag_of_commute_hermitian` | `exists_unitary_diag_of_commute_hermitian'` (`ConfusabilityBlockVanishing`) |
| `finrank_conjKrausSpan` | `finrank_conjKrausSpan_eq_fp` (`ConfusabilityFlagProduct`) |
| `finrank_eq_of_conjTranspose_iff` | `finrank_eq_of_conjTranspose_iff_as` (`ConfusabilityAsymmetricSlice`), `finrank_eq_of_conjTranspose_iff_dc` (`ConfusabilityDualCompression`), `finrank_eq_of_conjTranspose_iff_fp` (`ConfusabilityFlagProduct`), `finrank_eq_of_conjTranspose_iff_fr` (`ConfusabilityFullRankForcing`), `finrank_eq_of_conjTranspose_iff_gs` (`ConfusabilityGrassmannSlice`), `finrank_eq_of_conjTranspose_iff_kc` (`ConfusabilityKernelCompression`), `finrank_eq_of_conjTranspose_iff_os` (`ConfusabilityOutputSupportCompression`), `finrank_eq_of_conjTranspose_iff_ts` (`ConfusabilityTwoShotSlice`) |
| `finrank_map_add_inf_ker` | `finrank_map_add_inf_ker_fp` (`ConfusabilityFlagProduct`), `finrank_map_add_inf_ker_fr` (`ConfusabilityFullRankForcing`), `finrank_map_add_inf_ker_tp` (`ConfusabilityTwoShotProjection`) |
| `finrank_map_of_inj` | `finrank_map_of_inj_bf` (`ConfusabilityBilinearFlag`), `finrank_map_of_inj_tp` (`ConfusabilityTwoShotProjection`) |
| `finrank_orth_conjKrausSpan_inf_range_mulLeft_eq` | `finrank_orth_conjKrausSpan_inf_range_mulLeft_eq_six` (`ConfusabilityFullRankForcing`) |
| `finrank_orth_inf_range_rectTwoSidedMul_eq` | `finrank_orth_inf_range_rectTwoSidedMul_t2` (`ConfusabilitySixDimCodimThirteen`), `finrank_orth_rect_add_map_eq_nine_el` (`ConfusabilitySixDimThirteenExactLock`), `finrank_orth_rect_add_map_eq_nine` (`ConfusabilitySixDimThirteenLeftKernel`), `finrank_orth_conjKrausSpan_inf_rect_eq_nine` (`ConfusabilitySixDimTwelveBlockLock`) |
| `forall_isTP_discardRightBipartiteCircuit` | `forall_isTP_discardRightCircuit` (`OperationalDistillability`) |
| `inj_on_range_of_mul_proj_zero_rank` | `inj_on_range_of_mul_proj_zero_rank_bf` (`ConfusabilityBilinearFlag`), `inj_on_range_of_mul_proj_zero_rank_bp` (`ConfusabilityBilinearProduct`), `inj_on_range_of_mul_proj_zero_rank_kc` (`ConfusabilityKernelCompression`), `inj_on_range_of_mul_proj_zero_rank_os` (`ConfusabilityOutputSupportCompression`), `inj_on_range_of_mul_proj_zero_rank_tp` (`ConfusabilityTwoShotProjection`) |
| `inlined` | `filter_le_eq_insert_filter_lt` (`Subquotient`) |
| `isUnit_of_forall_mulVec_eq_zero` | `isUnit_of_forall_mulVec_eq_zero_t2` (`ConfusabilityTypeIIPencilCoords`) |
| `mem_orth_twoCopyOutputSupport_iff` | `mem_orth_twoCopyOutputSupport_iff_tp` (`ConfusabilityTwoShotProjection`) |
| `not_slice_five_five` | `not_slice_five_five_gs` (`ConfusabilityGrassmannSlice`) |
| `physicalRegionExchange` | `physicalExchange` (`GoodConfigurationMergeMoment`) |
| `prod_ofFn_smul` | `prod_ofFn_smul` (`Temperature`) |
| `proj_mul_eq_self_of_col_mem_range` | `proj_mul_eq_self_of_col_mem_range_bf` (`ConfusabilityBilinearFlag`), `proj_mul_eq_self_of_col_mem_range_fr` (`ConfusabilityFullRankForcing`), `proj_mul_eq_self_of_col_mem_range_os` (`ConfusabilityOutputSupportCompression`), `proj_mul_eq_self_of_col_mem_range_tp` (`ConfusabilityTwoShotProjection`) |
| `rank_mul_eq_of_range_eq` | `rank_mul_eq_of_range_eq_tp` (`ConfusabilityTwoShotProjection`) |
| `rank_one_mat` | `rank_one_mat_as` (`ConfusabilityAsymmetricSlice`), `rank_one_mat_bf` (`ConfusabilityBilinearFlag`), `rank_one_mat_bp` (`ConfusabilityBilinearProduct`), `rank_one_mat_dc` (`ConfusabilityDualCompression`), `rank_one_mat_kc` (`ConfusabilityKernelCompression`), `rank_one_mat_os` (`ConfusabilityOutputSupportCompression`), `rank_one_mat'` (`ConfusabilitySharpBounds`), `rank_one_mat_ts` (`ConfusabilityTwoShotSlice`) |
| `rank_one_sub_idem` | `rank_one_sub_idem_bf` (`ConfusabilityBilinearFlag`), `rank_one_sub_idem_bp` (`ConfusabilityBilinearProduct`), `rank_one_sub_idem_dc` (`ConfusabilityDualCompression`), `rank_one_sub_idem_fp` (`ConfusabilityFlagProduct`), `rank_one_sub_idem_fr` (`ConfusabilityFullRankForcing`), `rank_one_sub_idem_kc` (`ConfusabilityKernelCompression`), `rank_one_sub_idem_os` (`ConfusabilityOutputSupportCompression`), `rank_one_sub_idem_tp` (`ConfusabilityTwoShotProjection`) |
| `rank_sub_proj_eq` | `rank_sub_proj_six` (`ConfusabilitySixDimThirteenRightKernel`) |
| `re_inner_toEuclideanLin_eq_dotProduct` | `re_inner_matrix_eq_dotProduct` (`MeanTreeProjectionUpper`) |
| `slice_bound_of_rank_seven_seven` | `slice_bound_seven_seven_gs` (`ConfusabilityGrassmannSlice`) |
| `slice_swap_finrank` | `slice_swap_finrank_gs` (`ConfusabilityGrassmannSlice`) |
| `succShot_slice_rank_stats` | `succShot_slice_rank_stats_fr` (`ConfusabilityFullRankForcing`) |
| `tensorPowMatrix_one` | `tensorPowMatrix_one_dc` (`ConfusabilityDualCompression`) |
| `twoShot_dim_sum_slices` | `twoShot_dim_sum_slices_gs` (`ConfusabilityGrassmannSlice`) |
| `two_lt_rank_of_mem_confusabilitySpan_of_twoShot_eq_eight` | `two_lt_rank_of_mem_confSpan_twoShot_eight_fifteen` (`ConfusabilityTwoShotEightFifteenLock`) |

Five helpers merged here were replaced in later passes by general rank and dimension lemmas and are
no longer listed.

## Second pass

- **Copies.** 87 further declarations restated a definition or lemma of the library or of Mathlib.
  Where no common import held the original, one copy moved to a module below all its users:
  `Algebra/Matrix/MatrixAux.lean`, `Analysis/Norm/MatrixToEuclidean.lean`,
  `Analysis/TraceNorm/JordanSupport.lean`, `Analysis/FunctionalCalculus/TraceCFC.lean`,
  `Spectral/Jordan/JordanBasis.lean` or `Channel/Choi/RectangularChoi.lean`. The eight copies of
  the lemmas on one on-site layer of a bipartite circuit are now in
  `Circuit/Model/BipartiteCircuit.lean`. Two lemmas lost their last use this way and were deleted.
- **Definitions under two names.** These pairs had the same body, and the first name is gone:
  `embedMatrix` and `coordinateInclusion`; `hermitianDouble` and `hermitianDilation`, now in
  `Algebra/Hermitian/HermitianDilation.lean`; `kroneckerRamp` and `spectralCornerRamp`, now in
  `Analysis/Calculus/SpectralCornerRamp.lean`; `diagonalMarginalPurification` and `schmidtVector`;
  `diagonalMarginalQuarter` and `probabilityQuarter`; `twoCount` and `twoMarkerCoefficient`;
  `rightMiddleSlice` and `bipartiteSlice`; `singleSiteOutcome` and
  `singleSiteMeasureLayerIndexEquiv`, now in `Circuit/Model/QCcc.lean`.
- **Long proofs.** The 21 proofs above 200 lines of code that carried
  `set_option linter.longDeclaration false` are divided into private lemmas and the option is
  gone. `Circuit/Model/FlagSelectionDistillation.lean` passed the limit on module length and was
  divided; its second half is `Circuit/Model/FlagSelectionSuperadditivity.lean`.
- **Options.** 67 lines in 17 modules of `ManyBody/` set options that the package configuration
  already sets. 12 overrides of heartbeats, instance size or transparency were no longer needed.
- **Imports.** 13 modules no longer import all of `Mathlib.Tactic`.
- **Headers.** 41 modules lacked an `Authors:` line and 15 had a header the header linter rejects.
  All now have the standard header. Statements about the origin of a file, such as the list of
  proofs adapted from openai/math in `Probability/Gaussian/Basic.lean`, moved unchanged into a
  Provenance section of the module docstring.

## Third pass

- **The `TNLean` namespace.** 142 declarations were still in the namespace `TNLean`, left from
  the extraction of this library. TNLean's Lean sources use none of them. They moved as follows:
  the five modules on vector majorization and doubly substochastic matrices to `Majorization`;
  `TNLean.Klein` to `KleinInequality`; `TNLean.RelativeEntropyConvexity` to
  `RelativeEntropyConvexity`; the sandwiched Rényi traces and `RelativeModularHalfMoment` to
  `Entropy`; `trace_rpow_concave` and `trace_rpow_convex` to `Matrix`; `MatrixCLM` and
  `IsCompact.convexHull` to the root.
- **Copies found by comparing statements.** `Matrix.frobenius_norm_sq_eq_sum`, proved in five
  modules, is in `Algebra/Matrix/MatrixAux.lean`. The probability simplex, defined in five modules,
  is `probabilitySimplex` in `Analysis/Optimization/ProbabilitySimplex.lean`. `Wolf.QubitMatrix`
  and `Wolf.QubitMap` are stated once, in `Channel/LorentzNormalForm/QubitNormalForm.lean`.
- **Second names of a theorem.** These are gone, with the surviving name on the right:

  | Removed | Kept |
  |---------|------|
  | `hayashi_ssa_equality_characterization_forward` (root), `Entropy.exists_quantumMarkovDecomposition_of_ssaEquality` | `Matrix.hayashi_ssa_equality_characterization_forward` |
  | `Entropy.isSSAEquality_of_quantumMarkovDecomposition` | `hayashi_ssa_equality_characterization_reverse` |
  | `Matrix.product_marginal_support`, `mulVec_eq_zero_of_kronecker_marginals_mulVec_eq_zero` | `Matrix.PosSemidef.productMarginals_kernel_le` |
  | `Entropy.Matrix.PosSemidef.nonempty_of_trace_eq_one` | `Matrix.nonempty_of_trace_eq_one` |
  | `ProjectiveRepresentation.norm_factorSystem` | `ProjectiveRepresentation.norm_factor_eq_one_of_unitary` |
  | `ProjectiveRepresentation.circlePhaseInclusion_eq` | `ProjectiveRepresentation.circlePhaseInclusion_eq_of_unitary` |
  | `Entropy.ConditionalSkew.unitY`, `Entropy.ConditionalSkew.unitY_contraction` | `unitP` and its lemma |

- **Private copies of a public lemma.** Found by comparing the names of private lemmas with the
  public ones. The private copies of `EuclideanSpace.norm_toLp_comp_equiv` (two),
  `Matrix.isHermitian_sum`, `Matrix.norm_toEuclideanLin_apply_le`,
  `Matrix.IsHermitian.isStarProjection_supportProj`, `Matrix.IsHermitian.posPart_eq_cfc`,
  `Kraus.dotProduct_star_self_eq_sum_norm_sq` and `CFC.rpow_eq_cfc_real` are gone.
  `Kraus.gaugePhaseEquiv_of_gauged_intertwining` and
  `SchwarzMap.linear_eq_zero_of_quadratic_nonneg` were each proved twice, once privately in a
  module below the public one; one public proof is left, in the lower module.
- **Further unused declarations.** `Entropy.abs_re_inner_sub_conj_localLift_le` and
  `Entropy.abs_re_inner_sub_chain_conj_le` (`ManyBody/Entropy/Filter/ChainEnergy`),
  `Kraus.gauged_intertwining_core` (`Kraus/MixedMap/GaugeConstruction`) and
  `Matrix.posSemidef_of_kernel_lift`. The first two were cited by one blueprint lemma that nothing
  used; it is gone as well.
- **Local instances.** About 85 local `DecidableEq` instances on configuration spaces in
  `ManyBody/Replica` and `Representation/Replica` restated what instance search finds. The few
  that remain are on nested products where the search exceeds its size limit.
- **References.** Module docstrings named about 55 modules by their path before the extraction or
  before a later move; they now name the present module. Notes on the origin of a file keep the
  old path, since it refers to TNLean at the stated commit.
- **Paper-gap notes.** `scripts/blueprint_decls.py` now also checks the declarations that
  `docs/paper-gaps/*.tex` cite; TNLean's script already did. About twenty notes cited declarations
  or modules under former names and were corrected. Issue and pull-request numbers of TNLean linked
  to this repository; they now link to TNLean. `cpsv16_unit_weight_rfp_scale_tension` and
  `cpsv16_zcl_canonical_form_normalization` still called the implication (ii)⇒(iv) of Theorem 4.9 of
  arXiv:1606.00608 open, although `cpgsv17_pf_rank_one` records its counterexample; the three notes
  now agree.
  `cpgsv17_pf_rank_one` is reduced from 1,924 to 848 lines: it described each stage of the search
  for a counterexample to Lemma C.5 and cited declarations that TNLean has removed. It now gives
  the failing step, the sufficient conditions, the normal case, and the five-letter counterexample
  in the general case.
- **Import cycles between directories.** The import check kept a list of five directories whose
  subdirectories imported each other in a cycle: `Circuit/Party`, `Circuit/Party/Compression`,
  `ManyBody/Entropy`, `ManyBody/Replica` and `ManyBody/Sites`. The list is gone, and a cycle is now
  an error in every directory. These modules moved:

  | From | To |
  |------|----|
  | `Circuit/Party/Original/Basic` | `Circuit/Party/Syntax/OriginalCircuit` |
  | `Circuit/Party/Compression/SourceSampling/Approximation` | `Circuit/Party/Compression/SamplingTheorem` |
  | `ManyBody/Sites/Dyadic/DistanceLayers` | `ManyBody/Sites/Template/DistanceLayers` |
  | `ManyBody/Entropy/Typical/PlaneMarginalTails` | `ManyBody/Entropy/Filter/PlaneMarginalTails` |
  | `ManyBody/Replica/Metric/RegionalReplicaMetric`, `…/RegionalReplicaMetricRegions` | `ManyBody/Replica/Configuration/…` |
  | `ManyBody/Replica/Symbol/CoherentLog` | `Representation/Coherent/CoherentLog` |
  | `ManyBody/Replica/Symbol/CoherentMeasure` | `Representation/Coherent/SphereMeasure` |

  Seven lemmas on label observables moved from `ManyBody/Replica/Metric` to
  `Representation/Permutation`, and `symDim` and `realCoherentIntegral` to
  `Representation/Coherent/Measure`: none of them mentions sites. `Channel/Semigroup/LindbladForm/
  TraceBridge` is now `TracePreservation`.
- **Comments on the origin of a notion.** About twenty modules called notions of this library
  TNLean's. They now name the module that defines the notion.
- **Layer document.** `docs/library_layers.md` listed module counts of November, of which nine in
  ten were out of date, and the history of the reorganization. It now describes the present
  directories only.

## Fourth pass

- **Unused auxiliary results.** 118 further declarations without a user in QICLean or TNLean were
  deleted. About 25 of them were weaker than a theorem that is kept, for instance the Birkhoff
  corollaries for doubly substochastic matrices, the singular value decomposition of an invertible
  transfer matrix, and `Matrix.exists_starAlgEquiv_of_algEquiv_matrix`. The existential forms
  `RelativePinBound` and `SplitSkewBound` of two hypotheses of the replica transport theorem are
  gone with the theorems stated for them; the theorems with explicit constants are kept.
- **Zero-error capacity.** The modules `Kraus/Wielandt/Confusability*` recorded each stage of the
  search for the regularized form of Theorem 2 of arXiv:0909.5347. 117 declarations are gone:
  - the forms for a power \(E^n\) of a positivity-improving map, which are the theorem for the
    blocked family \(K^{[n]}\), by `Kraus.transferMap_block`;
  - bounds on \(\dim S(K)\) that restate the bound on \(\dim S(K)^\perp\);
  - results for codimension 7, 9, 12 and 27, for \(D \le 3\), \(D \le 4\) and \(D \le 6\), and
    for Kraus rank 14 and 18, which later theorems of the same modules contain.

  `Kraus.rank_bounds_of_twoShot_ortho` now also gives rank at least five for both witnesses, and
  is proved from the determinantal bound alone. The elementary dimension bounds that preceded the
  determinantal bound are gone. The remaining contents of `ConfusabilityLowDim` and
  `ConfusabilityTwoShotBound` moved to `ConfusabilityKrausRankBound` and `ConfusabilityHigherCodim`.
  Each module docstring listed the progress of the whole search; it now states what the module
  proves. The paper-gap note `spwc10_zero_error_capacity` is reduced from 2,488 to 126 lines: the
  source statement, what is proved, the open window, and the known restrictions on it. The
  blueprint keeps the proofs.

## Fifth pass

This pass looked for long proofs of results that have a short one, and for arguments repeated inside
proofs. Statements changed only by losing hypotheses or by covering more cases.

| Result | Present proof |
|--------|---------------|
| Wolf, Chapter 1, extension of completely positive maps from operator systems | Krein's extension theorem for a positive functional on a finite direct sum of matrix algebras, `Submodule.exists_nonneg_extension`; the separate theorem for one summand is gone |
| Wolf Propositions 1.6 and 5.1, Theorems 5.5 and 5.6 | simultaneous diagonalization of commuting normal matrices |
| Wolf Theorem 6.16, structure of cycles | on the asymptotic image, the map and its inverse are Schwarz maps in block coordinates and hence star-automorphisms. Two theorems, for a Schwarz map and for a map with a Schwarz trace adjoint, replace one that assumed both |
| Wolf Theorems 7.1 and 7.2, Propositions 7.2 to 7.4 and 7.6, Corollary 7.2 | one theory of the exponential series and of continuous semigroups in a Banach algebra; the trace condition on a generator is stated once for every drift |
| Wolf Proposition 7.5 | the spectrum of the generator on the imaginary axis |
| Ky Fan's maximum principle, Wolf Lemma 3.1 and Proposition 3.2 | proved for every index; the versions for the largest index are gone |
| Wolf Equations (3.11) and (3.18) for the reduction map | one definition of the map, without restriction on the dimension |
| Bounds with a support resolvent in `Entropy/Relative` | one proof, without two redundant hypotheses |

- **Modules removed.** `Channel/OperatorSystem/{ExtensionDirectSum,ExtensionStarSubalgebra}`, the
  six modules of `Channel/Peripheral/Cycles` (the theorem is in
  `Channel/Peripheral/Asymptotic/CycleStructure`), `Channel/FixedPoint/DirectSum/DirectSumInverseKraus`,
  `Channel/Schwarz/PositiveOnAbelian/{Basic,CompletePositivity}`,
  `Channel/Semigroup/LindbladForm/EulerStep` and
  `Channel/Semigroup/Primitivity/{Helpers,IrreducibleAnalysis}`.
- **Arguments stated once.** Rank and nullity of a matrix, the span of an independent family of full
  size, a Hermitian element outside a star-closed subspace, the entries of the Choi matrix, a linear
  map determined by its values on density matrices, and the absorption of a matrix by its support
  projection. The last section of `CLAUDE.md` lists the lemmas.
- **Dimensions.** More than 25 statements no longer assume that a dimension is nonzero.
- **Dropped with their proofs.** The permutation of the extreme points of the states under a mutually
  inverse pair of positive trace-preserving maps, and the connectedness of the set of pure states.

## Sixth pass

The same search as in the fifth pass, now over the zero-error modules, the fixed points of Schwarz
maps, and the bounds with support projections: 154 Lean files, +4,839/−11,025 lines. No statement that
is kept gained a hypothesis.

| Result | Present proof |
|--------|---------------|
| Wolf Corollaries 6.6 and 6.7 | the fixed points on the support corner of a stationary state of maximal rank, `Matrix.PosSemidef.SupportCorner`; two modules of 1,197 lines have now 492 |
| Wolf Propositions 6.9 to 6.11 | absorption of the support projection of a matrix below a multiple of another, `Matrix.PosSemidef.supportProj_absorb_of_le_smul` |
| Normal form of a matrix under unitary congruence | functional calculus commutes with transposition, `Matrix.transpose_cfc` |
| Fuchs--van de Graaf bound for a pure target | stated for every unit vector, `Matrix.traceNorm_sub_vecMulVec_le_two_sqrt` |
| Hermitian matrices in \(S(K)^\perp\) have at least two positive and two negative eigenvalues | the bound \(\dim S_1(K)X \ge D + \operatorname{rank}(X) - 1\), applied to the matrix and to its positive and negative parts |
| Universal lower bound \(2D-1\) on the Kraus rank | the same bound for \(X = 1\) |
| Spans of products of matrices | `Kraus.finrank_mulSpan_ge_of_two_drops`, in place of two bounds that used an eigenvector |
| Compressions \(Q S(K)^\perp Q\) | `Kraus.two_mul_finrank_rightKernel_add_finrank_le_of_vecMulVec_mem` for every \(D\), in place of a proof at \(D = 6\) |
| Kraus matrices from \(\ker B\) to \(\operatorname{ran} B\) | `Kraus.rangeCompress_orthogonal_offDiagonal` for every \(D\), in place of bounds at \(D = 6\) and \(D = 8\) |
| \(S(K)^\perp\) contains no block copies, and no Gram-preserving spectral bijection exists | for every \(D\) and every block size, by the rank obstruction |

- **Arguments stated once.** The dimension of the image of a subspace under a map injective on it,
  rank and kernel of an orthogonal projection with prescribed range, transport of the span of the
  products \(A^\dagger B\) (`Kraus.gramSpan`), subadditivity of the rank, the ranks of the positive
  and negative parts, the zero trace pairing of positive semidefinite matrices, the derivative of a
  conjugation by an exponential, and matrices \(W(\bigoplus_k \sigma_k \otimes X_k)W^\dagger\) as a
  function of the blocks.
- **New modules.** `Channel/FixedPoint/DirectSum/DensityBlockMap` and
  `Kraus/Wielandt/ConfusabilityBilinearBounds`, both with contents of existing modules.
- **Instance arguments.** About 60 modules lost instance arguments that no proof used.

## Seventh pass

The Gram-span bounds of the zero-error chapter: 36 Lean files, +2,959/−9,938 lines. No statement
that is kept gained a hypothesis; three were stated for any row index type of the right size.

| Result | Present proof |
|--------|---------------|
| \(\dim \operatorname{span}\{A^\dagger B\} \ge 4\) for a constant-rank subspace of dimension at least \(3\) in \(M_{2n\times n}(\mathbb{C})\) | one proof for \(n = 3\) and for \(n = 4\) without ranks \(1, 2\) in the Gram span, `Kraus.four_le_finrank_gramSpan_of_three_le_finrank`, in place of a proof at \((6,3)\) by congruence reflections and one at \((8,4)\) by matching graphs, Pauli tensors and weighted master equations |
| A self-adjoint space of dimension at most \(3\) without common eigenvector, with \(n = 3\) or \(n = 4\) | it acts irreducibly and has no nonzero element of square zero, `Kraus.irreducible_of_no_common_eigenvector` |
| The scalar branch at \((8,4)\) | a traceless normal form with real diagonal middle block, `Kraus.ScalarNormalForm`, whose support graph is a \(4\)-cycle |
| Orthogonal pairs in block coordinates | `Kraus.exists_block_coordinates_of_orthogonal_pair` for every \(n\), with the transport of the rank hypotheses stated once |
| Gauge to a trace-preserving family in the dual compression | simultaneous congruence of two positive definite matrices, `Matrix.PosDef.exists_simulDiag` |
| Real dimension of the Hermitian part of a self-adjoint subspace | `Submodule.finrank_inf_selfAdjoint`, in place of a slice definition and two dimension counts |

- **Removed modules.** `ConfusabilityGramReflection`, `ConfusabilityGramDiagonalRigidity`,
  `ConfusabilityGramScalarRigidity` and the \((8,4)\) modules `Matching`, `DimThree`, `Pauli`,
  `ScalarPauli`, `ScalarGraph`, `DimThreeScalar`, `DimThreeWeighted` and `DimThreeSubspace`:
  together about 7,000 lines, replaced by `ConfusabilityGramIrreducible` and
  `ConfusabilityGramThreeDim` (about 1,100 lines).
- **Block matrices.** The \(8 \times 4\) stacking of two \(4 \times 4\) blocks is now Mathlib's
  `Matrix.fromRows`, with the Gram product and kernel of a block column in
  `ConfusabilityGramBlocks`.
- **New modules.** `Algebra/Module/PencilKernel` (a pencil of maps between spaces of equal dimension
  has a kernel; every complex square matrix has an eigenvector) and
  `Analysis/FunctionalCalculus/SimultaneousCongruence`.

## Eighth pass

- **One Grassmann slice bound.** The bound
  \(\dim V(1,1) + \dim V(1,0) + \dim V(0,1) \le \dim V_P + \dim(V(1,0) \cap V(0,1))\) for the
  slices of a subspace of \(M_{3\times 6}(\mathbb{C})\) is
  `Kraus.finrank_comap_horizStack3PairLin_add_le`, in place of a private copy in each of the type I
  pencil and the \(D = 6\), codimension-13 modules.
- **Shared lemmas at their call sites.** Eigenvectors of complex matrices come from
  `Matrix.exists_mulVec_eq_smul`; the dimension of an image under a map injective on a subspace
  from `Kraus.finrank_map_of_inj` and `Kraus.finrank_map_of_forall_eq_zero`, instead of
  `domRestrict` and `LinearMap.finrank_range_of_inj`; a private copy of
  `Kraus.mulVecLin_injective_of_rank_eq` is gone.
- **Unused declarations.** Fourteen declarations that nothing in either library, the blueprints
  or the docs names: reindexing and conjugation helpers (`sum_finSigmaFinEquiv`,
  `blockDiagonal'_conj`, `submatrix_left_conj_equiv`, `Finset.sum_sum_star_mul_mul_eq_star`,
  `blockDiagonal'_mul_sigmaBlockRow`, `sigmaBlockRow_conjTranspose_mul`), a private Hermiticity
  lemma, `sigmaBlockRow_reconstruction` (it restates its hypothesis),
  `commute_gram_of_dressed_adjoint_of_conjTranspose_eq` (a variant the source does not use),
  `Matrix.IsHermitian.opposite_corner_eq_zero`, `card_regionConfig_fin_le`, a rescaling transfer
  of the fourth-power coherence bound, and two specializations of the Bell-overlap criterion for
  distillable entanglement.
- **More unused declarations.** The two-window family of bond sums with its three lemmas (the
  five-part sum identity and its alphabet form stay), `dyadicBlock_zero`,
  `sum_single_kronecker_submatrix`, the square-root reformulation of the filtered block
  Cauchy--Schwarz bound, and `trace_square_mul_le`, which nothing used after its adaptation.
- **Private copies replaced by one shared lemma.** Powers of a positive map are positive,
  `IsPositiveMap.pow`, now beside the definition, in place of two private copies and the public
  duplicate `iterate_posSemidef`; the real inner product on a complex Euclidean space,
  `EuclideanSpace.real_inner_eq_re_inner`, in place of three private copies (Mathlib's
  `real_inner_eq_re_inner` concerns the other real structure); the random subspace under a
  linear isometric equivalence, `Submodule.randomSubspace_map_linearIsometryEquiv`, in place of
  two; the trace of a Kronecker power from `Matrix.trace_piKronecker`; the adjoint of a unitary
  layer, `QuantumCircuit.Layer.forall_isUnitary_adjoint`, now beside the adjoint, in place of a
  public statement and a private copy in modules that did not import each other.
- **Private copies of public lemmas.** Ten private lemmas restated a public one, under another
  name or as a verbatim copy: the operator-Schmidt rank under the swap of factors
  (`operatorSchmidtRank_reindex_prodComm`), composition and sums of positive maps
  (`IsPositiveMap.comp`, `IsPositiveMap.add`), positive multiples of a positive map
  (`IsPositiveMap.nonneg_smul`), the real part of a quadratic form
  (`Matrix.abs_re_inner_toEuclideanLin_le`), the vanishing of the lower corner of an invariant
  projection (`invariance_implies_lowerZero`), diagonal density matrices
  (`Matrix.diagonal_ofReal_mem_densityMatrices`, moved down to the trace-memory module so that
  both POVM modules see it), the corner of an isometric compression
  (`conjTranspose_mul_mul_mul_conjTranspose_mul_of_isometry`), and the norm of a unitary as an
  operator on Euclidean space (`Entropy.norm_toEuclideanLin_of_conjTranspose_mul_self`). The
  callers now use the public lemma.

## Ninth pass

One development for each idea of the party circuits, the regional entropies and the replica
metrics. No statement that is kept gained a hypothesis.

- **Births and deaths of sheets.** The birth and the death of Lemma 6.5 were developed twice, for
  the environment of all sites not owned by \(P_\circ\) and for an arbitrary environment disjoint
  from \(T\); only the second was used. It now carries the names `Sheet.birthWord`,
  `Sheet.deathChain`, `Sheet.birthEquivP`, `Sheet.birthEquivP'` and
  `Sheet.configBirthOp_apply_changeOwner`, and the death is defined by the adjoints of the local
  operations of the birth, so that `op_deathChain` is the adjoint of `op_birthWord`. The case in
  which \(T\) stays at \(P_\circ\) is one local operation, by `Sheet.exists_privateBirthWord` and
  `Sheet.exists_privateDeathChain`, because the canonical map is a contraction supported on sites
  of \(P_\circ\). Removed: the modules `Sheet/Environment`, `Sheet/EnvironmentBirth` and
  `Sheet/EnvironmentDeath`; `privateBirthFamily`, `privateBirthWord` and `privateDeathChain` with
  their lemmas; `deathFamily`, `birthEquivSelf`, `changeOwner_owner_eq_self_iff`,
  `changeOwner_self_owner_eq_iff`, `mem_sdiff_birthEnv_iff` and
  `configBirthOp_apply_changeOwner_self`.

- **Depth lower bounds for the Bell pair.** A unitary dilation is one `QCcc` block without
  measurements, so its depth lower bounds and its asymptotic separation are now the one-block case
  of those for `QCcc` protocols, and stand after them in `Circuit/Compile/QCccDepthLowerBound`. The
  overlap of a vector of small cut rank with the encoded Bell pair is Wolf's Lemma 3.1 (new
  `ManyBody.sq_norm_inner_le_cutRank_mul`) instead of two projection arguments. No public
  declaration was removed.
- **Changes of the sheet stack.** The closure properties were stated for changes with and without
  a bound on the pair sources. Every change of the schedule has the bound, so only that version
  stays, with `HasSourceBoundedChange.hasBoundedChange` to forget it. Removed:
  `HasBoundedChange.mono`, `HasBoundedChange.perm_left`, `HasBoundedChange.perm_right`,
  `hasBoundedChange_of_perm`, `hasBoundedChange_refl`, `hasBoundedChange_liftOne`,
  `hasBoundedChange_liftTwo`, `hasBoundedChange_activate`, `hasBoundedChange_perm_liftOne`.
- **Clipped filters.** The properties of a maximizing filter (it commutes with the regional state
  and its logarithmic spectrum is a clipped multiple of that of the state) were spelled out in
  twelve statements. They are now the predicate `Entropy.IsClippedFilter`, by definition the same
  conjunction.
- **Bounded adaptive protocols.** The protocols of `K` blocks whose classical control visits the
  sites in an arbitrary order and those with one fixed order per block were developed in parallel.
  They are now the cases `boundedControl` and `orderedControl` of `IsControlProtocol`, and what
  their composition uses is `IsControlFamily`. The predicates `IsBoundedQCccBlock`,
  `IsBoundedAdaptiveProtocol`, `IsBoundedAdaptiveAsymptoticConversion` and their ordered
  counterparts keep their names and meaning. Removed, in favour of `IsControlBlock.imp`,
  `IsControlProtocol.{imp,dimension_bounds,comp,mono,isAdaptiveProtocol}` and
  `IsControlAsymptoticConversion.{refl,trans}`: `IsBoundedProtocol.isBoundedAdaptiveProtocol`,
  `IsBoundedQCccBlock.mono`, `IsBoundedAdaptiveProtocol.{dimension_bounds,mono,comp,isAdaptiveProtocol}`,
  `IsBoundedAdaptiveApproxConversion`, `IsBoundedAdaptiveAsymptoticConversion.trans`, and
  `IsOrderedBoundedQCccBlock.mono`,
  `IsOrderedBoundedAdaptiveProtocol.{dimension_bounds,isAdaptiveProtocol,mono,comp}`,
  `IsOrderedBoundedAdaptiveApproxConversion`,
  `IsOrderedBoundedAdaptiveAsymptoticConversion.{refl,trans}`.
- **Depth-zero coarsening of `QCcc` protocols.** The coarsening on the port ring and on the ring
  are one argument for any geometry whose cells of cost `0` lie in the blocks of a grouping of the
  sites, by `Layer.exists_coarsen`. Removed: `QuantumCircuit.isTP_prodKraus`, which is
  `KrausFamily.IsTP.prodFamily`.
- **Uniform normal form of bounded control.** An instrument followed by maps in normal form is in
  normal form; the onsite channels, the measurements and the leaves use this one step. The decoding
  and the extended instrument are `KrausFamily.decode` and `KrausFamily.encode`, and the outcomes
  outside the code are dropped by `sum_comp_encode_comp_map_encodeCircuit`, for the ring and for the
  port ring. Removed: `decOp`, `decFamily`, `decFamily_isTP`, `decFamily_map_embed`.
- **Declarations no result reaches.** The dependency graph of the built library, with every
  declaration outside the party, model, compilation, site, entropy and replica modules, every name
  in the blueprint and the paper-gap notes, and every use in the five downstream libraries as
  roots, does not reach the following; most restate by `rfl` a definition by recursion on
  circuits. Results with content of their own that are unreached are kept. In
  `QuantumCircuit.Geometry`: `portChain_cell_inl`, `portChain_cell_inr`, `portChain_cost_inl`,
  `portChain_cost_inr`. In `QuantumCircuit.Circuit`: `map_eq_submatrix_toSeparableOperation_map`,
  `isTraceNonincreasing_toSeparableOperation`. In `QuantumCircuit.Party.EffectCircuit`:
  `isTermwiseBounded_done`, `isTermwiseBounded_gate`, `isTermwiseBounded_localOp`,
  `isTermwiseBounded_localOps`, `isTermwiseBounded_comp`,
  `traceNorm_rescaledOriginal_density_sub_le_inv_pow`, `expandMessageGateLists_gate`,
  `expandMessageGateLists_comp`, `isMessageResourceBounded_gate`, `isMessageResourceBounded_comp`,
  `isMessageGateApproximation_gate`, `isMessageGateApproximation_comp`, `reexpand_done`,
  `reexpand_gate`, `reexpand_localOp`, `reexpand_localOps`, `reexpand_comp`,
  `reexpandGateMaps_gate`, `reexpandGateMaps_comp`, `auxiliary_done`, `auxiliary_gate`,
  `auxiliary_localOp`, `auxiliary_localOps`, `auxiliary_comp`, `numGates_replacement`,
  `evalWithGateMaps_done`, `evalWithGateMaps_gate`, `evalWithGateMaps_comp`,
  `rescaledOriginal_comp`, `isExpansionBounded_done`, `isExpansionBounded_gate`,
  `isExpansionBounded_localOp`, `isExpansionBounded_localOps`, `isMonomialBounded_done`,
  `isMonomialBounded_localOp`, `isMonomialBounded_localOps`, `isMonomialBounded_gate`,
  `isSourceBounded_done`, `isSourceBounded_localOp`, `isSourceBounded_localOps`,
  `isSourceBounded_gate`, `monomialCount_gate`, `monomialCount_comp_inl`,
  `monomialCount_comp_inr`. In `QuantumCircuit.Party.OriginalCircuit`: `isTermwiseBounded_comp`,
  `isTermwiseBounded_gate`, `numGates_replacement`, `nonprivateCount_sourceCircuit`,
  `nonprivateCount_effectCircuit`, `nonprivateCount_done`, `nonprivateCount_gate`,
  `nonprivateCount_localOp`, `nonprivateCount_localOps`, `isExpansionBounded_gate`,
  `isMonomialBounded_gate`, `isSourceBounded_gate`. In `QuantumCircuit.Party`:
  `gateApproximation_error_inv_pow_le`, `partyReadoutEquiv_apply`, `card_affectedSides_false`,
  `isEmpty_affectedOwner_true_eq_none`. In `QuantumCircuit.Party.MessageMonomial`:
  `messageDimensions_segment`, `messageDimensions_comp`, `effectCount_segment`, `expand_segment`,
  `expand_comp`, `messageDimensions_transfer`, `effectCount_transfer`, `expand_transfer`,
  `op_segment`, `op_transfer`, `isAllowed_segment`, `isAllowed_transfer`, `isAllowed_comp`. In
  `QuantumCircuit.Party.SourceCircuit`: `choiceAt_comp_inl`, `choiceAt_comp_inr`,
  `emptyGateScalar_done`, `emptyGateScalar_localOp`, `emptyGateScalar_localOps`,
  `sourceOrder_done`, `sourceOrder_localOp`, `sourceOrder_localOps`, `sourceVectorAt_comp_inl`,
  `sourceVectorAt_comp_inr`, `sourceAt_comp_inl`, `sourceAt_comp_inr`,
  `partialSourceGlobalMatrix_eq_piKronecker`, `selectedPartialSlotEquiv_apply`,
  `partialSourceWord_sampled_none_partialTrace_eq_scalar_smul_one`, `gateLocations_done`,
  `gateLocations_comp`, `gateLocations_localOp`, `gateLocations_localOps`, `gateLocations_gate`,
  `participants_gate`, `slotCount_gate`, `slotCount_comp_inl`, `slotCount_comp_inr`,
  `endpoints_comp_inl`, `endpoints_comp_inr`, `branchLabels_gate`, `branchLabels_comp_inl`,
  `branchLabels_comp_inr`, `leftBasis_comp_inl`, `leftBasis_comp_inr`, `rightBasis_comp_inl`,
  `rightBasis_comp_inr`, `sourceDims_comp_inl`, `sourceDims_comp_inr`, `choices_done`,
  `choices_comp`, `choices_localOp`, `choices_localOps`, `coefficient_done`,
  `coefficient_localOp`, `coefficient_localOps`, `partialWord_done`. In
  `QuantumCircuit.Party.PreparedSourceGate`: `branchWithSources_vector`. In
  `QuantumCircuit.Party.Word`: `preparedMatrix_gate_density_eq_sum_single`,
  `toOriginalCircuit_done`, `toOriginalCircuit_comp`, `isAllowed_combineSources`,
  `sources_combineSources`, `localPartOp_done`, `localPartOp_localOps`, `isLocal_restrict`. In
  `QuantumCircuit.Party.Monomial`: `toOriginalCircuit_done`, `toOriginalCircuit_comp`,
  `nonprivateCount_toOriginalCircuit`. In `QuantumCircuit.Party.SourceGate`:
  `vector_restrictCell`. In `QuantumCircuit.Party.PairEffectGate`: `vector_restrictCell`. In
  `QuantumCircuit.Party.OriginalGate`: `toWeightedGate_ofChainGate`. In
  `QuantumCircuit.Party.ChainGate`: `effectCount_toMonomial_inl`, `effectCount_toMonomial_inr`,
  `sourceCount_toMonomial_inl`, `sourceCount_toMonomial_inr`. In `QuantumCircuit.Party.Sheet`:
  `isAllowed_taggedExchangeWord`, `sourceCount_taggedExchangeWord`, `op_taggedExchangeWord`. In
  `QuantumCircuit.Party.SourceInventory`: `systemEquivOfEqNil_nil`. In
  `QuantumCircuit.Party.PreparedGate`: `ι_frame`, `coeff_frame`. In
  `QuantumCircuit.Party.PartyCircuit`: `partyOp_gate`, `isLocal_frame`. In `Entropy`:
  `cutEnvEquiv_symm_apply`. In `ManyBody`: `supDist_add_right`, `innerPart_glueConfig`. In
  `QuantumCircuit`: `spectatorConfigEquiv_symm_apply_none`,
  `spectatorConfigEquiv_symm_apply_some`.
`QuantumCircuit.layerCrossingCells`, `QuantumCircuit.layerCrossingLeft` and `QuantumCircuit.Layer.cutSchmidtRank_mulVec_le` repeated `QuantumCircuit.Layer.crossingLeftSites` and `QuantumCircuit.Layer.cutRank_kraus_mulVec_le`; `QuantumCircuit.Layer.cutSchmidtRank_conjTranspose_mulVec_le` is now `QuantumCircuit.Layer.cutRank_conjTranspose_kraus_mulVec_le`.
`QuantumCircuit.prodEntry_mul_placeSingleSite`: the block compiler now multiplies product matrices site by site with `Matrix.piKronecker_mul`.

## Kept although unused

- Named results of cited papers and the endpoints of a development, such as the Nowosad and
  Yamagami estimates for Choi-type maps.

## Later removal of the zero-error case analysis

The modules `Kraus/Wielandt/Confusability*` named in the sections above, other than
`ConfusabilitySpan`, `ConfusabilityDeterminantalBound`, `ConfusabilityHigherCodim`,
`ConfusabilityMultiShotBound` and `ConfusabilityKrausRankBound`, were later removed (47 files,
20,783 lines). They held the case analysis for dimensions 6 and 8 of the open zero-error question
in `docs/paper-gaps/spwc10_zero_error_capacity.tex`, which closed no dimension and had no other
users. `Kraus.exists_isTracePreserving_same_zeroError_of_isPositivityImproving` moved from
`ConfusabilityDualCompression` to `ConfusabilityKrausRankBound`. The removed modules remain in the
history at commit `fe90125`.

## Spin statements replaced by statements for observable nets

With the generator of flux threading for observable nets (2026-12-25), these spin statements were
replaced by the statements for a net with localizing expectations and removed:

- `ManyBody.regionExpectation_mul_comm`: `ManyBody.IsLocalExpectation.mul_comm_of_disjoint`.
- `ManyBody.regionExpectation_mem_of_mem`: `ManyBody.IsLocalExpectation.mem_inter`.
- `ManyBody.commute_regionExpectation_regionCharge`: `ManyBody.commute_expectation_regionCharge`.
- `ManyBody.regionShell_mem_supportedOperators`: `ManyBody.regionShell_mem`.
- `ManyBody.commute_chargeCurrent`: a step in the proof of
  `ManyBody.exists_localInteraction_regionCharge_sub_localFluctuation`, its only use.
