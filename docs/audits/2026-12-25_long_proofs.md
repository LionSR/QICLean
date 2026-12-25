# Audit: long proofs without a shorter argument

**Date:** 2026-12-25
**Scope:** proofs of at least 70 lines in `QICLean/ManyBody/` and `QICLean/Circuit/`, and a selection
of long proofs in the other directories

## Summary

- Each proof listed below was read with one question: is there a shorter argument, a result of
  Mathlib or of this library that replaces a part of it, or a step repeated elsewhere? For the
  listed proofs the answer was no, or the saving was too small to be worth a change. The list is
  kept so that they need not be read again for this purpose.
- In `ManyBody/ChargeTransport` only the two longest assembly proofs were read; see the section
  on charge transport. The other proofs there are not covered.
- Outside these two directories, proofs under 80 lines are not covered systematically.

A proof leaves the list when its statement changes or when a new general lemma applies to it.

## Shortened in this pass

- `ManyBody/Thermal/ClusterWeight`: `card_union_boundary_le` counts the pairs of a term and a site
  of the connected set in two ways. The induction over connected sets only gives the number of
  sites, `card_biUnion_add_card_le`.
- `ManyBody/Thermal/ProductApproximation`: the shifted terms `-β h_k + s` are expanded at inverse
  temperature `-1`, which removes the case `β = 0`; the bound on one cluster is
  `ClusterExpansion.norm_trace_mul_clusterPart_neg_one_le`.
- `ManyBody/Sites/SupportedDecomposition`: `IsSupportedOn.hasProductDecomposition_inner` bounds the
  norms of the factors as norms of submatrices, instead of through two auxiliary isometries.
- `ManyBody/Replica/BandMetric/RelativePinBound`: the two directions of the moving case in
  `relativePinBoundAt` are one estimate, and the case without a move uses that the projection onto a
  unit vector is a star projection.
- `ManyBody/Thermal/Chain`: `norm_conj_sub_regionExpectation_le` states once the approximation of a
  partial trace by its restriction to a window, and `Interaction.trace_transfer_cut` the pairing and
  the trace bound across a cut; `exists_transfer` and `exists_initial` both proved these.
- `Algebra/Matrix/MinkowskiCanonicalPairExistence`: one passage to the orthogonal complement of a
  nondegenerate plane or line serves the nonreal, the nilpotent and the diagonalizable case.
- `Algebra/Nilpotent/SubspaceThreeGrading`: invariance of the conclusion under conjugation is proved
  once and used for both changes of basis.
- `Analysis/Complex/SkewFromPhases`, `Analysis/Real/ChebyshevFilter`, `Analysis/Real/EulerAngles`:
  the estimate on a strip, the monotonicity of the Chebyshev polynomials, and the entries of a
  rotation about an axis are separate lemmas, each used more than once.
- `Analysis/Parameter/InterleavedPolynomialCoefficient`: the lower bounds of the constants are
  one-line facts.
- `Spectral/Eigenvalue/SupportCompressionNorming`: the output and the effect are factored by one
  lemma, and the two sums over the matching are one identity.
- `ManyBody/Hamiltonian/DisjointRegionalGround`: the ground energy bounds of the full and of the
  truncated Hamiltonian are one statement about clipped sums.
- `ManyBody/Dynamics/CutPropagatorDecay` and `ManyBody/Hamiltonian/SpectralFlow/PowerDecayLocality`:
  the volume bound for a neighbourhood is a lemma, and the double sum over a neighbourhood and its
  complement uses the existing estimate. The rest of both proofs stays as it is, see below.
- `ManyBody/Hamiltonian/Martingale/NachtergaeleLowerEndpoint`: the kernels and the sum of the local
  terms of the counterexample are read off its diagonal weights.
- `ManyBody/Hamiltonian/Stability/Continuity`: the cases of a zero and of a full kernel use the same
  constant family of patches.
- `ManyBody/ReflectionPositivity/LongRangeOrder`: the bound for the third correlation no longer
  separates a vanishing first coupling.
- `ManyBody/Replica/Bell`: `nonempty_config_of_norm_eq_one` and
  `IsHermitian.nonempty_of_spectralRestrictionMass_pos` replace the opening lines of the proofs on
  selected Bell states; the first also serves three proofs in `ManyBody/Entropy/Filter`.
- `ManyBody/Dynamics/OrderedLocality`: the recursion of the partial sums is a shift of the index, and
  the Gronwall kernel of the short-time bound takes the largest exponential from the start. The
  composition rules for conjugated schedules cancel the unitaries by one identity.
- `ManyBody/Subspace/Sampling/StoppedHalfSamplingProbability`: the bounds on the half-sampling event
  are preimages under evaluation, and the joint failure bound uses the existing event.
- `Circuit/Gate/Givens`: the phase is absorbed into the elimination word, so the last step is the
  unitarity of one matrix whose column at `a` is a basis vector.
- `Circuit/Compile/QCccAdaptiveBlockCompile`: the environments before and after the first layer are
  two cases of one construction, with one pair of wire equivalences.
- `Circuit/Compile/UnblockPortGate`: the conditions on the wires are compared after substituting the
  wire permutation.
- `ManyBody/Sites/EndFactorization`: the expectation of `Fᴴ F` in two close states is compared by one
  lemma, used for the defect and for the final operator.
- `Circuit/Geometry/RingArcScheduling`: if every bucket met the new arc, its first site would lie in
  one arc too many; this replaces a count of the buckets that meet it.
- `Circuit/Compile/DilationOutput`: the preparation of the environment is conjugation by a basis
  inclusion, so the branches are submatrices of one product and no sum over configurations is split.
- `Circuit/Compile/PortAdaptive`: the operator of a layer with one gate is the known placement.
- `Circuit/Compile/Universality`: the induction on the Hamming distance starts at zero, and one step
  treats distance one and larger distances.
- `Circuit/Compile/QCccDepthLowerBound`, `Circuit/Model/OperationalDistillability` and
  `Circuit/Party/Source/LocalPartCoarsen`: known norms and trace identities replace computations, and
  a repeated identification of systems is stated once.

- `ManyBody/Dynamics/SiteWeights`: the weight of a pair of sites is a definition, with one lemma for
  its sum over the sites and one for the bound at each distance.
- `ManyBody/Dynamics/PowerDecay`: the comparison of the rounded radii at a power of two is a lemma on
  integers.
- `ManyBody/Hamiltonian/Martingale/AbstractCriterion`: the norm lower bound follows from positivity
  of `H` at `H w - γ w` and from the hypothesis at `w`, without the spectral theorem.
- `ManyBody/Entropy/AGSPRegionalEntropy`: `Real.sum_min_one_mul_pow_le` splits the sum at one index
  and needs no cases.
- `ManyBody/Hamiltonian/KroneckerSum`: a ground vector is annihilated by both nonnegative summands,
  so its rows and columns are ground vectors of the factors.
- `ManyBody/Entropy/Filter/PatchStationarity`: the bound `G ≤ λ` is tested on the positive part of
  `G - λ`, without a common eigenbasis.
- `ManyBody/Hamiltonian/PlaneLocalization`, `ManyBody/Hamiltonian/Chain/RegionalTruncation`,
  `ManyBody/Hamiltonian/Chain/Doubled`, `ManyBody/Entropy/RegionEntropy`,
  `ManyBody/Replica/Bell/PinnedTreeAction` and `ManyBody/Replica/Metric/Similarity`: existing lemmas
  replace computations, and finite identities are decided.
- `ManyBody/Entropy/SupportedMarginalTails`, `ManyBody/PoissonWord/LocalConstraintProducts`,
  `ManyBody/Hamiltonian/Chain/Doubled` (`partialSwap_term_difference_spec`) and
  `ManyBody/Replica/NormComparison/Bounds` (`exists_sharp_upper`): one chain of estimates replaces
  two, existing identities are rewritten in place, and one relabelling serves both operators.

## Long proofs that stay, with the reason

- `op_birthWord`: the factors at the two parties and at all others have different forms, and each is
  computed once.
- `chainPre_mulVec`: one step of the induction commutes four operators past each other, each by its
  own support argument.
- `exists_sameSpace_distillableEntanglement_nonconvex_of_npt_undistillable`: a list of properties of
  two explicit states, each a short consequence of a lemma.
- `norm_heisenberg_sub_regionExpectation_graphBall_le`: the bound for a neighbourhood of a finite set
  has a larger velocity and a larger constant, so it does not imply this one.
- `strip_poisson_damped_bound` (`Analysis/Complex/StripPoisson`): the boundary values are only
  locally uniformly continuous, so both the Gaussian damping and the passage to a smaller strip are
  needed before the residue theorem applies.
- `exists_interleaved_output_polynomial_bound_with_constants`: the statement fixes explicit
  constants, and the proof is one chain of estimates for them.
- `exists_local_block_decomposition` (`Stability/BlockDecomposition`): the rates must be fixed before
  the system, and the cases of radius zero and of scale zero are separate because topological order
  is assumed only at distances at least one. The two steps that hold for general operators, the
  bound on a larger ball and the telescoping sum, are already lemmas.
- `exists_siteWeight` (`Dynamics/SiteWeights`): the weight, its sum and the threshold for the time
  are lemmas; what remains is the choice of the constants and one use of the bound at a distance.
- `exists_norm_filtered_sitePart_sub_le` (`Stability/Transformation`) and
  `exists_gap_of_quasilocal_transformation` (`Stability/GapOfTransformation`): the rates and the
  constants are fixed before the system, and the rest applies existing lemmas in turn.
- `exists_real_norm_mul_regionGroundProjection_le` (`Stability/BlockDecomposition`): one chain from
  the ground space of the whole system to those of the balls; the two estimates that use the
  topological order are already lemmas.
- `exists_norm_propagator_sub_regionExpectation_le_of_tail` (`Dynamics/TailPropagation`): the removed
  terms and the localization of the remaining evolution are already lemmas, and the rest verifies
  their hypotheses.
- `exists_norm_heisenbergAverage_sub_le_of_tail`: three errors of different nature (the
  removed terms, short times, long times) are each used once.
- `exists_norm_propagator_sub_cut_le`: the crossing terms near and far from the boundary need
  different estimates, and the general localization is already a lemma.
- `exists_cut` (`Thermal/Chain/Cut`): the terms left of the cut, right of it and across it are
  estimated differently, and no step occurs twice.
- `exists_ordered_product_gibbsState` and `exists_ordered_product_halfExp`: the first applies the
  second; they are not two cases of one statement.
- `Interaction.exists_productForm_traceNorm_gibbsState_sub_le_of_hasClusterWeight`: after the change
  above, a shift of the terms by scalars, then the cluster expansion and the bound on each cluster,
  which are already lemmas.
- `exists_quasilocal_transformation` (`Stability/Transformation`), `exists_metric_truncated_filter_budget`
  and `graph_integrable_and_integral_channelWordOmissionDefect_le`: the constants are fixed before the
  system, and the rest applies existing lemmas in turn.
- `heisenbergCommutatorNorm_le_of_disjoint_of_nonneg`: verification of the hypotheses of the
  weighted Volterra comparison, each once.
- `BondInteraction.pow_le_finrank_ground_of_lt_gap`: a dimension count on one cut; the eigenvectors
  of the placed operator and the comparison of dimensions are already lemmas.
- `orderedNorm_differenceOp_KR_le`, `log_orderedNorm_pieceEvolution_le_linear` and
  `orderedNorm_duhamel_term_le`: the Duhamel step over a schedule and the Gronwall inequality are
  already lemmas; the three proofs bound different integrands.
- `IsQCccBlock.exists_mapSites`: the preparation and the trace on the enlarged system are compared
  entry by entry at each site; the two computations have different index types.
- `exists_markedRatio_inv_sub_clipped_sq_le`: the estimates above and below the clipping value are
  different, and the scalar inequalities are already lemmas.
- `exists_replicaMetric_symmetric_floor`: one chain, in which the bound on the inverse, the
  commutations and the floor of the square each occur once.
- `pow_le_sum_norm_offDiagonalEntry_localTerm`: the compressed terms at the last two depths differ.
- `regional_physicalBuffer_filter`: the transport of an existing filter along one relabelling.
- `norm_trace_gibbsState_sub_truncated_le`: the integral formula and the covariance bound are already
  lemmas, and the rest verifies their hypotheses for the interpolated interaction.
- `hasCommutingParentHamiltonian_of_isDecorrelated`: the two support projections are placed on
  opposite sides of their blocks.
- `exists_norm_ground_correlation_le`: the constants are fixed before the system.
- `trace_regionGroundProjection_cssInteraction`: a group average and two different trace identities.
- `exists_max_feasible_chain_zero_floor_normalized_abs_energy_sharp`: a closed condition and the limit
  of positive floors.
- `noncommProd_placeAlong_apply`: one induction step with one surviving configuration.
- `norm_medStripFun_half_add_im_le`: one trace computation with consistent marginals.
- `abs_re_inner_sub_chain_conj_le_of_local_bound`: the chain is decomposed differently with and
  without a split index.
- `PosSemidef.hasDerivAt_add_smul_add_smul_one_rpow_of_commute`: a joint diagonalization and the
  derivatives of the scalar powers, each once.
- `hasDerivWithinAt_of_isSpectralPatch_at` (`SpectralFlow/Projection`): the diagonal and the
  off-diagonal blocks need different arguments.
- `sum_abs_meanCos_pow_two_le` (`ReflectionPositivity/TorusMoments`): two different sums of sines.
- `quasilocal_region_localization` (`Hamiltonian/PlaneLocalization`): what remains after the change
  above is the choice of the radius and one chain of estimates.
- `exists_block_layer_bounded`: four factors of one decomposition, each with its own hypotheses.
- `exists_sourceSample_original_error_le` and `integrable_actualGaussianBranch_and_integral_le`
  (`Party/Compression/SamplingTheorem`): the sampling bound and the bound for separated densities are
  already lemmas; the rest identifies the readouts, each once.
- `partialSchmidtOutput_side_eq_sum` (`CorrectedSources/BranchOutput`): one chain of equalities
  between three groupings of the same wires.
- `exists_isQCccProtocol_ghzState_connectedCorrelation`: one identity for diagonal observables is
  used for both observables and their product; the rest checks positions on the ring.
- `exists_region_hard_truncation_spectral_comparison`: the statement is long, and the proof applies
  the residual bounds and the comparison of spectral spans once each.
- `norm_twoBlockTruncatedHamiltonian_low_le`: the bound for one region is already a lemma, and the
  rest writes the truncated Hamiltonian in its form.
- `replicaMetric_compressed_bandProduct_bellPin_rpow`: one chain of intertwining relations.
- `exists_prevector_labels`: the properties of one vector are transported along one relabelling, by
  one statement used for each of them.
- `exists_replicaMetric_square_and_inv_le_exp`: the bounds for the square and for its inverse are two
  cases of one inequality for functions of three labels.
- `eventually_exists_commonLabelCutoff_compressedTypical_bell_vector` and
  `exists_globalReplicaLowDefectProjection_sharp_lower_pin`: long statements; the proofs verify the
  hypotheses of one existing theorem.

## ManyBody/ChargeTransport

- `exists_hasRapidDecay_mul_hallConductance` (`Hall`): an assembly of four existing theorems: the
  fluctuations at the two boundaries, the flux generator, the transport of a unitary connected to
  the identity and the index theorem on the torus. Each step is one application, and the long part
  is the choice of the three rapidly decaying errors and the function that dominates them. That
  choice depends on the constants of all four theorems at once, and splitting it out would only
  pass the same dozen quantities to a lemma. The error function itself is already a separate lemma,
  `hasRapidDecay_hall_error`.
- `exists_hasRapidDecay_propagatorTransport` (`TorusConnected`, formerly the proof of
  `exists_hasRapidDecay_regionTransport`): the geometry of the strips, the Duhamel comparison and
  the current through one boundary are separate lemmas (`section Strips`,
  `norm_propagator_conj_sub_le`, `norm_propagator_sum_chargeCurrent_sub_le`). What remains is the
  choice of the exceptional terms of diameter at least `L / 64` and of the rapidly decaying
  function from the constants of the Lieb--Robinson bound, as in the Hall conductance.

## ManyBody/ChargeTransport

- `exists_hasRapidDecay_mul_hallConductance` (`Hall`): an assembly of four existing theorems: the
  fluctuations at the two boundaries, the flux generator, the transport of a unitary connected to
  the identity and the index theorem on the torus. Each step is one application, and the long part
  is the choice of the three rapidly decaying errors and the function that dominates them. That
  choice depends on the constants of all four theorems at once, and splitting it out would only
  pass the same dozen quantities to a lemma. The error function itself is already a separate lemma,
  `hasRapidDecay_hall_error`.
- `exists_hasRapidDecay_propagatorTransport` (`TorusConnected`, formerly the proof of
  `exists_hasRapidDecay_regionTransport`): the geometry of the strips, the Duhamel comparison and
  the current through one boundary are separate lemmas (`section Strips`,
  `norm_propagator_conj_sub_le`, `norm_propagator_sum_chargeCurrent_sub_le`). What remains is the
  choice of the exceptional terms of diameter at least `L / 64` and of the rapidly decaying
  function from the constants of the Lieb--Robinson bound, as in the Hall conductance.

## Possible small savings, not carried out

- `ManyBody/Hamiltonian/PatchClustering`, `exists_shifted_filter`: a shorter proof changes a
  definition that TNLean uses.
- `ManyBody/Replica/Symbol/MarkedSimilaritySymbol`: about 20 lines, by grouping the norm estimates
  that precede `norm_pairing_approx_le`; `norm_markedScalarSymbol_sub_le` would use the same bounds.
- `Entropy/Conditional/RelativeLogMoments` and `Entropy/Conditional/UnitaryCovariance`: about 20
  lines of a common computation.

## ManyBody and Circuit

**`Circuit/Compile`**

- `Block`: `exists_block_layer_bounded`
- `QCccAdaptiveBlockCompile`: `exists_leaf_block`, `exists_sequential_teleportation_block`, `IsUniformNormalControl.exists_portRing_isQCccBlock_zero`
- `UnblockPort`: `IsBoundedProtocol.unblock_portRing_direct`
- `UnblockPortGate`: `exists_unblock_single_region`

**`Circuit/Gate`**

- `Givens`: `isTwoLevelWord_of_fixesOutside`

**`Circuit/Model`**

- `BellHashing`: `card_hash_collision_le`
- `FlagSelectionCircuit`: `toSeparableOperation_map_flag01HeraldedCircuit_flaggedHalf`
- `HashingDistillation`: `exists_hashingCircuit_traceNorm_le`

**`Circuit/Party`**

- `Compression/CorrectedSources/BranchOutput`: `hasSchmidtOutput_partialSchmidtOutput`
- `Monomial/Stack`: `op_insWord`

**`Circuit/Protocol`**

- `QCccLightConeSeparation`: `exists_isQCccBlock_depth_zero_correlated_portRing`
- `Teleportation/Hop`: `pre_mulVec`

**`ManyBody/Dynamics`**

- `BoundedDegreeImaginaryTime`: `exists_commutator_iterate_decomposition`
- `CutPropagatorDecay`: `exists_norm_propagator_sub_cut_le`
- `DecayFunction/Neighborhoods`: `exists_hasDecayBound_graphNeighborhood`
- `DecayPropagation`: `norm_commutator_propagator_le`
- `DisjointRelativeEvolution`: `disjointProjectedPropagator_spec`, `exists_supported_gaussian_integral_graphNeighborhood`, `exists_supported_gaussian_integral_of_projection_bounds`
- `GraphPropagation`: `heisenbergCommutatorNorm_le_graph_of_nonneg`, `heisenbergCommutatorNorm_le_of_disjoint_of_nonneg`
- `OrderedLocality/Bounds`: `log_orderedLocalitySup_le_shortTime`, `log_orderedNorm_pieceEvolution_le_linear`, `orderedNorm_differenceOp_KR_le`

**`ManyBody/Entropy`**

- `Filter/BufferDiscount`: `neg_two_mul_log_le_entropy`
- `Filter/BufferedRectangleEntropy`: `condEntropy_le_initialBuffer_of_constants`
- `Filter/Regularized/ListCoordinates`: `PosSemidef.exists_unitary_diagonal_clipped_of_forall_density`
- `Filter/Regularized/RadiusDerivative`: `exists_hasDerivAt_log_regularizedPatchObjective_exp_neg_uniform`
- `GibbsMarkov/GlobalMarkov`: `med_freeEnergy_gap_le_explicit`, `sinh_integral_locality_le`
- `GibbsMarkov/StripFunction`: `medStripFun_deriv_terms`
- `InformationReset`: `information_reset_of_supported_localization`
- `MixedRegionEntropy`: `mixed_cut_spectral_probability`

**`ManyBody/Hamiltonian`**

- `Chain/GapUpperBound`: `BondInteraction.pow_le_finrank_ground_of_lt_gap`
- `ClusterExpansion/ProductForm`: `sum_prod_clusterCoeff`
- `DisjointRegionalGround`: `exists_region_hard_truncation_residuals`
- `GaussianFilterMetric`: `exists_metric_truncated_filter_budget`
- `Martingale/NachtergaeleFullRangeEstimate`: `energy_lower_bound_of_nachtergaele_c1_c3_threshold`
- `Martingale/NachtergaeleLowerEndpoint`: `not_unrestrictedNachtergaeleEstimate`
- `NegativeFrequency`: `norm_commutator_gaussianNegativeFrequencyOperator_le`
- `PatchClustering`: `exists_shifted_filter`, `norm_patch_entry_le`
- `SpectralFlow/PowerDecayLocality`: `exists_norm_heisenbergAverage_sub_le_of_tail`
- `Stability/BlockDecomposition`: `exists_local_block_decomposition`
- `Stability/CommutingPauli`: `exists_compression_eq_smul_of_pauli`
- `Stability/Continuity`: `exists_gap_of_transformation`
- `Stability/Transformation`: `exists_quasilocal_transformation`
- `TranslationCommutator`: `norm_groundCompression_commutator_le_finite_translation_exp`

**`ManyBody/PoissonWord`**

- `SpatialOmission`: `graph_integrable_and_integral_channelWordOmissionDefect_le`

**`ManyBody/ReflectionPositivity`**

- `GaussianDomination`: `pairOperator_eq`
- `LongRangeOrder`: `orderParameter_neighbour_ge'`

**`ManyBody/Replica`**

- `BandMetric/Energy`: `exists_energy_le_of_splitSkewBoundAt`
- `BandMetric/EntropyGain`: `exists_entropyGain_le_exactDerivative_of_relativePinBoundAt`
- `Bell/PinnedSharpLeaf`: `exists_log_re_inner_replicaPinnedFactor_post_le`
- `Bell/PinnedSharpTree`: `exists_selectedBellPost_sharp_tree_bounds`
- `Bell/PinnedTreeAction`: `exists_replicaPinnedLeaf_expectation_le`
- `Bell/SchmidtBellPhysicalWitness`: `eventually_exists_suppliedSchmidtBell_physicalWitness`
- `Bell/SelectedBellPostPin`: `eventually_suppliedSchmidtBell_sharp_upper`, `selectedBellPost_inverse_norm_le_physical`
- `Configuration/GoodConfigurationSharpMoment`: `replicaGoodConfigurationMarginal_exp_merge_sub_physical_sharp_le`
- `LowDefect/RegionalRoughLowerNorm`: `exists_replicaMetric_symProj_bandProduct_lower_norm`
- `LowDefect/RegionalSharpLowerNorm`: `exists_replicaMetric_symProj_bandProduct_sharp_lower_norm`
- `Metric/MarkedRatioInverse`: `exists_markedRatio_inv_sub_clipped_sq_le`
- `Metric/Similarity`: `exists_norm_markedSimilarity_mulVec_le`
- `NormComparison/Bounds`: `exists_sharp_lower`
- `RelativePin`: `relativePin_explicit`
- `Symbol/MarkedSimilaritySymbol`: `hasCoherentSymbol_markedSimilarity`, `norm_markedSimilarity_sub_polyWord_le`

**`ManyBody/Sites`**

- `EndFactorization`: `exists_contractions_norm_sub_sq_le`
- `Lattice/ChainCut`: `exists_interval_subset_boundaryEdges_sdiff_ssubset`
- `Lattice/TorusConnection`: `exists_gauge_eq_one_of_isFlatAt`
- `Template/DyadicRows`: `Template.card_mixedDyadicIndices_sample_dilation_le`

**`ManyBody/Subspace`**

- `Sampling/StoppedHalfSamplingProbability`: `canonicalHalfSamplingParent_joint_probability_of_threshold`, `exists_measurable_half_sample_reference_trim_event`, `exists_measurable_randomRangeSubspace_half_trim_event`, `joint_failure_le_of_step`
- `Trimming`: `isCloseTo_prodExt_trimSubspace`

**`ManyBody/Thermal`**

- `Chain/Contraction`: `exists_contraction_step`, `exists_norm_covariance_le`
- `Chain/Cut`: `exists_cut`
- `Chain/Decay`: `exists_norm_gibbs_covariance_chain_le`
- `Chain/OrderedProduct`: `exists_ordered_product_gibbsState`, `exists_ordered_product_halfExp`
- `Chain/Transfer`: `exists_transfer`
- `ProductApproximation`: `Interaction.exists_productForm_traceNorm_gibbsState_sub_le_of_hasClusterWeight`

## Other directories

**`Algebra/Kronecker`**

- `KroneckerFactorPositivity`: `exists_pi_smul_posSemidef_of_piKronecker_posSemidef`

**`Algebra/StarSubalgebra`**

- `BlockDiagonal`: `exists_adapted_orthonormalBasis`
- `IsotypicDecomp`: `exists_adapted_orthonormal_family_of_sameIsotype`

**`Algebra/Word`**

- `FunctionalWordComparison`: `map_list_prod_eq_pow_mul_of_length_three`

**`Analysis/Calculus`**

- `SinhRatioFourier`: `rectBoundaryIntegral_fourierIntegrand`
- `SinhRatioShift`: `integral_exp_mul_sinhRatioDensity_shift`

**`Analysis/ClusterExpansion`**

- `ClusterPart`: `norm_trace_mul_list_prod_clusterPart_le_pow`

**`Analysis/Complex`**

- `StripPoisson`: `strip_poisson_damped_bound`

**`Analysis/Exponential`**

- `TraceExpAlternatingSum`: `norm_trace_altSum_step_le`

**`Analysis/Majorization`**

- `ConcaveNormInequalities`: `PosSemidef.vectorPrefix_cfc_hinge_add_le`
- `SchattenAndRussoDye`: `schattenNorm_lt_iff_two_le_rank`

**`Analysis/Norm`**

- `IdempotentTracePerturbation`: `exists_norm_trace_prod_sub_one_le_sq`

**`Analysis/Order`**

- `LowEnergyPerturbation`: `isCloseTo_spectralSpanLE_of_perturbation`

**`Analysis/Parameter`**

- `InterleavedOutputPolynomialBound`: `exists_interleaved_output_polynomial_bound_with_constants`

**`Analysis/Resolvent`**

- `PhaseBound`: `integral_sqrtRatio_le`

**`Analysis/Support`**

- `ProjectionOrder`: `exists_pos_sub_smul_posSemidef_of_isCompact_of_common_kernel`

**`Analysis/TraceInequality`**

- `ProductFactorization`: `exists_contractions_re_trace_sub_kronecker_le`

**`Channel/BoundarySDP`**

- `ApproximateCertificates`: `IsAllSpectralApproxCompressedBoundarySDPFeasibleAtEnergy.exists_explicit_primary_search`
- `SearchCompleteness`: `exists_accepted_rational_code_of_grid_certificate`

**`Channel/Choi`**

- `OperatorNormFrobenius`: `norm_le_of_mul_add_mul_eq_mul`

**`Channel/Convexity`**

- `LoewnerTheorem`: `hasCompactLoewnerRep_dilation_of_pick`
- `OperatorPerspective`: `rpow_kronecker_rpow_concave_general`

**`Channel/Entanglement`**

- `PPTIndecomposable`: `IsIndecomposablePositiveMap.exists_isPPT_not_isSeparable`
- `Superactivation`: `isNActivable_iff_exists_isCompletelyPPTPreserving_trace_omegaProjPT_neg`

**`Channel/KrausMap`**

- `ConditionNumberInterpolation`: `exists_isCPMap_unital_map_smul_iff_conditionNumber_le`

**`Channel/LorentzNormalForm`**

- `Infimum`: `infimum_is_attained`

**`Channel/OperatorMean`**

- `EnergyBlock`: `exists_auxBlock`

**`Channel/PSDConeAutomorphism`**

- `CyclicCornerPerturbation`: `exists_anticommuting_two_corner_perturbation`

**`Channel/Schmidt`**

- `AGSPGeometricTails`: `sum_eigenvalues_geometric_tail_of_operatorSchmidtRank`

**`Entropy/Conditional`**

- `MarginalPhaseSingular`: `norm_phaseDifference_le`
- `MovementEstimate`: `conditionalMovement_norm_le_explicit`
- `UnitaryCovariance`: `one_copy_move_cfc`

**`Entropy/Markov`**

- `AmbientMarkovBipartiteBlockForm`: `exists_ambientMarkovBipartiteBlockForm`
- `MarkovDilationBlockForm`: `exists_markovDilationBlockForm_of_ambientBipartiteBlockForm`

**`Entropy/StrongSubadditivity`**

- `MarkovChain`: `hayashi_ssa_equality_characterization_forward`
- `PositiveOverlappingProduct`: `exists_unitary_positive_blockProduct_of_overlappingLifts_commute`, `nonempty_quantumMarkovDecomposition_of_positive_blockProduct`

**`Kraus/Wielandt`**

- `ZeroErrorDichotomy`: `forall_hasOneShotZeroErrorBit_or_isNormal`

**`Representation/Partition`**

- `ReplicaWeight`: `exists_abs_log_replicaWeight_add_le`

**`Representation/SchurWeyl`**

- `WeylDimension`: `multiplicity_eq_weylFormula`

**`Representation/YoungSubgroup`**

- `GroupedCopies`: `dim_le_index_mul_of_compatible`

**`Spectral/Filter`**

- `PhysicalPowerFilterLowerGap`: `power_filter_exp_spec_of_posSemidef_terms`
- `PositiveReplacement`: `filterIntegral_mulVec_of_posSemidef_gap`

**`Spectral/LowEnergy`**

- `Basis/Recursive`: `exists_orthonormalBasis_uniform_kernel_aux`
- `WeightedLowRestriction`: `exists_weighted_low_restriction_of_conjugation_le`

The long proofs of these modules were read as well: `Entropy/Classical/TailEntropy`,
`Analysis/TraceInequality/TraceHolderSchatten`, `Channel/LorentzNormalForm/LorentzSVD`,
`Spectral/Gap/FiniteRangeKnabe` and `Kraus/Wielandt/ConfusabilityDeterminantalBound`.
