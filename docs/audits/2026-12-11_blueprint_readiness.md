# QICLean blueprint readiness

The live blueprint inputs include the chapter and fragment directories. The theorem and definition entries have checked declaration links and their applicable annotations. The weighted positive kernel and reducing compression estimates also have standalone declarations.

The full Lake build and the blueprint declaration check passed. The source
inventory resolved 16,085 distinct declaration references. All 15 tests of the
inventory script passed.

## Annotations repaired

Each entry in the table has its applicable statement and proof annotations.
The middle column records what was missing at the start of the audit.

<details>

<summary>62 blueprint entries</summary>

[ch01_positive_maps](../../blueprint/src/chapter/ch01_positive_maps.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:mpdo_single_kraus_map_apply`](../../blueprint/src/chapter/ch01_positive_maps.tex#L1161) | Proof entry | `singleKrausMap_apply` |
| [`thm:mpdo_single_kraus_map_cptp`](../../blueprint/src/chapter/ch01_positive_maps.tex#L1173) | Proof entry | `singleKrausMap_isKrausCPTP` |
| [`lem:mpdo_single_kraus_map_cp`](../../blueprint/src/chapter/ch01_positive_maps.tex#L1187) | Proof entry | `singleKrausMap_isKrausCP` |
| [`lem:is_kraus_cp_comp`](../../blueprint/src/chapter/ch01_positive_maps.tex#L1256) | Proof entry | `isKrausCP_comp` |
| [`lem:mpdo_rectangular_kraus_map_cp`](../../blueprint/src/chapter/ch01_positive_maps.tex#L1423) | Proof entry | `Matrix.rectangularKrausMap_isKrausCP` |
| [`lem:mpdo_state_preparation_cp`](../../blueprint/src/chapter/ch01_positive_maps.tex#L1680) | Proof entry | `Matrix.preparationMap_isKrausCP` |

[ch02_channels_peripheral_spectrum_and_primitivity](../../blueprint/src/chapter/ch02_channels_peripheral_spectrum_and_primitivity.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:unital_conjtranspose_tp`](../../blueprint/src/chapter/ch02_channels_peripheral_spectrum_and_primitivity.tex#L660) | Proof entry | `KadisonSchwarz.isUnitalKraus_conjTranspose` |
| [`thm:adjoint_map_conjtranspose_family`](../../blueprint/src/chapter/ch02_channels_peripheral_spectrum_and_primitivity.tex#L674) | Proof entry | `Kraus.adjointMap_conjTranspose_eq_map` |
| [`thm:peripheral_conjtranspose_family`](../../blueprint/src/chapter/ch02_channels_peripheral_spectrum_and_primitivity.tex#L700) | Proof entry | `Kraus.peripheralEigenvalues_mapLM_conjTranspose` |

[ch02_channels_rectangular_kraus_maps](../../blueprint/src/chapter/ch02_channels_rectangular_kraus_maps.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:is_kraus_cp_iff_is_cp_map`](../../blueprint/src/chapter/ch02_channels_rectangular_kraus_maps.tex#L54) | Proof entry | `isKrausCP_iff_isCPMap` |
| [`lem:is_kraus_cp_basic`](../../blueprint/src/chapter/ch02_channels_rectangular_kraus_maps.tex#L68) | Proof entry | `IsKrausCP.map_posSemidef`, `IsKrausCP.map_le_map`, `IsKrausCPTP.isKrausCP` |
| [`lem:is_kraus_cptp_map_pos`](../../blueprint/src/chapter/ch02_channels_rectangular_kraus_maps.tex#L194) | Proof entry | `IsKrausCPTP.map_posSemidef` |

[ch02_channels_tensor_maps_and_controlled_trace](../../blueprint/src/chapter/ch02_channels_tensor_maps_and_controlled_trace.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:tensor_map_id_pos`](../../blueprint/src/chapter/ch02_channels_tensor_maps_and_controlled_trace.tex#L67) | Proof entry | `IsKrausCPTP.tensorMapId_posSemidef` |
| [`lem:id_tensor_map_pos`](../../blueprint/src/chapter/ch02_channels_tensor_maps_and_controlled_trace.tex#L81) | Proof entry | `IsKrausCPTP.idTensorMap_posSemidef` |
| [`lem:tensor_map_both_pos`](../../blueprint/src/chapter/ch02_channels_tensor_maps_and_controlled_trace.tex#L96) | Proof entry | `IsKrausCPTP.tensorMapBoth_posSemidef` |

[ch03_channel_representations_dilations_and_ordered_cp](../../blueprint/src/chapter/ch03_channel_representations_dilations_and_ordered_cp.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:stinespring_v_apply`](../../blueprint/src/chapter/ch03_channel_representations_dilations_and_ordered_cp.tex#L31) | Proof entry | `stinespringV_apply` |
| [`lem:stinespring_v_gen_apply`](../../blueprint/src/chapter/ch03_channel_representations_dilations_and_ordered_cp.tex#L52) | Proof entry | `stinespringVGen_apply` |
| [`thm:stinespring_v_conjTranspose_mul`](../../blueprint/src/chapter/ch03_channel_representations_dilations_and_ordered_cp.tex#L65) | Proof entry | `stinespringV_conjTranspose_mul` |
| [`thm:cp_exists_radon_nikodym`](../../blueprint/src/chapter/ch03_channel_representations_dilations_and_ordered_cp.tex#L835) | Proof entry | `IsCPMap.exists_radon_nikodym` |

[ch03_channel_representations_normal_forms_and_determinant](../../blueprint/src/chapter/ch03_channel_representations_normal_forms_and_determinant.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:lorentz_displayed_qubit_representatives`](../../blueprint/src/chapter/ch03_channel_representations_normal_forms_and_determinant.tex#L1280) | Proof entry | `Wolf.diagonalBellWeight`, `Wolf.diagonalPauliEigenvalue`, `Wolf.diagonalKrausCoefficient`, `Wolf.diagonalKraus`, `Wolf.diagonalMap`, `Wolf.sum_diagonalBellWeight`, `Wolf.diagonalBellWeight_nonneg_iff`, `Wolf.diagonalBellWeight_nonneg_of_ordered`, `Wolf.diagonalKraus_isTP`, `Wolf.diagonalMap_isChannel`, `Wolf.diagonalMap_pauli`, `Wolf.pauliTransferMatrix_diagonalMap`, `Wolf.isLorentzDiagonal_diagonalMap`, `Wolf.choiRank_diagonalMap`, `Wolf.nonDiagonalKrausBase`, `Wolf.nonDiagonalKrausCoefficient`, `Wolf.nonDiagonalKraus`, `Wolf.nonDiagonalMap`, `Wolf.nonDiagonalKraus_isTP`, `Wolf.nonDiagonalMap_isChannel`, `Wolf.nonDiagonalMap_apply`, `Wolf.pauliTransferMatrix_nonDiagonalMap`, `Wolf.isLorentzNonDiagonal_nonDiagonalMap`, `Wolf.choiRank_nonDiagonalMap_eq_three`, `Wolf.nonDiagonalBoundaryKraus`, `Wolf.nonDiagonalKraus_one_one`, `Wolf.nonDiagonalMap_one_eq_boundaryMap`, `Wolf.choiRank_nonDiagonalMap_one`, `Wolf.singularKraus`, `Wolf.singularMap`, `Wolf.singularKraus_isTP`, `Wolf.singularMap_isChannel`, `Wolf.singularMap_apply`, `Wolf.pauliTransferMatrix_singularMap`, `Wolf.isLorentzSingular_singularMap`, `Wolf.choiRank_singularMap` |

[ch04_positive_not_cp_positivity_reduction_and_breuer_hall](../../blueprint/src/chapter/ch04_positive_not_cp_positivity_reduction_and_breuer_hall.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [Kraus-form Kadison--Schwarz as a special case](../../blueprint/src/chapter/ch04_positive_not_cp_positivity_reduction_and_breuer_hall.tex#L465) | Proof entry | `kadison_schwarz_from_2positive` |

[ch05_schwarz_abstract_domains_and_order](../../blueprint/src/chapter/ch05_schwarz_abstract_domains_and_order.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`cor:two_variable_schwarz_equality_converse`](../../blueprint/src/chapter/ch05_schwarz_abstract_domains_and_order.tex#L731) | Proof entry | `SchwarzTwoVariable.mem_equalityAttaining_of_forall_eq` |

[ch05_schwarz_douglas](../../blueprint/src/chapter/ch05_schwarz_douglas.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:douglas_tfae`](../../blueprint/src/chapter/ch05_schwarz_douglas.tex#L3) | Proof entry | `Douglas.douglas_tfae` |
| [`lem:mul_pinv_eq_supportProj`](../../blueprint/src/chapter/ch05_schwarz_douglas.tex#L33) | Proof entry | `Douglas.mul_pinv_eq_supportProj` |
| [`thm:factorization_pinv`](../../blueprint/src/chapter/ch05_schwarz_douglas.tex#L48) | Proof entry | `Douglas.factorization_pinv` |
| [`thm:factorization_unique`](../../blueprint/src/chapter/ch05_schwarz_douglas.tex#L60) | Proof entry | `Douglas.factorization_unique` |
| [`thm:pinv_norm_minimal`](../../blueprint/src/chapter/ch05_schwarz_douglas.tex#L74) | Proof entry | `Douglas.pinv_norm_minimal` |

[ch05_schwarz_retractions_and_peripheral_equality](../../blueprint/src/chapter/ch05_schwarz_retractions_and_peripheral_equality.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:douglas_range_inclusion_factorization`](../../blueprint/src/chapter/ch05_schwarz_retractions_and_peripheral_equality.tex#L126) | Proof annotation | `Douglas.factorization_of_range_mulVecLin_le` |

[ch05_schwarz_schur_complement](../../blueprint/src/chapter/ch05_schwarz_schur_complement.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:schur_tfae`](../../blueprint/src/chapter/ch05_schwarz_schur_complement.tex#L3) | Proof entry | `SchurComplement.blockMatrix_posSemidef_iff`, `SchurComplement.blockMatrix_posSemidef_iff_contraction`, `SchurComplement.wolf_condition_three_not_sufficient` |
| [`lem:blockMatrix_isHermitian`](../../blueprint/src/chapter/ch05_schwarz_schur_complement.tex#L49) | Proof entry | `SchurComplement.blockMatrix_isHermitian` |

[ch05_schwarz_supporting_results](../../blueprint/src/chapter/ch05_schwarz_supporting_results.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:trace_mul_map_eq_trace_adjointMap_mul`](../../blueprint/src/chapter/ch05_schwarz_supporting_results.tex#L294) | Proof entry | `Kraus.trace_mul_map_eq_trace_adjointMap_mul` |
| [`lem:posSemidef_eq_zero_of_posDef_trace_mul_eq_zero`](../../blueprint/src/chapter/ch05_schwarz_supporting_results.tex#L307) | Proof entry | `Kraus.posSemidef_eq_zero_of_posDef_trace_mul_eq_zero` |

[ch07_qpf_cesaro_fixed_points](../../blueprint/src/chapter/ch07_qpf_cesaro_fixed_points.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:peripheral_spectral_complementarity`](../../blueprint/src/chapter/ch07_qpf_cesaro_fixed_points.tex#L84) | Proof entry | `Module.End.isCompl_peripheralSubspace_nonPeripheralSubspace` |
| [`thm:peripheral_spectral_projection_properties`](../../blueprint/src/chapter/ch07_qpf_cesaro_fixed_points.tex#L177) | Proof entry | `Module.End.range_peripheralProjection`, `Module.End.isIdempotentElem_peripheralProjection`, `Module.End.peripheralProjection_comp`, `Module.End.peripheralWeightedProjection_eq_comp`, `Module.End.peripheralWeightedProjection_eq_peripheralProjection_comp`, `Module.End.peripheralProjection_apply_of_mem_eigenspace`, `Module.End.peripheralWeightedProjection_apply_of_mem_eigenspace` |

[ch08_spectral_supporting_results](../../blueprint/src/chapter/ch08_spectral_supporting_results.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:spectralRadius_lt_one_of_eigenvalues_lt_one`](../../blueprint/src/chapter/ch08_spectral_supporting_results.tex#L104) | Proof entry | `spectralRadius_lt_one_of_eigenvalues_lt_one` |
| [`thm:compression_isometry_projection`](../../blueprint/src/chapter/ch08_spectral_supporting_results.tex#L313) | Proof entry | `cornerSubmoduleMatrixLinearEquiv` |

[ch09_channel_asymptotics_fixed_points_and_wedderburn_i](../../blueprint/src/chapter/ch09_channel_asymptotics_fixed_points_and_wedderburn_i.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:scalar_conditional_expectation_apply`](../../blueprint/src/chapter/ch09_channel_asymptotics_fixed_points_and_wedderburn_i.tex#L31) | Proof entry | `Kraus.scalarConditionalExpectation_apply` |
| [`thm:scalar_conditional_expectation_unital`](../../blueprint/src/chapter/ch09_channel_asymptotics_fixed_points_and_wedderburn_i.tex#L43) | Proof entry | `Kraus.scalarConditionalExpectation_unital` |
| [`thm:scalar_conditional_expectation_idempotent`](../../blueprint/src/chapter/ch09_channel_asymptotics_fixed_points_and_wedderburn_i.tex#L54) | Proof entry | `Kraus.scalarConditionalExpectation_idempotent` |
| [`lem:scalar_conditional_expectation_range_scalar`](../../blueprint/src/chapter/ch09_channel_asymptotics_fixed_points_and_wedderburn_i.tex#L66) | Proof entry | `Kraus.scalarConditionalExpectation_range_scalar` |
| [`lem:scalar_conditional_expectation_fixes_scalar`](../../blueprint/src/chapter/ch09_channel_asymptotics_fixed_points_and_wedderburn_i.tex#L78) | Proof entry | `Kraus.scalarConditionalExpectation_fixes_scalar` |
| [`thm:scalar_conditional_expectation_absorbs_adjointMap`](../../blueprint/src/chapter/ch09_channel_asymptotics_fixed_points_and_wedderburn_i.tex#L89) | Proof entry | `Kraus.scalarConditionalExpectation_absorbs_adjointMap` |
| [`thm:adjointMap_absorbs_scalarConditionalExpectation`](../../blueprint/src/chapter/ch09_channel_asymptotics_fixed_points_and_wedderburn_i.tex#L101) | Proof entry | `Kraus.adjointMap_absorbs_scalarConditionalExpectation` |
| [`lem:scalar_conditional_expectation_mem_adjointFixedPoints`](../../blueprint/src/chapter/ch09_channel_asymptotics_fixed_points_and_wedderburn_i.tex#L115) | Proof entry | `Kraus.scalarConditionalExpectation_mem_adjointFixedPoints` |

[ch11_semigroup_dissipation_and_primitivity](../../blueprint/src/chapter/ch11_semigroup_dissipation_and_primitivity.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [Semigroup power identity](../../blueprint/src/chapter/ch11_semigroup_dissipation_and_primitivity.tex#L235) | Proof entry | `semigroup_pow` |
| [Density matrices are nonzero](../../blueprint/src/chapter/ch11_semigroup_dissipation_and_primitivity.tex#L245) | Proof entry | `ne_zero_of_mem_densityMatrices'` |
| [Generator eigenvectors along the exponential semigroup](../../blueprint/src/chapter/ch11_semigroup_dissipation_and_primitivity.tex#L254) | Proof entry | `expSemigroup_apply_eigenvector` |
| [Spectral mapping for semigroup generators](../../blueprint/src/chapter/ch11_semigroup_dissipation_and_primitivity.tex#L264) | Proof entry | `eigenvalue_exp_of_eigenvalue_generator` |
| [Peripheral generator eigenvalues are purely imaginary](../../blueprint/src/chapter/ch11_semigroup_dissipation_and_primitivity.tex#L293) | Proof entry | `re_eq_zero_of_peripheral_generator` |
| [Peripheral cardinality bound](../../blueprint/src/chapter/ch11_semigroup_dissipation_and_primitivity.tex#L305) | Proof entry | `peripheral_card_le_finrank` |
| [Bounded order under peripheral power-closure](../../blueprint/src/chapter/ch11_semigroup_dissipation_and_primitivity.tex#L316) | Proof entry | `bounded_root_of_peripheral_closed_powers` |
| [Peripheral powers stay peripheral under irreducibility](../../blueprint/src/chapter/ch11_semigroup_dissipation_and_primitivity.tex#L328) | Proof entry | `peripheral_powers_closed_of_irreducible_channel_with_fixed` |

[ch12_entropy_mutual_information](../../blueprint/src/chapter/ch12_entropy_mutual_information.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:entropy_strong_subadditivity`](../../blueprint/src/chapter/ch12_entropy_mutual_information.tex#L51) | Proof entry | `Entropy.strongSubadditivity` |
| [`thm:entropy_ssa_equality_quantum_markov`](../../blueprint/src/chapter/ch12_entropy_mutual_information.tex#L84) | Proof entry | `Entropy.ssaEquality_iff_exists_quantumMarkovDecomposition` |

[ch12_entropy_von_neumann_and_relative_ii](../../blueprint/src/chapter/ch12_entropy_von_neumann_and_relative_ii.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:support_inverse_square_root_hermitian`](../../blueprint/src/chapter/ch12_entropy_von_neumann_and_relative_ii.tex#L15) | Proof entry | `Matrix.PosSemidef.supportInvSqrt_isHermitian` |
| [`lem:partial_trace_support_petz_map_apply`](../../blueprint/src/chapter/ch12_entropy_von_neumann_and_relative_ii.tex#L268) | Proof entry | `Matrix.partialTraceRightPetzMap_apply` |

[ch13_source_reduction](../../blueprint/src/chapter/ch13_source_reduction.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:product_reference_density_error`](../../blueprint/src/chapter/ch13_source_reduction.tex#L358) | Statement and proof annotations | `Matrix.partialTraceRight_tensorVector_eq_smul`, `Matrix.rectangularTraceNorm_product_reference_sub_le`, `Matrix.rectangularTraceNorm_partialTraceRight_sub_product_reference_le`, `Matrix.rectangularTraceNorm_partialTraceRight_sub_product_reference_le_of_norm_sub_le` |
| [`cor:product_reference_norm_compression`](../../blueprint/src/chapter/ch13_source_reduction.tex#L398) | Statement and proof annotations | `Matrix.one_sub_le_norm_of_product_reference`, `Matrix.trace_deficit_partialTraceRight_le_of_product_reference`, `Matrix.rectangularTraceNorm_sub_pure_le_of_product_reference` |
| [`lem:rectangular_trace_norm_reindex`](../../blueprint/src/chapter/ch13_source_reduction.tex#L433) | Statement and proof annotations | `Matrix.rectangularTraceNorm_reindex` |

[replica_excitation_compression](../../blueprint/src/fragment/replica_excitation_compression.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:positive_form_finite_sum`](../../blueprint/src/fragment/replica_excitation_compression.tex#L9) | Statement and proof annotations | `Matrix.PosSemidef.re_dotProduct_sum_mulVec_le_card_sum` |
| [`thm:replica_cutoff_component_bound`](../../blueprint/src/fragment/replica_excitation_compression.tex#L28) | Statement and proof annotations | `Matrix.re_dotProduct_replicaDefectCutoff_le_of_component_bounds` |
| [`thm:replica_excitation_compression_bound`](../../blueprint/src/fragment/replica_excitation_compression.tex#L64) | Statement and proof annotations | `Matrix.compression_le_of_replicaExcitationComponent_bounds` |

</details>
