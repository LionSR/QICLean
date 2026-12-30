import QICLean
set_option pp.universes false
#print axioms Wielandt.trace_pow_bound_of_missing
#print axioms Wielandt.pow_eq_top_of_sylvester
#print axioms Wielandt.pow_eq_top_of_not_normalized
#print axioms Wielandt.pow_eq_top_of_algebra_translate
#print axioms Wielandt.exists_spreading_compression
#print axioms Wielandt.pow_eq_top_of_head_transitions
#print axioms Wielandt.wordSpan_eq_top_of_sq_sub_one
#print axioms Wielandt.pow_eq_top_of_cycle_edge
#print axioms Wielandt.headMap
#print axioms Wielandt.IsPersistentPrefix.headMap_ne_zero
#print axioms Wielandt.sum_finrank_headMap_le
#print axioms Wielandt.HeadStep
#print axioms Wielandt.HeadStep.exists_factor
#print axioms Wielandt.HeadStep.rowTransition
#print axioms Wielandt.PersistentHead
#print axioms Wielandt.exists_head_transitions
#print axioms Wielandt.exists_cyclic_basis_of_missing
#print axioms Wielandt.exists_pow_translate_of_charpoly_eq
#print axioms Kraus.wordSpan_eq_top_of_isNormal_of_sq_sub_one
#print axioms Kraus.wielandtIndex_le_sq_sub_one
#print axioms Kraus.wordSpan_eq_top_of_isNormal_of_singular
#print axioms Kraus.wielandtIndex_le_of_singular
#print axioms Kraus.wordSpan_eq_top_of_isNormal_of_rank_one
#print axioms Kraus.wielandtIndex_le_of_rank_one
#print axioms Kraus.wielandtIndex_le_of_algebra_translate
#print axioms Kraus.wielandtIndex_le_of_pvm
#print axioms Kraus.choiMatrix_mapLM_pow_posDef_iff_primitive_of_sq_sub_one
#print axioms Wielandt.endSubmodule_pow_eq_top_of_sq_sub_one
#print axioms Wielandt.matrixSubmodule_pow_eq_top_of_sq_sub_one
#print axioms Wielandt.matrixSubmodule_pow_eq_top_of_singular
#print axioms Wielandt.matrixSubmodule_pow_eq_top_of_rank_one
#print axioms Wielandt.matrixSubmodule_pow_eq_top_of_algebra_translate
#print axioms Wielandt.matrixSpan_pow_eq_top_of_sq_sub_one
#print axioms Wielandt.exists_long_normalized_pow
#print axioms Wielandt.missing_apply_iff_of_normalized
#print axioms Wielandt.infinite_charpoly_fiber_of_trace_bound
#print axioms Kraus.populationMatrix
#print axioms Kraus.populationMatrix_mem_colStochastic
#print axioms Kraus.diag_mapLM_pow_eq_stochasticFamily_of_row_support
#print axioms Kraus.shiftReset_diag_mapLM_pow
#print axioms Kraus.shiftReset_stochastic_indices
#print axioms Kraus.shiftReset_population_delay
#print axioms Wielandt.exists_cond_bound_of_missing
#print axioms Wielandt.pow_eq_top_of_rank_one_return
#print axioms Wielandt.endSubmodule_pow_eq_top_of_rank_one
#print axioms Wielandt.pow_restrict_eq_top
#print axioms Wielandt.lt_finrank_mul_of_missing
#print axioms Wielandt.RowTransition
#print axioms Wielandt.RowTransition.trans
#print axioms Wielandt.RowTransition.finrank_le
#print axioms Wielandt.RowTransition.map_eq_range
#print axioms Wielandt.RowTransition.min_le_finrank_map_pow
#print axioms Wielandt.RowTransition.map_pow_eq_range_of_finrank
#print axioms Wielandt.RowTransition.map_pow_eq_range
#print axioms Wielandt.finrank_pow_lt_of_isUnit
#print axioms Wielandt.pow_eq_top_of_isUnit_of_finrank
#print axioms Wielandt.finrank_or_growth_of_rotation
#print axioms Wielandt.exists_pow_apply_eq_of_sharp
#print axioms Kraus.shiftReset
#print axioms Kraus.shiftReset_isTP
#print axioms Kraus.shiftReset_has_rank_one
#print axioms Kraus.shiftReset_mem_return_times
#print axioms Kraus.shiftReset_wordSpan_eq_top
#print axioms Kraus.shiftReset_isNormal
#print axioms Kraus.shiftReset_return_times_gap
#print axioms Kraus.shiftReset_vectorSpreadSpan_ne_top
#print axioms Kraus.shiftReset_wielandtIndex
#print axioms Wielandt.wordSpan_eq_top_of_first_kernel
#print axioms Wielandt.endSubmodule_pow_eq_top_of_singular_letter
#print axioms Wielandt.endSubmodule_pow_eq_top_of_singular
#print axioms IsPositivityImproving.traceAdjointMap
#print axioms isPositivityImproving_traceAdjointMap_pow_iff
#print axioms Kraus.vectorSpreadSpan_eq_top_of_sq_sub_dim_add_one
#print axioms Kraus.isPositivityImproving_pow_of_sq_sub_dim_add_one
#print axioms Kraus.shiftReset_isPositivityImproving_pow_iff
#print axioms Kraus.shiftReset_positivityImprovingIndex
#print axioms Kraus.exists_qubit_unital_schwarz_index_three
#print axioms IsChannel.positivityImprovingIndex_le_sq_sub_dim_add_one
#print axioms isGreatest_positivityImprovingIndex
#print axioms Wielandt.not_smul_le_of_pow_eq_top
#print axioms Wielandt.pow_smul_eq_top_of_growth
#print axioms Wielandt.RowTransition.pow_eq_top
#print axioms LinearMap.finrank_ker_le_of_surjective_intertwiner
#print axioms LinearMap.finrank_le_ker_commutator
#print axioms LinearMap.finrank_range_commutator_le
#print axioms LinearMap.mapsTo_ker_range_of_maximal_rank
#check IsChannel.positivityImprovingIndex_le_sq_sub_dim_add_one
#check isGreatest_positivityImprovingIndex
#check Wielandt.exists_pow_apply_eq_of_sharp
#check Kraus.wielandtIndex_le_of_pvm
example {D : ℕ} (hD : 2 ≤ D) :
    IsGreatest {q : ℕ | ∃ E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsChannel E ∧ (∃ n : ℕ, IsPositivityImproving (E ^ n)) ∧ positivityImprovingIndex E = q}
      (D ^ 2 - D + 1) := isGreatest_positivityImprovingIndex hD
example {ι : Type} (K : ι → Matrix (Fin 7) (Fin 7) ℂ) (hn : Kraus.IsNormal K)
    (x : Fin 7 → ℂ) (hx : x ≠ 0) : Kraus.vectorSpreadSpan K x 43 = ⊤ :=
  Kraus.vectorSpreadSpan_eq_top_of_sq_sub_dim_add_one K hn (by decide) x hx
example {ι : Type} [Fintype ι] (K : ι → Matrix (Fin 5) (Fin 5) ℂ)
    (hn : Kraus.IsNormal K) : IsPositivityImproving (Kraus.mapLM K ^ 21) :=
  Kraus.isPositivityImproving_pow_of_sq_sub_dim_add_one K hn (by decide)
#check Kraus.choiMatrix_mapLM_pow_posDef_iff_primitive_of_sq_sub_one
#check Kraus.exists_qubit_unital_schwarz_index_three
example : Kraus.wielandtIndex (Kraus.shiftReset 2) = 7 :=
  Kraus.shiftReset_wielandtIndex (by decide)
example : ¬IsPositivityImproving ((Kraus.mapLM (Kraus.shiftReset 1)) ^ 2) := by
  rw [Kraus.shiftReset_isPositivityImproving_pow_iff (by decide)]
  decide
example : positivityImprovingIndex (Kraus.mapLM (Kraus.shiftReset 1)) = 3 :=
  Kraus.shiftReset_positivityImprovingIndex (by decide)
example : positivityImprovingIndex (Kraus.mapLM (Kraus.shiftReset 3)) = 13 :=
  Kraus.shiftReset_positivityImprovingIndex (by decide)
example : positivityImprovingIndex (Kraus.mapLM (Kraus.stochasticFamily
    (Kraus.populationMatrix (Kraus.shiftReset 3)))) = 10 :=
  (Kraus.shiftReset_stochastic_indices (by decide : 0 < 3)).2
example : Kraus.wielandtIndex (Kraus.shiftReset 3) ≤ 13 := by
  obtain ⟨B, hB, hr⟩ := Kraus.shiftReset_has_rank_one 3
  exact Kraus.wielandtIndex_le_of_rank_one _ (Kraus.shiftReset_isNormal (by decide)) hB hr
example {D : ℕ} [NeZero D] (E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) (h : IsChannel E)
    (h' : ∃ n : ℕ, IsPositivityImproving (E ^ n)) :
    positivityImprovingIndex E ≤ D ^ 2 - D + 1 := h.positivityImprovingIndex_le_sq_sub_dim_add_one h'
