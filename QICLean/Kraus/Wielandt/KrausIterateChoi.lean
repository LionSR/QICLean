/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Hermitian.FrameOperator
public import QICLean.Channel.KrausMap.KrausRank
public import QICLean.Kraus.Transfer
public import QICLean.Kraus.WordSpan
public import QICLean.Kraus.Wielandt.Primitivity.EasyDirections

/-!
# Positive-definite Choi matrices and Choi rank of finite Kraus-map iterates

For a finite Kraus family `K`, the operators in the `m`-fold iterate are the
length-`m` Kraus words. Its Choi matrix is therefore the frame operator of the
normalized vectorized words. The Choi matrix is positive definite exactly when
those words span the full matrix algebra, and the Choi rank of the map equals
the dimension of the span of its Kraus operators (the exact one-letter word span).

## Main declarations

* `Kraus.choiMatrix_mapLM_pow_posDef_iff_wordSpan_eq_top` characterizes one
  fixed iterate.
* `Kraus.eventually_choiMatrix_mapLM_pow_posDef_iff_isNormal`
  gives the corresponding eventual statement.
* `Kraus.hasEventuallyFullVectorSpread_of_eventually_choiMatrix_mapLM_pow_posDef`
  proves Wolf's implication from item 4 to item 2.
* `Channel.choiRank_mapLM_eq_finrank_span`,
  `Channel.choiRank_mapLM_eq_finrank_wordSpan_one` identify the Choi rank with
  the dimension of the one-letter Kraus span.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace Kraus

variable {ι : Type*} {D : ℕ}

private theorem span_normalized_uncurry_words_eq_top_iff
    [NeZero D] (K : ι → Matrix (Fin D) (Fin D) ℂ) (m : ℕ) :
    Submodule.span ℂ
        (Set.range fun σ : Fin m → ι =>
          fun p : Fin D × Fin D =>
            ((1 : ℂ) / ((D : ℝ).sqrt : ℂ)) *
              Kraus.evalWord K (List.ofFn σ) p.fst p.snd) = ⊤ ↔
      wordSpan K m = ⊤ := by
  let e : Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] ((Fin D × Fin D) → ℂ) :=
    (LinearEquiv.curry ℂ ℂ (Fin D) (Fin D)).symm
  let c : ℂ := (1 : ℂ) / ((D : ℝ).sqrt : ℂ)
  have hD : D ≠ 0 := NeZero.ne D
  have hsqrtR : (D : ℝ).sqrt ≠ 0 :=
    (Real.sqrt_ne_zero (Nat.cast_nonneg D)).2 (Nat.cast_ne_zero.2 hD)
  have hsqrtC : ((D : ℝ).sqrt : ℂ) ≠ 0 := by
    exact_mod_cast hsqrtR
  have hc : c ≠ 0 := one_div_ne_zero hsqrtC
  have hscale :
      Submodule.span ℂ
          (Set.range fun σ : Fin m → ι =>
            c • e (Kraus.evalWord K (List.ofFn σ))) =
        Submodule.span ℂ
          (Set.range fun σ : Fin m → ι =>
            e (Kraus.evalWord K (List.ofFn σ))) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨σ, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨σ, rfl⟩
      change e (Kraus.evalWord K (List.ofFn σ)) ∈ _
      rw [← inv_smul_smul₀ hc (e (Kraus.evalWord K (List.ofFn σ)))]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
  have hmap :
      Submodule.map e.toLinearMap (wordSpan K m) =
        Submodule.span ℂ
          (Set.range fun σ : Fin m → ι =>
            e (Kraus.evalWord K (List.ofFn σ))) := by
    rw [wordSpan, Submodule.map_span]
    congr 1
    ext v
    simp
  change Submodule.span ℂ
      (Set.range fun σ : Fin m → ι =>
        c • e (Kraus.evalWord K (List.ofFn σ))) = ⊤ ↔ _
  rw [hscale, ← hmap]
  exact Submodule.map_eq_top_iff

/-- Wolf, Section 6.8, items 3 and 4 at a fixed iterate: the Choi matrix of a
finite Kraus-map iterate is positive definite exactly when the Kraus words of
that length span the full matrix algebra. -/
theorem choiMatrix_mapLM_pow_posDef_iff_wordSpan_eq_top
    [Fintype ι] [NeZero D] (K : ι → Matrix (Fin D) (Fin D) ℂ) (m : ℕ) :
    (ChoiRectangular.choiMatrix ((mapLM K) ^ m)).PosDef ↔
      wordSpan K m = ⊤ := by
  classical
  let wordEquiv := Fintype.equivFin (Fin m → ι)
  let W : Fin (Fintype.card (Fin m → ι)) → Matrix (Fin D) (Fin D) ℂ :=
    fun j => Kraus.evalWord K (List.ofFn (wordEquiv.symm j))
  have hW : ∀ X : Matrix (Fin D) (Fin D) ℂ,
      ((mapLM K) ^ m) X = ∑ j, W j * X * (W j)ᴴ := by
    intro X
    rw [mapLM_pow_apply]
    exact Fintype.sum_equiv wordEquiv _ _ fun σ => by simp [W]
  rw [Channel.choiMatrix_eq_sum_vecMulVec_of_kraus W ((mapLM K) ^ m) hW]
  rw [Matrix.posDef_sum_vecMulVec_iff_span_eq_top]
  have hrange :
      Set.range (fun j =>
          fun p : Fin D × Fin D =>
            ((1 : ℂ) / ((D : ℝ).sqrt : ℂ)) * W j p.fst p.snd) =
        Set.range (fun σ : Fin m → ι =>
          fun p : Fin D × Fin D =>
            ((1 : ℂ) / ((D : ℝ).sqrt : ℂ)) *
              Kraus.evalWord K (List.ofFn σ) p.fst p.snd) := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨wordEquiv.symm j, rfl⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨wordEquiv σ, ?_⟩
      simp [W]
  rw [hrange]
  exact span_normalized_uncurry_words_eq_top_iff K m

/-- Wolf, Section 6.8, items 3 and 4 in eventual form: a finite Kraus family
has eventually full word span exactly when the Choi matrices of all sufficiently
large iterates are positive definite, that is, exactly when it is normal. -/
theorem eventually_choiMatrix_mapLM_pow_posDef_iff_isNormal
    [Fintype ι] [NeZero D] (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    (∀ᶠ m : ℕ in Filter.atTop,
      (ChoiRectangular.choiMatrix ((mapLM K) ^ m)).PosDef) ↔
      IsNormal K := by
  rw [isNormal_iff_eventually_isNBlkInjective]
  constructor
  · intro h
    filter_upwards [h] with m hm
    exact (choiMatrix_mapLM_pow_posDef_iff_wordSpan_eq_top K m).mp hm
  · intro h
    filter_upwards [h] with m hm
    exact (choiMatrix_mapLM_pow_posDef_iff_wordSpan_eq_top K m).mpr hm

/-- Wolf, Theorem 6.8, item 4 implies item 2: eventual positive definiteness of
Kraus-map Choi matrices gives eventual full vector spread. -/
theorem hasEventuallyFullVectorSpread_of_eventually_choiMatrix_mapLM_pow_posDef
    [Fintype ι] [NeZero D] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hK : ∀ᶠ m : ℕ in Filter.atTop,
      (ChoiRectangular.choiMatrix ((mapLM K) ^ m)).PosDef) :
    HasEventuallyFullVectorSpread K :=
  hasEventuallyFullVectorSpread_of_isNormal K
    ((eventually_choiMatrix_mapLM_pow_posDef_iff_isNormal K).mp hK)

end Kraus

/-! ## Choi rank and the one-letter Kraus span -/

section ChoiRankSpan

open scoped Pointwise
open Matrix

namespace Channel

private theorem rank_sum_vecMulVec_eq_finrank_span
    {n ι : Type*} [Finite n] [Fintype ι] (v : ι → n → ℂ) :
    (∑ i : ι, Matrix.vecMulVec (v i) (star (v i))).rank =
      Module.finrank ℂ (Submodule.span ℂ (Set.range v)) := by
  classical
  let : Fintype n := Fintype.ofFinite n
  let C : Matrix n ι ℂ := fun p i ↦ v i p
  have hsum :
      ∑ i : ι, Matrix.vecMulVec (v i) (star (v i)) = C * Cᴴ := by
    ext p q
    rw [Matrix.sum_apply, Matrix.mul_apply]
    rfl
  rw [hsum, Matrix.rank_self_mul_conjTranspose, ← Matrix.finrank_span_range_col]
  rfl

/-- The Choi rank of a finite Kraus map equals the dimension of the span of
its Kraus operators. The normalization of the Choi matrix has no effect on
rank, including when the matrix algebra has dimension zero. -/
theorem choiRank_mapLM_eq_finrank_span {ι : Type*} [Fintype ι] {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    choiRank (Kraus.mapLM K) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range K)) := by
  classical
  let e := Fintype.equivFin ι
  let K' : Fin (Fintype.card ι) → Matrix (Fin D) (Fin D) ℂ := K ∘ e.symm
  have hmap : Kraus.mapLM K = Kraus.mapLM K' := by
    apply LinearMap.ext
    intro X
    simp only [Kraus.mapLM_apply, K']
    exact (Equiv.sum_comp e.symm (fun i ↦ K i * X * (K i)ᴴ)).symm
  have hrangeK : Set.range K' = Set.range K := e.symm.surjective.range_comp K
  rw [hmap, ← hrangeK]
  by_cases hD : D = 0
  · subst D
    have hchoi : ChoiRectangular.choiMatrix (Kraus.mapLM K') = 0 :=
      Subsingleton.elim _ _
    have hspan : Submodule.span ℂ (Set.range K') = ⊥ := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        rw [Subsingleton.elim (K' j) 0]
        exact Submodule.zero_mem _
      · exact bot_le
    change (ChoiRectangular.choiMatrix (Kraus.mapLM K')).rank = _
    rw [hchoi, Matrix.rank_zero, hspan]
    simp
  · let c : ℂ := 1 / ((D : ℝ).sqrt : ℂ)
    let v : Fin (Fintype.card ι) → (Fin D × Fin D → ℂ) :=
      fun j p ↦ c * K' j p.fst p.snd
    have hc : c ≠ 0 := by
      dsimp [c]
      have hDpos : 0 < D := Nat.pos_of_ne_zero hD
      have hsqrt : Real.sqrt (D : ℝ) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by exact_mod_cast hDpos)
      simp [hsqrt]
    change (ChoiRectangular.choiMatrix (Kraus.mapLM K')).rank = _
    rw [choiMatrix_mapLM_eq_sum_vecMulVec]
    change (∑ j : Fin (Fintype.card ι), Matrix.vecMulVec (v j) (star (v j))).rank = _
    rw [rank_sum_vecMulVec_eq_finrank_span]
    let eLin : Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] (Fin D × Fin D → ℂ) :=
      (LinearEquiv.curry ℂ ℂ (Fin D) (Fin D)).symm
    have hv : v = fun j ↦ c • eLin (K' j) := by
      funext j p
      rfl
    rw [hv]
    have hrange : Set.range (fun j ↦ c • eLin (K' j)) =
        c • Set.range (fun j ↦ eLin (K' j)) := by
      ext x
      simp only [Set.mem_range, Set.mem_smul_set]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨eLin (K' j), ⟨j, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
    rw [hrange, Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr hc)]
    have hmapSpan : (Submodule.span ℂ (Set.range K')).map (eLin : _ →ₗ[ℂ] _) =
        Submodule.span ℂ (Set.range (fun j ↦ eLin (K' j))) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp
    rw [← hmapSpan, eLin.finrank_map_eq]

/-- The Choi rank of a finite Kraus map is the dimension of its exact
one-letter word span. -/
theorem choiRank_mapLM_eq_finrank_wordSpan_one {ι : Type*} [Fintype ι] {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    choiRank (Kraus.mapLM K) = Module.finrank ℂ (Kraus.wordSpan K 1) := by
  rw [choiRank_mapLM_eq_finrank_span, Kraus.wordSpan_one]

end Channel

end ChoiRankSpan
