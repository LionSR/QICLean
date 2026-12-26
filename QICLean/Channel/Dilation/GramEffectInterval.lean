/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import QICLean.Init.EmptyIndex
import QICLean.Channel.Dilation.OrderedCP
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt

/-!
# Effect intervals under a common Gram factor

A matrix effect is a positive matrix bounded by the identity. If `Bᴴ * B = ρ`,
then `E ↦ Bᴴ * E * B` maps the effect interval onto the order interval
`[0, ρ]`, including singular `ρ`. If `B` has a right inverse, the map is
an order isomorphism. Every positive matrix has such a factor with exactly
`rank ρ` rows, the least possible number.

The factorization uses the rectangular Douglas lemma proved for Wolf,
Theorem 2.3. Families whose sum is `ρ` correspond at minimal dimension to
effects whose sum is the identity, the finite mixed-ensemble version of
the Hughston--Jozsa--Wootters measurement construction.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder BigOperators

noncomputable section

namespace Matrix

variable {n r : Type*} [Fintype n] [Fintype r]

omit [Fintype n] in
/-- Matrix congruence by a possibly rectangular factor preserves the
positive semidefinite order. -/
theorem gram_sandwich_mono [Finite n] (B : Matrix r n ℂ) :
    Monotone (fun E : Matrix r r ℂ ↦ Bᴴ * E * B) := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  intro E F h
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).conjTranspose_mul_mul_same B

variable [DecidableEq r]

omit [Fintype n] in
/-- The order interval below a Gram matrix is exactly the image of the
effect interval under congruence by the supplied factor. No faithfulness
or rank assumption is needed on the factor. -/
theorem mem_Icc_gram_iff_exists_effect [Finite n] (B : Matrix r n ℂ) (W : Matrix n n ℂ) :
    W ∈ Set.Icc (0 : Matrix n n ℂ) (Bᴴ * B) ↔
      ∃ E ∈ Set.Icc (0 : Matrix r r ℂ) (1 : Matrix r r ℂ), Bᴴ * E * B = W := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  constructor
  · intro hW
    have hpos : W.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hW.1
    let A : Matrix n n ℂ := hpos.isHermitian.cfc Real.sqrt
    have hA : Aᴴ * A = W := by
      rw [hpos.cfc_sqrt_isHermitian.eq, hpos.cfc_sqrt_mul_self]
    have hle : Aᴴ * A ≤ Bᴴ * B := by rw [hA]; exact hW.2
    obtain ⟨C, hC, hfactor⟩ := exists_contraction_mul_of_conjTranspose_mul_le A B hle
    refine ⟨Cᴴ * C, ⟨(posSemidef_conjTranspose_mul_self C).nonneg, hC⟩, ?_⟩
    rw [← hA, hfactor, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  · rintro ⟨E, hE, rfl⟩
    exact ⟨by simpa using gram_sandwich_mono B hE.1,
      by simpa using gram_sandwich_mono B hE.2⟩

/-- A right inverse of `B` recovers the effect from its image without
inverting the Gram matrix. -/
theorem gram_sandwich_recover (B : Matrix r n ℂ) (R : Matrix n r ℂ)
    (hR : B * R = 1) (E : Matrix r r ℂ) :
    Rᴴ * (Bᴴ * E * B) * R = E := by
  calc
    _ = (B * R)ᴴ * E * (B * R) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = E := by rw [hR, conjTranspose_one, one_mul, mul_one]

/-- For a factor with a right inverse, congruence reflects as well as
preserves the positive semidefinite order. -/
theorem gram_sandwich_le_iff (B : Matrix r n ℂ) (R : Matrix n r ℂ) (hR : B * R = 1)
    (E F : Matrix r r ℂ) :
    Bᴴ * E * B ≤ Bᴴ * F * B ↔ E ≤ F := by
  refine ⟨fun h ↦ ?_, fun h ↦ gram_sandwich_mono B h⟩
  have hh : Rᴴ * (Bᴴ * E * B) * R ≤ Rᴴ * (Bᴴ * F * B) * R := gram_sandwich_mono R h
  rwa [gram_sandwich_recover B R hR E, gram_sandwich_recover B R hR F] at hh

/-- The interval of effects on a minimal Gram factor and the order interval
below the Gram matrix are order-isomorphic. The inverse is congruence by
any right inverse of the factor. -/
def gramEffectOrderIso (B : Matrix r n ℂ) (R : Matrix n r ℂ) (hR : B * R = 1) :
    Set.Icc (0 : Matrix r r ℂ) 1 ≃o Set.Icc (0 : Matrix n n ℂ) (Bᴴ * B) where
  toFun E := ⟨Bᴴ * E.val * B, (mem_Icc_gram_iff_exists_effect B _).2 ⟨E.val, E.property, rfl⟩⟩
  invFun W := ⟨Rᴴ * W.val * R, by
    obtain ⟨E, hE, heq⟩ := (mem_Icc_gram_iff_exists_effect B _).1 W.property
    rwa [← heq, gram_sandwich_recover B R hR E]⟩
  left_inv E := Subtype.ext (gram_sandwich_recover B R hR E.val)
  right_inv W := by
    obtain ⟨E, _, heq⟩ := (mem_Icc_gram_iff_exists_effect B _).1 W.property
    apply Subtype.ext
    change Bᴴ * (Rᴴ * W.val * R) * B = W.val
    rw [← heq, gram_sandwich_recover B R hR E]
  map_rel_iff' := gram_sandwich_le_iff B R hR _ _

/-- A finite family of effects sums to the identity exactly when its
images sum to the Gram matrix, provided the factor has a right inverse. -/
theorem sum_gram_sandwich_eq_gram_iff {ι : Type*} [Fintype ι]
    (B : Matrix r n ℂ) (R : Matrix n r ℂ) (hR : B * R = 1) (E : ι → Matrix r r ℂ) :
    (∑ i, Bᴴ * E i * B) = Bᴴ * B ↔ ∑ i, E i = 1 := by
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  have hOne : Bᴴ * B = Bᴴ * (1 : Matrix r r ℂ) * B := by rw [Matrix.mul_one]
  rw [hOne]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hh := congrArg (fun W : Matrix n n ℂ ↦ Rᴴ * W * R) h
  simpa only [gram_sandwich_recover B R hR] using hh

section MinimalFactor

variable {ρ : Matrix n n ℂ}

/-- A positive semidefinite matrix has a Gram factor with exactly as many
rows as its rank, and this factor has a right inverse. The spectral
construction works unchanged for the zero matrix. -/
theorem PosSemidef.exists_rank_gram_factor_rightInverse (hρ : ρ.PosSemidef) :
    ∃ (B : Matrix (Fin ρ.rank) n ℂ) (R : Matrix n (Fin ρ.rank) ℂ),
      Bᴴ * B = ρ ∧ B * R = 1 := by
  classical
  obtain ⟨a, U, ha, hU, hρeq⟩ := hρ.exists_compact_spectral_isometry
  let S : Matrix (Fin ρ.rank) (Fin ρ.rank) ℂ := diagonal (fun i ↦ (Real.sqrt (a i) : ℂ))
  let L : Matrix (Fin ρ.rank) (Fin ρ.rank) ℂ := diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)⁻¹)
  have hS : Sᴴ = S := by simp [S]
  have hSS : S * S = diagonal (fun i ↦ (a i : ℂ)) := by
    dsimp only [S]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact_mod_cast Real.mul_self_sqrt (ha i).le
  have hSL : S * L = 1 := by
    dsimp only [S, L]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 (ha i)).ne')
  refine ⟨S * Uᴴ, U * L, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, hS]
    calc
      _ = U * (S * S) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hSS]; exact hρeq.symm
  · calc
      _ = S * (Uᴴ * U) * L := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, mul_one, hSL]

set_option linter.unusedFintypeInType false in
omit [DecidableEq r] in
/-- A Gram factor cannot have fewer rows than the rank of the matrix
it represents. -/
theorem rank_le_card_of_gram_factor (B : Matrix r n ℂ) (hB : Bᴴ * B = ρ) :
    ρ.rank ≤ Fintype.card r := by
  rw [← hB]
  exact (rank_mul_le_right Bᴴ B).trans B.rank_le_card_height

/-- A common rank-sized factor realizes every member of a family of
matrices in the order interval below `ρ`. Each effect is uniquely
determined for that factor; the family need not sum to the identity. -/
theorem PosSemidef.exists_common_rank_gram_effects {ι : Type*} (hρ : ρ.PosSemidef)
    (W : ι → Matrix n n ℂ) (hW : ∀ i, W i ∈ Set.Icc 0 ρ) :
    ∃ (B : Matrix (Fin ρ.rank) n ℂ) (R : Matrix n (Fin ρ.rank) ℂ),
      Bᴴ * B = ρ ∧ B * R = 1 ∧
        ∃! E : ι → Matrix (Fin ρ.rank) (Fin ρ.rank) ℂ,
          ∀ i, E i ∈ Set.Icc 0 1 ∧ Bᴴ * E i * B = W i := by
  obtain ⟨B, R, hB, hR⟩ := hρ.exists_rank_gram_factor_rightInverse
  let e := gramEffectOrderIso B R hR
  let X (i : ι) : Set.Icc (0 : Matrix n n ℂ) (Bᴴ * B) := ⟨W i, by rw [hB]; exact hW i⟩
  refine ⟨B, R, hB, hR, fun i ↦ (e.symm (X i)).val, ?_, ?_⟩
  · intro i
    exact ⟨(e.symm (X i)).property, congrArg Subtype.val (e.apply_symm_apply (X i))⟩
  · intro E hE
    funext i
    have heq : e ⟨E i, (hE i).1⟩ = X i := Subtype.ext (hE i).2
    exact congrArg Subtype.val (e.eq_symm_apply.mpr heq)

end MinimalFactor

end Matrix
