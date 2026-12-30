/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.QuantumWielandt
import QICLean.Kraus.Wielandt.ConfusabilitySpan
import QICLean.Algebra.Matrix.TraceFormDuality
import QICLean.Algebra.Matrix.MatrixMulRange
import QICLean.Algebra.Matrix.RankOneFactorization
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Two-step spanning at high Kraus rank

A complex subspace `S ≤ M_D` of codimension less than `D - 1` satisfies
`S S = M_D`. No trace preservation or normality is assumed. If a nonzero
matrix `X` annihilates `S S` in the trace pairing, then `X S` lies in the
annihilator of `S`. Rank-nullity forces `X` to have rank one. Writing
`X = u vᵀ`, the column `A u` and row `vᵀ A` for `A ∈ S` then vary in two
mutually annihilating spaces. This costs at least `D - 1` dimensions.
-/

@[expose] public section

open Matrix Module
open scoped Matrix

namespace Kraus

variable {D : ℕ}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Vec" => Fin D → ℂ

private theorem finrank_range_le_add_codim {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : Submodule ℂ Mat) (f : Mat →ₗ[ℂ] E) :
    finrank ℂ (LinearMap.range f) ≤ finrank ℂ (S.map f) + (D ^ 2 - finrank ℂ S) := by
  have h := finrank_map_add_inf_ker S f
  have h' := LinearMap.finrank_range_add_finrank_ker f
  have hk := Submodule.finrank_mono (inf_le_right : S ⊓ LinearMap.ker f ≤ LinearMap.ker f)
  simp only [finrank_matrix, Fintype.card_fin, finrank_self, mul_one, sq] at h' ⊢
  omega

/-- Simultaneously test a matrix on a fixed column and row. -/
private noncomputable def rowColumn (u v : Vec) : Mat →ₗ[ℂ] (Vec) × Dual ℂ (Vec) where
  toFun A := (A *ᵥ u, dotProductEquiv ℂ _ (v ᵥ* A))
  map_add' A B := by simp [Matrix.add_mulVec, Matrix.vecMul_add]
  map_smul' a A := by simp [Matrix.smul_mulVec, Matrix.vecMul_smul]

private theorem exists_dot_one {u : Vec} (hu : u ≠ 0) : ∃ w : Vec, w ⬝ᵥ u = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  exact ⟨Pi.single i (u i)⁻¹, by rw [single_dotProduct, inv_mul_cancel₀ hi]⟩

private theorem rowColumn_rank {u v : Vec} (hu : u ≠ 0) (hv : v ≠ 0) :
    2 * D ≤ finrank ℂ (LinearMap.range (rowColumn u v)) + 1 := by
  let e := dotProductEquiv ℂ (Fin D)
  obtain ⟨a, ha⟩ := exists_dot_one hu
  obtain ⟨b, hb⟩ := exists_dot_one hv
  rw [dotProduct_comm] at hb
  let p : (Vec) × Dual ℂ (Vec) := (0, e a)
  have hp : p ≠ 0 := by
    intro h
    have h0 : e a = 0 := congrArg Prod.snd h
    have : a = 0 := e.map_eq_zero_iff.mp h0
    simp [this] at ha
  have htop : LinearMap.range (rowColumn u v) ⊔ ℂ ∙ p = ⊤ := by
    refine eq_top_iff.mpr ?_
    rintro ⟨z, f⟩ _
    obtain ⟨w, rfl⟩ := e.surjective f
    let A := vecMulVec z a + vecMulVec b (w - (w ⬝ᵥ u) • a)
    have hAu : A *ᵥ u = z := by
      simp [A, Matrix.add_mulVec, vecMulVec_mulVec, sub_dotProduct, smul_dotProduct, ha]
    have hvA : v ᵥ* A + (w ⬝ᵥ u - v ⬝ᵥ z) • a = w := by
      rw [show A = _ + _ from rfl, Matrix.vecMul_add, vecMul_vecMulVec, vecMul_vecMulVec, hb,
        one_smul, sub_smul]
      abel
    refine Submodule.mem_sup.mpr ⟨rowColumn u v A, ⟨A, rfl⟩, (w ⬝ᵥ u - v ⬝ᵥ z) • p,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    apply Prod.ext
    · change A *ᵥ u + _ • (0 : Vec) = z
      rw [smul_zero, add_zero, hAu]
    · change e (v ᵥ* A) + (w ⬝ᵥ u - v ⬝ᵥ z) • e a = e w
      rw [← e.map_smul, ← e.map_add, hvA]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (rowColumn u v)) (ℂ ∙ p)
  rw [htop, finrank_top, finrank_prod, ← e.finrank_eq, finrank_pi, Fintype.card_fin,
    finrank_span_singleton hp] at h
  omega

private theorem rowColumn_map_le (S : Submodule ℂ Mat) (u v : Vec)
    (h : ∀ A ∈ S, ∀ B ∈ S, (v ᵥ* A) ⬝ᵥ (B *ᵥ u) = 0) :
    finrank ℂ (S.map (rowColumn u v)) ≤ D := by
  let T := S.map ((LinearMap.fst ℂ (Vec) (Dual ℂ (Vec))).comp (rowColumn u v))
  have hle : S.map (rowColumn u v) ≤ T.prod T.dualAnnihilator := by
    rintro _ ⟨A, hA, rfl⟩
    refine Submodule.mem_prod.mpr ⟨⟨A, hA, rfl⟩, (Submodule.mem_dualAnnihilator _).mpr ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    exact h A hA B hB
  refine (Submodule.finrank_mono hle).trans_eq ?_
  rw [(T.prodEquiv T.dualAnnihilator).finrank_eq, finrank_prod,
    Subspace.finrank_add_finrank_dualAnnihilator_eq, finrank_pi, Fintype.card_fin]

/-- **Two-step spanning criterion.** If `S` has codimension less than `D-1`,
products of exactly two elements of `S` span the full matrix algebra. -/
theorem submodule_mul_self_eq_top_of_codim_lt (S : Submodule ℂ Mat)
    (hS : D ^ 2 - finrank ℂ S < D - 1) : S * S = ⊤ := by
  apply Matrix.eq_top_of_trace_separating
  intro X hX
  by_contra hne
  have hle : S.map (LinearMap.mulLeft ℂ X) ≤ (traceBilinForm (Fin D)).orthogonal S := by
    rintro _ ⟨A, hA, rfl⟩
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun B hB ↦ ?_
    change (B * (X * A)).trace = 0
    rw [trace_mul_comm, Matrix.mul_assoc]
    exact hX _ (Submodule.mul_mem_mul hA hB)
  have hc := Submodule.finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal traceBilinForm_nondegenerate, finrank_matrix,
    Fintype.card_fin, finrank_self, mul_one, ← sq] at hc
  have hr := finrank_range_le_add_codim S (LinearMap.mulLeft ℂ X)
  rw [finrank_range_mulLeft] at hr
  have hrank : X.rank = 1 := by
    have := Matrix.one_le_rank_of_ne_zero hne
    by_contra h
    have := Nat.mul_le_mul_left D (show 2 ≤ X.rank by omega)
    omega
  obtain ⟨u, v, hu, hv, rfl⟩ := X.exists_eq_vecMulVec_of_rank_eq_one hrank
  have hrc := rowColumn_rank hu hv
  have hdim := finrank_range_le_add_codim S (rowColumn u v)
  have him := rowColumn_map_le S u v (by
    intro A hA B hB
    have ht := hX _ (Submodule.mul_mem_mul hA hB)
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec] at ht
    exact ht)
  omega

variable {ι : Type*}

/-- **High Kraus rank forces two-step spanning.** A rank of at least
`D² - D + 2` suffices, even for an unnormalized family. -/
theorem wordSpan_two_eq_top_of_high_rank (K : ι → Mat)
    (h : D ^ 2 - krausRank K < D - 1) : wordSpan K 2 = ⊤ := by
  rw [show 2 = 1 + 1 from rfl, wordSpan_add]
  exact submodule_mul_self_eq_top_of_codim_lt _ h

/-- The high-rank criterion gives a constant Wielandt bound in every dimension.
Normality follows from the criterion. -/
theorem wielandtIndex_le_two_of_high_rank (K : ι → Mat)
    (h : D ^ 2 - krausRank K < D - 1) : wielandtIndex K ≤ 2 :=
  wielandtIndex_minimal K fun _ hn ↦ isNBlkInjective_of_le (by decide : 0 < 2)
    (wordSpan_two_eq_top_of_high_rank K h) hn

end Kraus
