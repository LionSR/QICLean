/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Convexity.UnitaryTwirl
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finite exact averaging over a compact family of unitary symmetries

One positive rule works on the entire operator space, independently of the
number of symmetries or observables. In particular the same rule can be
applied to every time slice of an interaction.
-/

@[expose] public section

open Module Set
open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- A finite convex combination of unitary conjugations. -/
structure UnitaryTwirl (n : Type*) [Fintype n] [DecidableEq n] where
  /-- Number of conjugations. -/
  size : ℕ
  /-- Symmetries used by the rule. -/
  op : Fin size → unitaryGroup n ℂ
  /-- Positive weights. -/
  weight : Fin size → ℝ
  /-- Every sample has positive mass. -/
  pos : ∀ i, 0 < weight i
  /-- The masses sum to one. -/
  total : ∑ i, weight i = 1

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace UnitaryTwirl

variable (μ : UnitaryTwirl n)

/-- Linear averaging of observables. -/
noncomputable def avg : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := ∑ i, μ.weight i • ((μ.op i).val * A * (μ.op i).valᴴ)
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

theorem avg_apply (A : Matrix n n ℂ) :
    μ.avg A = ∑ i, μ.weight i • ((μ.op i).val * A * (μ.op i).valᴴ) := rfl

/-- Every convex constraint satisfied by all the samples is retained. -/
theorem avg_mem {s : Set (Matrix n n ℂ)} (hs : Convex ℝ s) {A : Matrix n n ℂ}
    (h : ∀ i, (μ.op i).val * A * (μ.op i).valᴴ ∈ s) : μ.avg A ∈ s :=
  hs.sum_mem (fun i _ ↦ (μ.pos i).le) μ.total (fun i _ ↦ h i)

/-- The average fixes common invariants. -/
theorem avg_eq {A : Matrix n n ℂ} (h : ∀ i, Commute A (μ.op i).val) : μ.avg A = A := by
  have he (i) : (μ.op i).val * A * (μ.op i).valᴴ = A := by
    rw [← (h i).eq, Matrix.mul_assoc, show (μ.op i).val * (μ.op i).valᴴ = 1 from
      (μ.op i).property.2, Matrix.mul_one]
  simp only [avg_apply, he, ← Finset.sum_smul, total, one_smul]

/-- No operator norm increases. -/
theorem norm_avg_le (A : Matrix n n ℂ) : ‖μ.avg A‖ ≤ ‖A‖ := by
  rw [avg_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_of_nonneg (μ.pos _).le,
    CStarRing.norm_mul_mem_unitary _ (show (μ.op _).valᴴ ∈ unitary (Matrix n n ℂ)
      from Unitary.star_mem (μ.op _).property), CStarRing.norm_mem_unitary_mul _ (μ.op _).property,
    ← Finset.sum_mul, total, one_mul, le_refl]

/-- The norm bound survives any scalar recentering of each input. -/
theorem norm_avg_sub_scalar_le (A : Matrix n n ℂ) (c : ℂ) :
    ‖μ.avg A - c • 1‖ ≤ ‖A - c • 1‖ := by
  have h := μ.norm_avg_le (A - c • 1)
  rwa [map_sub, μ.avg_eq (fun i ↦ (Commute.one_left _).smul_left c)] at h

/-- Hermiticity is preserved. -/
theorem isHermitian_avg {A : Matrix n n ℂ} (hA : A.IsHermitian) : (μ.avg A).IsHermitian := by
  simp only [IsHermitian, avg_apply, conjTranspose_sum, conjTranspose_smul, star_trivial,
    conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

end UnitaryTwirl

/-- **Exact finite twirl** on the full matrix algebra. It has at most
`2 d⁴ + 1` samples in dimension `d`, even for infinitely many symmetries. -/
theorem exists_unitaryTwirl {G : Set (unitaryGroup n ℂ)}
    (hG : IsCompact G) (hne : G.Nonempty) (hm : ∀ U ∈ G, ∀ V ∈ G, U * V ∈ G) :
    ∃ μ : UnitaryTwirl n, μ.size ≤ 2 * Fintype.card n ^ 4 + 1 ∧
      (∀ i, μ.op i ∈ G) ∧ ∀ A U, U ∈ G → Commute (μ.avg A) U.val := by
  let X : n × n → Matrix n n ℂ := fun k ↦ single k.1 k.2 1
  obtain ⟨Y, hy, hY⟩ := exists_fixed_unitary_orbit hG hne hm X
  obtain ⟨κ, hκ, v, w, hv, ha, hw, hw', he⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have ht (j : κ) : ∃ U ∈ G, (fun i ↦ U.val * X i * U.valᴴ) = v j := hv ⟨_, rfl⟩
  choose u hu he' using ht
  let e := (Fintype.equivFin κ).symm
  let μ : UnitaryTwirl n := ⟨Fintype.card κ, u ∘ e, w ∘ e, fun j ↦ hw _, (e.sum_comp w).trans hw'⟩
  refine ⟨μ, ?_, fun j ↦ hu _, ?_⟩
  · have hl : Fintype.card κ ≤ finrank ℝ (n × n → Matrix n n ℂ) + 1 :=
      ha.card_le_finrank_succ.trans (by gcongr; exact Submodule.finrank_le _)
    refine hl.trans ?_
    rw [finrank_pi_fintype, Module.finrank_matrix, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, smul_eq_mul, Complex.finrank_real_complex]
    exact le_of_eq (by ring)
  have hb (i) : μ.avg (X i) = Y i := by
    refine (e.sum_comp fun j ↦ w j • ((u j).val * X i * (u j).valᴴ)).trans ?_
    have h := congrFun he i
    rw [Finset.sum_apply] at h
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.smul_apply, ← he' j]
  intro A U hU
  refine Matrix.induction_on' A ?_ ?_ ?_
  · rw [map_zero]
    exact Commute.zero_left _
  · intro A B ha hb'
    rw [map_add]
    exact ha.add_left hb'
  · intro i j c
    rw [show single i j c = c • X (i, j) by simp [X, Matrix.smul_single], map_smul, hb]
    exact (hY U hU _).smul_left _

end Matrix
