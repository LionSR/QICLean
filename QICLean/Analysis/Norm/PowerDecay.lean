/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Detecting the norm of a symmetric operator from individual orbits

If the powers of a bounded symmetric operator grow at most as `q ^ n`
on each member of a total family, its norm is at most `q`. The constant
in the bound may depend arbitrarily on the member of the family.

We also allow a fixed continuous linear map before the powers, for
instance the orthogonal projection away from a stationary vector.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {T : E →L[𝕜] E} {q : ℝ}

/-- Log-convexity of the norms along a symmetric orbit. -/
theorem norm_apply_sq_le_norm_mul_norm_apply_apply (hT : T.toLinearMap.IsSymmetric) (x : E) :
    ‖T x‖ ^ 2 ≤ ‖x‖ * ‖T (T x)‖ := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), hT.apply_clm x (T x)]
  exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- A bound for the whole orbit implies a one-step bound with constant
one, regardless of the constant in the hypothesis. -/
theorem norm_apply_le_of_pow_le (hT : T.toLinearMap.IsSymmetric) (hq : 0 ≤ q)
    (x : E) {C : ℝ} (h : ∀ n : ℕ, ‖(T ^ n) x‖ ≤ C * q ^ n) :
    ‖T x‖ ≤ q * ‖x‖ := by
  by_contra! hbad
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; simp at hbad)
  have hc : 0 < C := hx.trans_le (by simpa using h 0)
  let a := ‖T x‖ / ‖x‖
  have ha : q < a := (lt_div_iff₀ hx).mpr hbad
  have ha₀ : 0 < a := hq.trans_lt ha
  have step (n : ℕ) : 0 < ‖(T ^ n) x‖ ∧
      a * ‖(T ^ n) x‖ ≤ ‖T ((T ^ n) x)‖ := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact ⟨hx, (div_mul_cancel₀ ‖T x‖ hx.ne').le⟩
    | succ n ih =>
      rw [pow_succ']
      have hpos := (mul_pos ha₀ ih.1).trans_le ih.2
      refine ⟨hpos, le_of_mul_le_mul_left ?_ ih.1⟩
      refine le_trans ?_ (norm_apply_sq_le_norm_mul_norm_apply_apply hT _)
      rw [← mul_assoc, mul_comm _ a, sq]
      exact mul_le_mul_of_nonneg_right ih.2 hpos.le
  have lower (n : ℕ) : ‖x‖ * a ^ n ≤ ‖(T ^ n) x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ a, pow_succ']
      exact (mul_le_mul_of_nonneg_left ih ha₀.le).trans (step n).2
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hx hc) ((div_lt_one ha₀).mpr ha)
  rw [div_pow, div_lt_div_iff₀ (pow_pos ha₀ n) hc, mul_comm _ C] at hn
  exact hn.not_ge ((lower n).trans (h n))

/-- A common rate on a total family implies the same norm bound on the
image of the entire space. The prefactors need not be uniformly bounded. -/
theorem norm_apply_le_of_pow_le_on_total {ι : Type*} (hT : T.toLinearMap.IsSymmetric)
    (hq : 0 ≤ q) (A : E →L[𝕜] E) (x : ι → E)
    (hx : Dense (↑(Submodule.span 𝕜 (Set.range x)) : Set E))
    (h : ∀ i, ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) (A (x i))‖ ≤ C * q ^ n)
    (y : E) : ‖T (A y)‖ ≤ q * ‖A y‖ := by
  let W : Submodule 𝕜 E :=
    { carrier := {u | ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) (A u)‖ ≤ C * q ^ n}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro u v ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a + b, fun n ↦ ?_⟩
        rw [map_add, map_add, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (ha n) (hb n))
      smul_mem' := by
        rintro c u ⟨a, ha⟩
        refine ⟨‖c‖ * a, fun n ↦ ?_⟩
        rw [map_smul, map_smul, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _) }
  have hw : Submodule.span 𝕜 (Set.range x) ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact h i
  have hc : IsClosed {u | ‖T (A u)‖ ≤ q * ‖A u‖} :=
    isClosed_le (T.continuous.comp A.continuous).norm
      (continuous_const.mul A.continuous.norm)
  refine closure_minimal ?_ hc (hx y)
  intro u hu
  obtain ⟨_, hC⟩ := hw hu
  exact norm_apply_le_of_pow_le hT hq (A u) hC

end ContinuousLinearMap
