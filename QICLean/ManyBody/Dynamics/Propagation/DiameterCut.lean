/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DiameterTail
public import QICLean.ManyBody.Dynamics.Propagation.Cut
public import QICLean.ManyBody.Dynamics.Propagation.Moment

/-!
# A cut in the diameters of interactions

Truncating before exponentiating allows the local strength and
the total weight of large terms to be controlled independently.
-/

@[expose] public section

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} {G : SimpleGraph V} {T : ι → Finset V} {K : ℕ}
  {W : ℕ → ℝ} {M : ℝ}

/-- Sum over the long terms, once for each site at which they act. -/
noncomputable def siteTail [Fintype ι] (G : SimpleGraph V) (T : ι → Finset V) (a : ι → ℝ)
    (K : ℕ) : ℝ := diameterTail G T (fun i ↦ a i * (T i).card) K

theorem siteTail_nonneg [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ siteTail G T a K :=
  sum_nonneg fun i _ ↦ mul_nonneg (ha i) (Nat.cast_nonneg _)

theorem siteTail_mono [Fintype ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) :
    siteTail G T a K ≤ siteTail G T b K :=
  diameterTail_mono fun i ↦ mul_le_mul_of_nonneg_right (hab i) (Nat.cast_nonneg _)

namespace Interaction

variable [Fintype V] [DecidableEq V] {X : V → Type*} [∀ x, Fintype (X x)]
  [∀ x, DecidableEq (X x)] {Φ : Interaction X T} {i : ι}

/-- Retain exactly the terms of diameter strictly less than `K`. -/
noncomputable def below (Φ : Interaction X T) (G : SimpleGraph V) (K : ℕ) : Interaction X T :=
  Φ.restrict fun i ↦ supportDiameter G (T i) < (K : ℕ∞)

theorem multiWeight_below (Φ : Interaction X T) :
    (Φ.below G K).multiWeight i =
      if supportDiameter G (T i) < (K : ℕ∞) then Φ.multiWeight i else 0 :=
  multiWeight_restrict Φ _ i

theorem multiWeight_restrict_le (Φ : Interaction X T) (p : ι → Prop) [DecidablePred p] (i : ι) :
    Interaction.multiWeight (Φ.restrict p) i ≤ Φ.multiWeight i := by
  rw [multiWeight_restrict]
  split_ifs
  · exact le_rfl
  exact Φ.multiWeight_nonneg _

theorem below_restrict (Φ : Interaction X T) (p : ι → Prop) [DecidablePred p] :
    Interaction.below (Φ.restrict p) G K = (Φ.below G K).restrict p := by
  ext : 1
  funext i
  simp only [below, LocalInteraction.restrict_term]
  split_ifs <;> rfl

theorem norm_sub_below (Φ : Interaction X T) (hK : 0 < K) (i : ι) :
    ‖Φ.term i - (Φ.below G K).term i‖ =
      if (K : ℕ∞) ≤ supportDiameter G (T i) then Φ.multiWeight i else 0 := by
  by_cases hi : (K : ℕ∞) ≤ supportDiameter G (T i)
  · have hcard : 1 < (T i).card := by
      by_contra! he
      exact (Nat.cast_pos (α := ℕ∞) |>.mpr hK).not_ge
        (hi.trans_eq (supportDiameter_eq_zero_iff.mpr he))
    simp [below, not_lt.mpr hi, hi, multiWeight, hcard]
  simp [below, lt_of_not_ge hi, hi]

variable [Fintype ι]

theorem sum_norm_sub_below (Φ : Interaction X T) (hK : 0 < K) :
    ∑ i, ‖Φ.term i - (Φ.below G K).term i‖ = diameterTail G T Φ.multiWeight K := by
  simp only [norm_sub_below Φ hK, diameterTail, sum_filter]

theorem sum_norm_sub_below_mul_card (Φ : Interaction X T) (hK : 0 < K) :
    ∑ i, ‖Φ.term i - (Φ.below G K).term i‖ * (T i).card = siteTail G T Φ.multiWeight K := by
  simp only [norm_sub_below Φ hK, ite_mul, zero_mul, siteTail, diameterTail, sum_filter]

theorem sum_below_card (Φ : Interaction X T) (x : V) :
    ∑ i with x ∈ T i, (Φ.below G K).multiWeight i * (T i).card =
      truncatedStrength G T Φ.multiWeight K x := by
  simp only [multiWeight_below, truncatedStrength, sum_filter, ite_mul, zero_mul, ite_and]

/-- The growth of the weight need be paid only up to `K−1`. -/
theorem hasSiteMoment_below (hW : IsRadialWeight W)
    (hM : ∀ x, truncatedStrength G T Φ.multiWeight K x ≤ M) :
    HasSiteMoment G T (Φ.below G K).multiWeight W (W (K - 1) * M) := by
  intro L x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hM x) (hW.pos _).le)
  rw [← sum_below_card, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  by_cases hd : supportDiameter G (T i) < (K : ℕ∞)
  · have hdiam : supportDiameter G (T i) ≤ ((K - 1 : ℕ) : ℕ∞) := by
      cases K with
      | zero => simp at hd
      | succ k =>
        rw [Nat.cast_succ, ENat.lt_add_one_iff (ENat.natCast_ne_top k)] at hd
        exact hd
    rw [mul_left_comm (W _), mul_comm (W _)]
    refine mul_le_mul_of_nonneg_left ?_ ((Φ.below G _).multiWeight_nonneg _)
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy ↦ hW.mono (capDistance_le
      ((edist_le_supportDiameter (mem_filter.mp hi).2 hy).trans hdiam))
  simp [multiWeight_below, hd]

theorem hasSiteMoment_below_exp (hK : 0 < K)
    (hM : ∀ x, truncatedStrength G T Φ.multiWeight K x ≤ M) (hM₀ : 0 ≤ M) :
    HasSiteMoment G T (Φ.below G K).multiWeight (fun r ↦ exp ((K : ℝ)⁻¹ * r)) (exp 1 * M) := by
  have h := hasSiteMoment_below (IsRadialWeight.exponential (by positivity : 0 ≤ (K : ℝ)⁻¹)) hM
  intro L x
  refine (h L x).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hM₀)
  rw [inv_mul_le_iff₀ (by positivity : 0 < (K : ℝ)), mul_one]
  exact Nat.cast_le.mpr (Nat.sub_le _ _)

end Interaction

end ManyBody
