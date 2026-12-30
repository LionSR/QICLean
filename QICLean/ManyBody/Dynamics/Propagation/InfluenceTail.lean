/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.KernelIncidence
public import QICLean.ManyBody.Dynamics.Propagation.DiameterCut

/-!
# Long terms weighted by their effective volume

The same tail bounds both a large operator perturbation and
the sum of its local effects. It automatically uses the smaller
cost at each support.
-/

@[expose] public section

open Finset Real Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [Fintype V] [Fintype ι] {G : SimpleGraph V} {T : ι → Finset V}
  {a b : ι → ℝ} {M t u C : ℝ} {K : ℕ}

/-- Total influence through time `t` of terms omitted at cutoff `K`.
The strength parameter `M` is charged only to the retained terms. -/
noncomputable def influenceTail (G : SimpleGraph V) (T : ι → Finset V)
    (a : ι → ℝ) (K : ℕ) (M t : ℝ) : ℝ :=
  diameterTail G T (fun i ↦ a i * regionMass G (fun n ↦ exp ((K : ℝ)⁻¹ * n)) (exp 1 * M) t (T i)) K

theorem influenceTail_nonneg (ha : ∀ i, 0 ≤ a i) :
    0 ≤ influenceTail G T a K M t :=
  sum_nonneg fun i _ ↦ mul_nonneg (ha i)
    (regionMass_nonneg (IsRadialWeight.exponential (by positivity)) _)

theorem influenceTail_mono (h : ∀ i, a i ≤ b i) :
    influenceTail G T a K M t ≤ influenceTail G T b K M t :=
  diameterTail_mono fun i ↦ mul_le_mul_of_nonneg_right (h i)
    (regionMass_nonneg (IsRadialWeight.exponential (by positivity)) _)

theorem influenceTail_mono_time (ha : ∀ i, 0 ≤ a i) (hM : 0 ≤ M) (htu : t ≤ u) :
    influenceTail G T a K M t ≤ influenceTail G T a K M u :=
  diameterTail_mono fun i ↦ mul_le_mul_of_nonneg_left
    (regionMass_mono (IsRadialWeight.exponential (by positivity)) (by positivity) htu _) (ha i)

theorem siteTail_le_influenceTail (ha : ∀ i, 0 ≤ a i) (hM : 0 ≤ M) (ht : 0 ≤ t) :
    siteTail G T a K ≤ influenceTail G T a K M t :=
  diameterTail_mono fun i ↦ mul_le_mul_of_nonneg_left
    (card_le_regionMass (IsRadialWeight.exponential (by positivity)) (by positivity) ht _) (ha i)

theorem influenceTail_le_siteTail (ha : ∀ i, 0 ≤ a i) (hM : 0 ≤ M)
    (hC : ∀ x, ∑ y, pairKernel G (fun k ↦ exp ((K : ℝ)⁻¹ * k)) (exp 1 * M) t x y ≤ C) :
    influenceTail G T a K M t ≤ C * siteTail G T a K := by
  rw [influenceTail, siteTail, diameterTail, diameterTail, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (regionMass_le_of_pairKernel
    (IsRadialWeight.exponential (by positivity)) (by positivity) hC _) (ha i)

theorem influenceTail_le_diameterTail (ha : ∀ i, 0 ≤ a i) :
    influenceTail G T a K M t ≤ Fintype.card V * diameterTail G T a K := by
  rw [influenceTail, diameterTail, diameterTail, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_comm (Fintype.card V : ℝ)]
  exact mul_le_mul_of_nonneg_left (regionMass_le_card _ _ _ _ _) (ha i)

variable [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

theorem Interaction.sum_norm_sub_below_mul_regionMass (Φ : Interaction X T) (hK : 0 < K) :
    ∑ i, ‖Φ.term i - (Φ.below G K).term i‖ *
        regionMass G (fun n ↦ exp ((K : ℝ)⁻¹ * n)) (exp 1 * M) t (T i) =
      influenceTail G T Φ.multiWeight K M t := by
  simp only [norm_sub_below Φ hK, ite_mul, zero_mul, influenceTail, diameterTail, sum_filter]

theorem Interaction.influenceTail_restrict_add_le (Φ : Interaction X T) {D E : Finset V}
    (hDE : Disjoint D E) :
    influenceTail G T (Interaction.multiWeight (Φ.restrict fun i ↦ T i ⊆ D)) K M t +
    influenceTail G T (Interaction.multiWeight (Φ.restrict fun i ↦ T i ⊆ E)) K M t ≤
    influenceTail G T Φ.multiWeight K M t := by
  unfold influenceTail diameterTail
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [multiWeight_restrict, multiWeight_restrict]
  split_ifs with hd he
  · have he' : T i = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      Finset.disjoint_left.mp hDE (hd hx) (he hx)
    simp [he', Interaction.multiWeight]
  · simp
  · simp
  rw [zero_mul, add_zero]
  exact mul_nonneg (Φ.multiWeight_nonneg i)
    (regionMass_nonneg (IsRadialWeight.exponential (by positivity)) _)

end ManyBody
