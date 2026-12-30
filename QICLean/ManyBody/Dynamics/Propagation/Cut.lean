/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Hamiltonian
public import QICLean.ManyBody.Dynamics.InteractionOperations
import Mathlib.Tactic.Ring

/-!
# Propagation up to a cut

The terms within a region generate a second flow. Every term left
out of it that touches an interior site must also reach the exterior.
This pays for its commutator from the same incidence sum as the
growth of the interior evolution.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {β : ι → ℝ → ℝ} {S D : Finset V} {p : ℝ → V → ℝ} {w : V → ℝ} {b : ℝ}

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ Ψ : ℝ → Interaction X T} {U Y : ℝ → Matrix (Config X) (Config X) ℂ}
  {A : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

open Real

omit [Fintype ι] in
theorem Interaction.continuousOn_restrict_term {I : Set ℝ}
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) I) (p : ι → Prop) [DecidablePred p] (k : ι) :
    ContinuousOn (fun t ↦ ((Φ t).restrict p).term k) I := by
  by_cases hk : p k
  · simpa only [LocalInteraction.restrict_term_of_pos hk] using hc k
  simp only [LocalInteraction.restrict_term_of_neg hk]
  exact continuousOn_const

omit [Fintype ι] in
theorem Interaction.multiWeight_restrict (Φ : Interaction X T) (p : ι → Prop) [DecidablePred p]
    (i : ι) : Interaction.multiWeight (Φ.restrict p) i = if p i then Φ.multiWeight i else 0 := by
  simp only [Interaction.multiWeight, LocalInteraction.restrict_term]
  split_ifs <;> simp

private theorem restrict_growth (Φ : Interaction X T)
    (hw : ∀ x, 0 ≤ w x) (hb : 0 ≤ b)
    (h : ∀ x ∈ D, siteSum T Φ.multiWeight w x ≤ b * w x)
    {v : V → ℝ} (hv : ∀ x, 0 ≤ v x) (he : ∀ x ∈ D, v x = 2 * b * w x) (x : V) :
    siteSum T (Interaction.multiWeight (Φ.restrict fun k ↦ T k ⊆ D)) v x ≤ b * v x := by
  by_cases hx : x ∈ D
  · rw [he x hx, mul_left_comm b]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x hx) (by positivity : 0 ≤ 2 * b))
    rw [← siteSum_const_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Interaction.multiWeight_restrict]
    split_ifs with hk
    · exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun a ha ↦ he a (hk ha)))
    rw [zero_mul]
    exact mul_nonneg (Φ.multiWeight_nonneg _) (Finset.sum_nonneg fun a _ ↦
      mul_nonneg (by positivity) (hw a))
  refine le_trans (Finset.sum_nonpos fun k hk ↦ ?_) (mul_nonneg hb (hv x))
  have h' : ¬ T k ⊆ D := fun hd ↦ hx (hd (Finset.mem_filter.mp hk).2)
  rw [Interaction.multiWeight_restrict, ite_eq_right h', zero_mul]

private theorem restrict_incident (Φ : Interaction X T)
    (hw : ∀ x, 0 ≤ w x) (hD : ∀ x ∈ Dᶜ, 1 ≤ w x) {x : V} (hx : x ∈ D) :
    ∑ i with x ∈ T i, ‖Φ.term i - (Φ.restrict fun k ↦ T k ⊆ D).term i‖ ≤
      siteSum T Φ.multiWeight w x := by
  refine Finset.sum_le_sum fun k hk ↦ ?_
  by_cases hd : T k ⊆ D
  · rw [LocalInteraction.restrict_term_of_pos (p := fun k ↦ T k ⊆ D) hd, sub_self, norm_zero]
    exact mul_nonneg (Φ.multiWeight_nonneg _) (Finset.sum_nonneg fun _ _ ↦ hw _)
  obtain ⟨y, hy, hy'⟩ := Finset.not_subset.mp hd
  have hcard := one_lt_card_of_crossing
    (Finset.not_disjoint_iff.mpr ⟨x, hx, (Finset.mem_filter.mp hk).2⟩) hd
  rw [LocalInteraction.restrict_term_of_neg (p := fun k ↦ T k ⊆ D) hd, sub_zero,
    Interaction.multiWeight, ite_eq_left hcard]
  exact le_mul_of_one_le_right (norm_nonneg _) ((hD y (Finset.mem_compl.mpr hy')).trans
    (Finset.single_le_sum (fun z _ ↦ hw z) hy))

/-- Compare the full and restricted evolutions. The same weight as
for conditional expectation suffices, with half the prefactor. -/
theorem norm_propagator_sub_restrict_le_of_siteSum
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hb : 0 ≤ b) (hw : ∀ x, 0 ≤ w x) (hD : ∀ x ∈ Dᶜ, 1 ≤ w x)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, siteSum T (Φ t).multiWeight w x ≤ b * w x)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hY₀ : Y 0 = 1)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Y
      (Complex.I • (((Φ t).restrict fun k ↦ T k ⊆ D).hamiltonian * Y t)) (Icc 0 1) t)
    (hd : S ⊆ D) (hA : A ∈ supportedOperators X S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - (Y t)ᴴ * A * Y t‖ ≤
      (exp (2 * b * t) - 1) * (∑ x ∈ S, w x) * ‖A‖ := by
  let p (k : ι) := T k ⊆ D
  have hc' : ContinuousOn (fun s ↦ ∑ k, ‖(Φ s).term k‖) (Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum _ fun k _ ↦ (hc k).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  -- The exterior weight never enters the interior evolution.
  let v (x : V) := if x ∈ D then 2 * b * w x else 2 * |C|
  have hv (x : V) : 0 ≤ v x := by
    have := hw x
    unfold v
    split_ifs <;> positivity
  have he (x : V) (hx : x ∈ D) : v x = 2 * b * w x := ite_eq_left hx
  refine (norm_propagator_sub_le_of_siteSum (Φ := fun s ↦ (Φ s).restrict p) (Ψ := Φ)
    (fun s hs k ↦ LocalInteraction.isHermitian_restrict_term (hH s hs k))
    (Interaction.continuousOn_restrict_term hc p)
    (fun s hs ↦ Interaction.isHermitian_hamiltonian (hH s hs)) hb hv
    (fun s hs ↦ restrict_growth (Φ s) hw hb (h s hs) hv he)
    ?_ hY₀ hY hU₀ hU hA ht).trans_eq ?_
  · intro s hs x
    by_cases hx : x ∈ D
    · rw [he x hx, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((restrict_incident (Φ s) hw hD hx).trans (h s hs x hx)) zero_le_two
    rw [show v x = 2 * |C| from ite_eq_right hx]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine le_trans ?_ ((le_abs_self _).trans ((hC s hs).trans (le_abs_self C)))
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _)
    by_cases hi : p i
    · rw [LocalInteraction.restrict_term_of_pos hi, sub_self, norm_zero]
      exact norm_nonneg _
    rw [LocalInteraction.restrict_term_of_neg hi, sub_zero]
  · rw [Finset.sum_congr rfl (fun x hx ↦ he x (hd hx)), ← Finset.mul_sum,
      intervalIntegral.integral_mul_const, integral_propagation]

end ManyBody
