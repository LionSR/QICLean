/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.StationaryPair
public import QICLean.Probability.StationaryAmplitude

/-!
# A rank criterion from a strictly positive one-step kernel

Strict positivity of the entries supplies the contraction and fixed
space hypotheses for the limit of the even powers. The stationary
vector is only assumed nonnegative. It need not be given as a limit.

This is a sufficient criterion for the operator step in Theorem 2 of
[the compact QED problem](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md).
It does not estimate a rate or assume one is positive.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ProbabilityTheory

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : HilbertBasis α ℝ E} {T : E →L[ℝ] E} {w : E}

private theorem stationary_pos (hT : T.toLinearMap.IsSymmetric)
    (hK : ∀ i j, 0 < ⟪b i, T (b j)⟫_ℝ) (hw : ‖w‖ = 1) (hTw : T w = w)
    (hp : ∀ i, 0 ≤ b.repr w i) (i : α) : 0 < b.repr w i := by
  have he : ∃ j, 0 < b.repr w j := by
    by_contra! h
    have hz : w = 0 := by
      rw [← (b.hasSum_repr w).tsum_eq]
      simp only [fun j ↦ (h j).antisymm (hp j), zero_smul, tsum_zero]
    simp [hz] at hw
  obtain ⟨j, hj⟩ := he
  have H : HasSum (fun k ↦ ⟪b i, T (b k)⟫_ℝ * b.repr w k) (b.repr w i) := by
    simpa only [hT.apply_clm, hTw, b.repr_apply_apply] using
      b.hasSum_inner_mul_inner (T (b i)) w
  rw [← H.tsum_eq]
  exact H.summable.tsum_pos (fun k ↦ mul_nonneg (hK i k).le (hp k)) j (mul_pos (hK i j) hj)

variable [DistribLattice α] [LocallyFiniteOrder α] [CompleteSpace E]

/-- A nonnegative stationary unit vector of a symmetric, strictly
positive log-supermodular kernel is positive and log-supermodular.
No simplicity, compactness or mixing assumption is needed. -/
theorem IsMTP2.stationary_of_pos
    (hK : IsMTP2 (fun z : α × α ↦ ⟪b z.1, T (b z.2)⟫_ℝ))
    (hT : T.toLinearMap.IsSymmetric) (hpos : ∀ i j, 0 < ⟪b i, T (b j)⟫_ℝ)
    (hw : ‖w‖ = 1) (hTw : T w = w) (hp : ∀ i, 0 ≤ b.repr w i) :
    (∀ i, 0 < b.repr w i) ∧ IsMTP2 (fun i ↦ b.repr w i) := by
  have hp' := stationary_pos hT hpos hw hTw hp
  have H := b.norm_le_and_eq_of_positive hT hpos hp' hTw
  refine ⟨hp', hK.stationary hT (fun y ↦ (H y).1) hw hTw ?_ hp⟩
  intro y hy
  exact (H y).2 ((H y).1.antisymm (by simpa only [hy] using (H (T y)).1))

/-- The norm on the stationary orthogonal complement is detected by
one rank correlation. Only the single-step kernel is tested. -/
theorem norm_le_iff_rank_decay_of_pos
    (hT : T.toLinearMap.IsSymmetric)
    (hpos : ∀ i j, 0 < ⟪b i, T (b j)⟫_ℝ)
    (hK : IsMTP2 (fun z : α × α ↦ ⟪b z.1, T (b z.2)⟫_ℝ))
    (hw : ‖w‖ = 1) (hTw : T w = w) (hp : ∀ i, 0 ≤ b.repr w i)
    {r : α → ℝ} (hr : ∀ x y, x < y → r x + 1 ≤ r y)
    {u : E} (hu : ∀ i, b.repr u i = r i * b.repr w i)
    {q : ℝ} (hq : 0 ≤ q) :
    (∀ y, ⟪w, y⟫_ℝ = 0 → ‖T y‖ ≤ q * ‖y‖) ↔
      ∃ C : ℝ, ∀ n : ℕ,
        ⟪u, (T ^ (n + n)) u⟫_ℝ - ⟪w, u⟫_ℝ ^ 2 ≤ C * q ^ (n + n) := by
  obtain ⟨hw₁, hw₂⟩ := hK.stationary_of_pos hT hpos hw hTw hp
  exact norm_le_iff_rank_decay_of_kernel hT hTw hw hw₁ hw₂ hK hr hu hq

/-- For a semigroup it suffices to check strict positivity at time one
when log-supermodularity holds at every positive time. -/
theorem norm_le_iff_rank_decay_of_pos_semigroup
    {S : ℝ → E →L[ℝ] E} (h₀ : S 0 = 1)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t)
    (hS : ∀ t, 0 ≤ t → (S t).toLinearMap.IsSymmetric)
    (hpos : ∀ i j, 0 < ⟪b i, S 1 (b j)⟫_ℝ)
    (hK : ∀ t, 0 < t → IsMTP2 (fun z : α × α ↦ ⟪b z.1, S t (b z.2)⟫_ℝ))
    (hw : ‖w‖ = 1) (hSw : ∀ t, 0 ≤ t → S t w = w) (hp : ∀ i, 0 ≤ b.repr w i)
    {r : α → ℝ} (hr : ∀ x y, x < y → r x + 1 ≤ r y)
    {u : E} (hu : ∀ i, b.repr u i = r i * b.repr w i) (m : ℝ) :
    (∀ t, 0 ≤ t → ∀ y, ⟪w, y⟫_ℝ = 0 → ‖S t y‖ ≤ Real.exp (-m * t) * ‖y‖) ↔
      ∃ C : ℝ, ∀ t, 0 ≤ t → ⟪u, S t u⟫_ℝ - ⟪w, u⟫_ℝ ^ 2 ≤ C * Real.exp (-m * t) := by
  obtain ⟨hw₁, hw₂⟩ := (hK 1 one_pos).stationary_of_pos
    (hS 1 zero_le_one) hpos hw (hSw 1 zero_le_one) hp
  exact norm_le_iff_rank_decay_of_kernels h₀ hadd hS hSw hw hw₁ hw₂ hK hr hu m

end ProbabilityTheory
