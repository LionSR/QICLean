/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.RankCovariance
public import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Ring

/-!
# An increasing rank controls each vector of a Gram family

Let the pair weight be the Gram matrix of a summable family `a`. A single
rank observation controls the component of each `a x` transverse to the
sum of the family. For infinitely many vectors only convergence of two
vector sums is assumed. The finite covariance inequality is applied before
the limit.

The application to two observations of a symmetric evolution uses the
vectors at half the time separation.
-/

@[expose] public section

open Finset Filter Topology
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sum_pair_inner [Fintype α] (a b : α → E) (f g : α → ℝ) :
    (∑ z : α × α, ⟪a z.1, b z.2⟫_ℝ * (f z.1 * g z.2)) =
      ⟪∑ i, f i • a i, ∑ i, g i • b i⟫_ℝ := by
  rw [Fintype.sum_prod_type, sum_inner]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

private theorem sum_pair_variance [Fintype α] (a : α → E) (f : α → ℝ) :
    (∑ z : α × α, ⟪a z.1, a z.2⟫_ℝ) *
        (∑ z : α × α, ⟪a z.1, a z.2⟫_ℝ * (f z.1 * f z.2)) -
      (∑ z : α × α, ⟪a z.1, a z.2⟫_ℝ * f z.1) *
        (∑ z : α × α, ⟪a z.1, a z.2⟫_ℝ * f z.2) =
      ‖∑ i, a i‖ ^ 2 * ‖∑ i, f i • a i‖ ^ 2 -
        ⟪∑ i, a i, ∑ i, f i • a i⟫_ℝ ^ 2 := by
  have h₀ := sum_pair_inner a a (fun _ ↦ 1) (fun _ ↦ 1)
  have h₁ := sum_pair_inner a a f (fun _ ↦ 1)
  have h₂ := sum_pair_inner a a (fun _ ↦ 1) f
  simp only [one_mul, mul_one, one_smul] at h₀ h₁ h₂
  rw [h₀, sum_pair_inner a a f f, h₁, h₂, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm (∑ i, a i), sq ⟪_, _⟫_ℝ]

variable [DistribLattice α] {a : α → E} {r : α → ℝ}

private theorem inner_mono_finite [Fintype α] {b : α → E}
    (hp : IsMTP2 (fun z : α × α ↦ ⟪a z.1, b z.2⟫_ℝ))
    {f g : α → ℝ} (hf : Monotone f) (hg : Monotone g) :
    ⟪∑ i, f i • a i, ∑ i, b i⟫_ℝ * ⟪∑ i, a i, ∑ i, g i • b i⟫_ℝ ≤
      ⟪∑ i, a i, ∑ i, b i⟫_ℝ * ⟪∑ i, f i • a i, ∑ i, g i • b i⟫_ℝ := by
  have H := hp.sum_mul_sum_le (f := fun z ↦ f z.1) (g := fun z ↦ g z.2)
    (fun _ _ h ↦ hf h.1) (fun _ _ h ↦ hg h.2)
  have h₀ := sum_pair_inner a b (fun _ ↦ 1) (fun _ ↦ 1)
  have h₁ := sum_pair_inner a b f (fun _ ↦ 1)
  have h₂ := sum_pair_inner a b (fun _ ↦ 1) g
  simp only [one_mul, mul_one, one_smul] at h₀ h₁ h₂
  rwa [h₁, h₂, h₀, sum_pair_inner] at H

/-- The Gram determinant with the total vector is bounded by the
determinant for the rank-weighted sum, for every member of the family. -/
theorem IsMTP2.gram_le_rank [Fintype α]
    (hp : IsMTP2 (fun z : α × α ↦ ⟪a z.1, a z.2⟫_ℝ))
    (hr : ∀ x y, x < y → r x + 1 ≤ r y) (i : α) :
    ‖∑ j, a j‖ ^ 2 * ‖a i‖ ^ 2 - ⟪∑ j, a j, a i⟫_ℝ ^ 2 ≤
      ‖∑ j, a j‖ ^ 2 * ‖∑ j, r j • a j‖ ^ 2 -
        ⟪∑ j, a j, ∑ j, r j • a j⟫_ℝ ^ 2 := by
  classical
  let f (x : α) : ℝ := if x = i then 1 else 0
  have hf (x : α) : f x ∈ Set.Icc (0 : ℝ) 1 := by unfold f; split <;> simp
  have H := hp.abs_cov_le (f := fun z ↦ f z.1) (g := fun z ↦ f z.2)
    (u := fun z ↦ r z.1) (v := fun z ↦ r z.2)
    (fun _ _ h ↦ abs_sub_le_of_rank hr hf h.1) (fun _ _ h ↦ abs_sub_le_of_rank hr hf h.2)
  have hsum : ∑ j, f j • a j = a i := by simp [f]
  rw [sum_pair_variance a f, sum_pair_variance a r, hsum] at H
  exact (le_abs_self _).trans H

attribute [local instance] distribLatticeIcc

/-- FKG for a weight given by two families of vectors. Only four
vector sums need to converge, with no hypothesis on a double series. -/
theorem IsMTP2.inner_mono_of_hasSum [LocallyFiniteOrder α] {b : α → E}
    (hp : IsMTP2 (fun z : α × α ↦ ⟪a z.1, b z.2⟫_ℝ))
    {f g : α → ℝ} (hf : Monotone f) (hg : Monotone g) {x y u v : E}
    (ha : HasSum a x) (hb : HasSum b y)
    (hu : HasSum (fun i ↦ f i • a i) u) (hv : HasSum (fun i ↦ g i • b i) v) :
    ⟪u, y⟫_ℝ * ⟪x, v⟫_ℝ ≤ ⟪x, y⟫_ℝ * ⟪u, v⟫_ℝ := by
  cases isEmpty_or_nonempty α with
  | inl he =>
    rw [← ha.tsum_eq, ← hb.tsum_eq]
    simp
  | inr he =>
    have H {k : α → E} {z : E} (h : HasSum k z) :
        Tendsto (fun p : α × α ↦ ∑ i : Set.Icc p.1 p.2, k i)
          (atBot ×ˢ atTop) (𝓝 z) := by
      simpa only [h.tsum_eq] using tendsto_sum_Icc_of_summable h.summable
    refine le_of_tendsto_of_tendsto'
      (((H hu).inner (𝕜 := ℝ) (H hb)).mul ((H ha).inner (𝕜 := ℝ) (H hv)))
      (((H ha).inner (𝕜 := ℝ) (H hb)).mul ((H hu).inner (𝕜 := ℝ) (H hv))) fun p ↦ ?_
    exact inner_mono_finite (a := fun i : Set.Icc p.1 p.2 ↦ a i)
      (b := fun i ↦ b i) (f := fun i ↦ f i) (g := fun i ↦ g i)
      ⟨fun z ↦ hp.1 (z.1, z.2), fun z z' ↦ hp.2 (z.1, z.2) (z'.1, z'.2)⟩
      (fun _ _ h ↦ hf h) (fun _ _ h ↦ hg h)

/-- Transverse norm comparison with no finiteness hypothesis on the
number of vectors. The two sums converge in the Hilbert space. -/
theorem IsMTP2.gram_le_rank_of_hasSum [LocallyFiniteOrder α]
    (hp : IsMTP2 (fun z : α × α ↦ ⟪a z.1, a z.2⟫_ℝ))
    (hr : ∀ x y, x < y → r x + 1 ≤ r y) {w u : E}
    (hw : HasSum a w) (hu : HasSum (fun i ↦ r i • a i) u) (i : α) :
    ‖w‖ ^ 2 * ‖a i‖ ^ 2 - ⟪w, a i⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 * ‖u‖ ^ 2 - ⟪w, u⟫_ℝ ^ 2 := by
  let _ : Nonempty α := ⟨i⟩
  have h₁ := tendsto_sum_Icc_of_summable hw.summable
  have h₂ := tendsto_sum_Icc_of_summable hu.summable
  rw [hw.tsum_eq] at h₁
  rw [hu.tsum_eq] at h₂
  have hi : Tendsto (fun _ : α × α ↦ a i) (atBot ×ˢ atTop) (𝓝 (a i)) :=
    tendsto_const_nhds
  refine le_of_tendsto_of_tendsto
    (((h₁.norm.pow 2).mul (hi.norm.pow 2)).sub ((h₁.inner (𝕜 := ℝ) hi).pow 2))
    (((h₁.norm.pow 2).mul (h₂.norm.pow 2)).sub ((h₁.inner (𝕜 := ℝ) h₂).pow 2)) ?_
  filter_upwards [prod_mem_prod (eventually_le_atBot i) (eventually_ge_atTop i)] with b hb
  have hI : IsMTP2 (fun z : Set.Icc b.1 b.2 × Set.Icc b.1 b.2 ↦ ⟪a z.1, a z.2⟫_ℝ) :=
    ⟨fun z ↦ hp.1 (z.1, z.2), fun z z' ↦ hp.2 (z.1, z.2) (z'.1, z'.2)⟩
  exact hI.gram_le_rank (a := fun j : Set.Icc b.1 b.2 ↦ a j)
    (r := fun j : Set.Icc b.1 b.2 ↦ r j) (fun x y h ↦ hr _ _ h) ⟨i, hb.1, hb.2⟩

end ProbabilityTheory
