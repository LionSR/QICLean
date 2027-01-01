/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.LatticeCovariance

/-!
# Composition of log-supermodular kernels over an infinite index set

Only the lattice of intermediate states must have finite order intervals.
For each pair of endpoints the series defining that entry must converge.
No summability over the endpoints is needed.
-/

@[expose] public section

open Filter Topology

namespace ProbabilityTheory

variable {α β γ : Type*} [DistribLattice α] [DistribLattice β] [DistribLattice γ]

/-- Pointwise limits preserve log-supermodularity, including at a zero
of the limiting weight. -/
theorem isMTP2_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {p : α → ℝ} {f : ι → α → ℝ}
    (ht : ∀ x, Tendsto (fun i ↦ f i x) l (𝓝 (p x))) (h : ∀ᶠ i in l, IsMTP2 (f i)) :
    IsMTP2 p := by
  refine ⟨fun x ↦ ge_of_tendsto (ht x) (h.mono fun _ hi ↦ hi.1 x), fun x y ↦ ?_⟩
  exact le_of_tendsto_of_tendsto ((ht x).mul (ht y))
    ((ht (x ⊓ y)).mul (ht (x ⊔ y))) (h.mono fun _ hi ↦ hi.2 x y)

/-- Log-supermodular weights multiply. -/
theorem IsMTP2.mul {f g : α → ℝ} (hf : IsMTP2 f) (hg : IsMTP2 g) :
    IsMTP2 (fun x ↦ f x * g x) := by
  refine ⟨fun x ↦ mul_nonneg (hf.1 x) (hg.1 x), fun x y ↦ ?_⟩
  rw [mul_mul_mul_comm, mul_mul_mul_comm (f (x ⊓ y)) (g (x ⊓ y))]
  exact mul_le_mul (hf.2 x y) (hg.2 x y) (mul_nonneg (hg.1 _) (hg.1 _))
    (mul_nonneg (hf.1 _) (hf.1 _))

/-- Weighting the endpoints independently preserves log-supermodularity. -/
theorem IsMTP2.endpoints {K : α × β → ℝ} {p : α → ℝ} {q : β → ℝ}
    (hK : IsMTP2 K) (hp : IsMTP2 p) (hq : IsMTP2 q) :
    IsMTP2 (fun z : α × β ↦ p z.1 * (q z.2 * K z)) :=
  IsMTP2.mul (f := fun z : α × β ↦ p z.1)
    ⟨fun z ↦ hp.1 z.1, fun x y ↦ hp.2 x.1 y.1⟩
    (IsMTP2.mul (f := fun z : α × β ↦ q z.2)
      ⟨fun z ↦ hq.1 z.2, fun x y ↦ hq.2 x.2 y.2⟩ hK)

attribute [local instance] distribLatticeIcc

/-- Summing out one variable. The series need only converge row by row. -/
theorem IsMTP2.marginal_of_hasSum [LocallyFiniteOrder β] {K : α × β → ℝ} {p : α → ℝ}
    (hK : IsMTP2 K) (h : ∀ x, HasSum (fun y ↦ K (x, y)) (p x)) : IsMTP2 p := by
  cases isEmpty_or_nonempty β with
  | inl he =>
    have h₀ (x : α) : p x = 0 := by rw [← (h x).tsum_eq]; simp
    constructor <;> intro x
    · simp [h₀]
    · intro y; simp [h₀]
  | inr he =>
    refine isMTP2_of_tendsto (l := atBot ×ˢ atTop)
      (f := fun b : β × β ↦ fun x ↦ ∑ y : Set.Icc b.1 b.2, K (x, y)) (fun x ↦ ?_)
      (.of_forall fun b ↦ ?_)
    · have ht := tendsto_sum_Icc_of_summable (h x).summable
      rwa [(h x).tsum_eq] at ht
    · apply IsMTP2.marginal (P := fun z : α × Set.Icc b.1 b.2 ↦ K (z.1, z.2))
      exact ⟨fun z ↦ hK.1 (z.1, z.2), fun x y ↦ hK.2 (x.1, x.2) (y.1, y.2)⟩

/-- Sum over the common index of two kernels. No finiteness condition
is needed at either endpoint. -/
theorem IsMTP2.comp_of_hasSum [LocallyFiniteOrder β]
    {K : α × β → ℝ} {L : β × γ → ℝ} {M : α × γ → ℝ}
    (hK : IsMTP2 K) (hL : IsMTP2 L)
    (h : ∀ x z, HasSum (fun y ↦ K (x, y) * L (y, z)) (M (x, z))) : IsMTP2 M := by
  refine IsMTP2.marginal_of_hasSum
    (K := fun p : (α × γ) × β ↦ K (p.1.1, p.2) * L (p.2, p.1.2)) ?_
    (fun p ↦ h p.1 p.2)
  exact IsMTP2.mul (f := fun p : (α × γ) × β ↦ K (p.1.1, p.2))
    (g := fun p ↦ L (p.2, p.1.2))
    ⟨fun p ↦ hK.1 (p.1.1, p.2), fun p q ↦ hK.2 (p.1.1, p.2) (q.1.1, q.2)⟩
    ⟨fun p ↦ hL.1 (p.2, p.1.2), fun p q ↦ hL.2 (p.2, p.1.2) (q.2, q.1.2)⟩

end ProbabilityTheory
