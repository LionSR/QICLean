/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.MTP2Composition
public import QICLean.Probability.RankDecay
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Log-supermodular kernels in a Hilbert basis

In an infinite basis the matrix entry of a product is a convergent
series. Thus log-supermodularity of one operator implies the same
property for every positive power. With log-supermodular stationary
amplitudes this gives the two-time condition in the rank criterion
from a single step.
-/

@[expose] public section

open scoped InnerProductSpace

namespace ProbabilityTheory

variable {α E : Type*} [DistribLattice α] [LocallyFiniteOrder α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : HilbertBasis α ℝ E} {T U : E →L[ℝ] E} {w : E}

/-- Composition of two bounded operators in a possibly infinite basis.
Convergence of each matrix entry follows by applying continuous linear
maps to the Hilbert expansion. -/
theorem IsMTP2.inner_mul
    (hT : IsMTP2 (fun z : α × α ↦ ⟪b z.1, T (b z.2)⟫_ℝ))
    (hU : IsMTP2 (fun z : α × α ↦ ⟪b z.1, U (b z.2)⟫_ℝ)) :
    IsMTP2 (fun z : α × α ↦ ⟪b z.1, (T * U) (b z.2)⟫_ℝ) := by
  refine hT.comp_of_hasSum hU fun x y ↦ ?_
  have h := ((b.hasSum_repr (U (b y))).mapL T).mapL (innerSL ℝ (b x))
  simpa only [map_smul, innerSL_apply_apply, smul_eq_mul, b.repr_apply_apply,
    mul_comm, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h

/-- All positive powers are log-supermodular if one step is. -/
theorem IsMTP2.inner_pow
    (hT : IsMTP2 (fun z : α × α ↦ ⟪b z.1, T (b z.2)⟫_ℝ))
    (n : ℕ) (hn : 0 < n) :
    IsMTP2 (fun z : α × α ↦ ⟪b z.1, (T ^ n) (b z.2)⟫_ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simpa
  | succ n hn ih =>
    rw [pow_succ]
    exact ih.inner_mul hT

omit [DistribLattice α] [LocallyFiniteOrder α] in
private theorem total_weighted (hpos : ∀ i, 0 < b.repr w i) :
    Dense (↑(Submodule.span ℝ (Set.range fun i ↦ b.repr w i • b i)) : Set E) := by
  have hb := Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  refine Dense.mono (s₁ := ↑(Submodule.span ℝ (Set.range b))) ?_ hb
  change Submodule.span ℝ (Set.range b) ≤ _
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  apply (Submodule.smul_mem_iff _ (hpos i).ne').mp
  exact Submodule.subset_span ⟨i, rfl⟩

omit [DistribLattice α] [LocallyFiniteOrder α] in
private theorem hasSum_weighted {r : α → ℝ} {u : E}
    (hu : ∀ i, b.repr u i = r i * b.repr w i) :
    HasSum (fun i ↦ r i • b.repr w i • b i) u := by
  simpa only [hu, mul_smul] using b.hasSum_repr u

/-- The connected correlation of two increasing observations is
nonnegative. Their products with the stationary amplitude are vectors
in the Hilbert space, and the observations may have either sign. -/
theorem IsMTP2.inner_cov_nonneg
    (hK : IsMTP2 (fun z : α × α ↦ ⟪b z.1, T (b z.2)⟫_ℝ))
    (hT : T.toLinearMap.IsSymmetric) (hTw : T w = w) (hw : ‖w‖ = 1)
    (hw' : IsMTP2 (fun i ↦ b.repr w i))
    {f g : α → ℝ} (hf : Monotone f) (hg : Monotone g)
    {u v : E} (hu : ∀ i, b.repr u i = f i * b.repr w i)
    (hv : ∀ i, b.repr v i = g i * b.repr w i) :
    ⟪w, u⟫_ℝ * ⟪w, v⟫_ℝ ≤ ⟪u, T v⟫_ℝ := by
  let a := fun i ↦ b.repr w i • b i
  have hp : IsMTP2 (fun z : α × α ↦ ⟪a z.1, T (a z.2)⟫_ℝ) := by
    simpa only [a, map_smul, real_inner_smul_left, real_inner_smul_right, mul_left_comm] using
      hK.endpoints hw' hw'
  have Hv : HasSum (fun i ↦ g i • T (a i)) (T v) := by
    simpa only [map_smul, a] using (hasSum_weighted hv).mapL T
  have H := hp.inner_mono_of_hasSum (a := a) (b := fun i ↦ T (a i)) hf hg
    (b.hasSum_repr w) ((b.hasSum_repr w).mapL T) (hasSum_weighted hu) Hv
  rwa [hTw, ← hT.apply_clm, hTw, real_inner_self_eq_norm_sq, hw, one_pow, one_mul,
    real_inner_comm w u] at H

/-- A one-step kernel criterion for decay. The hypotheses on the coordinates
of `u` amount to square integrability of the rank for the stationary mass.
No positivity of the operator as a quadratic form is assumed. -/
theorem norm_le_iff_rank_decay_of_kernel
    (hT : T.toLinearMap.IsSymmetric) (hTw : T w = w) (hw : ‖w‖ = 1)
    (hpos : ∀ i, 0 < b.repr w i) (hw' : IsMTP2 (fun i ↦ b.repr w i))
    (hK : IsMTP2 (fun z : α × α ↦ ⟪b z.1, T (b z.2)⟫_ℝ))
    {r : α → ℝ} (hr : ∀ x y, x < y → r x + 1 ≤ r y)
    {u : E} (hu : ∀ i, b.repr u i = r i * b.repr w i)
    {q : ℝ} (hq : 0 ≤ q) :
    (∀ y, ⟪w, y⟫_ℝ = 0 → ‖T y‖ ≤ q * ‖y‖) ↔
      ∃ C : ℝ, ∀ n : ℕ,
        ⟪u, (T ^ (n + n)) u⟫_ℝ - ⟪w, u⟫_ℝ ^ 2 ≤ C * q ^ (n + n) := by
  refine norm_le_iff_rank_decay hT hTw hw (total_weighted hpos) (b.hasSum_repr w)
    hr (hasSum_weighted hu) ?_ hq
  intro n hn
  have hs : (T ^ n).toLinearMap.IsSymmetric := by
    rw [ContinuousLinearMap.toLinearMap_pow]
    exact hT.pow n
  have h := (hK.inner_pow (n + n) (by omega)).endpoints hw' hw'
  rw [pow_add, ContinuousLinearMap.mul_def] at h
  simp only [ContinuousLinearMap.comp_apply] at h
  simpa only [map_smul, real_inner_smul_left, real_inner_smul_right, hs.apply_clm,
    mul_left_comm] using h

/-- The kernel criterion for all real times. For a Hamiltonian semigroup
the stationary amplitudes are the ground-state coordinates. -/
theorem norm_le_iff_rank_decay_of_kernels
    {S : ℝ → E →L[ℝ] E} (h₀ : S 0 = 1)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t)
    (hS : ∀ t, 0 ≤ t → (S t).toLinearMap.IsSymmetric)
    (hSw : ∀ t, 0 ≤ t → S t w = w) (hw : ‖w‖ = 1)
    (hpos : ∀ i, 0 < b.repr w i) (hw' : IsMTP2 (fun i ↦ b.repr w i))
    (hK : ∀ t, 0 < t → IsMTP2 (fun z : α × α ↦ ⟪b z.1, S t (b z.2)⟫_ℝ))
    {r : α → ℝ} (hr : ∀ x y, x < y → r x + 1 ≤ r y)
    {u : E} (hu : ∀ i, b.repr u i = r i * b.repr w i) (m : ℝ) :
    (∀ t, 0 ≤ t → ∀ y, ⟪w, y⟫_ℝ = 0 → ‖S t y‖ ≤ Real.exp (-m * t) * ‖y‖) ↔
      ∃ C : ℝ, ∀ t, 0 ≤ t → ⟪u, S t u⟫_ℝ - ⟪w, u⟫_ℝ ^ 2 ≤ C * Real.exp (-m * t) := by
  refine norm_le_iff_rank_decay_semigroup h₀ hadd hS hSw hw (total_weighted hpos)
    (b.hasSum_repr w) hr (hasSum_weighted hu) ?_ m
  intro t ht
  simpa only [map_smul, real_inner_smul_left, real_inner_smul_right, mul_left_comm] using
    (hK t ht).endpoints hw' hw'

end ProbabilityTheory
