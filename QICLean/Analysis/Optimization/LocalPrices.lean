/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.Incidence
public import QICLean.Analysis.Real.MedianOperatorNorm

/-!
# Site prices from local arities

A finite collection can live in an infinite ambient site set.
One only has to pay for prices on a finite covering region.
The price multiplying each site's power depends on the largest
even size through that site, independently of the incidence degree.
-/

@[expose] public section

open Finset

namespace Incidence

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {b : V → ℝ} {k : ℕ} {F : (V → ℝ) → ℝ} {f g : V → ℝ}
variable {S : Finset V} {w d : ι → ℝ} {p : V → ℝ} {r : V → ℕ}

/-- Local weak duality, with no finiteness assumption on the space. -/
theorem Packing.le_on (hw : Packing T b w) (hp : Cover T d p) (hs : ∀ i, T i ⊆ S) :
    ∑ i, w i * d i ≤ ∑ x ∈ S, b x * p x := by
  calc
    _ ≤ ∑ i, w i * ∑ x ∈ T i, p x :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp.2 _) (hw.1 i)
    _ = ∑ x ∈ S, (∑ i with x ∈ T i, w i) * p x := by
      simp only [sum_filter, sum_mul, ite_mul, zero_mul]
      rw [sum_comm (γ := V)]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_ite_mem, inter_eq_right.mpr (hs i), mul_sum]
    _ ≤ _ := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hw.2 x) (hp.1 x)

omit [Fintype ι] [DecidableEq V] in
/-- Price one unit of site budget using only the incident arities
and the displacement from a reference level. -/
theorem cover_of_arity (hr : ∀ i, ∀ x ∈ T i, 2 * ((T i).card / 2) ≤ r x)
    (hk : 0 < k) (f : V → ℝ) (c : ℝ) :
    Cover T (fun i ↦ (T i).medianCost f ^ k)
      (fun x ↦ (r x : ℝ) ^ (k - 1) * |f x - c| ^ k) := by
  refine ⟨fun _ ↦ by positivity, fun i ↦ ((T i).medianCost_pow_le f hk c).trans ?_⟩
  rw [mul_sum]
  exact sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hr i x hx)) _) (by positivity)

end Incidence
