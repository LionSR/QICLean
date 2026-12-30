/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.Lattice.IncidentCount

/-!
# Uniform locality from a budget per support

If the radius-`R` ball has at most `v` sites, a `k`-body interaction
can spend at most `incidentBudget v k J` at a site. The same estimate
applies to abstract local algebras, including spin systems.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody.IsUniformlyLocal

variable {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} {ι : Type*} [Fintype ι] {T : ι → Finset V}
  {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 T} {R k v kg : ℕ} {Kg : ℝ}

/-- Locality from a bound on the total strength assigned to each support,
allowing many interaction labels per support. -/
theorem of_support_budget {J : ℕ → ℝ} (hne : ∀ i, (T i).Nonempty)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ R)
    (hk : ∀ i, (T i).card ≤ k)
    (hv : ∀ x, (graphBall G x R).card ≤ v)
    (hs : ∀ x (r : ℕ), ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
      Kg * ((r : ℝ) + 1) ^ kg)
    (hJ : ∀ j, 0 ≤ J j) (hΦ : ∀ Z, ∑ i with T i = Z, ‖Φ.term i‖ ≤ J Z.card) :
    IsUniformlyLocal G Φ R k (incidentBudget v k J) Kg kg where
  nonempty := hne
  edist_le := hR
  card_le := hk
  card_sphere_le := hs
  sum_norm_le x := by
    refine sum_le_incidentBudget (T := T) (mem_graphBall.mpr (by simp : G.edist x x ≤ R))
      (hv x) ?_ hJ ?_
    · intro i hi
      have hx := (mem_filter.mp hi).2
      exact ⟨fun y hy ↦ mem_graphBall.mpr (hR i x hx y hy), hx, hk i⟩
    · intro Z _
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
        (fun i _ _ ↦ norm_nonneg _)).trans (hΦ Z)

/-- A single term per support, with strength depending on arity. -/
theorem of_arity {J : ℕ → ℝ} (hT : Function.Injective T) (hne : ∀ i, (T i).Nonempty)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ R)
    (hk : ∀ i, (T i).card ≤ k)
    (hv : ∀ x, (graphBall G x R).card ≤ v)
    (hs : ∀ x (r : ℕ), ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
      Kg * ((r : ℝ) + 1) ^ kg)
    (hJ : ∀ j, 0 ≤ J j) (hΦ : ∀ i, ‖Φ.term i‖ ≤ J (T i).card) :
    IsUniformlyLocal G Φ R k (incidentBudget v k J) Kg kg := by
  classical
  refine of_support_budget hne hR hk hv hs hJ fun Z ↦ ?_
  by_cases hx : ∃ i, T i = Z
  · obtain ⟨i, rfl⟩ := hx
    simpa [sum_filter, hT.eq_iff] using hΦ i
  simp [not_exists.mp hx, hJ]

/-- Uniform term bound and distinct supports. -/
theorem of_term_bound {J : ℝ} (hT : Function.Injective T) (hne : ∀ i, (T i).Nonempty)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ R)
    (hk : ∀ i, (T i).card ≤ k)
    (hv : ∀ x, (graphBall G x R).card ≤ v)
    (hs : ∀ x (r : ℕ), ((univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
      Kg * ((r : ℝ) + 1) ^ kg)
    (hΦ : ∀ i, ‖Φ.term i‖ ≤ J) (hJ : 0 ≤ J) :
    IsUniformlyLocal G Φ R k (v.incidentCount k * J) Kg kg := by
  rw [← incidentBudget_const]
  exact of_arity hT hne hR hk hv hs (fun _ ↦ hJ) hΦ

end ManyBody.IsUniformlyLocal
