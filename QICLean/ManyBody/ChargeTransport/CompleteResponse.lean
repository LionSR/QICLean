/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ExactResponse
public import QICLean.Analysis.Optimization.SupportProfile

/-!
# Full-region exchanges and complete graphs

A single collective exchange realizes the optimum if its support
contains every other term. At first order the same optimum is attained
when only the individual pairs are available.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset Incidence
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}
variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {w : ι → ℝ} {b c : V → ℝ} {k : ℕ}
variable {B : ℝ} {I : Finset ι} {Φ : Interaction (fun _ : V ↦ Bool) T}

/-- Concentrate the full budget on one label. Empty supports and
a zero budget are allowed. -/
theorem response_of_single (T : ι → Finset V) (i : ι) (hb : 0 ≤ B)
    (f : V → ℝ) (hk : 0 < k) :
    B * (T i).medianCost f ^ k ∈ hamiltonianResponses T (fun _ ↦ B) f k IsHermitian := by
  classical
  have hd : Set.Pairwise (↑({i} : Finset ι)) fun j l ↦ Disjoint (T j) (T l) := by simp
  have hw := packing_of_disjoint hd hb
  have hi (j : ι) (hj : 0 < if j ∈ ({i} : Finset ι) then B else 0) : j = i := by
    by_contra hn
    simp [hn] at hj
  have hr := response_of_disjoint hw (fun j hj l hl hne ↦
    (hne ((hi j hj).trans (hi l hl).symm)).elim) f hk
  simpa only [ite_mul, zero_mul, sum_ite_mem, univ_inter, sum_singleton] using hr

/-- Exact answer if one term spans all available sites. -/
theorem isGreatest_region_response (hs : ∀ i, T i ⊆ S) (ht : ∃ j, T j = S)
    (hb : 0 ≤ B) (f : V → ℝ) (hk : 0 < k) :
    let r := B * S.medianCost f ^ k
    IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian) r ∧
    IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k PosSemidef) (r / 2) := by
  obtain ⟨j, rfl⟩ := ht
  intro r
  have hg : IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian) r := by
    refine ⟨response_of_single T j hb f hk, ?_⟩
    rintro _ ⟨Ψ, _, hc, hw, rfl⟩
    exact (norm_hamiltonianResponse_le hc f hk).trans (hw.sum_medianCost_pow_le_region hs f hk)
  exact ⟨hg, isGreatest_positive_response hk hg⟩

omit [Fintype V] [DecidableEq V] [Fintype ι] in
/-- The complete graph has first matching reward equal to the total
deviation at the median. Compare against a single collective exchange. -/
theorem pairMatching_complete [Finite V] (hs : ∀ i, T i ⊆ S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, x ∈ T i ∧ y ∈ T i) (f : V → ℝ) :
    pairMatching T f 1 = S.medianCost f := by
  classical
  let := Fintype.ofFinite V
  refine le_antisymm (pairMatching_le_medianCost hs f) ?_
  obtain ⟨Ψ, _, hc, hw, he⟩ := response_of_single (fun _ : Unit ↦ S) () zero_le_one f one_pos
  have hr (_ : Unit) (x) (hx : x ∈ S) y (hy : y ∈ S) (hne : x ≠ y) :
      ∃ p : availablePairs T, p.val = {x, y} := by
    obtain ⟨i, h₁, h₂⟩ := ht x hx y hy hne
    exact exists_availablePair i x h₁ y h₂ hne
  have h := norm_hyperCurrent_le hc (R := fun p : availablePairs T ↦ p.val) hr zero_le_one
    (fun _ ↦ 0) (by simpa only [zero_smul, sub_zero] using hw) f
  rw [pow_one, commutatorCLM_apply, one_mul, pow_one] at he
  rw [he, one_mul] at h
  simpa only [pairMatching, pow_one] using h

/-- Pair availability alone realizes the full first derivative. -/
theorem isGreatest_complete_current (hs : ∀ i, T i ⊆ S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, T i = {x, y}) (hb : 0 ≤ B) (f : V → ℝ) :
    IsGreatest (hamiltonianResponses T (fun _ ↦ B) f 1 IsHermitian) (B * S.medianCost f) ∧
    IsGreatest (hamiltonianResponses T (fun _ ↦ B) f 1 PosSemidef) (B * S.medianCost f / 2) := by
  have he := pairMatching_complete hs (fun x hx y hy h ↦ by
    obtain ⟨i, hi⟩ := ht x hx y hy h
    exact ⟨i, by simp [hi]⟩) f
  rw [← he]
  exact isGreatest_hyper_response (fun i x hx y hy ↦ ht x (hs i hx) y (hs i hy)) hb f
    one_pos (.inl rfl)

end ManyBody.Wire
