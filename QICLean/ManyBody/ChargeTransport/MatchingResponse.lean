/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.DisjointResponse
public import QICLean.Analysis.Optimization.DisjointTerms

/-!
# Matching lower bounds on any support family

Matching values are attained by the full Hamiltonian, also for
hypergraphs and with arbitrary overlaps among the unused supports.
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

/-- Assign the entire uniform budget to each term of a matching. -/
theorem response_of_matching (h : IsMatching T I) (hb : 0 ≤ B) (f : V → ℝ) (hk : 0 < k) :
    B * ∑ i ∈ I, (T i).medianCost f ^ k ∈
      hamiltonianResponses T (fun _ ↦ B) f k IsHermitian := by
  classical
  have hw := packing_of_disjoint h.disjoint hb
  have hi (i : ι) (hi : 0 < if i ∈ I then B else 0) : i ∈ I := by
    by_contra hn
    simp [hn] at hi
  have hr := response_of_disjoint hw
    (fun i h₁ j h₂ ↦ h.disjoint (hi i h₁) (hi j h₂)) f hk
  simpa only [ite_mul, zero_mul, sum_ite_mem, univ_inter, Finset.mul_sum] using hr

/-- A disjoint-term baseline on arbitrary hypergraphs. -/
theorem matchingValue_mem_responses (T : ι → Finset V) (hb : 0 ≤ B) (f : V → ℝ)
    (hk : 0 < k) :
    B * matchingValue T (fun i ↦ (T i).medianCost f ^ k) ∈
      hamiltonianResponses T (fun _ ↦ B) f k IsHermitian := by
  obtain ⟨I, hi, he⟩ := exists_matchingValue T (fun i ↦ (T i).medianCost f ^ k)
  rw [← he]
  exact response_of_matching hi hb f hk

/-- An auxiliary matching problem suffices provided every chosen
support is available in the physical interaction. -/
theorem response_of_matching_lift {κ : Type*} [Finite κ] {S : κ → Finset V}
    (ht : ∀ j, ∃ i, T i = S j) (hb : 0 ≤ B) (f : V → ℝ) (hk : 0 < k) :
    B * matchingValue S (fun j ↦ (S j).medianCost f ^ k) ∈
      hamiltonianResponses T (fun _ ↦ B) f k IsHermitian := by
  obtain ⟨J, hj, he⟩ := exists_matchingValue S (fun j ↦ (S j).medianCost f ^ k)
  obtain ⟨I, _, hi, he'⟩ := hj.lift (T := T) (I := univ)
    (fun j _ ↦ (ht j).imp fun i h ↦ ⟨mem_univ i, h⟩)
    (fun s ↦ s.medianCost f ^ k)
  rw [← he, ← he']
  exact response_of_matching hi hb f hk

end ManyBody.Wire
