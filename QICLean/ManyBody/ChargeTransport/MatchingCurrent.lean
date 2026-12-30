/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.MatchingResponse
public import QICLean.ManyBody.Sites.Lattice.MatchingCut
public import QICLean.ManyBody.ChargeTransport.CurrentCapacity

/-!
# Integral sharp currents

A crossing matching and its cover give the exact current norm.
For pair graphs the same matching attains every positive order
for the cut profile.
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

variable {U : Finset V}

/-- The full response attains the cut capacity at every positive order
when each support can transport at most one particle across the cut.
At order one the latter restriction is unnecessary. -/
theorem isGreatest_response_of_cutMatching (h : IsCutMatching T Γ I U)
    (hb : 0 ≤ B) (hk : 0 < k) (ht : k = 1 ∨ ∀ i, cutMultiplicity Γ (T i) ≤ 1) :
    let r := B * (I.card : ℝ)
    IsGreatest (hamiltonianResponses T (fun _ ↦ B) (cutProfile Γ) k IsHermitian) r ∧
    IsGreatest (hamiltonianResponses T (fun _ ↦ B) (cutProfile Γ) k PosSemidef) (r / 2) := by
  intro r
  have hg : IsGreatest (hamiltonianResponses T (fun _ ↦ B) (cutProfile Γ) k IsHermitian) r := by
    refine ⟨?_, ?_⟩
    · have he : ∑ i ∈ I, (T i).medianCost (cutProfile Γ) ^ k = (I.card : ℝ) := by
        refine (sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun i hi ↦ ?_).trans (by simp)
        rw [medianCost_cutProfile, h.multiplicity i hi, Nat.cast_one, one_pow]
      simpa only [he] using response_of_matching h.matching hb (cutProfile Γ) hk
    rintro _ ⟨Ψ, _, hc, hw, rfl⟩
    refine (norm_hamiltonianResponse_le hc (cutProfile Γ) hk).trans ?_
    have hl := cutMoment_le_mul_cutCapacity Γ hw.1 hb hw.2
    rw [cutMoment_first, h.cutCapacity_eq] at hl
    refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) hl
    rw [medianCost_cutProfile]
    rcases ht with rfl | ht
    · rw [pow_one]
    have hh := ht i
    rcases Nat.eq_zero_or_pos (cutMultiplicity Γ (T i)) with hz | hz
    · rw [hz, Nat.cast_zero, zero_pow hk.ne']
    rw [show cutMultiplicity Γ (T i) = 1 by omega, Nat.cast_one, one_pow]
  exact ⟨hg, isGreatest_positive_response hk hg⟩

/-- On arbitrary pair graphs the capacity is an integer at unit
budget and gives the maximum norm, with a common maximizing matching. -/
theorem isGreatest_cut_pair_response (ht : ∀ i, (T i).card ≤ 2)
    (Γ : Finset V) (hb : 0 ≤ B) :
    ∃ I U, IsCutMatching T Γ I U ∧ cutCapacity T Γ 1 = (I.card : ℝ) ∧
      ∀ k : ℕ, 0 < k →
        IsGreatest (hamiltonianResponses T (fun _ ↦ B) (cutProfile Γ) k IsHermitian)
          (B * I.card) ∧
        IsGreatest (hamiltonianResponses T (fun _ ↦ B) (cutProfile Γ) k PosSemidef)
          (B * I.card / 2) := by
  obtain ⟨I, U, h⟩ := exists_cutMatching_of_pairs T ht Γ
  refine ⟨I, U, h, h.cutCapacity_eq, fun k hk ↦
    isGreatest_response_of_cutMatching h hb hk (.inr fun i ↦ ?_)⟩
  have := (two_mul_cutMultiplicity_le Γ (T i)).trans (ht i)
  omega

/-- The sharp current formula also holds for many-site interactions
when the family contains each available crossing pair separately. -/
theorem isGreatest_cut_current
    (hp : ∀ i, ∀ x ∈ T i, x ∈ Γ → ∀ y ∈ T i, y ∉ Γ → ∃ j, T j = {x, y}) (hb : 0 ≤ B) :
    let Q := regionCharge occupation Γ
    let b : V → ℝ := fun _ ↦ B
    IsGreatest {r | ∃ Ψ : Interaction Spins T, (∀ i, (Ψ.term i).IsHermitian) ∧
      Commute Ψ.hamiltonian (regionCharge occupation Finset.univ) ∧
      Packing T b (fun i ↦ ‖Ψ.term i‖) ∧ ‖Q * Ψ.hamiltonian - Ψ.hamiltonian * Q‖ = r}
      (cutCapacity T Γ b) := by
  obtain ⟨I, U, h⟩ := exists_cutMatching hp
  have hs := cutCapacity_scale (b := 1) T Γ (fun _ ↦ zero_le_one) hb
  simp only [Pi.one_apply, mul_one, h.cutCapacity_eq] at hs
  have hg := (isGreatest_response_of_cutMatching h hb one_pos (.inl rfl)).1
  simp only [hamiltonianResponses, pow_one, commutatorCLM_apply, field_cutProfile] at hg
  dsimp only
  rwa [hs]

end ManyBody.Wire
