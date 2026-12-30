/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseSeminorm

/-!
# The exact coefficient of the site power sum

Optimizing over fields as well as interactions removes all dependence
on overlap. It is enough to use the largest even part of a single
support, for local norms and for the full response simultaneously.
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

variable {n : ℕ}

/-- Upper bound for the local optimum, hence also for the full
Hamiltonian with the same budget. -/
theorem fractionalProfile_uniform_le (ht : ∀ i, 2 * ((T i).card / 2) ≤ n)
    (hb : 0 ≤ B) (f : V → ℝ) (hk : 0 < k) (a : ℝ) :
    fractionalProfile T (fun _ ↦ B) k f ≤ B * (n : ℝ) ^ (k - 1) * ∑ x, |f x - a| ^ k := by
  have hp := cover_of_arity (T := T) (r := fun _ ↦ n) (fun i _ _ ↦ ht i) hk f a
  have hu := (fractionalProfile_optimal T (fun _ ↦ hb) hk).le_on
    (fun i ↦ subset_univ (T i)) hp
  simpa only [mul_assoc, Finset.mul_sum] using hu

/-- All four optimal sizes at one field. The field is independent
of both the budget and derivative order. -/
theorem exists_field_extremizer (ht : ∀ i, 2 * ((T i).card / 2) ≤ n)
    (ha : ∃ i, 2 * ((T i).card / 2) = n) :
    ∃ f : V → ℝ, ∀ k : ℕ, 0 < k → (∑ x, |f x| ^ k) = n ∧ ∀ B : ℝ, 0 ≤ B →
      let b : V → ℝ := fun _ ↦ B
      let A := B * (n : ℝ) ^ k
      IsGreatest (hamiltonianResponses T b f k IsHermitian) A ∧
      IsGreatest (hamiltonianResponses T b f k PosSemidef) (A / 2) ∧
      IsGreatest (fieldResponses T b f k IsHermitian) A ∧
      IsGreatest (fieldResponses T b f k PosSemidef) (A / 2) := by
  obtain ⟨f, hf⟩ := exists_profiles_extremizer ht ha
  refine ⟨f, fun k hk ↦ ?_⟩
  obtain ⟨hs, he, _⟩ := hf k hk
  refine ⟨hs, fun B hb ↦ ?_⟩
  have hm := matchingValue_mem_responses T hb f hk
  unfold integralProfile at he
  rw [he] at hm
  have hu := fractionalProfile_uniform_le ht hb f hk 0
  simp only [sub_zero, hs, mul_assoc, pow_sub_one_mul hk.ne'] at hu
  have hg : IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian)
      (B * (n : ℝ) ^ k) := ⟨hm, fun _ h ↦ (hamiltonianResponse_le_fractional hk h).trans hu⟩
  refine ⟨hg, isGreatest_positive_response hk hg, ?_⟩
  have hl := isGreatest_fractionalProfile T (fun _ ↦ hb) f hk
  rw [hu.antisymm (hamiltonianResponse_le_fractional hk hm)] at hl
  exact hl

/-- **Sharp for the given interaction geometry.** The optimal factor
does not depend on the number of sites, degrees, or term count. -/
theorem hamiltonianResponse_power_bound_iff (ht : ∀ i, 2 * ((T i).card / 2) ≤ n)
    (ha : ∃ i, 2 * ((T i).card / 2) = n) (hn : 0 < n)
    (hb : 0 ≤ B) (hk : 0 < k) (C : ℝ) :
    (∀ (f : V → ℝ) (a : ℝ), ∀ r ∈ hamiltonianResponses T (fun _ ↦ B) f k IsHermitian,
      r ≤ C * ∑ x, |f x - a| ^ k) ↔ B * (n : ℝ) ^ (k - 1) ≤ C := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_field_extremizer ht ha
    obtain ⟨hs, hu⟩ := hf k hk
    have he := h f 0 _ (hu B hb).1.1
    simp only [sub_zero, hs] at he
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n by positivity)
    rw [mul_assoc, pow_sub_one_mul hk.ne']
    exact he
  intro h f a r hr
  refine (hamiltonianResponse_le_fractional hk hr).trans
    ((fractionalProfile_uniform_le ht hb f hk a).trans ?_)
  exact mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ ↦ by positivity)

end ManyBody.Wire
