/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ResponseDifference

/-!
# Homogeneity and exact sharpness

A one-site field on any nontrivial support realizes every pair
of prescribed nonnegative endpoint radii. This tests the coefficient
of the two-field estimate on the given family itself.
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

theorem field_response_smul (f : V → ℝ) (B : Op) (t : ℝ) (k : ℕ) :
    (commutatorCLM (field (t • f)) ^ k) B =
      (t ^ k) • (commutatorCLM (field f) ^ k) B := by
  rw [field_eq_chargeMode, field_eq_chargeMode, ← mixedResponse_const, ← mixedResponse_const]
  simpa only [RingHom.id_apply, prod_const, card_univ, Fintype.card_fin] using
    (mixedResponse occupation k B).map_smul_univ (fun _ ↦ t) (fun _ ↦ f)

theorem totalProfile_smul (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x)
    (hk : 0 < k) (t : ℝ) (f : V → ℝ) :
    totalProfile T b k (t • f) = |t| ^ k * totalProfile T b k f := by
  have hf := (isGreatest_totalProfile T hb f hk).1
  have hg := (isGreatest_totalProfile T hb (t • f) hk).1
  apply le_antisymm
  · obtain ⟨Φ, hh, hc, hw, he⟩ := hg.1
    rw [← he, field_response_smul, norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left (hf.2 ⟨Φ, hh, hc, hw, rfl⟩) (by positivity)
  obtain ⟨Φ, hh, hc, hw, he⟩ := hf.1
  refine hg.2 ⟨Φ, hh, hc, hw, ?_⟩
  rw [field_response_smul, norm_smul, Real.norm_eq_abs, abs_pow, he]

/-- Sharpness on any prescribed family. Both endpoints and their
distance are controlled, including equal or vanishing radii. -/
theorem exists_totalProfile_equality {i : ι} {x y : V}
    (hx : x ∈ T i) (hy : y ∈ T i) (hne : x ≠ y) (hk : 0 < k)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let a := (fractionalProfile_optimal T (b := 1) (fun _ ↦ zero_le_one) hk).root
    ∃ f g, a f = s ∧ a g = t ∧ a (f - g) = |s - t| ∧
      |totalProfile T 1 k f - totalProfile T 1 k g| =
        a (f - g) * ∑ j ∈ range k, a f ^ j * a g ^ (k - 1 - j) := by
  intro a
  let u (z : V) : ℝ := if z = x then 1 else 0
  obtain ⟨hi, hf⟩ := profiles_spike hx hy hne hk
  have hu : totalProfile T 1 k u = 1 := le_antisymm
    ((totalProfile_le_fractional (b := 1) T (fun _ ↦ zero_le_one) u hk).trans_eq hf)
    (hi.ge.trans (integralProfile_le_total T u hk))
  have ha : a u = 1 := by
    change fractionalProfile T 1 k u ^ (k : ℝ)⁻¹ = 1
    rw [show fractionalProfile T 1 k u = 1 from hf, Real.one_rpow]
  have he (r : ℝ) : a (r • u) = |r| := by rw [map_smul_eq_mul, Real.norm_eq_abs, ha, mul_one]
  refine ⟨s • u, t • u, (he _).trans (abs_of_nonneg hs), (he _).trans (abs_of_nonneg ht),
    by rw [← sub_smul, he], ?_⟩
  have hb (x : V) : 0 ≤ (1 : V → ℝ) x := zero_le_one
  rw [totalProfile_smul T hb hk, totalProfile_smul T hb hk, hu, mul_one, mul_one,
    ← sub_smul, he, he, he, abs_of_nonneg hs, abs_of_nonneg ht, ← geom_sum₂_mul,
    abs_mul, abs_of_nonneg (sum_nonneg fun _ _ ↦ by positivity), mul_comm]

end ManyBody.Wire
