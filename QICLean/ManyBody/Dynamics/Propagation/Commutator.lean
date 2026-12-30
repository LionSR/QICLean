/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Weighted
public import QICLean.ManyBody.Dynamics.Propagation.Interval

/-!
# Evolving the commutator with an extended perturbation

The cost of an initial perturbation is tested locally, even when the
perturbation itself has a large total norm. A single estimate controls
every time segment of the drive.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {β : ι → ℝ → ℝ} {S D : Finset V} {p : ℝ → V → ℝ} {w : V → ℝ} {b : ℝ}

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {A B : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

open Real

theorem norm_commutator_propagator_le_of_siteSum
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hb : 0 ≤ b) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, siteSum T (Φ t).multiWeight w x ≤ b * w x)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hA : A ∈ supportedOperators X S)
    (hB : ∀ R, ∀ M ∈ supportedOperators X R, ‖M * B - B * M‖ ≤ (∑ x ∈ R, w x) * ‖M‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t * B - B * ((U t)ᴴ * A * U t)‖ ≤
      exp (2 * b * t) * (∑ x ∈ S, w x) * ‖A‖ := by
  have hγ := Interaction.continuousOn_multiWeight hc
  have hp := isPropagationMajorant_weight (T := T) (D := ∅) (m := fun _ ↦ b)
    continuous_const (fun _ _ ↦ hb) hγ hw (by simp) (fun s hs x _ ↦ h s hs x)
  refine (hp.norm_commutator_le_of_initial hH hc hγ (fun s _ ↦ (Φ s).multiWeight_nonneg)
    (fun s _ k hk ↦ by simp [Interaction.multiWeight, hk]) hU₀ hU hA
    (B := B) (by simpa using hB) ht).trans_eq ?_
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← Finset.mul_sum]
  rw [mul_comm t b, ← mul_assoc 2 b]

theorem norm_commutator_propagator_mul_le_of_siteSum
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hb : 0 ≤ b) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, siteSum T (Φ t).multiWeight w x ≤ b * w x)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hA : A ∈ supportedOperators X S)
    (hB : ∀ R, ∀ M ∈ supportedOperators X R, ‖M * B - B * M‖ ≤ (∑ x ∈ R, w x) * ‖M‖)
    {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hrs : r ≤ s) (hs : s ≤ 1) :
    ‖(U s * (U r)ᴴ)ᴴ * A * (U s * (U r)ᴴ) * B -
      B * ((U s * (U r)ᴴ)ᴴ * A * (U s * (U r)ᴴ))‖ ≤
      exp (2 * b * (s - r)) * (∑ x ∈ S, w x) * ‖A‖ := by
  exact propagator_mul_of_local
    (P := fun Ψ ↦ ∀ x, siteSum T Ψ.multiWeight w x ≤ b * w x)
    (Q := fun t Y ↦ ‖Yᴴ * A * Y * B - B * (Yᴴ * A * Y)‖ ≤
      exp (2 * b * t) * (∑ x ∈ S, w x) * ‖A‖) hH hc h hU₀ hU hr hrs hs
    fun _ hH' hc' h' _ hW₀ hW _ ht ↦
      norm_commutator_propagator_le_of_siteSum hH' hc' hb hw h' hW₀ hW hA hB ht

end ManyBody
