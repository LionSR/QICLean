/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.IsingStar
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exact distance from a time-evolved spin to the local algebra

For a star with all leaves outside the approximation region, the
extreme phases are visible on two configurations that agree inside.
The midpoint of the chord is also an optimal approximant up to a
quarter turn. The result allows arbitrary signs of the couplings.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.Ising

variable {V : Type*} [Fintype V] [DecidableEq V] {x : V} {D S : Finset V} {J : V → ℝ}
local notation "Spins" => (fun _ : V ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

omit [Fintype V] in
theorem starEnergy_flip (hx : x ∉ D) (J : V → ℝ) (σ : Ω) :
    starEnergy x D J (flipAt x σ) = -starEnergy x D J σ := by
  rw [starEnergy, starEnergy, ← sum_neg_distrib]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [flip_sign (show x ≠ y from fun h ↦ hx (h.symm ▸ hy)), mul_neg]

omit [Fintype V] [DecidableEq V] in
theorem abs_starEnergy_le (x : V) (D : Finset V) (J : V → ℝ) (σ : Ω) :
    |starEnergy x D J σ| ≤ ∑ y ∈ D, |J y| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
  by_cases h : σ x = σ y <;> simp [sign, h]

/-- Exact Heisenberg evolution. Each row acquires a phase of twice
the classical energy times the evolution time. -/
theorem heisenberg_star_spinFlip (hx : x ∉ D) (J : V → ℝ) (t : ℝ) :
    heisenbergEvolution (starInteraction x D J).hamiltonian t (spinFlip x) =
      diagonal (fun σ ↦ Complex.exp (↑(2 * t * starEnergy x D J σ) * Complex.I)) *
        spinFlip x := by
  rw [heisenbergEvolution_def, starInteraction_hamiltonian, ← diagonal_smul, ← diagonal_smul,
    ← diagonal_smul, exp_diagonal, exp_diagonal]
  ext σ τ
  simp only [mul_diagonal, diagonal_mul, Pi.coe_exp, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul, ← Complex.exp_eq_exp_ℂ, spinFlip_apply]
  split
  · rename_i h
    subst τ
    rw [starEnergy_flip hx, mul_one, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp

private noncomputable def aligned (D : Finset V) (J : V → ℝ) (b : Bool) (y : V) : Bool :=
  if y ∈ D then if J y < 0 then !b else b else false

omit [Fintype V] in
private theorem energy_aligned (hx : x ∉ D) (J : V → ℝ) (b : Bool) :
    starEnergy x D J (aligned D J b) =
      if b then ∑ y ∈ D, |J y| else -(∑ y ∈ D, |J y|) := by
  cases b <;> simp only [starEnergy, Bool.false_eq_true, ite_false, ite_true, ← sum_neg_distrib]
  all_goals
    refine sum_congr rfl fun y hy ↦ ?_
    by_cases h : J y < 0
    · simp [sign, aligned, hx, hy, h, abs_of_neg h]
    simp [sign, aligned, hx, hy, h, abs_of_nonneg (not_lt.mp h)]

/-- **All local approximants.** No choice of operator in the smaller
algebra can hide the two extreme phases. -/
theorem sin_le_spinFlip_error (hx : x ∈ S) (hd : Disjoint S D)
    (J : V → ℝ) (t : ℝ) {B : Matrix Ω Ω ℂ} (hB : B ∈ supportedOperators Spins S) :
    |Real.sin (2 * t * ∑ y ∈ D, |J y|)| ≤
      ‖heisenbergEvolution (starInteraction x D J).hamiltonian t (spinFlip x) - B‖ := by
  have hx' : x ∉ D := fun h ↦ disjoint_left.mp hd hx h
  let σ := aligned D J
  let τ := fun b ↦ flipAt x (σ b)
  have hs (i : V) (hi : i ∈ S) : σ true i = σ false i := by
    simp [σ, aligned, disjoint_left.mp hd hi]
  have eq : B (σ true) (τ true) = B (σ false) (τ false) := by
    refine IsSupportedOn.apply_eq (X := Spins) (A := B) (D := S) hB hs ?_ ?_
    · intro i hi
      simp [τ, flipAt, hs i hi]
    intro i hi
    have h : i ≠ x := fun h ↦ hi (h.symm ▸ hx)
    simp [τ, flipAt, h]
  let M := heisenbergEvolution (starInteraction x D J).hamiltonian t (spinFlip x)
  have he (b : Bool) :
      |Real.sin (2 * t * starEnergy x D J (σ b)) - (B (σ b) (τ b)).im| ≤ ‖M - B‖ := by
    refine le_trans ?_ ((Complex.abs_im_le_norm _).trans
      (norm_apply_le_l2_opNorm (M - B) (σ b) (τ b)))
    unfold M
    rw [Matrix.sub_apply, heisenberg_star_spinFlip hx', diagonal_mul, spinFlip_apply,
      ite_eq_left (show flipAt x (σ b) = τ b from rfl), mul_one, Complex.sub_im,
      Complex.exp_ofReal_mul_I_im]
  have hp := he true
  have hn := he false
  simp only [σ, energy_aligned hx', Bool.false_eq_true, ite_true, ite_false,
    mul_neg, Real.sin_neg] at hp hn
  unfold σ at eq
  rw [eq] at hp
  obtain ⟨h₁, h₂⟩ := abs_le.mp hp
  obtain ⟨h₃, h₄⟩ := abs_le.mp hn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ManyBody.Ising
