/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.Current
import QICLean.Algebra.Combinatorics.ZModCyclicSums
import QICLean.Spectral.Eigenvalue.Residual
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# The divergence of the bond current

The residual of a lifted mode is a sum of errors weighted by differences of
the mode. Its squared norm therefore contains one factor of the mode energy.
The same factor occurs in the lower bound for the norm of the lift.
-/

@[expose] public section

open scoped InnerProductSpace
open LinearMap Finset

namespace ProjectionGeometry.SpinWave

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h : ZMod N → E →ₗ[ℂ] E} {x : E} {μ ε ρ ν : ℝ} {F : ZMod N → ℝ}

open ZModCyclicSums

variable {a : ZMod N → ℝ}

/-- The errors on the two orientations are weighted by discrete derivatives. -/
theorem Chain.wave_action (p : Chain h) (hN : 3 ≤ N) (hx : (∑ i, h i) x = (μ : ℂ) • x)
    (m : CycleMode a ν) :
    let v := wave a (fun i ↦ h i x)
    (∑ i, h i) v - ((μ + ν : ℝ) : ℂ) • v =
      wave (fun i ↦ a (i + 1) - a i) (fun i ↦ edgeError h x i (i + 1)) +
      wave (fun i ↦ a (i - 1) - a i) (fun i ↦ edgeError h x i (i - 1)) := by
  let f (i : ZMod N) := (a i : ℂ) • h (i - 1) (h i x)
  let g (i : ZMod N) := (a i : ℂ) • h (i + 1) (h i x)
  let r (i : ZMod N) := (a i : ℂ) • ((μ : ℂ) • h i x -
    h i (h (i - 1) x) - h i (h (i + 1) x)) - ((μ + ν : ℝ) : ℂ) • (a i : ℂ) • h i x
  have he (i : ZMod N) :
      (∑ j, h j) ((a i : ℂ) • h i x) - ((μ + ν : ℝ) : ℂ) • (a i : ℂ) • h i x =
        r i + f i + g i := by
    rw [map_smul, p.local_action hN i hx]
    unfold r f g
    module
  dsimp only [wave]
  rw [map_sum, smul_sum, ← sum_sub_distrib, sum_congr rfl (fun i _ ↦ he i),
    sum_add_distrib, sum_add_distrib, ← sum_comp_addRight f 1, ← sum_comp_addRight g (-1),
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have ha : (a (i - 1) : ℂ) = 2 * (1 - (ν : ℂ)) * (a i : ℂ) - (a (i + 1) : ℂ) := by
    exact_mod_cast eq_sub_of_add_eq (m.equation i)
  simp only [r, f, g, edgeError, add_sub_cancel_right, ← sub_eq_add_neg, sub_add_cancel,
    map_add, map_smul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, ha]
  module

theorem ApproximateMode.wave_residual [FiniteDimensional ℂ E] (p : ApproximateMode h x ρ)
    (hN : 3 ≤ N) (hx : (∑ i, h i) x = (μ : ℂ) • x) (m : CycleMode a ν) :
    let v := wave a (fun i ↦ h i x)
    ‖(∑ i, h i) v - ((μ + ν : ℝ) : ℂ) • v‖ ^ 2 ≤ 520 * ρ ^ 2 * ν * ∑ i, a i ^ 2 := by
  change ‖_ - _‖ ^ 2 ≤ _
  rw [Chain.wave_action p.toIsChain hN hx m]
  have hp := p.current_bound (fun i ↦ i + 1) (fun _ ↦ .inr rfl) (fun i ↦ a (i + 1) - a i)
  have hm := p.current_bound (fun i ↦ i - 1) (fun _ ↦ .inl rfl) (fun i ↦ a (i - 1) - a i)
  have hs (u v : E) : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    linarith only [sq_nonneg (‖u‖ - ‖v‖)]
  refine (hs _ _).trans ?_
  linarith only [hp, hm, congrArg (fun t ↦ ρ ^ 2 * t) m.difference_sq]

/-- A nearby energy for every real mode, including modes at the bottom of the band. -/
theorem Moments.mode_energy [FiniteDimensional ℂ E] (w : Moments h x 1 μ F)
    (p : ApproximateMode h x ρ) (hN : 3 ≤ N) (hρ : 0 < ρ) (hμ : 0 ≤ μ) (hμρ : μ ≤ ρ)
    (m : CycleMode a ν) (hν : 0 ≤ ν) (hν' : ν ≤ 2) :
    ∃ ξ : ℝ, Module.End.HasEigenvalue (∑ i, h i) (ξ : ℂ) ∧ |ξ - ν| < 25 * ρ := by
  rcases le_total ν (24 * ρ) with hn | hn
  · refine ⟨μ, Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_eigenspace_iff.mpr w.eigen, ?_⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    intro hx
    simpa [hx] using w.mean 0
  let v := wave a (fun i ↦ h i x)
  have hν0 : 0 < ν := by linarith
  have he : 16 * (4 * ρ ^ 2 + μ) ≤ ν := by
    have hr : ρ ≤ 1 / 8 := by linarith
    linarith only [mul_le_mul_of_nonneg_right hr hρ.le, hn, hμρ, hρ]
  have hb : 15 * ν * (∑ i, a i ^ 2) ≤ 16 * ‖v‖ ^ 2 := by
    have h := w.wave_mass p.toDilute hN hμ m ⟨hν0.le, hν'⟩
    unfold v
    linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_right he m.pos.le]
  have hv : 0 < ‖v‖ ^ 2 := by
    linarith only [hb, mul_pos hν0 m.pos]
  have hres : ‖(∑ i, h i) v - ((μ + ν : ℝ) : ℂ) • v‖ < 24 * ρ * ‖v‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    have herr := p.wave_residual hN w.eigen m
    dsimp only at herr
    unfold v at hb hv ⊢
    linarith only [herr, mul_le_mul_of_nonneg_left hb (sq_nonneg ρ),
      mul_pos (pow_pos hρ 2) hv]
  have hp := nonneg_iff_isPositive.mp (sum_nonneg (s := univ) fun i _ ↦ p.nonneg i)
  obtain ⟨ξ, hξ, hd⟩ := hp.isSymmetric.exists_eigenvalue_of_residual_lt hres
  obtain ⟨hl, hu⟩ := abs_lt.mp hd
  exact ⟨ξ, hξ, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end ProjectionGeometry.SpinWave
