/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.TimeWindow
public import QICLean.ManyBody.Hamiltonian.ComplexBlocks
import QICLean.Spectral.Projection.ProjectionBounds

/-!
# A finite time filter for a whole ground space

A flat band supplies a common column energy. In the block leaving it the
multiplier therefore acts on rows only. The norm bound follows by a single
diagonal multiplication and costs no ground rank or dimension factor.
-/

@[expose] public section

open Matrix ManyBody Real Telegraph
open scoped Matrix.Norms.L2Operator

namespace Telegraph.Window

variable {T γ v C : ℝ} {n : Type*} [Fintype n] [DecidableEq n]
  {H A B P W : Matrix n n ℂ} {μ : Window T}
local notation "M" => Matrix n n ℂ

/-- A positive rule controlling both time growth and transitions out of `P`.
The leakage estimate charges only the original off-diagonal block. -/
structure IsGroundFilter (μ : Window T) (H P : M) (γ v : ℝ) : Prop where
  /-- Control of the time integral. -/
  growth : μ.HasGrowth γ v
  /-- Exponential suppression of the block leaving the ground space. -/
  leakage : ∀ A : M, ‖(1 - P) * μ.evolve H A * P‖ ≤ ‖(1 - P) * A * P‖ / cosh (T * γ)

/-- The opposite block has the same bound by taking adjoints. -/
theorem IsGroundFilter.leakage_in (hf : μ.IsGroundFilter H P γ v)
    (hH : H.IsHermitian) (hP : IsStarProjection P) (A : M) :
    ‖P * μ.evolve H A * (1 - P)‖ ≤ ‖P * A * (1 - P)‖ / cosh (T * γ) := by
  have hp : Pᴴ = P := hP.isSelfAdjoint
  have hq : (1 - P)ᴴ = 1 - P := hP.one_sub.isSelfAdjoint
  rw [← l2_opNorm_conjTranspose (P * μ.evolve H A * (1 - P)),
    ← l2_opNorm_conjTranspose (P * A * (1 - P))]
  simp only [conjTranspose_mul, hq, hp, ← μ.evolve_conjTranspose hH, ← Matrix.mul_assoc]
  exact hf.leakage Aᴴ

/-- The ground block is unchanged for every probability rule. -/
theorem compression (μ : Window T) (hP : IsLowEnergyPatch H P 0 γ)
    (hH : H.IsHermitian) (A : M) : P * μ.evolve H A * P = P * A * P := by
  have hc t : P * heisenbergEvolution H t A * P = P * A * P := by
    rw [show heisenbergEvolution H t A = complexTime H A t from (complexTime_real _ _ _).symm]
    exact hP.complexTime_compression hH A t
  simp only [evolve, avg, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, hc, ← Finset.sum_smul, total, one_smul]

theorem IsGroundFilter.norm_evolve_mul_sub_le (hf : μ.IsGroundFilter H P γ v)
    (hP : IsLowEnergyPatch H P 0 γ) (hH : H.IsHermitian) (A : M) :
    ‖μ.evolve H A * P - P * A * P‖ ≤ ‖(1 - P) * A * P‖ / cosh (T * γ) := by
  simpa only [sub_mul, one_mul, μ.compression hP hH] using hf.leakage A

private theorem block_bound {a b : n → ℝ} {E : ℝ}
    (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    (hPd : P = W * diagonal (fun j ↦ (b j : ℂ)) * Wᴴ) (hb : ∀ i, b i = 0 ∨ b i = 1)
    (he : ∀ i, H *ᵥ W.col i = (a i : ℂ) • W.col i)
    (hE : ∀ i, b i = 1 → a i = E)
    (hC : 0 ≤ C) (hm : ∀ i, b i = 0 → ‖μ.laplace (↑(a i - E) * Complex.I)‖ ≤ C)
    (A : M) : ‖(1 - P) * μ.evolve H A * P‖ ≤ C * ‖(1 - P) * A * P‖ := by
  let d i := if b i = 0 then μ.laplace (↑(a i - E) * Complex.I) else 0
  have hd : ‖diagonal d‖ ≤ C := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hC]
    intro i
    unfold d
    split
    next hi => exact hm i hi
    rw [norm_zero]
    exact hC
  let D := diagonal (fun j ↦ (b j : ℂ))
  have hr : P * W = W * D := by rw [hPd, mul_assoc, hW, mul_one]
  have hl : Wᴴ * (1 - P) = diagonal (fun j ↦ 1 - (b j : ℂ)) * Wᴴ := by
    rw [mul_sub, mul_one, hPd, ← mul_assoc Wᴴ, ← mul_assoc Wᴴ, hW, one_mul,
      ← diagonal_sub (d₁ := fun _ ↦ 1), diagonal_one, sub_mul, one_mul]
  let block (B : M) := Wᴴ * ((1 - P) * B * P) * W
  have hb' (B : M) (i j : n) : block B i j = (1 - (b i : ℂ)) * (Wᴴ * B * W) i j * b j := by
    unfold block
    rw [← mul_assoc Wᴴ, ← mul_assoc Wᴴ, hl, mul_assoc _ P W, hr]
    simp only [D, ← Matrix.mul_assoc, mul_diagonal]
    rw [mul_assoc (diagonal _) _ B, mul_assoc (diagonal _) _ W, diagonal_mul]
  have hmul : block (μ.evolve H A) = diagonal d * block A := by
    ext i j
    rw [diagonal_mul, hb', hb', μ.evolve_apply hW hW' he]
    rcases hb i with hi|hi <;> rcases hb j with hj|hj <;> simp [hi, hj, d]
    simp [hE j hj]
  rw [← l2_opNorm_unitaryCompression_eq hW hW', ← l2_opNorm_unitaryCompression_eq hW hW'
    ((1 - P) * A * P)]
  change ‖block (μ.evolve H A)‖ ≤ C * ‖block A‖
  rw [hmul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

end Telegraph.Window

namespace ManyBody.IsLowEnergyPatch

variable {T γ v C : ℝ} {n : Type*} [Fintype n] [DecidableEq n]
  {H A B P W : Matrix n n ℂ} {μ : Window T}
local notation "M" => Matrix n n ℂ

/-- Test only one frequency per row, even for an arbitrarily degenerate
ground space. The same finite test works for every time rule and every
observable. -/
theorem exists_groundFrequencies (hP : IsLowEnergyPatch H P 0 γ) (hH : H.IsHermitian) :
    ∃ ω : n → ℝ, ∀ {T C : ℝ} (μ : Window T), 0 ≤ C →
      (∀ i, γ ≤ |ω i| → ‖μ.laplace (ω i * Complex.I)‖ ≤ C) →
      ∀ A : M, ‖(1 - P) * μ.evolve H A * P‖ ≤ C * ‖(1 - P) * A * P‖ := by
  obtain ⟨W, a, b, hW, hW', hPd, hb, he, hg, hw⟩ := hP.exists_diagonalization hH
  obtain ⟨E, hE⟩ : ∃ E, ∀ i, b i = 1 → a i = E := by
    by_cases hx : ∃ j, b j = 1
    · obtain ⟨j, hj⟩ := hx
      exact ⟨a j, fun i hi ↦ by linarith [hw j i hj hi, hw i j hi hj]⟩
    exact ⟨0, fun i hi ↦ (hx ⟨i, hi⟩).elim⟩
  by_cases hx : ∃ j, b j = 1
  · obtain ⟨j, hj⟩ := hx
    refine ⟨fun i ↦ a i - E, fun _ hC hm ↦
      Window.block_bound hW hW' hPd hb he hE hC fun i hi ↦ hm i ?_⟩
    exact le_trans (by linarith [hg j i hj hi, hE j hj]) (le_abs_self _)
  have hz : P = 0 := by
    have hb' i := (hb i).resolve_right (fun hi ↦ hx ⟨i, hi⟩)
    simp [hPd, hb']
  exact ⟨a, fun _ _ _ A ↦ by simp [hz]⟩

/-- **Finite filter for a degenerate ground space.** A single rule works for
all observables. The number of samples is linear in the Hilbert dimension. -/
theorem exists_groundFilter (hP : IsLowEnergyPatch H P 0 γ) (hH : H.IsHermitian)
    (hγ : 0 ≤ γ) (hT : 0 ≤ T) (v : ℝ) :
    ∃ μ : Window T, μ.size ≤ 2 * Fintype.card n + 5 ∧ μ.IsGroundFilter H P γ v := by
  obtain ⟨ω, hω⟩ := hP.exists_groundFrequencies hH
  obtain ⟨μ, hs, hv, hm⟩ := exists_window_le hγ hT v ω
  refine ⟨μ, hs, hv, fun A ↦ ?_⟩
  exact (hω μ (one_div_nonneg.mpr (cosh_pos _).le) hm A).trans_eq (by ring)

end ManyBody.IsLowEnergyPatch
