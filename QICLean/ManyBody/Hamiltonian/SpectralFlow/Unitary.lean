/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Projection
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator
import Mathlib.Analysis.SpecialFunctions.Bernstein
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# The spectral flow

Along a continuously differentiable path `H(s)`, `0 ≤ s ≤ 1`, of Hermitian matrices with a
continuous family of spectral patches `P(s)` of separation `δ`, the propagator of the generator
`D(H(s), H'(s))`, that is the solution of `U' = i D(H, H') U` with `U(0) = 1`, is unitary and
carries the patch along: `P(s) = U(s) P(0) U(s)ᴴ`. A matrix commuting with the whole path commutes
with the flow.

## Main results

* `ManyBody.exists_spectralFlow` — existence of the flow.
* `ManyBody.eq_mul_mul_conjTranspose_of_spectralFlow` — any solution of the flow equation carries
  the patch along.
* `ManyBody.commute_spectralFlow` — symmetries of the path are symmetries of the flow.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Proposition `prop:main` and
  Corollary `cor:DW`.
-/

@[expose] public section

open Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} {δ : ℝ} {H H' P : ℝ → Matrix n n ℂ}

/-- The generator `D(H(s), H'(s))` is Hermitian along the path. -/
theorem isHermitian_spectralFlowGenerator_path (p : ℕ) (δ : ℝ)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, (spectralFlowGenerator p δ (H s) (H' s)).IsHermitian := by
  intro s hs
  have h : HasDerivWithinAt H (star (H' s)) (Set.Icc 0 1) s :=
    (hH' s hs).star.congr_of_mem (fun r hr ↦ (hH r hr).eq.symm) hs
  exact isHermitian_spectralFlowGenerator p δ (hH s hs)
    ((uniqueDiffOn_Icc one_pos s hs).eq_deriv _ h (hH' s hs))

/-- **A solution of the flow equation carries the spectral patch along.** -/
theorem eq_mul_mul_conjTranspose_of_spectralFlow (hp : 1 ≤ p) (hδ : 0 < δ)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hP : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralPatch (H s) (P s) δ)
    (hPc : ContinuousOn P (Set.Icc 0 1)) {U : ℝ → Matrix n n ℂ} (hU₀ : U 0 = 1)
    (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U
      (Complex.I • (spectralFlowGenerator p δ (H s) (H' s) * U s)) (Set.Icc 0 1) s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : P s = U s * P 0 * (U s)ᴴ := by
  have hG := isHermitian_spectralFlowGenerator_path p δ hH hH'
  have hP' := fun r hr ↦ hasDerivWithinAt_of_isSpectralPatch hp hδ hH hH' hP hPc (s := r) hr
  generalize hD : (fun r ↦ spectralFlowGenerator p δ (H r) (H' r)) = D
  replace hD (r : ℝ) : spectralFlowGenerator p δ (H r) (H' r) = D r := congrFun hD r
  simp only [hD] at hG hP' hU
  have hzero (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun r ↦ (U r)ᴴ * P r * U r) 0 (Set.Icc 0 1) r := by
    refine (MatrixEvolution.hasDerivWithinAt_conjTranspose_mul_mul (hG r hr) (hU r hr)
      (hP' r hr) (hU r hr)).congr_deriv ?_
    rw [← smul_add, sub_add_sub_cancel, sub_self, smul_zero, mul_zero, zero_mul]
  have h := norm_sub_le_integral_of_hasDerivWithinAt_Icc (φ := fun _ ↦ 0) (f' := fun _ ↦ 0)
    hzero continuous_const (fun _ _ ↦ norm_zero.le) hs
  rw [intervalIntegral.integral_zero, norm_le_zero_iff, sub_eq_zero] at h
  simp only [hU₀, conjTranspose_one, one_mul, mul_one] at h
  have hu := mem_unitaryGroup_iff.1
    (MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU₀ hU hs)
  rw [star_eq_conjTranspose] at hu
  calc P s = (U s * (U s)ᴴ) * P s * (U s * (U s)ᴴ) := by rw [hu, one_mul, mul_one]
    _ = U s * ((U s)ᴴ * P s * U s) * (U s)ᴴ := by simp only [mul_assoc]
    _ = U s * P 0 * (U s)ᴴ := by rw [h]

/-- **Symmetries of the path are symmetries of the flow.** A matrix that commutes with `H(s)` for
every `s` commutes with every solution of the flow equation. -/
theorem commute_spectralFlow (hp : 1 ≤ p) (hδ : 0 < δ)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hH'c : ContinuousOn H' (Set.Icc 0 1))
    {U : ℝ → Matrix n n ℂ} (hU₀ : U 0 = 1)
    (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U
      (Complex.I • (spectralFlowGenerator p δ (H s) (H' s) * U s)) (Set.Icc 0 1) s)
    {M : Matrix n n ℂ} (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute M (H s))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : Commute M (U s) := by
  refine MatrixEvolution.commute_of_hasDerivWithinAt_Icc
    (continuousOn_spectralFlowGenerator hp hδ hH (fun r hr ↦ (hH' r hr).continuousWithinAt) hH'c)
    hU₀ hU (fun r hr ↦ ?_) hs
  refine commute_spectralFlowGenerator hp hδ (hH r hr) (hM r hr) ?_
  -- The commutator of `M` with the path is zero, and so is its derivative.
  have h1 : HasDerivWithinAt (fun r ↦ M * H r - H r * M) (M * H' r - H' r * M) (Set.Icc 0 1) r :=
    ((hH' r hr).const_mul M).sub ((hH' r hr).mul_const M)
  have h2 : HasDerivWithinAt (fun r ↦ M * H r - H r * M) 0 (Set.Icc 0 1) r :=
    (hasDerivWithinAt_const r _ 0).congr_of_mem (fun q hq ↦ sub_eq_zero.2 (hM q hq).eq) hr
  exact sub_eq_zero.1 ((uniqueDiffOn_Icc one_pos r hr).eq_deriv _ h1 h2)

/-- **The spectral flow.** Along a continuously differentiable path of Hermitian matrices with a
continuous family of spectral patches, the propagator of `D(H, H')` is unitary and carries the patch
along. Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Proposition `prop:main` and
Corollary `cor:DW`. -/
theorem exists_spectralFlow (hp : 1 ≤ p) (hδ : 0 < δ)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hH'c : ContinuousOn H' (Set.Icc 0 1))
    (hP : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralPatch (H s) (P s) δ)
    (hPc : ContinuousOn P (Set.Icc 0 1)) :
    ∃ U : ℝ → Matrix n n ℂ, U 0 = 1 ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, U s ∈ unitaryGroup n ℂ) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U
        (Complex.I • (spectralFlowGenerator p δ (H s) (H' s) * U s)) (Set.Icc 0 1) s) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, P s = U s * P 0 * (U s)ᴴ := by
  have hHc : ContinuousOn H (Set.Icc 0 1) := fun s hs ↦ (hH' s hs).continuousWithinAt
  obtain ⟨U, hU₀, hU, hUu⟩ := MatrixEvolution.exists_unitary_solution_Icc zero_le_one
    (continuousOn_spectralFlowGenerator hp hδ hH hHc hH'c)
    (isHermitian_spectralFlowGenerator_path p δ hH hH')
  exact ⟨U, hU₀, hUu, hU, fun s hs ↦
    eq_mul_mul_conjTranspose_of_spectralFlow hp hδ hH hH' hP hPc hU₀ hU hs⟩

end ManyBody
