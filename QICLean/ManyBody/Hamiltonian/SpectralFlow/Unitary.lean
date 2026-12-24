/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.ContinuousUnitaryEvolution
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Projection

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
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : P s = U s * P 0 * (U s)ᴴ :=
  MatrixEvolution.eq_mul_mul_star_of_hasDerivWithinAt
    (isHermitian_spectralFlowGenerator_path p δ hH hH') hU₀ hU
    (fun _ hr ↦ hasDerivWithinAt_of_isSpectralPatch hp hδ hH hH' hP hPc hr) hs

/-- **Symmetries of the path are symmetries of the flow.** A matrix that commutes with `H(s)` for
every `s` commutes with every solution of the flow equation. -/
theorem commute_spectralFlow (hp : 1 ≤ p) (hδ : 0 < δ)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    {U : ℝ → Matrix n n ℂ} (hU₀ : U 0 = 1)
    (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U
      (Complex.I • (spectralFlowGenerator p δ (H s) (H' s) * U s)) (Set.Icc 0 1) s)
    {M : Matrix n n ℂ} (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute M (H s))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : Commute M (U s) := by
  refine MatrixEvolution.commute_of_hasDerivWithinAt
    (isHermitian_spectralFlowGenerator_path p δ hH hH') hU₀ hU (fun r hr ↦ ?_) hs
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
  obtain ⟨U, hU₀, hUu, hU, -⟩ := MatrixEvolution.exists_unitary_solution_Icc zero_le_one
    (continuousOn_spectralFlowGenerator hp hδ hH hHc hH'c)
    (isHermitian_spectralFlowGenerator_path p δ hH hH')
  exact ⟨U, hU₀, hUu, hU, fun s hs ↦
    eq_mul_mul_conjTranspose_of_spectralFlow hp hδ hH hH' hP hPc hU₀ hU hs⟩

end ManyBody
