/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import QICLean.Spectral.LowEnergy.Basis.OffDiagonal

/-!
# The spectral spread in dimension two

* `twoDimensionalSpectralSpread`: the difference of the two eigenvalues of a self-adjoint
  operator on a two-dimensional complex inner product space, the quantity `δλ` of Hastings,
  arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1680–1687.
* `twoDimensionalSpectralSpread_eq_two_mul_of_sq`: its value for an operator whose square is
  scalar.

Moved from TNLean (`e113e005`): `TNLean/Lattice/LowEnergyBasisTwoDimensional.lean`.
Changes: namespace `LowEnergyBasis`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LowEnergyBasis

attribute [local instance] completeSpace_of_finiteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The difference of the two eigenvalues of a self-adjoint operator on a two-dimensional
space. Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1680–1687. -/
noncomputable def twoDimensionalSpectralSpread (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hn : Module.finrank ℂ E = 2) : ℝ :=
  |hA.isSymmetric.eigenvalues hn 0 - hA.isSymmetric.eigenvalues hn 1|

/-- A two-dimensional Hermitian compression with zero spectral spread is scalar.
This is the degenerate case of Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`,
lines 1678–1694. -/
theorem eq_smul_one_of_twoDimensionalSpectralSpread_eq_zero (A : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hn : Module.finrank ℂ E = 2)
    (hzero : twoDimensionalSpectralSpread A hA hn = 0) :
    ∃ r : ℝ, A = (r : ℂ) • (1 : E →L[ℂ] E) := by
  let b := hA.isSymmetric.eigenvectorBasis hn
  let r := hA.isSymmetric.eigenvalues hn
  have hr : r 0 = r 1 := sub_eq_zero.mp (abs_eq_zero.mp hzero)
  have hAb (a : Fin 2) : A (b a) = (r 0 : ℂ) • b a := by
    calc A (b a) = (r a : ℂ) • b a := hA.isSymmetric.apply_eigenvectorBasis hn a
      _ = (r 0 : ℂ) • b a := by congr 1; fin_cases a <;> simp_all
  refine ⟨r 0, ?_⟩
  ext x
  calc A x = A (∑ a, ⟪b a, x⟫_ℂ • b a) := congrArg A (b.sum_repr' x).symm
    _ = (r 0 : ℂ) • ∑ a, ⟪b a, x⟫_ℂ • b a := by
      simp only [map_sum, map_smul, hAb, Finset.smul_sum, smul_smul, mul_comm]
    _ = ((r 0 : ℂ) • (1 : E →L[ℂ] E)) x := by rw [b.sum_repr']; rfl

/-- A self-adjoint operator whose square is a nonnegative multiple `r ^ 2` of the identity, and
which is not already a real scalar multiple of the identity when `r ≠ 0`, has spectral spread
`2 * r`. -/
theorem twoDimensionalSpectralSpread_eq_two_mul_of_sq
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hn : Module.finrank ℂ E = 2)
    {r : ℝ} (hr : 0 ≤ r) (hsq : A * A = ((r ^ 2 : ℝ) : ℂ) • 1)
    (hns : r ≠ 0 → ∀ c : ℝ, A ≠ (c : ℂ) • 1) :
    twoDimensionalSpectralSpread A hA hn = 2 * r := by
  let b := hA.isSymmetric.eigenvectorBasis hn
  let eVal := hA.isSymmetric.eigenvalues hn
  have he (i : Fin 2) : A (b i) = (eVal i : ℂ) • b i :=
    hA.isSymmetric.apply_eigenvectorBasis hn i
  have hval (i : Fin 2) : eVal i = r ∨ eVal i = -r := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    have hc := congrArg (fun M : E →L[ℂ] E ↦ M (b i)) hsq
    change A (A (b i)) = ((r ^ 2 : ℝ) : ℂ) • b i at hc
    rw [he i, map_smul, he i, smul_smul,
      ← pow_two] at hc
    exact_mod_cast (smul_left_injective ℂ (b.orthonormal.ne_zero i) hc)
  by_cases hz : r = 0
  · rcases hval 0 with h₀ | h₀ <;> rcases hval 1 with h₁ | h₁ <;>
      change |eVal 0 - eVal 1| = 2 * r <;> simp [h₀, h₁, hz]
  have hne : eVal 0 ≠ eVal 1 := by
    intro heq
    have hzero : twoDimensionalSpectralSpread A hA hn = 0 := by
      change |eVal 0 - eVal 1| = _
      simp [heq]
    obtain ⟨c, hc⟩ := eq_smul_one_of_twoDimensionalSpectralSpread_eq_zero A hA hn hzero
    exact hns hz c hc
  change |eVal 0 - eVal 1| = 2 * r
  rcases hval 0 with h₀ | h₀ <;> rcases hval 1 with h₁ | h₁
  · exact False.elim (hne (h₀.trans h₁.symm))
  · rw [h₀, h₁, abs_of_nonneg (by linarith : 0 ≤ r - -r)]
    ring
  · rw [h₀, h₁, abs_of_nonpos (by linarith : -r - r ≤ 0)]
    ring
  · exact False.elim (hne (h₀.trans h₁.symm))

end LowEnergyBasis
