/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.FilterFunction.FlowKernel
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution

/-!
# The generator of the spectral flow

For a Hermitian matrix `H` and a matrix `K`, the generator of the spectral flow is
`D(H, K) = ∫ W(t) e^{itH} K e^{-itH} dt`, with the odd kernel `W` of
`SpectralFilter.spectralFlowKernel`; along a differentiable path `H(s)` it is used with
`K = H'(s)`. The average `F(H, K) = ∫ w(t) e^{itH} K e^{-itH} dt` against the even kernel removes
the matrix elements of `K` between energies at distance at least `δ`. A spectral patch of `H` with
separation `δ` is an orthogonal projection commuting with `H` whose energies are at distance at
least `δ` from the other energies of `H`. The energies of the patch need not be the lowest, and the
patch may contain several of them. Nothing here involves sites.

## Main definitions

* `ManyBody.spectralFlowGenerator` — the generator `D(H, K)`.
* `ManyBody.spectralCutoffAverage` — the average `F(H, K)`.
* `ManyBody.IsSpectralPatch` — a spectral projection of `H` separated from the rest by `δ`.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Assumption `Assump:Hbd`,
  Proposition `prop:main` and eq. `eq:D_S`.
* Michalakis and Zwolak, arXiv:1109.1588, eq. `F:operator`.
-/

@[expose] public section

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The generator of the spectral flow**, `D(H, K) = ∫ W(t) e^{itH} K e^{-itH} dt`.
Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, eq. `eq:D_S`, with `K = H'(s)`. -/
noncomputable def spectralFlowGenerator (p : ℕ) (δ : ℝ) (H K : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t : ℝ, spectralFlowKernel p δ t • heisenbergEvolution H t K

/-- **The spectral cutoff of an operator**, `F(H, K) = ∫ w(t) e^{itH} K e^{-itH} dt`. Michalakis and
Zwolak, arXiv:1109.1588, eq. `F:operator`. -/
noncomputable def spectralCutoffAverage (p : ℕ) (δ : ℝ) (H K : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t : ℝ, spectralKernel p δ t • heisenbergEvolution H t K

/-- **A spectral patch with separation `δ`.** The orthogonal projection `P` commutes with `H`, and
an energy of `H` on the range of `P` is at distance at least `δ` from every energy of `H` on the
kernel of `P`. This is the pair `Σ₁(s)`, `Σ₂(s)` of Bachmann, Michalakis, Nachtergaele and Sims,
arXiv:1102.0842, Assumption `Assump:Hbd`, at one value of `s`; the intervals `I(s)` of that
assumption are needed only for the dependence on `s`. -/
structure IsSpectralPatch (H P : Matrix n n ℂ) (δ : ℝ) : Prop where
  /-- `P` is an orthogonal projection. -/
  isStarProjection : IsStarProjection P
  /-- `P` commutes with `H`. -/
  commute : Commute H P
  /-- The energies on the two sides of `P` are separated by `δ`. -/
  separated : ∀ (a b : ℝ) (v w : n → ℂ), v ≠ 0 → w ≠ 0 → H *ᵥ v = (a : ℂ) • v → P *ᵥ v = v →
    H *ᵥ w = (b : ℂ) • w → P *ᵥ w = 0 → δ ≤ |a - b|

end ManyBody
