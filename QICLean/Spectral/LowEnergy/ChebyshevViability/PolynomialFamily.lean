/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import QICLean.Analysis.Subspace.ViableSubspaceTensor
import QICLean.Spectral.Filter.ChebyshevSpectralProjector
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv

/-!
# Chebyshev improvement of viable subspaces from a common polynomial family

The Chebyshev filter of a Hermitian matrix enlarges a viable subspace of its low
spectral space. A common finite matrix family gives the tensor decomposition of
every polynomial of bounded degree, hence of the filter, and any upper bound on
its cardinality controls the dimension increase.

This is a supporting composition for ALVV, arXiv:1602.08828v2,
Theorem `thm:Cheby-AGSP`, lines 789–853, Lemma `l:er`, lines 597–622, and
Proposition 5.7, lines 1311–1333. The polynomial decomposition is supplied
explicitly; no physical representation or algorithmic bound is asserted.

**Corrected (false-source, closed spectral conditions and the sign of the filter):** The
theorem of this module uses the closed low/high spectral conditions and
`δ < 1` from the error-reduction estimate. It does not assert positivity of the
unsquared Chebyshev filter. These points are documented in
`docs/paper-gaps/alvv16_spectral_projector_boundary.tex` and
`docs/paper-gaps/alvv16_chebyshev_filter_positivity.tex`, published at
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf and
https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf.
-/

@[expose] public section

namespace Matrix

open scoped BigOperators TensorProduct InnerProductSpace

/-- Polynomial evaluation commutes with conjugating a matrix through continuous Euclidean
coordinates. -/
theorem aeval_conjEuclideanCLM {σ V : Type*} [Fintype σ] [DecidableEq σ]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (e : EuclideanSpace ℂ σ ≃L[ℂ] V)
    (H : Matrix σ σ ℂ) (Q : Polynomial ℂ) :
    Polynomial.aeval
        (e.conjContinuousAlgEquiv (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) H)) Q =
      e.conjContinuousAlgEquiv
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval H Q)) := by
  let f := e.conjContinuousAlgEquiv.toAlgHom.comp
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ)).toAlgEquiv.toAlgHom
  exact Polynomial.aeval_algHom_apply f H Q

/-- A numerical upper bound on the size of a common matrix family gives
an upper bound on the dimension of the enlarged viable space. Supporting
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333, and
Lemma `l:er`, lines 606–622. The decomposition is assumed for every polynomial
of degree at most `k`. -/
theorem chebyshev_viability_of_conjugated_polynomial_family_of_card_le
    {σ m e : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype m] [DecidableEq m]
    [Fintype e] [DecidableEq e] {N k : ℕ}
    (H : Matrix σ σ ℂ) (W : Fin N → Matrix m m ℂ)
    (Tm : EuclideanSpace ℂ σ ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ k →
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval H Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ r, TensorProduct.mapL
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)))
    (C : ℕ) (hN : N ≤ C) :
    let Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
        (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
      Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) H ∘L
        Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let A : Fin N → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m := fun r ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r)
    let grow : Submodule ℂ (EuclideanSpace ℂ m) → Submodule ℂ (EuclideanSpace ℂ m) :=
      fun S ↦ ⨆ r : Fin N, S.map (A r : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m)
    ∀ hHm : (Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →ₗ[ℂ]
        (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)).IsSymmetric,
      ∀ (d : ℕ) (hn : Module.finrank ℂ
          (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) = d),
        ∀ η₀ η₁ u : ℝ, η₀ < η₁ → η₁ ≤ u →
          (∀ j, hHm.eigenvalues hn j ≤ u) →
          (∀ j, hHm.eigenvalues hn j ≤ η₀ ∨ η₁ ≤ hHm.eigenvalues hn j) →
          let G : Submodule ℂ (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
            Submodule.span ℂ (hHm.eigenvectorBasis hn ''
              {j | hHm.eigenvalues hn j ≤ η₀})
          let Δ : ℝ := (2 * Real.exp
            (-2 * (k : ℝ) * Real.sqrt ((η₁ - η₀) / (u - η₀)))) ^ (2 : ℕ)
          ∀ (S : Submodule ℂ (EuclideanSpace ℂ m)) (δ : ℝ),
            Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ m)
              (F := EuclideanSpace ℂ e) δ S G → δ < 1 →
            Module.finrank ℂ (grow S) ≤ C * Module.finrank ℂ S ∧
              Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ m)
                (F := EuclideanSpace ℂ e) (Δ / (1 - δ) ^ (2 : ℕ)) (grow S) G := by
  intro Hm A grow hHm d hn η₀ η₁ u hsep hupperEndpoint hupper hgap G Δ S δ hS hδ
  obtain ⟨p, hdegree, -, hprojector⟩ :=
    Submodule.exists_isSpectralProjector_chebyshev Hm hHm hn k hsep hupperEndpoint hupper
  obtain ⟨hKT, hKTo, hlow, hhigh⟩ := hprojector.contract hgap
  obtain ⟨M, hdec⟩ := hdecomp (p.map (algebraMap ℝ ℂ))
    (Polynomial.natDegree_map_le.trans hdegree.le)
  obtain ⟨hdim, hviable⟩ := hS.map_of_tensor_decomposition A
    (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r))
    ((aeval_conjEuclideanCLM Tm.toContinuousLinearEquiv H _).trans hdec) hδ (sq_nonneg _)
    hKT hKTo hlow hhigh
  rw [Fintype.card_fin] at hdim
  exact ⟨hdim.trans (Nat.mul_le_mul_right _ hN), hviable⟩

end Matrix
