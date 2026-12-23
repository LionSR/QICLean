/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Filter.ChebyshevSpectralProjector
public import QICLean.Spectral.Perturbation.ClusterNormPerturbation
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
public import QICLean.Spectral.LowEnergy.Coordinates
public import QICLean.Analysis.TensorProduct.OperatorPower
public import QICLean.Analysis.TensorProduct.MatrixTensorCoordinates
public import QICLean.Analysis.Subspace.ViableSubspaceErrorReduction

/-!
# Chebyshev improvement of viable subspaces from a common polynomial family

A uniform polynomial reduction gives an enlargement of a viable subspace by
applying the actual Chebyshev filter. A common finite matrix family supplies
such a reduction through its conjugated tensor decomposition. Its cardinality,
or any prescribed numerical upper bound on it, controls the dimension increase.

These are supporting compositions for ALVV, arXiv:1602.08828v2,
Theorem `thm:Cheby-AGSP`, lines 789–853, Lemma `l:er`, lines 597–622, and
Proposition 5.7, lines 1311–1333. The polynomial decomposition is supplied
explicitly; no physical representation or algorithmic bound is asserted.

**Corrected (false-source, closed spectral conditions and the sign of the filter):** The three
consequences in this module use the closed low/high spectral conditions and
`δ < 1` from the error-reduction estimate. They do not assert positivity of the
unsquared Chebyshev filter. These points are documented in
`docs/paper-gaps/alvv16_spectral_projector_boundary.tex` and
`docs/paper-gaps/alvv16_chebyshev_filter_positivity.tex`, published at
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf and
https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace

namespace Submodule

/-- Compose a uniform polynomial viability reduction with the actual Chebyshev
filter. The enlargement operation and polynomial-filter reduction are supplied
before the spectral endpoints and before the subspace to be improved.
Supporting composition for ALVV, arXiv:1602.08828v2, Theorem `thm:Cheby-AGSP`
and Lemma `l:er`; this is not a separate physical representation assertion. -/
theorem chebyshev_viability_of_polynomial_reduction
    {HM HE : Type*}
    [NormedAddCommGroup HM] [InnerProductSpace ℂ HM] [FiniteDimensional ℂ HM]
    [NormedAddCommGroup HE] [InnerProductSpace ℂ HE] [FiniteDimensional ℂ HE]
    {n k R : ℕ}
    (Hm : (HM ⊗[ℂ] HE) →L[ℂ] (HM ⊗[ℂ] HE))
    (hHm : (Hm : (HM ⊗[ℂ] HE) →ₗ[ℂ] (HM ⊗[ℂ] HE)).IsSymmetric)
    (hn : Module.finrank ℂ (HM ⊗[ℂ] HE) = n)
    (grow : Submodule ℂ HM → Submodule ℂ HM)
    (filter : Polynomial ℂ → (HM ⊗[ℂ] HE) →L[ℂ] (HM ⊗[ℂ] HE))
    (hfilter : ∀ Q, filter Q = Polynomial.aeval Hm Q)
    (hreduce : ∀ Q : Polynomial ℂ, Q.natDegree ≤ k →
      ∀ (S : Submodule ℂ HM) (G : Submodule ℂ (HM ⊗[ℂ] HE)) (δ Δ : ℝ),
        IsViable (𝕜 := ℂ) (E := HM) (F := HE) δ S G → δ < 1 → 0 ≤ Δ →
        (∀ v ∈ G, filter Q v ∈ G) → (∀ v ∈ Gᗮ, filter Q v ∈ Gᗮ) →
        (∀ v ∈ G, ‖v‖ ≤ ‖filter Q v‖) →
        (∀ v ∈ Gᗮ, ‖filter Q v‖ ^ (2 : ℕ) ≤ Δ * ‖v‖ ^ (2 : ℕ)) →
        Module.finrank ℂ (grow S) ≤ R * Module.finrank ℂ S ∧
          IsViable (𝕜 := ℂ) (E := HM) (F := HE)
            (Δ / (1 - δ) ^ (2 : ℕ)) (grow S) G)
    {η₀ η₁ u : ℝ} (hsep : η₀ < η₁) (hupperEndpoint : η₁ ≤ u)
    (hupper : ∀ j, hHm.eigenvalues hn j ≤ u)
    (hgap : ∀ j, hHm.eigenvalues hn j ≤ η₀ ∨ η₁ ≤ hHm.eigenvalues hn j) :
    let G : Submodule ℂ (HM ⊗[ℂ] HE) := Submodule.span ℂ
      (hHm.eigenvectorBasis hn '' {j | hHm.eigenvalues hn j ≤ η₀})
    let Δ : ℝ := (2 * Real.exp
      (-2 * (k : ℝ) * Real.sqrt ((η₁ - η₀) / (u - η₀)))) ^ (2 : ℕ)
    ∀ (S : Submodule ℂ HM) (δ : ℝ),
      IsViable (𝕜 := ℂ) (E := HM) (F := HE) δ S G → δ < 1 →
      Module.finrank ℂ (grow S) ≤ R * Module.finrank ℂ S ∧
        IsViable (𝕜 := ℂ) (E := HM) (F := HE)
          (Δ / (1 - δ) ^ (2 : ℕ)) (grow S) G := by
  intro G Δ
  obtain ⟨p, hdegree, _hpoint, hprojector⟩ :=
    exists_isSpectralProjector_chebyshev Hm hHm hn k hsep hupperEndpoint hupper
  let Q : Polynomial ℂ := p.map (algebraMap ℝ ℂ)
  have hQdegree : Q.natDegree ≤ k := Polynomial.natDegree_map_le.trans hdegree.le
  have hprojector' : IsSpectralProjector (filter Q) Hm (hHm.eigenvectorBasis hn)
      (hHm.eigenvalues hn) (fun j ↦ p.eval (hHm.eigenvalues hn j)) η₀ η₁ Δ := by
    rw [hfilter Q]
    exact hprojector
  obtain ⟨hKT, hKTo, hlow, hhigh⟩ := hprojector'.contract hgap
  intro S δ hS hδ
  exact hreduce Q hQdegree S G δ Δ hS hδ (sq_nonneg _) hKT hKTo hlow hhigh

end Submodule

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

/-- A common matrix family with a supplied uniform conjugated polynomial
expansion improves viability for the actual Chebyshev filter. This is an
abstract finite-matrix composition for ALVV, arXiv:1602.08828v2,
Theorem `thm:Cheby-AGSP`, lines 789–853, and Lemma `l:er`, lines 606–622.
The polynomial expansion is an explicit input, not a physical assumption
derived from arbitrary trace data. -/
theorem chebyshev_viability_of_conjugated_polynomial_family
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
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r))) :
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
            Module.finrank ℂ (grow S) ≤ N * Module.finrank ℂ S ∧
              Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ m)
                (F := EuclideanSpace ℂ e) (Δ / (1 - δ) ^ (2 : ℕ)) (grow S) G := by
  intro Hm A grow hHm d hn η₀ η₁ u hsep hupperEndpoint hupper hgap G Δ
  let C := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ)
  let filter : Polynomial ℂ →
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
        (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) := fun Q ↦
    Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      C (Polynomial.aeval H Q) ∘L
      Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfilter (Q : Polynomial ℂ) : filter Q = Polynomial.aeval Hm Q := by
    symm
    exact aeval_conjEuclideanCLM Tm.toContinuousLinearEquiv H Q
  exact Submodule.chebyshev_viability_of_polynomial_reduction
    (HM := EuclideanSpace ℂ m) (HE := EuclideanSpace ℂ e)
    (n := d) (k := k) (R := N) Hm hHm hn grow filter hfilter (by
      intro Q hQ
      obtain ⟨M, hdec⟩ := hdecomp Q hQ
      let Rop : Fin N → EuclideanSpace ℂ e →L[ℂ] EuclideanSpace ℂ e := fun r ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)
      have hdec' : filter Q = ∑ r, TensorProduct.mapL (A r) (Rop r) := hdec
      intro S T δ Δ hS hδ hΔ hKT hKTo hlow hhigh
      obtain ⟨hdim, hviable⟩ :=
        Submodule.IsViable.map_of_tensor_decomposition
          (𝕜 := ℂ) (M := EuclideanSpace ℂ m) (R := EuclideanSpace ℂ e) (ι := Fin N)
          (δ := δ) (Δ := Δ) (S := S) (T := T) (K := filter Q)
          hS A Rop hdec' hδ hΔ hKT hKTo hlow hhigh
      exact ⟨by simpa only [Fintype.card_fin] using hdim, hviable⟩)
      hsep hupperEndpoint hupper hgap

open scoped BigOperators TensorProduct InnerProductSpace

/-- A numerical upper bound on the size of a common matrix family gives
an upper bound on the dimension of the enlarged viable space. Supporting
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333, and
Lemma `l:er`, lines 606–622. The polynomial decomposition, spectral hypotheses
and Chebyshev estimate are those of the preceding abstract theorem. -/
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
  obtain ⟨hdim, hviable⟩ :=
    chebyshev_viability_of_conjugated_polynomial_family H W Tm hdecomp
      hHm d hn η₀ η₁ u hsep hupperEndpoint hupper hgap S δ hS hδ
  exact ⟨hdim.trans (Nat.mul_le_mul_right (Module.finrank ℂ S) hN), hviable⟩

end Matrix
