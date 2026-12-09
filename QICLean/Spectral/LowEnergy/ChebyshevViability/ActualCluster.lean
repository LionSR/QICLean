/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Spectral.LowEnergy.ChebyshevViability.PolynomialFamily

/-!
# Chebyshev viability for an actual spectral cluster

The canonical spectral data transports the polynomial-family estimate to the original cluster.
-/

section

open scoped BigOperators TensorProduct InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
-- The isometric transport and spectral viability use nested tensor-space instances.
/-- An actual Hermitian matrix with equal source low spans gives Chebyshev
viability for their isometric image. Canonical symmetry, eigenvalue separation
and the canonical spectral upper bound are derived from the actual matrix data.
The polynomial family and its numerical cardinal bound remain explicit inputs.
Auxiliary to ALVV, arXiv:1602.08828v2, Theorem `thm:Cheby-AGSP`, lines 789–853,
Lemma `l:er`, lines 606–622, and Theorem `t:ais`, lines 1010–1024.

The closed spectral convention and `δ < 1` are those of the companion notes
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf
and https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf.
This is an auxiliary composition, not the physical DG existence theorem. -/
theorem chebyshev_viability_of_actual_cluster_polynomial_family
    {σ ι m e : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e]
    {N k : ℕ}
    (B : Matrix σ σ ℂ) (hB : B.IsHermitian)
    (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ σ)) (lam : ι → ℝ)
    (hv : ∀ i, B.toEuclideanLin (v i) = (lam i : ℂ) • v i)
    (W : Fin N → Matrix m m ℂ)
    (Tm : EuclideanSpace ℂ σ ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ k →
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval B Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ r, TensorProduct.mapL
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)))
    (C : ℕ) (hN : N ≤ C)
    (η₀ η₁ U : ℝ) (hsep : η₀ < η₁) (hupperEndpoint : η₁ ≤ U)
    (hcluster : Submodule.spectralSpanLE v lam η₀ =
      Submodule.spectralSpanLE v lam η₁)
    (hnorm : ‖B‖ ≤ U) :
    let A : Fin N → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m := fun r ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r)
    let grow : Submodule ℂ (EuclideanSpace ℂ m) → Submodule ℂ (EuclideanSpace ℂ m) :=
      fun S ↦ ⨆ r : Fin N, S.map (A r : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m)
    let G : Submodule ℂ (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
      (Submodule.spectralSpanLE v lam η₀).map
        (Tm.toLinearEquiv : EuclideanSpace ℂ σ →ₗ[ℂ]
          (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    let Δ : ℝ := (2 * Real.exp
      (-2 * (k : ℝ) * Real.sqrt ((η₁ - η₀) / (U - η₀)))) ^ (2 : ℕ)
    ∀ (S : Submodule ℂ (EuclideanSpace ℂ m)) (δ : ℝ),
      Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ m)
        (F := EuclideanSpace ℂ e) δ S G → δ < 1 →
      Module.finrank ℂ (grow S) ≤ C * Module.finrank ℂ S ∧
        Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ m)
          (F := EuclideanSpace ℂ e) (Δ / (1 - δ) ^ (2 : ℕ)) (grow S) G := by
  intro A grow G Δ
  obtain ⟨hK, hgap, hupper, hmap⟩ :=
    exists_canonical_isometric_spectral_data B hB v lam hv η₀ η₁ U hcluster hnorm Tm
  let Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
    Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) B ∘L
      Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hHm : (Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →ₗ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)).IsSymmetric := hK
  let d := Module.finrank ℂ (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)
  have hG : G = Submodule.span ℂ
      (hHm.eigenvectorBasis (rfl : Module.finrank ℂ
        (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) = d) ''
        {j | hHm.eigenvalues rfl j ≤ η₀}) := hmap η₀
  clear_value G
  subst G
  intro S δ hS hδ
  exact chebyshev_viability_of_conjugated_polynomial_family_of_card_le
    B W Tm hdecomp C hN hHm d rfl η₀ η₁ U hsep hupperEndpoint hupper hgap S δ hS hδ
end Matrix
end

section ChebyshevWordPower

open scoped BigOperators TensorProduct Matrix.Norms.L2Operator

namespace Matrix

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
-- The tensor decomposition and its word powers elaborate over the same spectral data.
/-- A common actual polynomial decomposition supplies one filter and its
complementary tensor factors before all input spaces. The filter preserves
the actual low cluster, has minimum gain one there, and contracts its
orthogonal complement. It need not be the identity or scalar on the low
band. The same factors also give every ordered word-family bound.
Supporting ALVV, arXiv:1602.08828v2, `thm:Cheby-AGSP`, lines 789–853,
and `l:er`, lines 597–622. Physical construction of the polynomial
family and spectral data remains separate. -/
theorem exists_chebyshev_tensor_family_of_actual_cluster
    {sigma iota m e : Type*}
    [Fintype sigma] [DecidableEq sigma] [Fintype iota]
    [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e] {N degree : ℕ}
    (B : Matrix sigma sigma ℂ) (hB : B.IsHermitian)
    (v : OrthonormalBasis iota ℂ (EuclideanSpace ℂ sigma)) (lam : iota → ℝ)
    (hv : ∀ i, B.toEuclideanLin (v i) = (lam i : ℂ) • v i)
    (W : Fin N → Matrix m m ℂ)
    (Tm : EuclideanSpace ℂ sigma ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ degree →
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := sigma) (Polynomial.aeval B Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ i, TensorProduct.mapL
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W i))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M i)))
    (C : ℕ) (hN : N ≤ C)
    (eta0 eta1 upper : ℝ) (hsep : eta0 < eta1) (hupperEndpoint : eta1 ≤ upper)
    (hcluster : Submodule.spectralSpanLE v lam eta0 =
      Submodule.spectralSpanLE v lam eta1) (hnorm : ‖B‖ ≤ upper) :
    let A : Fin N → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m :=
      fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W i)
    let T := (Submodule.spectralSpanLE v lam eta0).map Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp
      (-2 * (degree : ℝ) * Real.sqrt ((eta1 - eta0) / (upper - eta0)))) ^ 2
    ∃ (K : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
        (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
      (Rop : Fin N → EuclideanSpace ℂ e →L[ℂ] EuclideanSpace ℂ e),
      K = ∑ i, TensorProduct.mapL (A i) (Rop i) ∧
      (∀ t ∈ T, K t ∈ T) ∧ (∀ z ∈ Tᗮ, K z ∈ Tᗮ) ∧
      (∀ t ∈ T, ‖t‖ ≤ ‖K t‖) ∧
      (∀ z ∈ Tᗮ, ‖K z‖ ^ 2 ≤ Delta * ‖z‖ ^ 2) ∧
    ∀ (r : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ m)) (delta : ℝ),
      Submodule.IsViable delta S T → delta < 1 →
      let grow := ⨆ w : Fin r → Fin N,
        S.map ((List.ofFn (fun j ↦ A (w j))).prod : _ →ₗ[ℂ] _)
      Module.finrank ℂ grow ≤ C ^ r * Module.finrank ℂ S ∧
        Submodule.IsViable (Delta ^ r / (1 - delta) ^ 2) grow T := by
  intro A T Delta
  obtain ⟨hH, hgap, hupper, hmap⟩ :=
    exists_canonical_isometric_spectral_data B hB v lam hv eta0 eta1 upper hcluster hnorm Tm
  let H : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
    Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := sigma) B ∘L
      Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hH' : (H : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →ₗ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)).IsSymmetric := hH
  obtain ⟨p, hdegree, _hpoint, hprojector⟩ :=
    Submodule.exists_isSpectralProjector_chebyshev H hH' rfl degree
      hsep hupperEndpoint hupper
  let Q := p.map (algebraMap ℝ ℂ)
  have hQ : Q.natDegree ≤ degree := Polynomial.natDegree_map_le.trans hdegree.le
  obtain ⟨M, hdecomposition⟩ := hdecomp Q hQ
  let Rop := fun i : Fin N ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M i)
  have hfilter : Polynomial.aeval H Q =
      Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := sigma) (Polynomial.aeval B Q) ∘L
        Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    exact aeval_conjEuclideanCLM Tm.toContinuousLinearEquiv B Q
  have hdec : Polynomial.aeval H Q = ∑ i, TensorProduct.mapL (A i) (Rop i) :=
    hfilter.trans hdecomposition
  have hT : T = Submodule.span ℂ
      (hH'.eigenvectorBasis rfl '' {j | hH'.eigenvalues rfl j ≤ eta0}) := hmap eta0
  obtain ⟨hKT, hKTo, hlow, hhigh⟩ := hprojector.contract hgap
  clear_value T
  subst T
  refine ⟨Polynomial.aeval H Q, Rop, hdec, hKT, hKTo, hlow, hhigh, ?_⟩
  intro r S delta hS hdelta grow
  obtain ⟨hdimension, hviable⟩ :=
    hprojector.viability_word_power hgap (sq_nonneg _) A Rop hdec r S delta hS hdelta
  refine ⟨?_, hviable⟩
  exact hdimension.trans (Nat.mul_le_mul_right (Module.finrank ℂ S)
    (by simpa only [Fintype.card_fin] using Nat.pow_le_pow_left hN r))

end Matrix

end ChebyshevWordPower

section ChebyshevWordPower

open scoped BigOperators TensorProduct Matrix.Norms.L2Operator

namespace Matrix

/-- A common polynomial decomposition gives the actual ordered-word family
for every power, with one fixed transported low target. The actual matrix
cluster determines the symmetry, eigenbasis and filter. Supporting ALVV,
arXiv:1602.08828v2, `thm:Cheby-AGSP`, lines 789–853, and `l:er`, lines 597–622.
The polynomial decomposition is an input here; physical applications derive it. -/
lemma chebyshev_word_power_viability_of_actual_cluster_polynomial_family
    {sigma iota m e : Type*}
    [Fintype sigma] [DecidableEq sigma] [Fintype iota]
    [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e] {N degree : ℕ}
    (B : Matrix sigma sigma ℂ) (hB : B.IsHermitian)
    (v : OrthonormalBasis iota ℂ (EuclideanSpace ℂ sigma)) (lam : iota → ℝ)
    (hv : ∀ i, B.toEuclideanLin (v i) = (lam i : ℂ) • v i)
    (W : Fin N → Matrix m m ℂ)
    (Tm : EuclideanSpace ℂ sigma ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ degree →
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := sigma) (Polynomial.aeval B Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ i, TensorProduct.mapL
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W i))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M i)))
    (C : ℕ) (hN : N ≤ C)
    (eta0 eta1 upper : ℝ) (hsep : eta0 < eta1) (hupperEndpoint : eta1 ≤ upper)
    (hcluster : Submodule.spectralSpanLE v lam eta0 =
      Submodule.spectralSpanLE v lam eta1) (hnorm : ‖B‖ ≤ upper) :
    let A : Fin N → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m :=
      fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W i)
    let T := (Submodule.spectralSpanLE v lam eta0).map Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp
      (-2 * (degree : ℝ) * Real.sqrt ((eta1 - eta0) / (upper - eta0)))) ^ 2
    ∀ (r : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ m)) (delta : ℝ),
      Submodule.IsViable delta S T → delta < 1 →
      let grow := ⨆ w : Fin r → Fin N,
        S.map ((List.ofFn (fun j ↦ A (w j))).prod : _ →ₗ[ℂ] _)
      Module.finrank ℂ grow ≤ C ^ r * Module.finrank ℂ S ∧
        Submodule.IsViable (Delta ^ r / (1 - delta) ^ 2) grow T := by
  obtain ⟨_K, _Rop, _hdec, _hKT, _hKTo, _hlow, _hhigh, hwords⟩ :=
    exists_chebyshev_tensor_family_of_actual_cluster B hB v lam hv W Tm
      hdecomp C hN eta0 eta1 upper hsep hupperEndpoint hcluster hnorm
  exact hwords

end Matrix

end ChebyshevWordPower
