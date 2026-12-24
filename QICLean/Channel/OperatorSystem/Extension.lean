/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.OperatorSystem.Basic
public import QICLean.Algebra.Kronecker.MaximallyEntangled
public import QICLean.Channel.Basic
public import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
public import QICLean.Analysis.Order.PositiveExtension
public import QICLean.Channel.ConditionalExpectation.DirectSumConditionalExpectation
public import QICLean.Channel.KrausMap.LocalizedKrausCPTP
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Extending completely positive maps from operator systems

Wolf's proposition "Extending cp maps from operator systems"
(`Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`, lines 616--626): a completely positive
linear map from an operator system `S ⊆ 𝒜` to `ℬ`, with `𝒜` and `ℬ` finite-dimensional
`C^*`-algebras, extends to a completely positive map `𝒜 → ℬ`.

For `ℬ = M_p(ℂ)` this is the source argument: the positive functional
`X ↦ ⟨Ω|(T ⊗ id_p)(X)|Ω⟩` on `S ⊗ M_p(ℂ)` extends to a positive functional on `𝒜 ⊗ M_p(ℂ)`, and
the extension corresponds to a completely positive map. For a star subalgebra `ℬ ⊆ M_p(ℂ)` the
extension is composed with a completely positive conditional expectation onto `ℬ`.

**Scope restriction (concrete matrix realization):** Wolf states the result for arbitrary
finite-dimensional `C^*`-algebras. Here the domain is a finite direct sum of full matrix algebras
and the codomain a unital star subalgebra of a full matrix algebra. Documented in
`docs/paper-gaps/wolf_ch01_operator_system_extension_matrix_scope.tex`.

## Main results

* `Matrix.exists_cp_extension_of_operatorSystem_directSum`: the extension theorem with values in a
  full matrix algebra.
* `Matrix.exists_cp_extension_of_operatorSystem_directSum_starSubalgebra_range`: an extension whose
  range lies in the prescribed matrix star subalgebra.
* `Matrix.exists_cp_extension_of_operatorSystem_directSum_starSubalgebra`: the extension with
  codomain restricted to the matrix star subalgebra.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 1][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {r : ℕ} {d : Fin r → ℕ} {p q : ℕ}

/-! ### Extension to a full matrix algebra -/

/-- **Wolf's functional** (Ch. 1, line 623) `p ⟨Ω|(T ⊗ id_p)(X)|Ω⟩` on `S ⊗ M_p(ℂ)`, where `Ω` is
the maximally entangled unit vector of dimension `p`. The factor `p` removes the normalization of
`Ω`: the functional is the sum of the entries `((a, a), (b, b))` of `(T ⊗ id_p)(X)`. -/
noncomputable def sliceFunctional
    {S : Submodule ℂ (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ)}
    (T : ↥S →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ) : ↥(tensorSubmoduleDirectSum S p) →ₗ[ℂ] ℂ where
  toFun X := ∑ a, ∑ b, tensorMapIdSubDirectSum T X (a, a) (b, b)
  map_add' X Y := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      congrFun₂ (T.map_add ⟨_, X.property a b⟩ ⟨_, Y.property a b⟩) a b
  map_smul' c X := by
    simp only [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      congrFun₂ (T.map_smul c ⟨_, X.property a b⟩) a b

/-- Wolf's functional of a completely positive map is positive. -/
theorem sliceFunctional_nonneg
    {S : Submodule ℂ (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ)}
    {T : ↥S →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ} (hT : IsCPOnOperatorSystemDirectSum T)
    (X : ↥(tensorSubmoduleDirectSum S p)) (hX : ∀ k, (X.val k).PosSemidef) :
    0 ≤ sliceFunctional T X := by
  have h := (hT p X hX).dotProduct_mulVec_nonneg fun x ↦ if x.1 = x.2 then 1 else 0
  simpa [sliceFunctional, dotProduct, mulVec, Fintype.sum_prod_type] using h

/-- **Complete positivity from a positive functional**: if `ψ` is positive on
`⊕_k M_{d_k}(ℂ) ⊗ M_p(ℂ)`, then the map with entries `T(A)_{ab} = ψ(A ⊗ |a⟩⟨b|)` is completely
positive. The quadratic form of `(T ⊗ id_j)(X)` at `ξ` is the value of `ψ` at `V† X V`, where
`V = 1 ⊗ Ξ` and `Ξ` is the matrix of coefficients of `ξ`. -/
theorem isCPMapDirectSum_of_functional_nonneg
    (ψ : (∀ k : Fin r, Matrix (Fin (d k) × Fin p) (Fin (d k) × Fin p) ℂ) →ₗ[ℂ] ℂ)
    (hψ : ∀ X, (∀ k, (X k).PosSemidef) → 0 ≤ ψ X)
    (T : (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ) →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ)
    (hT : ∀ A a b, T A a b = ψ fun k ↦ A k ⊗ₖ Matrix.single a b 1) : IsCPMapDirectSum T := by
  intro j X hX
  refine posSemidef_of_forall_star_dotProduct_mulVec_nonneg fun ξ ↦ ?_
  let V (k : Fin r) : Matrix (Fin (d k) × Fin j) (Fin (d k) × Fin p) ℂ :=
    1 ⊗ₖ Matrix.of fun s a ↦ ξ (a, s)
  have hV : (fun k ↦ (V k)ᴴ * X k * V k) = ∑ u, ∑ v, (star (ξ u) * ξ v) • fun k ↦
      bipartiteSlice (X k) u.2 v.2 ⊗ₖ Matrix.single u.1 v.1 1 := by
    ext k ⟨x, a⟩ ⟨y, b⟩
    suffices ∑ t, ∑ s, star (ξ (a, s)) * X k (x, s) (y, t) * ξ (b, t) =
        ∑ s, ∑ t, star (ξ (a, s)) * ξ (b, t) * X k (x, s) (y, t) by
      simpa [V, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.single_apply,
        Matrix.sum_apply, ite_and, Finset.sum_mul, apply_ite, ite_mul] using this
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ mul_right_comm _ _ _
  have h := hψ _ fun k ↦ (hX k).conjTranspose_mul_mul_same (V k)
  rw [hV] at h
  simpa [dotProduct, mulVec, tensorMapIdDirectSum, hT, Finset.mul_sum, mul_assoc,
    mul_comm (ξ _)] using h

/-- **Extending cp maps from operator systems** (Wolf Ch. 1, lines 616--626): a completely positive
linear map `T : S → M_p(ℂ)` defined on an operator system `S ⊆ ⊕_k M_{d_k}(ℂ)` extends to a
completely positive map on the whole direct sum.

As in the source, Wolf's functional extends from `S ⊗ M_p(ℂ)` to a positive functional on the whole
algebra by the Hahn--Banach argument (`Submodule.exists_nonneg_extension`), and the functional
determines the extension of `T` through the matrix units of `M_p(ℂ)`. -/
theorem exists_cp_extension_of_operatorSystem_directSum
    {S : Submodule ℂ (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ)}
    (hS : IsOperatorSystemDirectSum S) {T : ↥S →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ}
    (hT : IsCPOnOperatorSystemDirectSum T) :
    ∃ T' : (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ) →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ,
      IsCPMapDirectSum T' ∧ ∀ x : ↥S, T' x.val = T x := by
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_nonneg_extension
    (A := ∀ k : Fin r, Matrix (Fin (d k) × Fin p) (Fin (d k) × Fin p) ℂ)
    (M := tensorSubmoduleDirectSum S p)
    (fun a b ↦ by
      convert S.smul_mem (if a = b then (1 : ℂ) else 0) hS.1 using 1
      ext k x y
      by_cases h : a = b <;> simp [h, Matrix.one_apply])
    (fun X hX a b ↦ hS.2 (hX b a)) (sliceFunctional T)
    fun X hX ↦ sliceFunctional_nonneg hT X fun k ↦ nonneg_iff_posSemidef.1 (Pi.le_def.1 hX k)
  let T' : (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ) →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ :=
    { toFun := fun A ↦ Matrix.of fun a b ↦ ψ fun k ↦ A k ⊗ₖ Matrix.single a b 1
      map_add' := fun A B ↦ by
        ext a b
        exact (congrArg ψ (funext fun k ↦ Matrix.add_kronecker _ _ _)).trans (map_add ψ _ _)
      map_smul' := fun c A ↦ by
        ext a b
        exact (congrArg ψ (funext fun k ↦ Matrix.smul_kronecker c (A k) _)).trans (map_smul ψ c _) }
  refine ⟨T', isCPMapDirectSum_of_functional_nonneg ψ
    (fun X hX ↦ hψ0 X fun k ↦ nonneg_iff_posSemidef.2 (hX k)) T' fun _ _ _ ↦ rfl, fun x ↦ ?_⟩
  ext a b
  have hslice (i l : Fin p) : (fun k ↦ bipartiteSlice (x.val k ⊗ₖ Matrix.single a b 1) i l) =
      Matrix.single a b (1 : ℂ) i l • x.val := by
    ext k u v
    simp [mul_comm]
  have hmem : (fun k ↦ x.val k ⊗ₖ Matrix.single a b 1) ∈ tensorSubmoduleDirectSum S p :=
    fun i l ↦ hslice i l ▸ S.smul_mem _ x.property
  have hT' (i l : Fin p) : tensorMapIdSubDirectSum T ⟨_, hmem⟩ (i, i) (l, l) =
      Matrix.single a b (1 : ℂ) i l * T x i l := by
    refine (congrArg (fun y ↦ T y i l) (Subtype.ext (hslice i l) :
      (⟨_, hmem i l⟩ : S) = Matrix.single a b (1 : ℂ) i l • x)).trans ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul]
  refine (hψ ⟨_, hmem⟩).trans ?_
  simp [sliceFunctional, hT', Matrix.single_apply, ite_and]

/-! ### Extension to a star subalgebra -/

/-- Postcomposing a completely positive map from a direct sum of matrix algebras with a Kraus
completely positive map preserves complete positivity. -/
theorem IsCPMapDirectSum.comp_isCPMap
    {F : (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ) →ₗ[ℂ]
      Matrix (Fin p) (Fin p) ℂ}
    {E : Matrix (Fin p) (Fin p) ℂ →ₗ[ℂ] Matrix (Fin q) (Fin q) ℂ}
    (hF : IsCPMapDirectSum F) (hE : IsCPMap E) :
    IsCPMapDirectSum (E ∘ₗ F) := by
  intro j X hX
  have hcomp :
      tensorMapIdDirectSum (E ∘ₗ F) X = tensorMapId E (tensorMapIdDirectSum F X) := by
    ext ⟨a, i⟩ ⟨b, l⟩
    rfl
  rw [hcomp]
  exact tensorMapId_posSemidef_of_isCPMap hE (hF j X hX)

/-- **Extending cp maps from operator systems, with range in a matrix star subalgebra**
(Wolf Ch. 1, lines 616--626): if a completely positive map on an operator system in a finite
direct sum of matrix algebras takes values in a matrix star subalgebra, then it has a completely
positive ambient-matrix-valued extension whose whole range lies in that subalgebra. -/
theorem exists_cp_extension_of_operatorSystem_directSum_starSubalgebra_range
    {S : Submodule ℂ (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ)}
    (hS : IsOperatorSystemDirectSum S)
    (B : StarSubalgebra ℂ (Matrix (Fin p) (Fin p) ℂ))
    {T : ↥S →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ}
    (hT : IsCPOnOperatorSystemDirectSum T) (hRange : ∀ x, T x ∈ B) :
    ∃ T' : (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ) →ₗ[ℂ]
        Matrix (Fin p) (Fin p) ℂ,
      IsCPMapDirectSum T' ∧ (∀ A, T' A ∈ B) ∧ ∀ x : ↥S, T' x.val = T x := by
  obtain ⟨F, hFcp, hFext⟩ := exists_cp_extension_of_operatorSystem_directSum hS hT
  obtain ⟨E, hEcptp, hE⟩ := B.exists_channel_conditionalExpectation
  refine ⟨E ∘ₗ F, hFcp.comp_isCPMap hEcptp.cp, ?_, ?_⟩
  · exact fun A ↦ hE.range_subset (F A)
  · intro x
    rw [LinearMap.comp_apply, hFext x]
    exact hE.fixes (T x) (hRange x)

/-- **Extending cp maps from operator systems, finite-dimensional matrix-algebra form**
(Wolf Ch. 1, lines 616--626): a completely positive map from an operator system in a finite
direct sum of full matrix algebras to a matrix star subalgebra extends to the whole domain.
Complete positivity is measured after the canonical inclusion of the codomain subalgebra into
its ambient full matrix algebra. -/
theorem exists_cp_extension_of_operatorSystem_directSum_starSubalgebra
    {S : Submodule ℂ (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ)}
    (hS : IsOperatorSystemDirectSum S)
    (B : StarSubalgebra ℂ (Matrix (Fin p) (Fin p) ℂ))
    {T : ↥S →ₗ[ℂ] ↥B}
    (hT : IsCPOnOperatorSystemDirectSum (B.subtype.toLinearMap ∘ₗ T)) :
    ∃ T' : (∀ k : Fin r, Matrix (Fin (d k)) (Fin (d k)) ℂ) →ₗ[ℂ] ↥B,
      IsCPMapDirectSum (B.subtype.toLinearMap ∘ₗ T') ∧ ∀ x : ↥S, T' x.val = T x := by
  obtain ⟨G, hGcp, hGrange, hGext⟩ :=
    exists_cp_extension_of_operatorSystem_directSum_starSubalgebra_range hS B hT
      (fun x ↦ (T x).property)
  let T' := LinearMap.codRestrict B.toSubalgebra.toSubmodule G hGrange
  refine ⟨T', ?_, ?_⟩
  · have hinclude : B.subtype.toLinearMap ∘ₗ T' = G := by
      ext A
      rfl
    rw [hinclude]
    exact hGcp
  · intro x
    apply Subtype.ext
    exact hGext x

end Matrix
