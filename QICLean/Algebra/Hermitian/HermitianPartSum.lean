/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Replacing local terms by their Hermitian parts

A Hamiltonian is often given as a finite sum `H = ∑ i, h i` of local terms whose total is
self-adjoint while the individual terms need not be. Replacing every term by its Hermitian
part `ℜ (h i) = (h i + (h i)⋆) / 2` loses nothing: the sum is unchanged, each new term is
self-adjoint, and the operations that describe locality and size are preserved.

* `sum_coe_realPart_of_isSelfAdjoint`: if `∑ i ∈ s, h i` is self-adjoint, then
  `∑ i ∈ s, ℜ (h i) = ∑ i ∈ s, h i`.
* `coe_realPart_mem_of_star_mem`: a real subspace containing `x` and `x⋆` contains `ℜ x`,
  so membership in any star-closed class of operators (such as the operators supported on
  a fixed region) passes to the Hermitian part.
* `Submodule.le_of_forall_isSelfAdjoint_mem`: a star-closed complex subspace is contained in
  `T` when its self-adjoint elements are; `Matrix.exists_isHermitian_mem_notMem` and
  `Matrix.exists_isHermitian_mem_ne_zero` are the contrapositive forms for matrices.
* `Submodule.finrank_inf_selfAdjoint`, `finrank_selfAdjoint`: the self-adjoint elements of a
  star-closed complex subspace `T` form a real space of dimension `dim T`.
* `LinearMap.map_star_of_forall_isSelfAdjoint`: a complex-linear map that preserves
  self-adjointness commutes with the star operation.
* `Matrix.conjTranspose_mem_of_mem_span`: adjoints of elements of a span lie in every subspace
  containing the adjoints of the generators.
* `Matrix.isHermitian_sum`, `Matrix.isHermitian_sum_of_subset`: a finite sum of Hermitian
  matrices is Hermitian, Mathlib's `isSelfAdjoint_sum` stated for `Matrix.IsHermitian`.

Two further facts needed in the same reduction are already in Mathlib: `realPart.norm_le`
gives `‖ℜ x‖ ≤ ‖x‖` in any normed star module over `ℂ` with isometric star, and
`map_realPart` commutes `ℜ` with a star-preserving linear map, such as the embedding of
operators on a region into operators on the whole system.

## References

* Polynomial-PEPS manuscript (September 24, 2026), Theorem `thm:main`, `eq:model`,
  `00-introduction.tex`, lines 39–44: a Hermitian Hamiltonian `H = ∑ h_v + ∑ h_e` with
  `‖h_v‖, ‖h_e‖ ≤ J`, where only the total is assumed Hermitian.
* The reduction reaches the hypothesis of the companion area-law theorem, in which every
  summand is Hermitian: two-dimensional area-law manuscript (September 24, 2026),
  `eq:hamiltonian`, `00-introduction.tex`, lines 19–23; Polynomial-PEPS manuscript,
  `01-preliminaries.tex`, lines 52–56.

Adapted from openai/math (Apache-2.0), commit adc7f1241b42e322a6451854ab7e4b4c146bf78a,
file `lean/OAI/MathematicalPhysics/PEPSFilters/HamiltonianEnergy.lean`, declarations
`hermitianPart_sum`, `hermitianPart_eq` and `hermitianPart_supported`; changes: Mathlib's
`realPart` replaces the auxiliary Hermitian-part definition, the statements hold in any
complex star module rather than for lattice operators, the sum is over an arbitrary finite
set, and lattice supports are replaced by an arbitrary star-closed real subspace.

The two statements about finite sums of Hermitian matrices are moved from TNLean,
`TNLean/Algebra/MatrixHermitianSum.lean` at commit `49b78ed821` (Apache-2.0).
-/

@[expose] public section

open ComplexStarModule

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]

/-- If a finite sum of terms is self-adjoint, replacing every term by its Hermitian part does
not change the sum. -/
theorem sum_coe_realPart_of_isSelfAdjoint {ι : Type*} (s : Finset ι) (h : ι → A)
    (hs : IsSelfAdjoint (∑ i ∈ s, h i)) :
    ∑ i ∈ s, (ℜ (h i) : A) = ∑ i ∈ s, h i := by
  rw [← hs.coe_realPart, map_sum, AddSubmonoidClass.coe_finsetSum]

/-- A real subspace containing `x` and `x⋆` contains the Hermitian part `ℜ x`. -/
theorem coe_realPart_mem_of_star_mem {S : Submodule ℝ A} {x : A} (hx : x ∈ S)
    (hsx : star x ∈ S) : (ℜ x : A) ∈ S := by
  rw [realPart_apply_coe]
  exact S.smul_mem _ (S.add_mem hx hsx)

/-- A star-closed complex subspace `S` lies in a subspace `T` as soon as its self-adjoint
elements do: every `x ∈ S` is `ℜ x + i ℑ x` with `ℜ x, ℑ x ∈ S`. -/
theorem Submodule.le_of_forall_isSelfAdjoint_mem {S T : Submodule ℂ A}
    (hS : ∀ x ∈ S, star x ∈ S) (h : ∀ x ∈ S, IsSelfAdjoint x → x ∈ T) : S ≤ T := by
  intro x hx
  have hre {y : A} (hy : y ∈ S) : (ℜ y : A) ∈ T :=
    h _ (coe_realPart_mem_of_star_mem (S := S.restrictScalars ℝ) hy (hS y hy)) (ℜ y).property
  have him : (ℑ x : A) ∈ T := by
    have := hre (S.smul_mem (-Complex.I) hx)
    rwa [neg_smul, map_neg, realPart_I_smul, neg_neg] at this
  rw [← realPart_add_I_smul_imaginaryPart x]
  exact T.add_mem (hre hx) (T.smul_mem _ him)

/-- The self-adjoint elements of a star-closed complex subspace \(T\) form a real vector space of
dimension \(\dim_{\mathbb{C}} T\): the map \(x \mapsto \Im x\) on \(T\) has this space both as
kernel and as range. -/
theorem Submodule.finrank_inf_selfAdjoint (T : Submodule ℂ A) [FiniteDimensional ℂ T]
    (hT : ∀ x ∈ T, star x ∈ T) :
    Module.finrank ℝ ↥(T.restrictScalars ℝ ⊓ selfAdjoint.submodule ℝ A) = Module.finrank ℂ T := by
  let T' := T.restrictScalars ℝ
  have : FiniteDimensional ℝ T' := FiniteDimensional.complexToReal T
  let f : T' →ₗ[ℝ] A := (selfAdjoint.submodule ℝ A).subtype ∘ₗ imaginaryPart ∘ₗ T'.subtype
  have hr : LinearMap.range f = T' ⊓ selfAdjoint.submodule ℝ A := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨⟨Complex.I • x, T.smul_mem _ hx.1⟩, ?_⟩⟩
    · rintro ⟨y, rfl⟩
      have h : f y = (ℜ (-Complex.I • (y : A)) : A) := by
        rw [neg_smul, map_neg, realPart_I_smul, neg_neg]; rfl
      rw [h]
      have hy := T.smul_mem (-Complex.I) y.property
      exact ⟨coe_realPart_mem_of_star_mem (S := T') hy (hT _ hy), (ℜ _).property⟩
    · change (ℑ (Complex.I • x) : A) = x
      rw [imaginaryPart_I_smul, IsSelfAdjoint.coe_realPart hx.2]
  have hk : (LinearMap.ker f).map T'.subtype = T' ⊓ selfAdjoint.submodule ℝ A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, imaginaryPart_eq_zero_iff.mp (Subtype.ext hy)⟩
    · exact fun hx ↦ ⟨⟨x, hx.1⟩, congrArg Subtype.val (imaginaryPart_eq_zero_iff.mpr hx.2), rfl⟩
  have h := f.finrank_range_add_finrank_ker
  have hT' : Module.finrank ℝ T' = 2 * Module.finrank ℂ T := finrank_real_of_complex T
  rw [hr, ← Submodule.finrank_map_subtype_eq T' (LinearMap.ker f), hk, hT'] at h
  change Module.finrank ℝ ↥(T' ⊓ selfAdjoint.submodule ℝ A) = _
  omega

/-- The self-adjoint elements of a complex star module \(A\) form a real vector space of dimension
\(\dim_{\mathbb{C}} A\). -/
theorem finrank_selfAdjoint [FiniteDimensional ℂ A] :
    Module.finrank ℝ (selfAdjoint A) = Module.finrank ℂ A := by
  have h := (⊤ : Submodule ℂ A).finrank_inf_selfAdjoint fun _ _ ↦ Submodule.mem_top
  rwa [Submodule.restrictScalars_top, top_inf_eq, finrank_top] at h

/-- A complex-linear map that preserves self-adjointness commutes with the star operation. -/
theorem LinearMap.map_star_of_forall_isSelfAdjoint {B : Type*} [AddCommGroup B] [Module ℂ B]
    [StarAddMonoid B] [StarModule ℂ B] (f : A →ₗ[ℂ] B)
    (hf : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (f a)) (a : A) : f (star a) = star (f a) := by
  have hre := (hf _ (ℜ a).property).star_eq
  have him := (hf _ (ℑ a).property).star_eq
  rw [← realPart_add_I_smul_imaginaryPart a]
  simp only [star_add, star_smul, map_add, map_smul, hre, him, (ℜ a).property.star_eq,
    (ℑ a).property.star_eq]

namespace Matrix

variable {ι n α : Type*} [AddCommMonoid α] [StarAddMonoid α]

/-- A finite sum of Hermitian matrices is Hermitian. -/
theorem isHermitian_sum (s : Finset ι) {A : ι → Matrix n n α}
    (hA : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian :=
  isSelfAdjoint_sum s fun i hi => (hA i hi).isSelfAdjoint

/-- A partial sum of a family Hermitian on a larger finite set is Hermitian. -/
theorem isHermitian_sum_of_subset {s t : Finset ι} {A : ι → Matrix n n α}
    (hA : ∀ i ∈ s, (A i).IsHermitian) (ht : t ⊆ s) :
    (∑ i ∈ t, A i).IsHermitian :=
  isHermitian_sum t fun i hi => hA i (ht hi)

/-- If the adjoints of the elements of a set lie in a subspace, so do the adjoints of the elements
of its span. -/
theorem conjTranspose_mem_of_mem_span {R m : Type*} [CommSemiring R] [StarRing R]
    {s : Set (Matrix m n R)} {T : Submodule R (Matrix n m R)} (h : ∀ A ∈ s, Aᴴ ∈ T)
    {X : Matrix m n R} (hX : X ∈ Submodule.span R s) : Xᴴ ∈ T := by
  induction hX using Submodule.span_induction with
  | mem A hA => exact h A hA
  | zero => simp
  | add A B _ _ hA hB => simpa using T.add_mem hA hB
  | smul c A _ hA => simpa using T.smul_mem (star c) hA

/-- A subspace closed under conjugate transposition with an element outside `T` has a Hermitian
element outside `T`. -/
theorem exists_isHermitian_mem_notMem {S T : Submodule ℂ (Matrix n n ℂ)}
    (hS : ∀ X ∈ S, Xᴴ ∈ S) {X : Matrix n n ℂ} (hX : X ∈ S) (hXT : X ∉ T) :
    ∃ H ∈ S, H.IsHermitian ∧ H ∉ T := by
  by_contra! h
  exact hXT (Submodule.le_of_forall_isSelfAdjoint_mem hS h hX)

/-- A nonzero subspace closed under conjugate transposition has a nonzero Hermitian element. -/
theorem exists_isHermitian_mem_ne_zero {S : Submodule ℂ (Matrix n n ℂ)}
    (hS : ∀ X ∈ S, Xᴴ ∈ S) {X : Matrix n n ℂ} (hX : X ∈ S) (hX0 : X ≠ 0) :
    ∃ H ∈ S, H.IsHermitian ∧ H ≠ 0 :=
  exists_isHermitian_mem_notMem (T := ⊥) hS hX hX0

end Matrix
