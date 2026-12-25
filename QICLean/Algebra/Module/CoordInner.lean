/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Algebra.Module.LinearMap.Star
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# The inner product in which a basis is orthonormal

A space of finitely supported wave functions over an infinite basis, such as the representation
basis of a link of a compact group, carries no `InnerProductSpace` instance, but every basis `b`
of a complex vector space `M` defines the inner product in which `b` is orthonormal: the `ℓ²`
pairing `⟨u, v⟩ = Σ_k conj(u_k) v_k` of the coefficients of `u` and `v` in `b`, a finite sum
(`Module.Basis.coordInner`). It is conjugate-linear in the first argument and linear in the second,
as in physics and in Mathlib, and positive definite.

An operator that is diagonal in `b` with entries `0` and `1`, `P b_k = b_k` or `0`, such as the
projection onto a sector spanned by basis states, is self-adjoint for this inner product
(`Module.Basis.coordInner_map_left`).

## Main definitions

* `Module.Basis.coordInner`: the inner product `Σ_k conj(u_k) v_k` of the coefficients in a basis.

## Main results

* `Module.Basis.coordInner_basis`: the basis is orthonormal.
* `Module.Basis.coordInner_self_nonneg`, `Module.Basis.coordInner_self_eq_zero_iff`: positive
  definiteness.
* `Module.Basis.linearIndependent_of_coordInner`: orthonormal vectors are linearly independent.
* `Module.Basis.coordInner_map_left`: a `0`–`1` diagonal operator is self-adjoint.
* `DFinsupp.basis_apply`: the vectors of the basis of a direct sum.
* `Module.Basis.coordInner_dfinsuppBasis`: the inner product of a direct sum is the sum of the
  inner products of the summands.

Adapted from LGTLean (Apache-2.0), `LGTLean/Net/BasisInner.lean`, commit
`6286afcbd224f29a6415cef997bf71cc654ee273`. Changes: the declarations are in the namespace
`Module.Basis`, with `coordInner` for `coordInner`.
-/

@[expose] public section

open scoped ComplexOrder

noncomputable section

namespace Module.Basis

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The inner product in which the basis `b` is orthonormal**: `⟨u, v⟩ = Σ_k conj(u_k) v_k` for
the coefficients `u_k`, `v_k` of `u` and `v` in `b`, the `ℓ²` pairing of finitely supported
functions. -/
def coordInner (b : Module.Basis κ ℂ M) : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v ↦ (b.repr u).sum fun k x ↦ star x * b.repr v k)
    (fun u u' v ↦ by
      rw [map_add]
      exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by rw [star_add, add_mul])
    (fun c u v ↦ by
      rw [map_smul, Finsupp.sum_smul_index' fun _ ↦ by simp, smul_eq_mul, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun k _ ↦ ?_
      rw [smul_eq_mul, star_mul', starRingEnd_apply]
      ring)
    (fun u v v' ↦ by
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun k _ ↦ ?_
      simp [mul_add])
    (fun c u v ↦ by
      rw [smul_eq_mul, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun k _ ↦ ?_
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring)

theorem coordInner_apply (b : Module.Basis κ ℂ M) (u v : M) :
    coordInner b u v = (b.repr u).sum fun k x ↦ star x * b.repr v k :=
  rfl

/-- The inner product as a sum over any finite set of basis indices containing the coefficients
of `u`. -/
theorem coordInner_eq_sum (b : Module.Basis κ ℂ M) {u : M} {s : Finset κ}
    (hs : (b.repr u).support ⊆ s) (v : M) :
    coordInner b u v = ∑ k ∈ s, star (b.repr u k) * b.repr v k := by
  rw [coordInner_apply]
  exact Finsupp.sum_of_support_subset _ hs _ fun _ _ ↦ by simp

/-- **The basis is orthonormal** for `coordInner b`. -/
theorem coordInner_basis [DecidableEq κ] (b : Module.Basis κ ℂ M) (i j : κ) :
    coordInner b (b i) (b j) = if i = j then 1 else 0 := by
  rw [coordInner_apply, b.repr_self, Finsupp.sum_single_index (by simp), b.repr_self,
    Finsupp.single_apply]
  simp [eq_comm]

/-- **Vectors orthonormal for the inner product of a basis are linearly independent.** -/
theorem linearIndependent_of_coordInner (b : Module.Basis κ ℂ M) {α : Type*} [DecidableEq α]
    {v : α → M} (hv : ∀ i j, coordInner b (v i) (v j) = if i = j then 1 else 0) :
    LinearIndependent ℂ v := by
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
  have h := congrArg (coordInner b (v i)) hg
  simpa [hv, hi] using h

/-- The inner product is positive semidefinite. -/
theorem coordInner_self_nonneg (b : Module.Basis κ ℂ M) (u : M) : 0 ≤ coordInner b u u := by
  rw [coordInner_apply]
  exact Finset.sum_nonneg fun k _ ↦ star_mul_self_nonneg _

/-- **The inner product is positive definite.** -/
theorem coordInner_self_eq_zero_iff (b : Module.Basis κ ℂ M) {u : M} :
    coordInner b u u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [coordInner_apply, Finsupp.sum,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ star_mul_self_nonneg _] at h
  refine b.repr.injective ?_
  rw [map_zero]
  ext k
  by_cases hk : k ∈ (b.repr u).support
  · exact (mul_eq_zero.mp (h k hk)).elim star_eq_zero.mp id
  · simpa using hk

/-- The coefficients of `P u` for an operator `P` that is diagonal in `b` with entries `0`
and `1`. -/
theorem repr_map_apply_of_diagonal (b : Module.Basis κ ℂ M) {p : κ → Prop} [DecidablePred p]
    {P : M →ₗ[ℂ] M} (hP : ∀ k, P (b k) = if p k then b k else 0) (u : M) (k : κ) :
    b.repr (P u) k = if p k then b.repr u k else 0 := by
  classical
  have h : (Finsupp.lapply k ∘ₗ b.repr.toLinearMap ∘ₗ P : M →ₗ[ℂ] ℂ) =
      if p k then Finsupp.lapply k ∘ₗ b.repr.toLinearMap else 0 := by
    refine b.ext fun j ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, hP, LinearEquiv.coe_toLinearMap]
    by_cases hj : p j <;> by_cases hk : p k <;> by_cases hjk : j = k <;>
      simp_all
  have := LinearMap.congr_fun h u
  by_cases hk : p k
  · simpa [hk] using this
  · simpa [hk] using this

/-- **An operator diagonal in `b` with entries `0` and `1` is self-adjoint** for
`coordInner b`. -/
theorem coordInner_map_left (b : Module.Basis κ ℂ M) {p : κ → Prop} [DecidablePred p]
    {P : M →ₗ[ℂ] M} (hP : ∀ k, P (b k) = if p k then b k else 0) (u v : M) :
    coordInner b (P u) v = coordInner b u (P v) := by
  have hs : (b.repr (P u)).support ⊆ (b.repr u).support := fun k hk ↦ by
    rw [Finsupp.mem_support_iff, repr_map_apply_of_diagonal b hP] at hk
    rw [Finsupp.mem_support_iff]
    intro h
    simp [h] at hk
  rw [coordInner_eq_sum b hs, coordInner_eq_sum b subset_rfl]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [repr_map_apply_of_diagonal b hP, repr_map_apply_of_diagonal b hP]
  split_ifs <;> simp

/-- The vectors of the basis `DFinsupp.basis b` of `Π₀ i, M i` are the vectors of the bases
`b i` placed in the summand `i`. -/
theorem _root_.DFinsupp.basis_apply {ι : Type*} [DecidableEq ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)] {η : ι → Type*}
    (b : ∀ i, Module.Basis (η i) ℂ (N i)) (k : Σ i, η i) :
    DFinsupp.basis b k = DFinsupp.single k.1 (b k.1 k.2) := by
  rw [DFinsupp.basis, Module.Basis.coe_ofRepr]
  simp

/-- **The inner product of a direct sum** for the union `DFinsupp.basis b` of bases `b i` of the
summands is the sum over the summands of their inner products: `⟨u, v⟩ = Σ_i ⟨u_i, v_i⟩`. -/
theorem coordInner_dfinsuppBasis {ι : Type*} [DecidableEq ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)] [∀ i (x : N i), Decidable (x ≠ 0)]
    {η : ι → Type*} (b : ∀ i, Module.Basis (η i) ℂ (N i)) (u v : Π₀ i, N i) :
    coordInner (DFinsupp.basis b) u v = u.sum fun i x ↦ coordInner (b i) x (v i) := by
  have hrepr : ∀ (w : Π₀ i, N i) (k : Σ i, η i),
      (DFinsupp.basis b).repr w k = (b k.1).repr (w k.1) k.2 := fun _ _ ↦ rfl
  rw [coordInner_eq_sum _ (s := u.support.sigma fun i ↦ ((b i).repr (u i)).support),
    Finset.sum_sigma, DFinsupp.sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordInner_eq_sum _ subset_rfl]
    simp only [hrepr]
  · intro k hk
    rw [Finsupp.mem_support_iff, hrepr] at hk
    rw [Finset.mem_sigma, DFinsupp.mem_support_iff, Finsupp.mem_support_iff]
    exact ⟨fun h ↦ hk (by simp [h]), hk⟩

end Module.Basis
