/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
import QICLean.ManyBody.Sites.Placement.PlaceAlongProduct
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates

/-!
# A symmetric term for a symmetric Hamiltonian on rings

The Hamiltonians on rings of the translates of an operator `h` on `k` sites determine `h` only up to
the operators whose translates sum to zero on every ring, such as `x ⊗ 1 - 1 ⊗ x`. Hence a product
unitary `u ⊗ ⋯ ⊗ u` can commute with all the Hamiltonians and not with `h`. The component of `h`
orthogonal to this subspace in the Hilbert--Schmidt inner product has the same Hamiltonians and
commutes with `u ⊗ ⋯ ⊗ u` for every such `u`. It depends linearly on `h`, so a continuous or
differentiable family of operators gives a family of the same kind, and it is Hermitian when `h` is.

## Main results

* `ManyBody.Interaction.hamiltonian_translationInvariant_piKronecker_conj`: conjugating the local
  operator by a product unitary conjugates the Hamiltonian.
* `ManyBody.Interaction.exists_symmetric_representative`.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Section II.C.2, lines 439--453: the symmetry of
  a path of interactions is a condition on the Hamiltonians. The representative is this library's.
-/

public section

open Matrix
open scoped ComplexOrder

namespace ManyBody

/-- For a subspace `V` of matrices, the orthogonal projection along `V` in the Hilbert--Schmidt
inner product. -/
private theorem exists_linearMap_trace_conjTranspose_mul_eq_zero {n : Type*} [Fintype n]
    (V : Submodule ℂ (Matrix n n ℂ)) :
    ∃ S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ,
      ∀ x, S x - x ∈ V ∧ ∀ v ∈ V, trace (vᴴ * S x) = 0 := by
  classical
  let e : Matrix n n ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (n × n) :=
    (LinearEquiv.curry ℂ ℂ n n).symm.trans (WithLp.linearEquiv 2 ℂ (n × n → ℂ)).symm
  have he (x : Matrix n n ℂ) (p : n × n) : e x p = x p.1 p.2 := rfl
  have hinner (x y : Matrix n n ℂ) : inner ℂ (e x) (e y) = trace (xᴴ * y) := by
    simp only [PiLp.inner_apply, he, trace, diag_apply, Fintype.sum_prod_type, RCLike.inner_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  set V' := V.map e.toLinearMap
  refine ⟨e.symm.toLinearMap ∘ₗ (V'ᗮ.starProjection : _ →ₗ[ℂ] _) ∘ₗ e.toLinearMap, fun x ↦ ⟨?_, ?_⟩⟩
  · have h1 : e x - V'ᗮ.starProjection (e x) ∈ V' := by
      have := V'ᗮ.sub_starProjection_mem_orthogonal (e x)
      rwa [Submodule.orthogonal_orthogonal] at this
    obtain ⟨v, hv, hvx⟩ := h1
    have h2 : e.symm (V'ᗮ.starProjection (e x)) - x = -v := by
      apply e.injective
      have hvx' : e v = e x - V'ᗮ.starProjection (e x) := hvx
      rw [map_sub, LinearEquiv.apply_symm_apply, map_neg, hvx', neg_sub]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe, h2]
      using V.neg_mem hv
  · intro v hv
    rw [← hinner]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact (Submodule.mem_orthogonal _ _).mp (V'ᗮ.starProjection_apply_mem (e x)) _
      (Submodule.mem_map_of_mem hv)

namespace Interaction

section Ring

open Fin.CommRing

variable {k N : ℕ} [NeZero N] {α : Type*} [Fintype α] [DecidableEq α]

/-- The Hamiltonian on the ring is additive in the local operator. -/
theorem hamiltonian_translationInvariant_add (h h' : Matrix (Fin k → α) (Fin k → α) ℂ) :
    (translationInvariant N (h + h')).hamiltonian =
      (translationInvariant N h).hamiltonian + (translationInvariant N h').hamiltonian := by
  by_cases hk : k ≤ N
  · simp only [hamiltonian_translationInvariant_of_le _ hk, placeAlong_add, Finset.sum_add_distrib]
  · simp only [hamiltonian_translationInvariant_of_not_le _ hk, add_zero]

/-- The Hamiltonian on the ring of the adjoint. -/
theorem hamiltonian_translationInvariant_conjTranspose (h : Matrix (Fin k → α) (Fin k → α) ℂ) :
    (translationInvariant N hᴴ).hamiltonian = (translationInvariant N h).hamiltonianᴴ := by
  by_cases hk : k ≤ N
  · simp only [hamiltonian_translationInvariant_of_le _ hk, placeAlong_conjTranspose,
      conjTranspose_sum]
  · simp only [hamiltonian_translationInvariant_of_not_le _ hk, conjTranspose_zero]

/-- A product operator `u ⊗ ⋯ ⊗ u` intertwines the terms when it intertwines the local
operators. -/
theorem piKronecker_mul_translationInvariant_term {h h' : Matrix (Fin k → α) (Fin k → α) ℂ}
    {u : Matrix α α ℂ}
    (hu : (piKronecker fun _ : Fin k ↦ u) * h' = h * piKronecker fun _ : Fin k ↦ u) (i : Fin N) :
    (piKronecker fun _ : Fin N ↦ u) * (translationInvariant N h').term i =
      (translationInvariant N h).term i * piKronecker fun _ : Fin N ↦ u := by
  by_cases hk : k ≤ N
  · rw [translationInvariant_term_of_le _ hk, translationInvariant_term_of_le _ hk]
    exact piKronecker_mul_placeAlong (X := fun _ ↦ α) (ringWindow hk i) (fun _ ↦ u) hu
  · rw [translationInvariant_term_of_not_le _ hk, translationInvariant_term_of_not_le _ hk,
      mul_zero, zero_mul]

/-- Conjugating the local operator by a product unitary `u ⊗ ⋯ ⊗ u` conjugates the Hamiltonian on
the ring by the product of `u` over the ring. -/
theorem hamiltonian_translationInvariant_piKronecker_conj {h : Matrix (Fin k → α) (Fin k → α) ℂ}
    {u : Matrix α α ℂ} (hu : u ∈ unitaryGroup α ℂ) :
    (translationInvariant N ((piKronecker fun _ : Fin k ↦ u) * h *
        (piKronecker fun _ : Fin k ↦ u)ᴴ)).hamiltonian =
      (piKronecker fun _ : Fin N ↦ u) * (translationInvariant N h).hamiltonian *
        (piKronecker fun _ : Fin N ↦ u)ᴴ := by
  have hk := piKronecker_mem_unitaryGroup (fun _ : Fin k ↦ hu)
  have hN := piKronecker_mem_unitaryGroup (fun _ : Fin N ↦ hu)
  have h1 : (piKronecker fun _ : Fin N ↦ u) * (translationInvariant N h).hamiltonian =
      (translationInvariant N ((piKronecker fun _ : Fin k ↦ u) * h *
        (piKronecker fun _ : Fin k ↦ u)ᴴ)).hamiltonian * piKronecker fun _ : Fin N ↦ u := by
    rw [LocalInteraction.hamiltonian, LocalInteraction.hamiltonian, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ piKronecker_mul_translationInvariant_term ?_ i
    rw [mul_assoc, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hk, mul_one]
  rw [h1, mul_assoc (translationInvariant N _).hamiltonian,
    ← star_eq_conjTranspose (piKronecker fun _ : Fin N ↦ u),
    Unitary.mul_star_self_of_mem hN, mul_one]

end Ring

variable {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The operators on `k` sites whose translates sum to zero on every ring. -/
private def ringNull (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Submodule ℂ (Matrix (Fin k → α) (Fin k → α) ℂ) where
  carrier := {h | ∀ (N : ℕ) [NeZero N], (translationInvariant N h).hamiltonian = 0}
  zero_mem' N _ := by
    simpa using hamiltonian_translationInvariant_smul (N := N) 0
      (0 : Matrix (Fin k → α) (Fin k → α) ℂ)
  add_mem' ha hb N _ := by rw [hamiltonian_translationInvariant_add, ha, hb, add_zero]
  smul_mem' c _ ha N _ := by rw [hamiltonian_translationInvariant_smul, ha, smul_zero]

private theorem conjTranspose_mem_ringNull {h : Matrix (Fin k → α) (Fin k → α) ℂ}
    (hh : h ∈ ringNull k α) : hᴴ ∈ ringNull k α := fun N _ ↦ by
  rw [hamiltonian_translationInvariant_conjTranspose, hh N, conjTranspose_zero]

private theorem conj_mem_ringNull {h : Matrix (Fin k → α) (Fin k → α) ℂ} {u : Matrix α α ℂ}
    (hu : u ∈ unitaryGroup α ℂ) (hh : h ∈ ringNull k α) :
    (piKronecker fun _ : Fin k ↦ u) * h * (piKronecker fun _ : Fin k ↦ u)ᴴ ∈ ringNull k α :=
  fun N _ ↦ by rw [hamiltonian_translationInvariant_piKronecker_conj hu, hh N, mul_zero, zero_mul]

/-- **A symmetric local operator for symmetric Hamiltonians.** There is a linear map `S` on the
operators on `k` sites with the following properties. The translates of `S h` have the same
Hamiltonian as those of `h` on every ring. If `h` is Hermitian, so is `S h`. If a unitary `u` is
such that the products of `u` over the sites commute with the Hamiltonians of `h` on all rings, then
`S h` commutes with `u ⊗ ⋯ ⊗ u`. -/
theorem exists_symmetric_representative (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ S : Matrix (Fin k → α) (Fin k → α) ℂ →ₗ[ℂ] Matrix (Fin k → α) (Fin k → α) ℂ,
      ∀ h : Matrix (Fin k → α) (Fin k → α) ℂ,
        (∀ (N : ℕ) [NeZero N], (translationInvariant N (S h)).hamiltonian =
          (translationInvariant N h).hamiltonian) ∧
        (h.IsHermitian → (S h).IsHermitian) ∧
        ∀ u ∈ unitaryGroup α ℂ,
          (∀ (N : ℕ) [NeZero N], Commute (translationInvariant N h).hamiltonian
            (piKronecker fun _ : Fin N ↦ u)) →
          Commute (S h) (piKronecker fun _ : Fin k ↦ u) := by
  obtain ⟨S, hS⟩ := exists_linearMap_trace_conjTranspose_mul_eq_zero (ringNull k α)
  -- an operator in the subspace and in its orthogonal complement vanishes
  have key {x : Matrix (Fin k → α) (Fin k → α) ℂ} (hx : x ∈ ringNull k α)
      (hx' : ∀ v ∈ ringNull k α, trace (vᴴ * x) = 0) : x = 0 :=
    trace_conjTranspose_mul_self_eq_zero_iff.mp (hx' x hx)
  refine ⟨S, fun h ↦ ⟨fun N _ ↦ ?_, fun hh ↦ ?_, fun u hu hc ↦ ?_⟩⟩
  · have h1 := (hS h).1 N
    rwa [sub_eq_add_neg, ← neg_one_smul ℂ h, hamiltonian_translationInvariant_add,
      hamiltonian_translationInvariant_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h1
  · refine sub_eq_zero.mp (key ?_ fun v hv ↦ ?_)
    · have h1 := (ringNull k α).sub_mem (conjTranspose_mem_ringNull (hS h).1) (hS h).1
      rwa [conjTranspose_sub, hh.eq, sub_sub_sub_cancel_right] at h1
    · rw [mul_sub, trace_sub, (hS h).2 v hv, sub_zero, ← conjTranspose_mul, trace_conjTranspose,
        trace_mul_comm]
      have h1 := (hS h).2 _ (conjTranspose_mem_ringNull hv)
      rw [conjTranspose_conjTranspose] at h1
      rw [h1, star_zero]
  · set w := piKronecker fun _ : Fin k ↦ u
    have hw : w ∈ unitaryGroup (Fin k → α) ℂ := piKronecker_mem_unitaryGroup (fun _ ↦ hu)
    have hw1 : wᴴ * w = 1 := Unitary.star_mul_self_of_mem hw
    have hhw : w * h * wᴴ - h ∈ ringNull k α := fun N _ ↦ by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ h, hamiltonian_translationInvariant_add,
        hamiltonian_translationInvariant_smul, neg_one_smul,
        hamiltonian_translationInvariant_piKronecker_conj hu, ← (hc N).eq, mul_assoc,
        ← star_eq_conjTranspose,
        Unitary.mul_star_self_of_mem (piKronecker_mem_unitaryGroup fun _ ↦ hu), mul_one,
        add_neg_cancel]
    have h2 : w * S h * wᴴ - S h = 0 := by
      refine key ?_ fun v hv ↦ ?_
      · have h1 := (ringNull k α).add_mem
          ((ringNull k α).sub_mem (conj_mem_ringNull hu (hS h).1) (hS h).1) hhw
        convert h1 using 1
        noncomm_ring
      · have h1 := conj_mem_ringNull (Unitary.star_mem hu) hv
        have hw' : (piKronecker fun _ : Fin k ↦ star u) = wᴴ := (conjTranspose_piKronecker _).symm
        have h3 := (hS h).2 _ h1
        rw [hw', conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_mul,
          conjTranspose_conjTranspose] at h3
        rw [mul_sub, trace_sub, (hS h).2 v hv, sub_zero, ← h3, ← mul_assoc, trace_mul_comm]
        simp only [mul_assoc]
    have h3 : w * S h = S h * w := by
      rw [sub_eq_zero] at h2
      conv_rhs => rw [← h2, mul_assoc (w * S h), hw1, mul_one]
    exact h3.symm

end Interaction

end ManyBody
