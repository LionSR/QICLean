/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.RingZeroModes
import QICLean.ManyBody.Hamiltonian.Motzkin.RingEntropy

/-!
# A translation-invariant counterexample with a uniform chiral operator

Karle, Serbyn and Michailidis, arXiv:2102.13633, consider translation-invariant chains with
periodic boundary conditions, a chiral operator `Π = ∏ Zᵢ` that acts in the same way on every site,
and inversion symmetry. This file refutes the conjecture of their introduction in that setting,
with three differences: the inversion is combined with one permutation of the basis of a site, the
same at every site; the length of the ring is odd; and the two-site term depends on the length.

The nullspace is not caused by a tensor factor on which the Hamiltonian acts trivially. Its
dimension comes from bits that are conserved at every site and set the strengths of the terms: the
spectrum depends on them, but the kernel of a sum of positive terms does not depend on the
positive strengths.

**What is not refuted.** On a ring of even length `L`, a chiral operator `Π = ⊗ π` with `π ^ 2 = 1`
forces zero modes, since the trace of `Π` times the rotation by `L / 2` sites is a positive
number. The example avoids this by the odd length. The conjecture for even rings with a
uniform chiral involution, for spin `1/2`, and for generic Hamiltonians is not settled here.

## Main results

* `Motzkin.chiral_ringChain`, `Motzkin.reflection_ringChain` — the symmetries. The invariance under
  rotations is `ManyBody.Interaction.sitePermOp_finRotate_mul_hamiltonian_translationInvariant`.
* `Motzkin.exists_ringChain` — the properties of the counterexample.
* `ManyBody.not_ringAreaLawZeroModeConjecture` — the refutation.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody

/-- **The conjecture on translation-invariant rings with a uniform chiral operator.** Along a
sequence of ring lengths `L p`, let `h p` be Hermitian operators on two neighbouring sites with
bounded norms, whose translates have a sum with nullspace of dimension at least `2 ^ (c L p)`,
`c > 0`. Suppose that involutions `π` and `ρ` of the basis of a site, the same for all sites and all
lengths, give a chiral operator `⊗ π` that anticommutes with each Hamiltonian and an inversion,
the reversal of the ring followed by `⊗ ρ`, that commutes with it. Then there are normalized zero
modes with uniformly bounded half-ring entropy. arXiv:2102.13633, introduction and Section
"Exponentially degenerate nullspace". -/
def RingAreaLawZeroModeConjecture : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (L : ℕ → ℕ) [∀ p, NeZero (L p)]
    (h : ℕ → Matrix (Fin 2 → A) (Fin 2 → A) ℂ) (J c : ℝ) (π ρ : Equiv.Perm A),
    StrictMono L → 0 < c → π * π = 1 → ρ * ρ = 1 →
    (∀ p, (h p).IsHermitian) → (∀ p, ‖h p‖ ≤ J) →
    (∀ p, (2 : ℝ) ^ (c * L p) ≤ Module.finrank ℂ
      (groundSpace (Interaction.translationInvariant (L p) (h p)).hamiltonian 0)) →
    (∀ p, (onSitePerm fun _ : Fin (L p) ↦ π).permMatrix ℂ *
        (Interaction.translationInvariant (L p) (h p)).hamiltonian =
      -((Interaction.translationInvariant (L p) (h p)).hamiltonian *
        (onSitePerm fun _ : Fin (L p) ↦ π).permMatrix ℂ)) →
    (∀ p, Commute (((onSitePerm fun _ : Fin (L p) ↦ ρ) * reversal (L p) A).permMatrix ℂ)
      (Interaction.translationInvariant (L p) (h p)).hamiltonian) →
    ∃ C : ℝ, ∀ p, ∃ Ψ ∈ groundSpace (Interaction.translationInvariant (L p) (h p)).hamiltonian 0,
      ‖Ψ‖ = 1 ∧ regionEntropy Ψ (interval (L p) 0 (L p / 2)) ≤ C

end ManyBody

namespace Motzkin

open Letter
open Fin.CommRing

variable {p : ℕ}

/-! ### Symmetries -/

/-- The flip of the sign on the basis of a site. -/
def ringFlip : Equiv.Perm RingSite where
  toFun a := (a.1, ⟨!a.2.s, a.2.d, a.2.q⟩)
  invFun a := (a.1, ⟨!a.2.s, a.2.d, a.2.q⟩)
  left_inv a := by simp
  right_inv a := by simp

/-- The exchange of the two layers and of opening and closing brackets on the basis of a site. -/
def ringReflect : Equiv.Perm RingSite where
  toFun a := ((a.1.2.flip, a.1.1.flip), a.2)
  invFun a := ((a.1.2.flip, a.1.1.flip), a.2)
  left_inv a := by simp
  right_inv a := by simp

theorem bondSign_flip (a b : RingLabel) :
    bondSign ⟨!a.s, a.d, a.q⟩ ⟨!b.s, b.d, b.q⟩ = -bondSign a b := by
  obtain ⟨s, d, q⟩ := a
  obtain ⟨s', d', q'⟩ := b
  cases s <;> cases s' <;> simp [bondSign, sg]

theorem ringDiagonal_flip (t : ℝ) (a b : RingLabel) :
    ringDiagonal p t ⟨!a.s, a.d, a.q⟩ ⟨!b.s, b.d, b.q⟩ = -ringDiagonal p t a b := by
  have h1 (a : RingLabel) : ringField p t ⟨!a.s, a.d, a.q⟩ = -ringField p t a := by
    have h3 : sg (!a.s) = -sg a.s := by cases a.s <;> simp [sg]
    rw [ringField, ringField, h3]
    push_cast
    ring
  have h2 : bondChange ⟨!a.s, a.d, a.q⟩ ⟨!b.s, b.d, b.q⟩ = -bondChange a b := by
    simp only [bondChange, bondSign_flip]
    split_ifs <;> simp
  simp only [ringDiagonal, h1, h2]
  push_cast
  ring

/-- The two-site operator is odd under the flip of the signs. -/
theorem ringMatrix_flip (t : ℝ) (x y : Fin 2 → RingSite) :
    ringMatrix p t (fun u ↦ ringFlip (x u)) (fun u ↦ ringFlip (y u)) = -ringMatrix p t x y := by
  have hlab : ((fun u ↦ (ringFlip (x u)).2) = fun u ↦ (ringFlip (y u)).2) ↔
      (fun u ↦ (x u).2) = fun u ↦ (y u).2 := by
    simp only [funext_iff]
    refine forall_congr' fun u ↦ ?_
    simp only [ringFlip, Equiv.coe_fn_mk, RingLabel.mk.injEq, Bool.not_inj_iff]
    exact ⟨fun h ↦ RingLabel.ext h.1 h.2.1 h.2.2, fun h ↦ by rw [h]; simp⟩
  have hK (e : Fin 2 → RingLabel) (u v : Fin 2 → Letter × Letter) :
      (((bondSign ⟨!(e 0).s, (e 0).d, (e 0).q⟩ ⟨!(e 1).s, (e 1).d, (e 1).q⟩ *
          strength (e 0).q (e 1).q : ℝ) : ℂ) • twoLayers (e 0).d (e 1).d +
        (ringDiagonal p t ⟨!(e 0).s, (e 0).d, (e 0).q⟩ ⟨!(e 1).s, (e 1).d, (e 1).q⟩ : ℂ) • 1) u v =
      -(((bondSign (e 0) (e 1) * strength (e 0).q (e 1).q : ℝ) : ℂ) •
          twoLayers (e 0).d (e 1).d + (ringDiagonal p t (e 0) (e 1) : ℂ) • 1) u v := by
    rw [bondSign_flip, ringDiagonal_flip]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  change (if (fun u ↦ (ringFlip (x u)).2) = fun u ↦ (ringFlip (y u)).2 then _ else 0) =
    -(if (fun u ↦ (x u).2) = fun u ↦ (y u).2 then _ else 0)
  by_cases h : (fun u ↦ (x u).2) = fun u ↦ (y u).2
  · rw [ite_eq_left h, ite_eq_left (hlab.mpr h)]
    exact hK (fun u ↦ (x u).2) _ _
  · rw [ite_eq_right h, ite_eq_right (hlab.not.mpr h), neg_zero]

theorem layerMatrix_reflect (wall : Bool) (x y : Fin 2 → Letter) :
    layerMatrix wall (reflectPair x) (reflectPair y) = layerMatrix wall x y := by
  have hdu (a : Letter) : a.flip.isDown = a.isUp ∧ a.flip.isUp = a.isDown := by
    cases a <;> simp [Letter.flip, Letter.isDown, Letter.isUp]
  have hinj : reflectPair x = reflectPair y ↔ x = y := by
    have := reflectPair_eq_iff x (y 0) (y 1)
    rw [show (![(y 1).flip, (y 0).flip] : Fin 2 → Letter) = reflectPair y from rfl] at this
    rw [this]
    simp [funext_iff, Fin.forall_fin_two]
  cases wall with
  | true =>
    simp only [layerMatrix, ite_true, wallMatrix, diagonal_apply, hinj]
    simp only [reflectPair, cons_val_zero, cons_val_one, hdu]
    split_ifs <;> simp
  | false =>
    have h := bondMatrix_reflect false false x y
    simpa [bondMatrix, leftEdge, rightEdge, layerMatrix, moveMatrix] using h

theorem ringDiagonal_comm (t : ℝ) (a b : RingLabel) :
    ringDiagonal p t b a = ringDiagonal p t a b := by
  have h : bondChange b a = bondChange a b := by
    obtain ⟨s, d, q⟩ := a
    obtain ⟨s', d', q'⟩ := b
    cases s <;> cases s' <;> cases d <;> cases d' <;> rfl
  rw [ringDiagonal, ringDiagonal, h, add_comm (ringField p t b)]

/-- The two-site operator is invariant under the reflection of the bond combined with
`ringReflect`. -/
theorem ringMatrix_reflect (t : ℝ) (x y : Fin 2 → RingSite) :
    ringMatrix p t (fun u ↦ ringReflect (x u.rev)) (fun u ↦ ringReflect (y u.rev)) =
      ringMatrix p t x y := by
  have hlab : ((fun u : Fin 2 ↦ (ringReflect (x u.rev)).2) = fun u ↦ (ringReflect (y u.rev)).2) ↔
      (fun u ↦ (x u).2) = fun u ↦ (y u).2 := by
    simp only [funext_iff, Fin.forall_fin_two]
    exact and_comm
  have hsign (a b : RingLabel) : bondSign b a = bondSign a b := by
    obtain ⟨s, d, q⟩ := a
    obtain ⟨s', d', q'⟩ := b
    cases s <;> cases s' <;> rfl
  have hstr (q q' : Bool) : strength q' q = strength q q' := by unfold strength; ring
  have hlayers (d d' : Bool) (u v : Fin 2 → Letter × Letter) :
      twoLayers d' d (fun i ↦ ((u i.rev).2.flip, (u i.rev).1.flip))
        (fun i ↦ ((v i.rev).2.flip, (v i.rev).1.flip)) = twoLayers d d' u v := by
    have hr (f : Fin 2 → Letter) : (fun i : Fin 2 ↦ (f i.rev).flip) = reflectPair f := by
      funext i
      fin_cases i <;> rfl
    have hf (f g : Fin 2 → Letter) : ((fun i : Fin 2 ↦ (f i.rev).flip) = fun i ↦ (g i.rev).flip) ↔
        f = g := by
      simp only [funext_iff, Fin.forall_fin_two, (Function.Involutive.injective
        Letter.flip_flip).eq_iff]
      exact and_comm
    have h1 : fibred (Equiv.refl _) (fun _ ↦ layerMatrix (!d' && d))
        (fun i ↦ ((u i.rev).2.flip, (u i.rev).1.flip))
        (fun i ↦ ((v i.rev).2.flip, (v i.rev).1.flip)) =
        fibred (Equiv.prodComm _ _) (fun _ ↦ layerMatrix (d && !d')) u v := by
      change (if (fun i : Fin 2 ↦ (u i.rev).1.flip) = (fun i ↦ (v i.rev).1.flip) then
          layerMatrix (!d' && d) (fun i : Fin 2 ↦ (u i.rev).2.flip) (fun i ↦ (v i.rev).2.flip)
            else 0) =
        if (fun i ↦ (u i).1) = (fun i ↦ (v i).1) then
          layerMatrix (d && !d') (fun i ↦ (u i).2) (fun i ↦ (v i).2) else 0
      rw [hr fun i ↦ (u i).2, hr fun i ↦ (v i).2, layerMatrix_reflect, Bool.and_comm]
      exact if_congr (hf (fun i ↦ (u i).1) fun i ↦ (v i).1) rfl rfl
    have h2 : fibred (Equiv.prodComm _ _) (fun _ ↦ layerMatrix (d' && !d))
        (fun i ↦ ((u i.rev).2.flip, (u i.rev).1.flip))
        (fun i ↦ ((v i.rev).2.flip, (v i.rev).1.flip)) =
        fibred (Equiv.refl _) (fun _ ↦ layerMatrix (!d && d')) u v := by
      change (if (fun i : Fin 2 ↦ (u i.rev).2.flip) = (fun i ↦ (v i.rev).2.flip) then
          layerMatrix (d' && !d) (fun i : Fin 2 ↦ (u i.rev).1.flip) (fun i ↦ (v i.rev).1.flip)
            else 0) =
        if (fun i ↦ (u i).2) = (fun i ↦ (v i).2) then
          layerMatrix (!d && d') (fun i ↦ (u i).1) (fun i ↦ (v i).1) else 0
      rw [hr fun i ↦ (u i).1, hr fun i ↦ (v i).1, layerMatrix_reflect, Bool.and_comm]
      exact if_congr (hf (fun i ↦ (u i).2) fun i ↦ (v i).2) rfl rfl
    rw [twoLayers, twoLayers, Matrix.add_apply, Matrix.add_apply, h1, h2, add_comm]
  have hone (u v : Fin 2 → Letter × Letter) :
      (1 : Matrix (Fin 2 → Letter × Letter) (Fin 2 → Letter × Letter) ℂ)
        (fun i ↦ ((u i.rev).2.flip, (u i.rev).1.flip))
        (fun i ↦ ((v i.rev).2.flip, (v i.rev).1.flip)) =
      (1 : Matrix (Fin 2 → Letter × Letter) (Fin 2 → Letter × Letter) ℂ) u v := by
    have hiff : ((fun i : Fin 2 ↦ ((u i.rev).2.flip, (u i.rev).1.flip)) =
        fun i ↦ ((v i.rev).2.flip, (v i.rev).1.flip)) ↔ u = v := by
      simp only [funext_iff, Fin.forall_fin_two, Prod.ext_iff, (Function.Involutive.injective
        Letter.flip_flip).eq_iff]
      exact ⟨fun h ↦ ⟨h.2.symm, h.1.symm⟩, fun h ↦ ⟨h.2.symm, h.1.symm⟩⟩
    exact (Matrix.one_apply (n := Fin 2 → Letter × Letter)).trans
      ((if_congr hiff rfl rfl).trans (Matrix.one_apply (n := Fin 2 → Letter × Letter)).symm)
  change (if (fun u : Fin 2 ↦ (ringReflect (x u.rev)).2) = (fun u ↦ (ringReflect (y u.rev)).2) then
      _ else 0) = if (fun u ↦ (x u).2) = (fun u ↦ (y u).2) then _ else 0
  refine if_congr hlab ?_ rfl
  have hK (e : Fin 2 → RingLabel) (u v : Fin 2 → Letter × Letter) :
      (((bondSign (e 1) (e 0) * strength (e 1).q (e 0).q : ℝ) : ℂ) • twoLayers (e 1).d (e 0).d +
        (ringDiagonal p t (e 1) (e 0) : ℂ) • 1) (fun i ↦ ((u i.rev).2.flip, (u i.rev).1.flip))
          (fun i ↦ ((v i.rev).2.flip, (v i.rev).1.flip)) =
      (((bondSign (e 0) (e 1) * strength (e 0).q (e 1).q : ℝ) : ℂ) • twoLayers (e 0).d (e 1).d +
        (ringDiagonal p t (e 0) (e 1) : ℂ) • 1) u v := by
    simp only [Matrix.add_apply, Matrix.smul_apply, hlayers, hone, hsign (e 0) (e 1),
      hstr (e 0).q (e 1).q, ringDiagonal_comm t (e 0) (e 1)]
  exact hK (fun u ↦ (x u).2) (fun u ↦ (x u).1) fun u ↦ (y u).1

/-- The Hamiltonian as a sum over the bonds of the ring. -/
theorem ringChain_apply (hp : 1 ≤ p) (t : ℝ) (σ τ : Fin (ringLength p) → RingSite) :
    (ringChain p t).hamiltonian σ τ = ∑ j, placeAlong (X := fun _ : Fin (ringLength p) ↦ RingSite)
      (ringBond (two_le_ringLength hp) j) (ringMatrix p t) σ τ := by
  rw [ringChain, Interaction.hamiltonian_translationInvariant_of_le _ (two_le_ringLength hp),
    Matrix.sum_apply]

/-- **Chiral symmetry.** The flip of the sign at every site anticommutes with the Hamiltonian. -/
theorem chiral_ringChain (hp : 1 ≤ p) (t : ℝ) :
    (onSitePerm fun _ : Fin (ringLength p) ↦ ringFlip).permMatrix ℂ *
      (ringChain p t).hamiltonian =
        -((ringChain p t).hamiltonian *
          (onSitePerm fun _ : Fin (ringLength p) ↦ ringFlip).permMatrix ℂ) := by
  refine permMatrix_mul_eq_neg fun σ τ ↦ ?_
  rw [ringChain_apply hp, ringChain_apply hp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [placeAlong_apply (X := fun _ : Fin (ringLength p) ↦ RingSite),
    placeAlong_apply (X := fun _ : Fin (ringLength p) ↦ RingSite)]
  have hinj (v) : onSitePerm (fun _ : Fin (ringLength p) ↦ ringFlip) σ v =
      onSitePerm (fun _ : Fin (ringLength p) ↦ ringFlip) τ v ↔ σ v = τ v :=
    ringFlip.injective.eq_iff
  simp only [hinj]
  split_ifs
  · exact ringMatrix_flip t _ _
  · simp

/-- **Inversion symmetry.** The reversal of the ring followed by `ringReflect` at every site
commutes with the Hamiltonian. -/
theorem reflection_ringChain (hp : 1 ≤ p) (t : ℝ) :
    Commute (((onSitePerm fun _ : Fin (ringLength p) ↦ ringReflect) *
      reversal (ringLength p) RingSite).permMatrix ℂ) (ringChain p t).hamiltonian := by
  have hN := two_le_ringLength hp
  refine commute_permMatrix fun σ τ ↦ ?_
  rw [ringChain_apply hp, ringChain_apply hp]
  refine Fintype.sum_equiv ((Equiv.addRight 1).trans Fin.revPerm) _ _ fun j ↦ ?_
  set j' : Fin (ringLength p) := (j + 1).rev with hj'
  have hrev : j' + 1 = j.rev := by
    have h1 := val_add_one_sub hN j 0
    have h2 := val_add_one_sub hN j' 0
    simp only [sub_zero] at h1 h2
    refine Fin.ext ?_
    have h3 : j'.val = ringLength p - ((j + 1).val + 1) := Fin.val_rev _
    have h4 := j.isLt
    rw [Fin.val_rev, h2]
    split_ifs at h1 h2 ⊢ <;> omega
  have hsite (σ : Fin (ringLength p) → RingSite) (v : Fin (ringLength p)) :
      ((onSitePerm fun _ : Fin (ringLength p) ↦ ringReflect) *
        reversal (ringLength p) RingSite) σ v = ringReflect (σ v.rev) := rfl
  have hbond (σ : Fin (ringLength p) → RingSite) :
      (fun u ↦ ((onSitePerm fun _ : Fin (ringLength p) ↦ ringReflect) *
        reversal (ringLength p) RingSite) σ (ringBond hN j u)) =
      fun u : Fin 2 ↦ ringReflect ((fun i ↦ σ (ringBond hN j' i)) u.rev) := by
    funext u
    rw [hsite]
    fin_cases u
    · change ringReflect (σ (ringBond hN j 0).rev) = ringReflect (σ (ringBond hN j' 1))
      rw [ringBond_zero, ringBond_one, hrev]
    · change ringReflect (σ (ringBond hN j 1).rev) = ringReflect (σ (ringBond hN j' 0))
      rw [ringBond_zero, ringBond_one]
  change placeAlong (X := fun _ : Fin (ringLength p) ↦ RingSite) (ringBond hN j) _ _ _ =
    placeAlong (X := fun _ : Fin (ringLength p) ↦ RingSite) (ringBond hN j') _ _ _
  rw [placeAlong_apply (X := fun _ : Fin (ringLength p) ↦ RingSite),
    placeAlong_apply (X := fun _ : Fin (ringLength p) ↦ RingSite)]
  have hiff : (∀ v, (∀ u, ringBond hN j u ≠ v) →
      ((onSitePerm fun _ : Fin (ringLength p) ↦ ringReflect) *
        reversal (ringLength p) RingSite) σ v =
      ((onSitePerm fun _ : Fin (ringLength p) ↦ ringReflect) *
        reversal (ringLength p) RingSite) τ v) ↔
      ∀ v, (∀ u, ringBond hN j' u ≠ v) → σ v = τ v := by
    simp only [hsite, ringReflect.injective.eq_iff, Fin.forall_fin_two, ringBond_zero,
      ringBond_one, hrev]
    constructor
    · intro h v hv
      have := h v.rev ⟨fun h1 ↦ hv.2 (by rw [h1, Fin.rev_rev]), fun h1 ↦ hv.1 (by
        rw [hj', h1, Fin.rev_rev])⟩
      rwa [Fin.rev_rev] at this
    · intro h v hv
      exact h v.rev ⟨fun h1 ↦ hv.2 (Fin.rev_injective h1), fun h1 ↦ hv.1 (Fin.rev_injective h1)⟩
  by_cases h : ∀ v, (∀ u, ringBond hN j' u ≠ v) → σ v = τ v
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    exact (congrArg₂ (ringMatrix p t) (hbond σ) (hbond τ)).trans (ringMatrix_reflect t
      (fun i ↦ σ (ringBond hN j' i)) fun i ↦ τ (ringBond hN j' i))
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hiff.mp h')]

/-! ### Uniform bounds -/

theorem isHermitian_ringMatrix (t : ℝ) : (ringMatrix p t).IsHermitian :=
  isHermitian_fibred _ fun _ ↦
    ((posSemidef_twoLayers _ _).isHermitian.smul (Complex.conj_ofReal _)).add
      (isHermitian_one.smul (Complex.conj_ofReal _))

theorem abs_ringDiagonal_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (a b : RingLabel) :
    |ringDiagonal p t a b| ≤ 2 := by
  have hL : (1 : ℝ) ≤ ringLength p := by
    exact_mod_cast (by omega : 1 ≤ 6 * p + 1)
  have hL0 : (0 : ℝ) < ringLength p := one_pos.trans_le hL
  have hLp : ((ringLength p : ℕ) : ℝ) = 6 * p + 1 := by push_cast; ring
  have ht : t ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hsg (s : Bool) : |((sg s : ℤ) : ℝ)| = 1 := by cases s <;> simp [sg]
  have hfield (a : RingLabel) : |ringField p t a| ≤ 1 := by
    rw [ringField, abs_div, abs_mul, hsg, one_mul, abs_of_pos hL0, div_le_one hL0]
    refine le_trans ?_ hL
    split_ifs
    · rwa [abs_of_nonneg ht0]
    · rwa [abs_of_nonneg h0]
  have hchange : |changeEnergy p t| ≤ 1 := by
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [changeEnergy, abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 2 * ringLength p by linarith),
      div_le_one (by linarith), abs_of_nonneg (by positivity), hLp]
    nlinarith
  have hbond : |((bondChange a b : ℤ) : ℝ)| ≤ 1 := by
    obtain ⟨s, d, q⟩ := a
    obtain ⟨s', d', q'⟩ := b
    cases s <;> cases s' <;> cases d <;> cases d' <;> simp [bondChange, bondSign, sg]
  rw [ringDiagonal]
  have h2 : |changeEnergy p t * bondChange a b| ≤ 1 := by
    rw [abs_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul hchange hbond (abs_nonneg _) zero_le_one
  have h3 := abs_add_le ((ringField p t a + ringField p t b) / 2)
    (changeEnergy p t * bondChange a b)
  have h4 : |(ringField p t a + ringField p t b) / 2| ≤ 1 := by
    rw [abs_div, abs_two, div_le_one two_pos]
    linarith [abs_add_le (ringField p t a) (ringField p t b), hfield a, hfield b]
  linarith

/-- The two-site operators are bounded uniformly in the length of the ring. -/
theorem exists_norm_ringMatrix_le : ∃ J : ℝ, ∀ (p : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ‖ringMatrix p t‖ ≤ J := by
  set K : Matrix (Fin 2 → RingSite) (Fin 2 → RingSite) ℂ := fibred (Equiv.refl _) fun e ↦
    ((bondSign (e 0) (e 1) * strength (e 0).q (e 1).q : ℝ) : ℂ) • twoLayers (e 0).d (e 1).d
    with hK
  refine ⟨‖K‖ + 2, fun p t h0 h1 ↦ ?_⟩
  have hgen (M : Matrix (Fin 2 → Letter × Letter) (Fin 2 → Letter × Letter) ℂ) (c : ℂ)
      (u v : Fin 2 → Letter × Letter) : (M + c • 1) u v = M u v + if u = v then c else 0 := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
  have hsplit : ringMatrix p t = K + diagonal fun x ↦ (ringDiagonal p t (x 0).2 (x 1).2 : ℂ) := by
    ext x y
    rw [Matrix.add_apply, diagonal_apply]
    change (if (fun u ↦ (x u).2) = (fun u ↦ (y u).2) then _ else 0) =
      (if (fun u ↦ (x u).2) = (fun u ↦ (y u).2) then _ else 0) + _
    by_cases h : (fun u ↦ (x u).2) = fun u ↦ (y u).2
    · rw [ite_eq_left h, ite_eq_left h]
      refine (hgen _ _ _ _).trans (congrArg _ (if_congr ?_ rfl rfl))
      constructor
      · intro h2
        exact funext fun u ↦ Prod.ext (congrFun h2 u) (congrFun h u)
      · rintro rfl
        rfl
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right fun h2 ↦ h (by rw [h2]), add_zero]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_two]
  exact fun x ↦ by simpa using abs_ringDiagonal_le h0 h1 _ _

/-- **The counterexample on translation-invariant rings.** There are a number `J` and
parameters `t p` such that on the ring of `6 p + 1` sites, `p ≥ 1`, the two-site operator is
Hermitian of norm at most `J`, its translates have a nullspace of dimension at least
`2 ^ (6 p + 1)`, and every normalized zero mode has entropy at least `(k - 8) log 2` on the first
`3 p` sites whenever `2 k + 1 ≤ p`. The same involutions of the site basis give the chiral
operator (`Motzkin.chiral_ringChain`) and the inversion (`Motzkin.reflection_ringChain`) for all
lengths. This refutes the statement for all local Hamiltonians in the introduction of
arXiv:2102.13633, and not the statement for generic ones. -/
theorem exists_ringChain : ∃ (J : ℝ) (t : ℕ → ℝ), ∀ p, 1 ≤ p →
    (ringMatrix p (t p)).IsHermitian ∧ ‖ringMatrix p (t p)‖ ≤ J ∧
    2 ^ ringLength p ≤ Module.finrank ℂ (groundSpace (ringChain p (t p)).hamiltonian 0) ∧
    ∀ k, 2 * k + 1 ≤ p → ∀ Ψ ∈ groundSpace (ringChain p (t p)).hamiltonian 0, ‖Ψ‖ = 1 →
      (k - 8 : ℝ) * Real.log 2 ≤ regionEntropy Ψ (interval (ringLength p) 0 (3 * p)) := by
  obtain ⟨J, hJ⟩ := exists_norm_ringMatrix_le
  have h (p : ℕ) : ∃ t : ℝ, 1 ≤ p → 0 < t ∧ t < 1 ∧
      ∀ Ψ : (Fin (ringLength p) → RingSite) → ℂ, (ringChain p t).hamiltonian *ᵥ Ψ = 0 →
        ∀ e : Fin (ringLength p) → RingLabel,
          (∃ x, IsTagged e x ∧ ∀ a b : Fin (ringLength p) → Letter,
            Ψ (fun v ↦ ((a v, b v), e v)) = ringAmp x a b * Ψ fun v ↦ ((flat, flat), e v)) ∨
          ∀ u : Fin (ringLength p) → Letter × Letter, Ψ (fun v ↦ (u v, e v)) = 0 := by
    by_cases hp : 1 ≤ p
    · obtain ⟨t, ht⟩ := exists_ringChain_zeroMode hp
      exact ⟨t, fun _ ↦ ht⟩
    · exact ⟨0, fun h ↦ absurd h hp⟩
  choose t ht using h
  refine ⟨J, t, fun p hp ↦ ⟨isHermitian_ringMatrix _, hJ p _ (ht p hp).1.le (ht p hp).2.1.le,
    two_pow_le_finrank_ringChain hp _, fun k hk Ψ hΨ hnorm ↦ ?_⟩⟩
  refine regionEntropy_ring_ge hk hnorm ((ht p hp).2.2 (WithLp.ofLp Ψ) ?_)
  have h2 := mem_groundSpace_iff_mulVec.mp hΨ
  rwa [Complex.ofReal_zero, zero_smul] at h2

end Motzkin

/-- **The conjecture fails on translation-invariant rings with a uniform chiral operator.** The
lengths of the counterexample are odd. The statement for generic local Hamiltonians in the
discussion section of arXiv:2102.13633 is not refuted. -/
theorem ManyBody.not_ringAreaLawZeroModeConjecture : ¬ RingAreaLawZeroModeConjecture := by
  intro h
  obtain ⟨J, t, hJ⟩ := Motzkin.exists_ringChain
  obtain ⟨C, hC⟩ := h Motzkin.RingSite (fun p ↦ Motzkin.ringLength (p + 1))
    (fun p ↦ Motzkin.ringMatrix (p + 1) (t (p + 1))) J 1 Motzkin.ringFlip Motzkin.ringReflect
    (fun p q hpq ↦ by change 6 * (p + 1) + 1 < 6 * (q + 1) + 1; omega) one_pos
    (Equiv.ext Motzkin.ringFlip.left_inv) (Equiv.ext Motzkin.ringReflect.left_inv)
    (fun p ↦ (hJ (p + 1) (by omega)).1) (fun p ↦ (hJ (p + 1) (by omega)).2.1)
    (fun p ↦ by
      rw [one_mul, Real.rpow_natCast]; exact_mod_cast (hJ (p + 1) (by omega)).2.2.1)
    (fun p ↦ Motzkin.chiral_ringChain (p := p + 1) (by omega) _)
    (fun p ↦ Motzkin.reflection_ringChain (p := p + 1) (by omega) _)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / Real.log 2 + 8)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Ψ, hΨ, hnorm, hS⟩ := hC (2 * k)
  rw [show Motzkin.ringLength (2 * k + 1) / 2 = 3 * (2 * k + 1) by
    rw [Motzkin.ringLength]; omega] at hS
  have h1 := (hJ (2 * k + 1) (by omega)).2.2.2 k le_rfl Ψ hΨ hnorm
  have h2 : C / Real.log 2 < k - 8 := by linarith
  rw [div_lt_iff₀ hlog] at h2
  linarith
