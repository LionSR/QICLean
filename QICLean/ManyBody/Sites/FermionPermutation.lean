/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.FermionNet
public import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.NoncommRing

/-!
# Permutations of fermionic modes

The permutation of the tensor factors of a system of fermionic modes does not map the annihilation
operator `c_a` to `c_{s(a)}`, because of the signs of the Jordan–Wigner representation. The
exchange of two modes `a ≠ b` is implemented by `W = 1 - (c_a - c_b)† (c_a - c_b)`: the operator
`d = (c_a - c_b) / √2` is again a fermionic mode, and `W = 1 - 2 d† d` is a self-adjoint unitary
operator which changes the sign of `d` and commutes with `c_a + c_b` and with the other modes. The
products of these operators implement all permutations. They are even, and they map the operators of
a set of modes to the operators of its image. A translation of a lattice is the case of a
permutation of the modes over a permutation of the sites.

## Main definitions

* `ManyBody.modeSwap` — the operator `1 - (c_a - c_b)† (c_a - c_b)`.

## Main results

* `ManyBody.exists_conj_annihilation_eq` — every permutation of the modes is implemented by an
  even unitary operator.
* `ManyBody.conj_mem_siteEvenAlgebra_image_iff` — such an operator maps the even algebra of a region
  onto the even algebra of its image.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec:setup`, and arXiv:2001.06458,
  Section `sec: flsm`, for the translations of lattice systems.
-/

@[expose] public section

open Matrix

namespace ManyBody

section Modes

variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]

/-- The operator `1 - (c_a - c_b)† (c_a - c_b)`, which exchanges the modes `a` and `b`. -/
noncomputable def modeSwap (a b : α) : Matrix (α → Fin 2) (α → Fin 2) ℂ :=
  1 - (annihilation a - annihilation b)ᴴ * (annihilation a - annihilation b)

theorem isHermitian_modeSwap (a b : α) : (modeSwap a b).IsHermitian := by
  simp [modeSwap, IsHermitian]

private theorem sub_mul_self (a b : α) :
    (annihilation a - annihilation b) * (annihilation a - annihilation b) = 0 := by
  have h := annihilation_mul_annihilation_add a b
  rw [sub_mul, mul_sub, mul_sub, annihilation_mul_self, annihilation_mul_self, zero_sub, sub_zero,
    ← neg_add', h, neg_zero]

private theorem sub_mul_conjTranspose {a b : α} (hab : a ≠ b) :
    (annihilation a - annihilation b) * (annihilation a - annihilation b)ᴴ =
      2 - (annihilation a - annihilation b)ᴴ * (annihilation a - annihilation b) := by
  have h1 := annihilation_mul_creation_of_ne hab
  have h2 := annihilation_mul_creation_of_ne hab.symm
  have h3 := annihilation_mul_creation_add_self a
  have h4 := annihilation_mul_creation_add_self b
  rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, h1, h2, eq_sub_of_add_eq h3,
    eq_sub_of_add_eq h4,
    show (2 : Matrix (α → Fin 2) (α → Fin 2) ℂ) = 1 + 1 from one_add_one_eq_two.symm]
  noncomm_ring

/-- The exchange operator squares to the identity. -/
theorem modeSwap_mul_self {a b : α} (hab : a ≠ b) : modeSwap a b * modeSwap a b = 1 := by
  obtain ⟨D, hD⟩ : ∃ D, D = annihilation a - annihilation b := ⟨_, rfl⟩
  have h1 : D * D = 0 := hD ▸ sub_mul_self a b
  have h2 : D * Dᴴ = 2 - Dᴴ * D := hD ▸ sub_mul_conjTranspose hab
  have h3 : Dᴴ * D * (Dᴴ * D) = 2 * (Dᴴ * D) := by
    calc _ = Dᴴ * (D * Dᴴ) * D := by simp only [mul_assoc]
      _ = 2 * (Dᴴ * D) - Dᴴ * Dᴴ * (D * D) := by rw [h2]; noncomm_ring
      _ = _ := by rw [h1, mul_zero, sub_zero]
  rw [modeSwap, ← hD, sub_mul, mul_sub, mul_sub, h3]
  noncomm_ring

/-- The exchange operator is even. -/
theorem commute_fermionParity_modeSwap (a b : α) : Commute fermionParity (modeSwap a b) := by
  refine (Commute.one_right _).sub_right ?_
  have h1 : fermionParity * (annihilation a - annihilation b) =
      -((annihilation a - annihilation b) * fermionParity) := by
    rw [mul_sub, sub_mul, fermionParity_mul_annihilation, fermionParity_mul_annihilation]
    abel
  have h2 : fermionParity * (annihilation a - annihilation b)ᴴ =
      -((annihilation a - annihilation b)ᴴ * fermionParity) := by
    rw [conjTranspose_sub, mul_sub, sub_mul, fermionParity_mul_creation,
      fermionParity_mul_creation]
    abel
  rw [Commute, SemiconjBy, ← mul_assoc, h2, neg_mul, mul_assoc, h1, mul_neg, neg_neg, mul_assoc]

/-- The exchange operator maps `c_a` to `c_b`. -/
theorem modeSwap_mul_annihilation {a b : α} (hab : a ≠ b) :
    modeSwap a b * annihilation a = annihilation b * modeSwap a b := by
  obtain ⟨D, hD⟩ : ∃ D, D = annihilation a - annihilation b := ⟨_, rfl⟩
  have h1 : D * D = 0 := hD ▸ sub_mul_self a b
  have h2 : D * Dᴴ = 2 - Dᴴ * D := hD ▸ sub_mul_conjTranspose hab
  have h3 : D * annihilation a = -(annihilation a * D) := by
    rw [eq_neg_iff_add_eq_zero, hD, sub_mul, mul_sub, annihilation_mul_self]
    have := annihilation_mul_annihilation_add a b
    linear_combination (norm := noncomm_ring) -this
  have h4 : Dᴴ * annihilation a = 1 - annihilation a * Dᴴ := by
    have h5 := annihilation_mul_creation_of_ne hab
    have h6 := annihilation_mul_creation_add_self a
    rw [hD, conjTranspose_sub, sub_mul, mul_sub, h5, ← h6]
    noncomm_ring
  have h5 : Dᴴ * D * annihilation a = -D + annihilation a * (Dᴴ * D) := by
    rw [mul_assoc, h3, mul_neg, ← mul_assoc, h4]
    noncomm_ring
  have h6 : D * (Dᴴ * D) = 2 * D := by
    rw [← mul_assoc, h2, sub_mul, mul_assoc, h1, mul_zero, sub_zero]
  have hb : annihilation b = annihilation a - D := by rw [hD]; abel
  rw [modeSwap, ← hD, sub_mul, one_mul, h5, hb, mul_sub, mul_one, sub_mul, h6]
  noncomm_ring

/-- The exchange operator commutes with the other modes. -/
theorem modeSwap_mul_annihilation_of_ne {a b c : α} (ha : c ≠ a) (hb : c ≠ b) :
    modeSwap a b * annihilation c = annihilation c * modeSwap a b := by
  obtain ⟨D, hD⟩ : ∃ D, D = annihilation a - annihilation b := ⟨_, rfl⟩
  have h1 : D * annihilation c = -(annihilation c * D) := by
    rw [hD, sub_mul, mul_sub, eq_neg_of_add_eq_zero_left (annihilation_mul_annihilation_add a c),
      eq_neg_of_add_eq_zero_left (annihilation_mul_annihilation_add b c)]
    abel
  have h2 : Dᴴ * annihilation c = -(annihilation c * Dᴴ) := by
    rw [hD, conjTranspose_sub, sub_mul, mul_sub, annihilation_mul_creation_of_ne ha,
      annihilation_mul_creation_of_ne hb]
    abel
  rw [modeSwap, ← hD, sub_mul, mul_sub, mul_assoc, h1, mul_neg, ← mul_assoc, h2, neg_mul, neg_neg,
    one_mul, mul_one, mul_assoc]

/-- **Permutations of the modes.** For every permutation `s` of the modes there is an even unitary
operator `W` with `W c_a W† = c_{s(a)}` for all `a`. -/
theorem exists_conj_annihilation_eq (s : Equiv.Perm α) :
    ∃ W ∈ unitaryGroup (α → Fin 2) ℂ, Commute fermionParity W ∧
      ∀ a, W * annihilation a * Wᴴ = annihilation (s a) := by
  induction s using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, one_mem _, Commute.one_right _, fun a ↦ by simp⟩
  | swap_mul s a b hab ih =>
    obtain ⟨W, hW, hWP, h⟩ := ih
    have hV : modeSwap a b * modeSwap a b = 1 := modeSwap_mul_self hab
    have hVs : (modeSwap a b)ᴴ = modeSwap a b := isHermitian_modeSwap a b
    refine ⟨modeSwap a b * W, mul_mem (mem_unitaryGroup_iff.mpr ?_) hW,
      (commute_fermionParity_modeSwap a b).mul_right hWP, fun c ↦ ?_⟩
    · rw [star_eq_conjTranspose, hVs, hV]
    · have key (e f : α) (hef : modeSwap a b * annihilation e = annihilation f * modeSwap a b) :
          modeSwap a b * annihilation e * modeSwap a b = annihilation f := by
        rw [hef, mul_assoc, hV, mul_one]
      calc _ = modeSwap a b * (W * annihilation c * Wᴴ) * modeSwap a b := by
            rw [conjTranspose_mul, hVs]
            simp only [mul_assoc]
        _ = _ := by
            rw [h, Equiv.Perm.mul_apply]
            refine key _ _ ?_
            by_cases ha : s c = a
            · rw [ha, Equiv.swap_apply_left, modeSwap_mul_annihilation hab]
            by_cases hb : s c = b
            · have h1 := congrArg conjTranspose (modeSwap_mul_annihilation hab)
              rw [hb, Equiv.swap_apply_right]
              calc _ = modeSwap a b * (annihilation b * modeSwap a b) * modeSwap a b := by
                    simp only [mul_assoc, hV, mul_one]
                _ = _ := by rw [← modeSwap_mul_annihilation hab, ← mul_assoc, hV, one_mul]
            · rw [Equiv.swap_apply_of_ne_of_ne ha hb, modeSwap_mul_annihilation_of_ne ha hb]

variable {W : Matrix (α → Fin 2) (α → Fin 2) ℂ} {s : Equiv.Perm α}

/-- The number operators are permuted. -/
theorem conj_number_eq (hW : W ∈ unitaryGroup (α → Fin 2) ℂ)
    (h : ∀ a, W * annihilation a * Wᴴ = annihilation (s a)) (a : α) :
    W * number a * Wᴴ = number (s a) := by
  have hWW : Wᴴ * W = 1 := mem_unitaryGroup_iff'.mp hW
  rw [number, number, ← h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc _ = W * (annihilation a)ᴴ * 1 * annihilation a * Wᴴ := by simp only [mul_one, mul_assoc]
    _ = _ := by rw [← hWW]; simp only [mul_assoc]

/-- An operator implementing the permutation `s` maps the operators of the modes in `D` to operators
of the modes in `s(D)`. -/
theorem conj_mem_fermionAlgebra_image (hW : W ∈ unitaryGroup (α → Fin 2) ℂ)
    (h : ∀ a, W * annihilation a * Wᴴ = annihilation (s a)) {D : Set α}
    {A : Matrix (α → Fin 2) (α → Fin 2) ℂ} (hA : A ∈ fermionAlgebra D) :
    W * A * Wᴴ ∈ fermionAlgebra (s '' D) := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (α → Fin 2) (α → Fin 2) ℂ) ⟨W, hW⟩
  have hle : fermionAlgebra D ≤ (fermionAlgebra (s '' D)).comap φ.toStarAlgHom := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨a, ha, rfl⟩
    change W * annihilation a * Wᴴ ∈ fermionAlgebra (s '' D)
    rw [h]
    exact annihilation_mem_fermionAlgebra (Set.mem_image_of_mem s ha)
  exact hle hA

/-- The inverse of an operator implementing `s` implements the inverse permutation. -/
theorem conjTranspose_conj_annihilation_eq (hW : W ∈ unitaryGroup (α → Fin 2) ℂ)
    (h : ∀ a, W * annihilation a * Wᴴ = annihilation (s a)) (a : α) :
    Wᴴ * annihilation a * Wᴴᴴ = annihilation (s⁻¹ a) := by
  have hWW : Wᴴ * W = 1 := mem_unitaryGroup_iff'.mp hW
  have h1 := h (s⁻¹ a)
  rw [show s (s⁻¹ a) = a from s.apply_symm_apply a] at h1
  rw [← h1, conjTranspose_conjTranspose]
  calc _ = Wᴴ * W * annihilation (s⁻¹ a) * (Wᴴ * W) := by simp only [mul_assoc]
    _ = _ := by rw [hWW, one_mul, mul_one]

/-- **An even operator implementing `s` maps the even algebra of `D` onto that of `s(D)`.** -/
theorem conj_mem_evenAlgebra_image_iff (hW : W ∈ unitaryGroup (α → Fin 2) ℂ)
    (hWP : Commute fermionParity W) (h : ∀ a, W * annihilation a * Wᴴ = annihilation (s a))
    {D : Set α} {A : Matrix (α → Fin 2) (α → Fin 2) ℂ} :
    W * A * Wᴴ ∈ evenAlgebra (s '' D) ↔ A ∈ evenAlgebra D := by
  have key {V : Matrix (α → Fin 2) (α → Fin 2) ℂ} {t : Equiv.Perm α}
      (hV : V ∈ unitaryGroup (α → Fin 2) ℂ) (hVP : Commute fermionParity V)
      (ht : ∀ a, V * annihilation a * Vᴴ = annihilation (t a)) {D : Set α}
      {A : Matrix (α → Fin 2) (α → Fin 2) ℂ} (hA : A ∈ evenAlgebra D) :
      V * A * Vᴴ ∈ evenAlgebra (t '' D) := by
    have hP : star (fermionParity : Matrix (α → Fin 2) (α → Fin 2) ℂ) = fermionParity :=
      conjTranspose_fermionParity
    have hVP' := hVP.star_star
    rw [hP, star_eq_conjTranspose] at hVP'
    obtain ⟨hA1, hA2⟩ := mem_evenAlgebra.mp hA
    exact mem_evenAlgebra.mpr ⟨conj_mem_fermionAlgebra_image hV ht hA1,
      (hVP.mul_right hA2).mul_right hVP'⟩
  refine ⟨fun hA ↦ ?_, key hW hWP h⟩
  have hWW : Wᴴ * W = 1 := mem_unitaryGroup_iff'.mp hW
  have hP := hWP.star_star
  rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_fermionParity] at hP
  have h1 := key (Unitary.star_mem hW) hP (conjTranspose_conj_annihilation_eq hW h) hA
  rw [star_eq_conjTranspose, conjTranspose_conjTranspose, ← Set.image_comp,
    show (s⁻¹ : Equiv.Perm α) ∘ s = id from funext fun a ↦ s.symm_apply_apply a,
    Set.image_id] at h1
  convert h1 using 1
  calc A = Wᴴ * W * A * (Wᴴ * W) := by rw [hWW, one_mul, mul_one]
    _ = _ := by simp only [mul_assoc]

end Modes

/-- **Translations of lattice fermions.** Let the permutation `s` of the modes lie over the
permutation `t` of the sites. An even unitary operator implementing `s` maps the even algebra of a
region `D` onto the even algebra of `t(D)`. -/
theorem conj_mem_siteEvenAlgebra_image_iff {α V : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder α] [DecidableEq V] (site : α → V) {s : Equiv.Perm α} {t : Equiv.Perm V}
    (hst : ∀ a, site (s a) = t (site a)) {W : Matrix (α → Fin 2) (α → Fin 2) ℂ}
    (hW : W ∈ unitaryGroup (α → Fin 2) ℂ) (hWP : Commute fermionParity W)
    (h : ∀ a, W * annihilation a * Wᴴ = annihilation (s a)) {D : Finset V}
    {A : Matrix (α → Fin 2) (α → Fin 2) ℂ} :
    W * A * Wᴴ ∈ siteEvenAlgebra site (D.image t) ↔ A ∈ siteEvenAlgebra site D := by
  have hD : site ⁻¹' ↑(D.image t) = s '' (site ⁻¹' ↑D) := by
    ext a
    obtain ⟨a, rfl⟩ := s.surjective a
    rw [s.injective.mem_set_image]
    simp [hst]
  rw [siteEvenAlgebra, siteEvenAlgebra, hD]
  exact conj_mem_evenAlgebra_image_iff hW hWP h

end ManyBody
