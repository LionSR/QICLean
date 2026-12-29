/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Repeater.Relays
public import QICLean.Channel.Twirl.ComplementaryWeylTwirl
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Transmission over a maximally entangled link

The ideal channel convention at the beginning of Section I of
arXiv:1602.00401v1 can be implemented with QICLean's maximally entangled
vector `Matrix.omegaVec`. We deduce completeness of the Bell measurement
from `Matrix.sum_weyl_conj`, and keep the corrected Kraus matrix for each
outcome separately. Thus links with different local dimensions and finite
sets of basis labels may be combined in one protocol.
-/

@[expose] public section

noncomputable section
namespace QuantumInfo.Repeater
open Matrix
open scoped Matrix Kronecker

variable {d : ℕ} [NeZero d]

private theorem matrix_unit (M : Matrix (ZMod d) (ZMod d) ℂ)
    (x r y s : ZMod d) :
    (M * single y x (1 : ℂ) * Mᴴ) s r = star (M r x) * M s y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem x (Finset.mem_univ _),
    mul_single_apply_same, mul_one, conjTranspose_apply, mul_comm]
  intro j _ hj
  rw [Matrix.mul_apply]
  simp [Ne.symm hj]

private theorem weyl_inner {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) (x r y s : ZMod d) :
    ∑ a, ∑ b, star (weyl ζ a b r x) * weyl ζ a b s y =
      if x = y ∧ r = s then (d : ℂ) else 0 := by
  have he := congrArg (fun M ↦ M s r) (sum_weyl_conj hζ (single y x 1))
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have ht : (single y x (1 : ℂ)).trace = if x = y then 1 else 0 := by
    by_cases h : x = y
    · subst y
      simp
    · simp [Matrix.trace, h, Ne.symm h]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, matrix_unit, ht,
    Matrix.one_apply] at he
  have hm := congrArg ((d : ℂ) ^ 2 * ·) he
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd), one_mul] at hm
  rw [hm]
  by_cases hx : x = y <;> by_cases hs : r = s <;> simp [hx, hs, eq_comm (a := s) (b := r)]
  field_simp

variable (X : Type*) [Fintype X]

/-- QICLean's maximally entangled vector, with arbitrary finite labels. -/
def pair (x y : X) : ℂ :=
  omegaVec (Fintype.card X) (Fintype.equivFin X x, Fintype.equivFin X y)

theorem pair_apply [DecidableEq X] (x y : X) :
    pair X x y = if x = y then amp (Fintype.card X) else 0 := by
  simp [pair, omegaVec_apply, amp]

variable [Nonempty X]

local instance : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩

/-- The cyclic indexing used for the Bell basis. -/
def alphabet : X ≃ ZMod (Fintype.card X) :=
  Fintype.equivOfCardEq (ZMod.card _).symm

/-- The standard root of unity for the Weyl operators. -/
def root (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / k)

/-- Each error matrix is obtained from a Weyl operator by relabelling. -/
def errorOp (o : X × X) : Matrix X X ℂ :=
  reindex (alphabet X).symm (alphabet X).symm
    (weyl (root (Fintype.card X)) (alphabet X o.1) (alphabet X o.2))

theorem errorOp_unitary [DecidableEq X] (o : X × X) : errorOp X o ∈ unitaryGroup X ℂ := by
  exact reindex_mem_unitaryGroup _ _ (weyl_mem_unitary
    (Complex.isPrimitiveRoot_exp _ Fintype.card_ne_zero) _ _)

/-- The sender measures the input and the first end of the pair. -/
def bell (o : X × X) : Matrix Unit (X × X) ℂ :=
  of fun _ p ↦ amp (Fintype.card X) * errorOp X o p.2 p.1

theorem error_inner [DecidableEq X] (x r y s : X) :
    ∑ o, star (errorOp X o r x) * errorOp X o s y =
      if x = y ∧ r = s then (Fintype.card X : ℂ) else 0 := by
  let e := alphabet X
  have he := weyl_inner (Complex.isPrimitiveRoot_exp _ Fintype.card_ne_zero)
    (e x) (e r) (e y) (e s)
  rw [← Fintype.sum_prod_type' _] at he
  rw [← Equiv.sum_comp (e.prodCongr e)] at he
  simp only [e, Equiv.prodCongr_apply, EmbeddingLike.apply_eq_iff_eq] at he
  exact he

/-- Completeness of the sender's measurement on both local systems. -/
theorem bell_tp [DecidableEq X] : Kraus.IsTP (bell X) := by
  unfold Kraus.IsTP
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [Matrix.sum_apply, Matrix.one_apply, Matrix.mul_apply, conjTranspose_apply,
    bell, Matrix.of_apply, Fintype.sum_unique, star_mul, star_amp, Prod.mk.injEq]
  have h (o : X × X) :
      star (errorOp X o r x) * amp (Fintype.card X) *
        (amp (Fintype.card X) * errorOp X o s y) =
      (Fintype.card X : ℂ)⁻¹ * (star (errorOp X o r x) * errorOp X o s y) := by
    rw [← amp_sq]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum, error_inner]
  split <;> simp [Fintype.card_ne_zero]

/-- At each classical outcome the receiver applies the adjoint Weyl
operator. The shared maximally entangled vector enters by contraction. -/
def link (o : X × X) : Matrix X X ℂ :=
  (errorOp X o)ᴴ * of fun y x ↦ ∑ r, pair X r y * bell X o () (x, r)

theorem link_eq [DecidableEq X] (o : X × X) :
    link X o = (Fintype.card X : ℂ)⁻¹ • (1 : Matrix X X ℂ) := by
  have he : of (fun y x ↦ ∑ r, pair X r y * bell X o () (x, r)) =
      (Fintype.card X : ℂ)⁻¹ • errorOp X o := by
    ext y x
    simp [pair_apply, bell, ← mul_assoc, amp_sq]
  unfold link
  rw [he, Matrix.mul_smul, ← star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.mp (errorOp_unitary X o)]

end QuantumInfo.Repeater
