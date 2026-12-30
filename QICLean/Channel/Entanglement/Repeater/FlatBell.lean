/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.Repeater.Link
import Mathlib.Algebra.Field.ZMod

/-!
# Closing a quantum wire without revealing whether it was used

A Bell measurement can be unbiased on the maximally entangled pair
itself. With such a basis, preparing a pair and measuring its two ends
gives the same outcome distribution as using it for teleportation.
This permits a coherent choice between an idle closed wire and an open
wire carrying quantum information.
-/

@[expose] public section

noncomputable section

namespace QuantumInfo.Repeater

open Matrix Finset
open scoped Matrix

/-- A unitary error basis whose members all have trace of modulus one.
Its vectorised and normalised rows define the local measurement. -/
structure FlatBell (X : Type) [Fintype X] [DecidableEq X] where
  op : X × X → Matrix X X ℂ
  isUnitary (o) : op o ∈ unitaryGroup X ℂ
  flat (o) : star (op o).trace * (op o).trace = 1
  frame (x r y s : X) :
    ∑ o, star (op o r x) * op o s y = if x = y ∧ r = s then (Fintype.card X : ℂ) else 0

namespace FlatBell

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Use any labelling of the basis. -/
def reindex (b : FlatBell X) (e : X ≃ Y) : FlatBell Y where
  op o := Matrix.reindex e e (b.op (e.symm o.1, e.symm o.2))
  isUnitary _ := reindex_mem_unitaryGroup _ _ (b.isUnitary _)
  flat o := by rw [trace_reindex]; exact b.flat _
  frame x r y s := by
    have h := b.frame (e.symm x) (e.symm r) (e.symm y) (e.symm s)
    rw [← Equiv.sum_comp (e.symm.prodCongr e.symm)] at h
    simpa only [Equiv.prodCongr_apply, Prod.map, EmbeddingLike.apply_eq_iff_eq,
      Matrix.reindex_apply, submatrix_apply, Fintype.card_congr e] using h

private def ph (a r : Bool) : ℂ :=
  if a = r then (1 + Complex.I) / 2 else (1 - Complex.I) / 2

private def sgn (b r x : Bool) : ℂ :=
  if r = x then 1 else if b = r then 1 else -1

private def quaternion (o : Bool × Bool) : Matrix Bool Bool ℂ :=
  of fun r x ↦ ph o.1 r * sgn o.2 r x

private theorem ph_norm (a r : Bool) : ph a r * star (ph a r) * 2 = 1 := by
  unfold ph
  split <;> simp <;> ring_nf <;> norm_num [Complex.I_sq]

private theorem ph_eq (r s : Bool) :
    ∑ a, star (ph a r) * ph a s = if r = s then 1 else 0 := by
  cases r <;> cases s <;> simp [ph] <;>
    ring_nf <;> norm_num [Complex.I_sq]

private theorem sgn_rows (b r s : Bool) :
    ∑ x, sgn b r x * star (sgn b s x) = if r = s then 2 else 0 := by
  cases b <;> cases r <;> cases s <;> norm_num [sgn, Fintype.sum_bool]

private theorem sgn_cols (r x y : Bool) :
    ∑ b, star (sgn b r x) * sgn b r y = if x = y then 2 else 0 := by
  cases r <;> cases x <;> cases y <;> norm_num [sgn, Fintype.sum_bool]

private theorem qubit_unitary (o : Bool × Bool) :
    quaternion o ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, quaternion, of_apply, star_mul]
  have h (x : Bool) :
      ph o.1 r * sgn o.2 r x * (star (sgn o.2 s x) * star (ph o.1 s)) =
        ph o.1 r * star (ph o.1 s) * (sgn o.2 r x * star (sgn o.2 s x)) := by ac_rfl
  simp_rw [h, ← mul_sum, sgn_rows]
  split
  · subst s; exact ph_norm _ _
  exact mul_zero _

private theorem qubit_flat (o : Bool × Bool) :
    star (quaternion o).trace * (quaternion o).trace = 1 := by
  have h : (quaternion o).trace = 1 := by
    rcases o with ⟨a, b⟩
    cases a <;> simp [Matrix.trace, quaternion, ph, sgn] <;> ring
  rw [h, star_one, one_mul]

private theorem qubit_frame (x r y s : Bool) :
    ∑ o, star (quaternion o r x) * quaternion o s y =
      if x = y ∧ r = s then (Fintype.card Bool : ℂ) else 0 := by
  have h (a b : Bool) : star (quaternion (a,b) r x) * quaternion (a,b) s y =
      star (ph a r) * ph a s * (star (sgn b r x) * sgn b s y) := by
    simp only [quaternion, of_apply, star_mul]
    ac_rfl
  rw [Fintype.sum_prod_type]
  simp_rw [h, ← mul_sum, ← sum_mul, ph_eq]
  by_cases he : r = s
  · subst s
    rw [sgn_cols]
    simp
  simp [he]

/-- The four qubit rotations have equal trace and orthogonal
vectorisations. -/
private def qubit : FlatBell Bool := ⟨quaternion, qubit_unitary, qubit_flat, qubit_frame⟩

section Odd

variable {p : ℕ} [NeZero p] {ζ : ℂ}

private def reflect (ζ : ℂ) (o : ZMod p × ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  of fun r x ↦ if r + x = o.1 then ζ ^ (o.2.val * x.val) else 0

private theorem phase (hζ : IsPrimitiveRoot ζ p) (k : ℕ) :
    star (ζ ^ k) * ζ ^ k = 1 := by
  rw [Complex.star_def, map_pow, starRingEnd_eq_inv_of_isPrimitiveRoot hζ, ← mul_pow,
    inv_mul_cancel₀ (hζ.ne_zero (NeZero.ne p)), one_pow]

private theorem reflect_unitary (hζ : IsPrimitiveRoot ζ p) (o : ZMod p × ZMod p) :
    reflect ζ o ∈ unitaryGroup (ZMod p) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext x y
  rw [Matrix.mul_apply, sum_eq_single_of_mem (o.1 - x) (mem_univ _)]
  · by_cases h : x = y
    · subst y
      simp only [reflect, conjTranspose_apply, of_apply, sub_add_cancel, ite_true,
        Matrix.one_apply]
      exact phase hζ _
    have hne : o.1 - x + y ≠ o.1 := by
      intro e
      exact h (add_left_cancel ((sub_add_cancel o.1 x).trans e.symm))
    simp [reflect, h, hne]
  intro r _ hr
  have he : r + x ≠ o.1 := fun h ↦ hr (eq_sub_iff_add_eq.mpr h)
  simp [reflect, he]

private theorem reflect_frame (hζ : IsPrimitiveRoot ζ p) (x r y s : ZMod p) :
    ∑ o, star (reflect ζ o r x) * reflect ζ o s y =
      if x = y ∧ r = s then (Fintype.card (ZMod p) : ℂ) else 0 := by
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem (r + x) (mem_univ _)]
  · rw [ZMod.card]
    by_cases h : s + y = r + x
    · simp only [reflect, of_apply, h, ite_true, Complex.star_def]
      simp_rw [mul_comm ((starRingEnd ℂ) _)]
      rw [sum_rootOfUnity_pow_eq hζ]
      by_cases he : x = y
      · subst y
        simp [add_right_cancel h]
      simp [he, Ne.symm he]
    have he : ¬(x = y ∧ r = s) := by rintro ⟨rfl, rfl⟩; exact h rfl
    simp [reflect, h, he]
  intro a _ ha
  simp [reflect, Ne.symm ha]

private theorem reflect_flat [Fact p.Prime] (hp : p ≠ 2) (hζ : IsPrimitiveRoot ζ p)
    (o : ZMod p × ZMod p) : star (reflect ζ o).trace * (reflect ζ o).trace = 1 := by
  have hn : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ (Nat.dvd_prime Nat.prime_two).mp h |>.elim
      (Fact.out (p := p.Prime)).ne_one hp
  have he (r : ZMod p) : r + r = o.1 ↔ r = o.1 / (2 : ZMod p) := by
    rw [eq_div_iff hn, mul_two]
  simp only [Matrix.trace, diag_apply, reflect, of_apply, he, sum_ite_eq', mem_univ, ite_true]
  exact phase hζ _

/-- Negating the shifted coordinate gives a unitary error basis with
exactly one nonzero diagonal entry in odd prime dimension. -/
private def odd [Fact p.Prime] (hp : p ≠ 2) : FlatBell (ZMod p) :=
  let hζ := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  ⟨reflect _, reflect_unitary hζ, reflect_flat hp hζ, reflect_frame hζ⟩

end Odd

/-- Each prime factor of a finite register admits an unbiased Bell
measurement, including the even prime. -/
theorem exists_prime {p : ℕ} (hp : p.Prime) : Nonempty (FlatBell (Fin p)) := by
  by_cases he : p = 2
  · subst p
    exact ⟨qubit.reindex (Fintype.equivOfCardEq (by simp))⟩
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨(odd he).reindex (Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_fin]))⟩

end FlatBell
end QuantumInfo.Repeater
