/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Repeater.Relays

/-!
# Exact transmission of a six-dimensional quantum state

In the two-relay network `N₃` from arXiv:1602.00401v1, Section III B,
a complete measurement at each relay and a unitary at the receiver
suffice for exact transmission of a six-dimensional state. This is the
middle operation of the protocol in the
correction to equation (13) in `docs/paper-gaps/cjyz16_qutrit_repeater.tex`.
The outside links are modelled by the ideal channels of the indicated
dimensions, as on pages 1–2 of the paper. The shared maximally entangled
pair *between* the relays is included explicitly.
-/

@[expose] public section

noncomputable section
namespace QuantumInfo.Repeater
open Matrix QuantumInfo
open scoped Matrix Kronecker

abbrev Input := Trit × Bool
abbrev Output := Bool × Trit
abbrev Outcome := (Trit × Bool) × (Bool × Bool)

/-- Contraction of the two measurement matrices against the shared
unit vector `(1/√3) ∑ r, |r,r⟩`. -/
def branch (o : Outcome) : Matrix Output Input ℂ :=
  of fun uv xy ↦ amp 3 * ∑ r : Trit,
    first o.1 uv.1 (xy.1, r) * second o.1.1 o.2 uv.2 (xy.2, r)

/-- For each classical outcome the retained basis vectors are permuted. -/
def letters (b : Bool) : Input ≃ Output where
  toFun p := match p.1 with
    | some x => (x, some p.2)
    | none => (p.2 ^^ b, none)
  invFun q := match q.2 with
    | some y => (some q.1, y)
    | none => (none, q.1 ^^ b)
  left_inv := by
    rintro ⟨_ | x, y⟩ <;> simp
  right_inv := by
    rintro ⟨x, _ | y⟩ <;> simp

/-- Only the third input letter requires a sign correction. -/
def weight (o : Outcome) (p : Input) : ℂ :=
  match p.1 with
  | some _ => 1
  | none => zSign o.1.2 * zSign (o.2.2 && (p.2 ^^ o.2.1))

@[simp] theorem star_weight (o : Outcome) (p : Input) :
    star (weight o p) = weight o p := by
  rcases p with ⟨_ | x, y⟩ <;> simp only [weight, star_mul, star_zSign, star_one, mul_comm]

@[simp] theorem weight_sq (o : Outcome) (p : Input) :
    weight o p * weight o p = 1 := by
  rcases p with ⟨_ | x, y⟩
  · simp only [weight]
    rw [mul_mul_mul_comm, zSign_mul_self, zSign_mul_self, one_mul]
  · simp [weight]

/-- The receiver applies the adjoint of this matrix. -/
def signed (o : Outcome) : Matrix Output Input ℂ :=
  of fun q p ↦ if q = letters o.2.1 p then weight o p else 0

/-- Each corrected outcome has the same positive scalar. -/
def scale : ℂ := amp 3 * amp 2 / 2

theorem signed_left (o : Outcome) : (signed o)ᴴ * signed o = 1 := by
  ext p p'
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (letters o.2.1 p) (Finset.mem_univ _)]
  · by_cases h : p = p'
    · subst p'
      simp only [signed, Matrix.one_apply, conjTranspose_apply, Matrix.of_apply, ite_true,
        star_weight, weight_sq]
    · simp [signed, h]
  · intro j _ hj
    simp [signed, hj]

theorem signed_right (o : Outcome) : signed o * (signed o)ᴴ = 1 := by
  ext q q'
  obtain ⟨p, rfl⟩ := (letters o.2.1).surjective q
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · by_cases h : letters o.2.1 p = q'
    · subst q'
      simp only [signed, Matrix.one_apply, conjTranspose_apply, Matrix.of_apply, ite_true,
        star_weight, weight_sq]
    · simp [signed, Ne.symm h, h]
  · intro j _ hj
    simp [signed, Ne.symm hj]

private theorem branch_entry (t : Trit) (a b c u : Bool) (v x : Trit) (y : Bool) :
    branch ((t,a),(b,c)) (u,v) (x,y) =
      amp 3 * ∑ r : Trit, firstEntry a u x r * secondEntry b c y v r := by
  exact congrArg (amp 3 * ·) (Equiv.sum_comp (Equiv.swap t none)
    (fun r ↦ firstEntry a u x r * secondEntry b c y v r))

/-- The Kraus matrix at every pair of relay outcomes is a constant
multiple of a signed permutation. -/
theorem branch_eq (o : Outcome) : branch o = scale • signed o := by
  rcases o with ⟨⟨t,a⟩,b,c⟩
  ext ⟨u,v⟩ ⟨x,y⟩
  rw [branch_entry, Matrix.smul_apply, smul_eq_mul, Fintype.sum_option]
  cases x with
  | none =>
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · simp only [firstEntry, secondEntry, signed, Matrix.of_apply, letters, Equiv.coe_fn_mk,
        weight, Prod.mk.injEq, scale]
      split_ifs <;> simp_all
      ring
    · intro z _ h
      simp [firstEntry, h]
  | some x =>
    simp [firstEntry, secondEntry, signed, letters, weight, scale]
    split_ifs <;> simp_all
    ring

/-- Both output systems are available to the receiver, who is told the
outcomes of both measurements. -/
def corrected (o : Outcome) : Matrix Input Input ℂ :=
  (signed o)ᴴ * branch o

theorem corrected_eq (o : Outcome) : corrected o = scale • 1 := by
  rw [corrected, branch_eq, Matrix.mul_smul, signed_left]

theorem scale_sq : star scale * scale = 1 / 24 := by
  have he : star scale = scale := by
    unfold scale
    rw [star_div₀, star_mul, star_amp, star_amp, star_ofNat, mul_comm]
  rw [he, scale, div_mul_div_comm, mul_mul_mul_comm, amp_sq, amp_sq]
  norm_num

/-- At each outcome the corrected operation on the input and any finite
reference is the identity times probability `1/24`. -/
theorem outcome_with_reference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (o : Outcome) (ρ : Matrix (Input × ι) (Input × ι) ℂ) :
    let K := corrected o ⊗ₖ (1 : Matrix ι ι ℂ)
    K * ρ * Kᴴ = (1 / 24 : ℂ) • ρ := by
  dsimp only
  rw [corrected_eq, smul_kronecker, one_kronecker_one, Matrix.conjTranspose_smul,
    conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, scale_sq]

/-- **Transmission in `N₃`.** The middle operation in arXiv:1602.00401v1,
Theorem 10, can preserve all six levels. The measurement at each end is
complete, the receiver's correction is unitary, and the resulting channel
on a joint input and reference is the identity. The exterior channels are
taken to be ideal. No postselection is allowed. -/
theorem exact_six_level_transfer :
    Fintype.card Input = 6 ∧ Fintype.card Trit = 3 ∧
    Kraus.IsTP first ∧ (∀ t, Kraus.IsTP (second t)) ∧
    (∀ o, (signed o)ᴴ * signed o = 1 ∧ signed o * (signed o)ᴴ = 1) ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix (Input × ι) (Input × ι) ℂ),
      Kraus.map (fun o ↦ corrected o ⊗ₖ (1 : Matrix ι ι ℂ)) ρ = ρ := by
  refine ⟨by decide, by decide, first_tp, second_tp, fun o ↦ ⟨signed_left o, signed_right o⟩, ?_⟩
  intro ι _ _ ρ
  unfold Kraus.map
  simp only [outcome_with_reference, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, show Fintype.card Outcome = 24 by decide]
  norm_num

end QuantumInfo.Repeater
