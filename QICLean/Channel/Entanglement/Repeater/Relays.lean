/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.BellBasis
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Two local measurements using a shared qutrit pair

The network `N₃` in Cui, Ji, Yu and Zeng, arXiv:1602.00401v1, Definition 1
and Section III B, has dimensions 3 and 2 at the inputs of the two relays
and dimensions 2 and 3 at their outputs. The shared link has dimension 3.
Here the two measurements are shown to be complete with the convention
of QICLean. The outcome operators and recovery are treated in the next
file. For equation (13) see `docs/paper-gaps/cjyz16_qutrit_repeater.tex`.

We write the trit `2` as `none` and the remaining two trits as `some b`.
For outcome `t` the two letters unequal to `t` may be enumerated in
either order, the same at both relays.
-/

@[expose] public section

noncomputable section
namespace QuantumInfo.Repeater
open Matrix QuantumInfo
open scoped Matrix Kronecker

/-- A trit with the third letter distinguished. -/
abbrev Trit := Option Bool

/-- Inverse square root as a complex amplitude. -/
def amp (n : ℕ) : ℂ := ((Real.sqrt n : ℝ) : ℂ)⁻¹

@[simp] theorem star_amp (n : ℕ) : star (amp n) = amp n := by
  simp [amp]

@[simp] theorem conj_amp (n : ℕ) : starRingEnd ℂ (amp n) = amp n := star_amp n

theorem amp_sq (n : ℕ) : amp n * amp n = (n : ℂ)⁻¹ := by
  rw [amp, ← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

/-- First local matrix, in coordinates with `t` moved to the third letter. -/
def firstEntry (a u : Bool) (x r : Trit) : ℂ :=
  if r = none ∧ x = some u then amp 2
  else if x = none ∧ r = some u then zSign a / 2 else 0

/-- Qutrit input and qutrit end of the pair at the lower relay, with one
qubit to send to the receiver. The outcome consists of a trit and a bit. -/
def first (o : Trit × Bool) : Matrix Bool (Trit × Trit) ℂ :=
  of fun u p ↦ firstEntry o.2 u p.1 (Equiv.swap o.1 none p.2)

/-- Second local matrix, in the coordinates chosen at the first relay. -/
def secondEntry (b c y : Bool) (v r : Trit) : ℂ :=
  if r = none ∧ v = some y then 1 / 2
  else if v = none ∧ r = some (y ^^ b) then zSign (c && (y ^^ b)) * amp 2 else 0

/-- Qubit input and qutrit end of the pair at the upper relay. The
choice of measurement depends only on the classical trit `t`. -/
def second (t : Trit) (o : Bool × Bool) : Matrix Trit (Bool × Trit) ℂ :=
  of fun v p ↦ secondEntry o.1 o.2 p.1 v (Equiv.swap t none p.2)

private def probability (x r : Trit) : ℂ :=
  if x = none then if r = none then 0 else 1 / 2 else if r = none then 1 else 0

private theorem first_inner (x r y s : Trit) :
    ∑ a, ∑ u, star (firstEntry a u x r) * firstEntry a u y s =
      if x = y ∧ r = s then probability x r else 0 := by
  rcases x with _ | (_ | _) <;> rcases r with _ | (_ | _) <;>
    rcases y with _ | (_ | _) <;> rcases s with _ | (_ | _) <;>
    norm_num [firstEntry, probability, zSign, amp_sq, map_ofNat]

private theorem sum_probability (x r : Trit) :
    ∑ t, probability x (Equiv.swap t none r) = 1 := by
  have he (t : Trit) : Equiv.swap t none r = none ↔ r = t := by
    exact ⟨fun h ↦ (Equiv.swap t none).injective (h.trans (Equiv.swap_apply_left t none).symm),
      fun h ↦ h ▸ Equiv.swap_apply_left t none⟩
  simp only [probability, he]
  cases x <;> cases r
  all_goals norm_num [Fintype.sum_option, Fintype.sum_bool]
  rename_i b
  cases b <;> norm_num

/-- Every input, including a coherent superposition between the two
branches, is measured with total probability one at the first relay. -/
theorem first_tp : Kraus.IsTP first := by
  unfold Kraus.IsTP
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [Matrix.sum_apply, Matrix.one_apply, Matrix.mul_apply, conjTranspose_apply,
    first, Matrix.of_apply, Fintype.sum_prod_type, first_inner, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  by_cases h : x = y ∧ r = s
  · simp only [ite_eq_left h]
    exact sum_probability x r
  · simp [h]

private theorem second_inner (x y : Bool) (r s : Trit) :
    ∑ b, ∑ c, ∑ v, star (secondEntry b c x v r) * secondEntry b c y v s =
      if x = y ∧ r = s then 1 else 0 := by
  rcases r with _ | u <;> rcases s with _ | v <;> simp [secondEntry]
  all_goals
    cases x <;> cases y <;> norm_num [zSign, map_ofNat]
  all_goals
    cases u <;> cases v <;> norm_num [amp_sq, map_ofNat]

/-- Every choice of the first trit gives a complete measurement at
the second relay. -/
theorem second_tp (t : Trit) : Kraus.IsTP (second t) := by
  unfold Kraus.IsTP
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [Matrix.sum_apply, Matrix.one_apply, Matrix.mul_apply, conjTranspose_apply,
    second, Matrix.of_apply, Fintype.sum_prod_type, second_inner, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]

end QuantumInfo.Repeater
