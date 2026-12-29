/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Repeater.Link
public import QICLean.Channel.Entanglement.Repeater.Qutrit

/-!
# Exact protocol with all five entangled links

**Corrected (false-source):** Cui, Ji, Yu and Zeng, arXiv:1602.00401v1,
Theorem 10, equation (13), give the one-shot value five for `N₃`.
The value is six. The lower bound is realized by `exact_repeater`
and `shared_six` below. For the source cut and the explicit protocol
see `docs/paper-gaps/cjyz16_qutrit_repeater.tex`.

The five shared vectors are QICLean's maximally entangled vectors under
basis relabelling. The source sends to two relays, first over dimension 3
and then over dimension 2. They share dimension 3. The first relay sends
the trit of its measurement to the second relay. Their quantum outputs of
dimensions 2 and 3 travel to one receiver. The receiver uses both reports.
This gives a direct check of the protocol in the model of
arXiv:1602.00401v1, Definition 1.
-/

@[expose] public section

noncomputable section
namespace QuantumInfo.Repeater
open Matrix
open scoped Matrix Kronecker

/-- Both local ends of the middle link are summed independently against
the shared maximally entangled vector. -/
def shared (o : Outcome) : Matrix Output Input ℂ :=
  of fun uv xy ↦ ∑ r, ∑ s, pair Trit r s *
    (first o.1 uv.1 (xy.1, r) * second o.1.1 o.2 uv.2 (xy.2, s))

theorem shared_eq (o : Outcome) : shared o = branch o := by
  ext uv xy
  have hc : Fintype.card Trit = 3 := by decide
  simp only [shared, Matrix.of_apply, pair_apply, hc, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, branch, Finset.mul_sum]

/-- Results of the two source Bell measurements, both relay reports,
and the two Bell measurements used for final transmission. -/
abbrev Record :=
  ((Trit × Trit) × (Bool × Bool)) × Outcome × ((Bool × Bool) × (Trit × Trit))

/-- The order of the links at the receiver is the reverse of their
order at the source. Corrections on the four outer links are part
of `link`. -/
def protocol (r : Record) : Matrix Input Input ℂ :=
  (signed r.2.1)ᴴ * ((link Bool r.2.2.1 ⊗ₖ link Trit r.2.2.2) *
    (shared r.2.1 * (link Trit r.1.1 ⊗ₖ link Bool r.1.2)))

theorem protocol_eq (r : Record) :
    protocol r = (1 / 36 : ℂ) • corrected r.2.1 := by
  have h₃ : Fintype.card Trit = 3 := by decide
  simp only [protocol, link_eq, h₃, Fintype.card_bool, shared_eq, smul_kronecker,
    kronecker_smul, one_kronecker_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, smul_smul, corrected]
  norm_num

/-- Each complete record occurs with probability `1/31104` on every
normalized joint input and has exactly the desired conditional output. -/
theorem record_with_reference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : Record) (ρ : Matrix (Input × ι) (Input × ι) ℂ) :
    let K := protocol r ⊗ₖ (1 : Matrix ι ι ℂ)
    K * ρ * Kᴴ = (1 / 31104 : ℂ) • ρ := by
  dsimp only
  rw [protocol_eq, smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, outcome_with_reference]
  simp only [smul_smul]
  norm_num [map_ofNat]

/-- Every measured end of a shared pair uses a complete measurement.
The unitaries listed here are the errors removed by the receiver of
each individual link and by the joint receiver. -/
def LocalOperations : Prop :=
  Kraus.IsTP (bell Bool) ∧ Kraus.IsTP (bell Trit) ∧
  (∀ o, errorOp Bool o ∈ unitaryGroup Bool ℂ) ∧
  (∀ o, errorOp Trit o ∈ unitaryGroup Trit ℂ) ∧
  Kraus.IsTP first ∧ (∀ t, Kraus.IsTP (second t)) ∧
  ∀ o, (signed o)ᴴ * signed o = 1 ∧ signed o * (signed o)ᴴ = 1

theorem local_operations : LocalOperations :=
  ⟨bell_tp _, bell_tp _, errorOp_unitary _, errorOp_unitary _, first_tp, second_tp,
    fun o ↦ ⟨signed_left o, signed_right o⟩⟩

/-- **Five-link protocol for `N₃`.** The protocol contradicts the value
five in arXiv:1602.00401v1, Theorem 10, equation (13). This is an exact
identity of channels on all joint states with arbitrary finite reference.
It includes the complete list of outcomes, with no conditioning. -/
theorem exact_repeater :
    Fintype.card Input = 6 ∧ Fintype.card Trit = 3 ∧ Fintype.card Bool = 2 ∧
    LocalOperations ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix (Input × ι) (Input × ι) ℂ),
      Kraus.map (fun r ↦ protocol r ⊗ₖ (1 : Matrix ι ι ℂ)) ρ = ρ := by
  refine ⟨by decide, by decide, Fintype.card_bool, local_operations, ?_⟩
  intro ι _ _ ρ
  have hc : Fintype.card Record = 31104 := by
    norm_num [Record, Outcome, Fintype.card_prod, Trit, Fintype.card_option]
  unfold Kraus.map
  simp only [record_with_reference, Finset.sum_const, Finset.card_univ, hc]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- Keeping the other half at the source gives a shared pair of
dimension six, as in Definition 1 of arXiv:1602.00401v1. -/
theorem shared_six :
    let e := Fintype.equivFin Input
    let ρ := (omegaProj (Fintype.card Input)).submatrix (e.prodCongr e) (e.prodCongr e)
    Kraus.map (fun r ↦ protocol r ⊗ₖ (1 : Matrix Input Input ℂ)) ρ = ρ :=
  exact_repeater.2.2.2.2 _

end QuantumInfo.Repeater
