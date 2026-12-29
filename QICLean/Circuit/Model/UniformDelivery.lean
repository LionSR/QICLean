/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Circuit.Model.SectorProgram
public import QICLean.Circuit.Model.Carrier

/-!
# Exact delivery at every large common multiplier

After the scheduled transmissions all outputs meet at the receiver.
Erase the other copies of the flags by independent local measurements
in the sign basis. The receiver can undo their phases and all the
closed-wire operations together. The corrected channel is the identity
against any reference, on the direct sum of all sectors.
-/

@[expose] public section

noncomputable section

namespace QuantumCircuit.Coherent

open Matrix QuantumInfo.Repeater DimensionFlow Finset Filter
open scoped Matrix Kronecker

variable {V E Z I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {a b : Shape V Z}

namespace Erase

/-- Sign of one measurement outcome on one stored flag. -/
def sign (r x : Bool) : ℂ := if r ∧ x then -1 else 1

/-- Measure a local flag in the sign basis. -/
def row (r : Bool) : Matrix Unit Bool ℂ := of fun _ x ↦ amp 2 * sign r x

theorem row_tp : Kraus.IsTP row := by
  unfold Kraus.IsTP
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply,
    row, of_apply, star_mul, star_amp, Matrix.one_apply]
  cases x <;> cases y <;> norm_num [sign, amp_sq]

variable [Fintype I]

/-- Phase of the entire string of local reports. -/
def phase (r x : I → Bool) : ℂ := ∏ i, sign (r i) (x i)

theorem phase_norm (r x : I → Bool) : star (phase r x) * phase r x = 1 := by
  rw [phase, star_prod, ← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  unfold sign
  split <;> simp

/-- The entries are a product of local rows, also when the
measurement sites are separated. -/
theorem entry [DecidableEq I] (r x : I → Bool) :
    ∏ i, row (r i) () (x i) = amp (Fintype.card (I → Bool)) * phase r x := by
  have h (s : Finset I) : (∏ _i ∈ s, amp 2) = amp (2 ^ s.card) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [amp]
    | @insert i s hi ih =>
      rw [prod_insert hi, ih, card_insert_of_notMem hi, pow_succ']
      simp [amp, Real.sqrt_mul, mul_comm]
  simp only [row, of_apply, prod_mul_distrib, phase, h, card_univ, Fintype.card_fun,
    Fintype.card_bool]

end Erase

/-- Erase any given family of copied flags. All reports form a single
instrument with the original ones. -/
def Instrument.erase [Fintype I] [DecidableEq I] (f : Instrument a b) (g : Z → I → Bool) :
    Instrument a b where
  Record := f.Record × (I → Bool)
  scalar := f.scalar * amp (Fintype.card (I → Bool))
  normalized := Instrument.normalized_mul f.normalized (by
    rw [star_amp, amp_sq, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)])
  unit i z := Erase.phase i.2 (g z) • f.unit i.1 z
  iso i z := by
    unfold IsIsometry
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Erase.phase_norm,
      one_smul]
    exact f.iso _ _

namespace Routing

variable {G : E → V × V} {d : E → ℕ+} {s t : V} {m : ℕ+} (T : Routing G d s t m)

omit [Fintype V] [Fintype E] in
/-- A flag travels down every one of the paths. Its last edge makes
the corresponding sector bit available at the receiver. -/
theorem sink_flag (hst : s ≠ t) (i : Fin T.count) :
    ∃ e, (T.orientation e).2 = t ∧ (layout T.paths).flag e = fun z ↦ z i := by
  have hd := (T.paths.follows i).demand_sum t
  by_contra! hn
  have h : 0 ≤ ∑ e ∈ T.paths.path i, demand (T.orientation e) t := by
    apply sum_nonneg
    intro e he
    have ht : (T.orientation e).2 ≠ t := fun hh ↦ hn e hh (flag_on T.paths he)
    simp only [demand, ite_eq_right ht, sub_zero]
    split <;> decide
  rw [hd] at h
  simp [demand, hst] at h

/-- Erase the source copy and one copy per edge at its receiving
endpoint. An inactive edge has a known constant flag. Retain the
sector label at the final receiver. -/
def copies (z : Sector T.count) : Fin T.count ⊕ E → Bool :=
  Sum.elim z (fun e ↦ (layout T.paths).flag e z)

/-- The scheduled operations and the final erasure. -/
def record : Instrument (slot s T.width) (slot t T.width) :=
  T.program.eval.erase T.copies

/-- Local basis identification at a terminal. -/
def alphabet (v : V) : Fin m ≃ Σ z, Board (slot v T.width) z :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sigma, ← T.total]
    apply sum_congr rfl
    intro z _
    rw [Fintype.card_congr (Board.single v T.width z), Fintype.card_fin])

/-- Normalised branch before the receiver's correction. -/
def transform (i : T.record.Record) : Matrix (Fin m) (Fin m) ℂ :=
  (T.record.joint i).submatrix (T.alphabet t) (T.alphabet s)

theorem transform_unitary (i : T.record.Record) : T.transform i ∈ unitaryGroup (Fin m) ℂ := by
  have hi : (T.transform i).IsIsometry :=
    (T.record.joint_isometry i).reindex _ (T.alphabet t).symm (T.alphabet s).symm
  exact (isUnitaryBetween_iff_mem_unitaryGroup _).mp (hi.isUnitaryBetween_of_card_eq _ rfl)

/-- Uncorrected Kraus matrices of the entire direct sum. -/
def kraus (i : T.record.Record) : Matrix (Fin m) (Fin m) ℂ := T.record.scalar • T.transform i

theorem kraus_tp : Kraus.IsTP T.kraus := by
  have ht := T.record.joint_tp
  unfold Kraus.IsTP at ht ⊢
  have he (i) : T.kraus i =
      (T.record.scalar • T.record.joint i).submatrix (T.alphabet t) (T.alphabet s) := rfl
  simp only [he, conjTranspose_submatrix, submatrix_mul_equiv]
  ext x y
  have hv := congrArg (fun M ↦ M (T.alphabet s x) (T.alphabet s y)) ht
  simpa only [Matrix.sum_apply, submatrix_apply, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq] using hv

/-- A single correction on the whole recovered register suffices
even for input operators entangled with an arbitrary reference. -/
theorem recover (R : Type) [Fintype R] [DecidableEq R] (ρ : Matrix (Fin m × R) (Fin m × R) ℂ) :
    (∑ i, let K := (T.transform i)ᴴ * T.kraus i
          let U := K ⊗ₖ (1 : Matrix R R ℂ)
          U * ρ * Uᴴ) = ρ := by
  have h (i : T.record.Record) :
      (((T.transform i)ᴴ * T.kraus i) ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
      (((T.transform i)ᴴ * T.kraus i) ⊗ₖ (1 : Matrix R R ℂ))ᴴ =
        (star T.record.scalar * T.record.scalar) • ρ := by
    have he : (T.transform i)ᴴ * T.transform i = 1 := (T.transform_unitary i).1
    rw [kraus, Matrix.mul_smul, he, smul_kronecker, one_kronecker_one, conjTranspose_smul,
      conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
  simp only [h, ← sum_smul, sum_const, card_univ, nsmul_eq_mul,
    T.record.normalized, one_smul]

end Routing

/-- Exact transmission with coherent controls, in the conditional
register model. The only quantum systems left to correct are local
to the sink. -/
def Delivers (G : E → V × V) (d : E → ℕ+) (s t : V) (m : ℕ+) : Prop :=
  ∃ T : Routing G d s t m, Kraus.IsTP T.kraus ∧
    ∃ U : T.record.Record → Matrix (Fin m) (Fin m) ℂ,
      (∀ i, U i ∈ unitaryGroup (Fin m) ℂ) ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Matrix (Fin m × R) (Fin m × R) ℂ),
        (∑ i, let K := U i * T.kraus i
              let W := K ⊗ₖ (1 : Matrix R R ℂ)
              W * ρ * Wᴴ) = ρ

/-- **Every large common multiplier.** At dimensions k times the
original edge dimensions the full minimum cut is delivered exactly. -/
theorem eventually_delivers (G : E → V × V) (d : E → ℕ+) {s t : V} (hst : s ≠ t) :
    ∀ᶠ k : ℕ+ in atTop, Delivers G (scale d k) s t (minCut G (scale d k) hst) := by
  filter_upwards [eventually_routing G d hst] with k h
  obtain ⟨T⟩ := h
  exact ⟨T, T.kraus_tp, fun i ↦ (T.transform i)ᴴ, fun i ↦
    Unitary.star_mem (T.transform_unitary i), T.recover⟩

end QuantumCircuit.Coherent
