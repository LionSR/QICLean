/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.ExactLength.TraceTest
public import QICLean.Kraus.Wielandt.ExactLength.Commutator
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Linarith

/-!
# Short words commuting with one letter

If all traces vanish at the candidate sharp length, a second commuting
element at a shorter length allows repeated rank reduction. A rank-one
element with invariant image already contradicts the trace restriction test.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {S : Submodule F (End F V)} {A B P : End F V} {N k i t : ℕ}

private theorem rank_pos_of_ne_zero (hp : P ≠ 0) : 0 < finrank F (range P) := by
  have h := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr (mt range_eq_bot.mp hp))
  rwa [finrank_bot] at h

private theorem rank_bound_of_trace_zero (hA : A ∈ S) (hu : IsUnit A)
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hz : ∀ X ∈ S ^ k, trace F V X = 0)
    (hP : P ∈ S ^ t) (hc : Commute P A) (hp : P ≠ 0) :
    k + 1 < t + finrank F V * finrank F (range P) := by
  have hpos : 0 < finrank F (range P) := rank_pos_of_ne_zero hp
  have hv := (Submodule.finrank_le (range P))
  have hh : 0 < finrank F V * finrank F (range P) := Nat.mul_pos (by omega) hpos
  by_contra! hle
  have hinv : ∀ x ∈ range P, A x ∈ range P := by
    rintro _ ⟨v, rfl⟩
    exact ⟨A v, LinearMap.congr_fun hc.eq v⟩
  apply hp
  apply eq_zero_of_traceAnnihilator_range_le (k := k - t) hA hu hN hfull hinv (by omega) _ le_rfl
  apply mem_traceAnnihilator.mpr
  intro X hX
  apply hz
  have hm := Submodule.mul_mem_mul hP hX
  rwa [← pow_add, Nat.add_sub_of_le (by omega)] at hm

private theorem exists_drop [IsAlgClosed F] (hu : IsUnit A)
    (hp : P ≠ 0) (hc : Commute P A) (hb : Commute P B) :
    ∃ c : F, finrank F (range ((B - c • A) * P)) < finrank F (range P) := by
  let U := range P
  let H := (hu.unit⁻¹).val * B
  have hh : Commute P H := (hc.units_inv_right (u := hu.unit)).mul_right hb
  have hinv : ∀ x ∈ U, H x ∈ U := by
    rintro _ ⟨v, rfl⟩
    exact ⟨H v, LinearMap.congr_fun hh.eq v⟩
  let : Nontrivial U := (finrank_pos_iff (R := F)).mp
    (rank_pos_of_ne_zero hp)
  obtain ⟨c, hc⟩ := End.exists_eigenvalue (H.restrict hinv)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let R := B - c • A
  have he : H v = c • (v : V) := congrArg Subtype.val hv.apply_eq_smul
  have hi : A * H = B := by
    change hu.unit.val * ((hu.unit⁻¹).val * B) = B
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hv0 : R.domRestrict U v = 0 := by
    change B v - c • A v = 0
    rw [← hi, mul_apply_eq_comp, he, map_smul, sub_self]
  have hpos : 0 < finrank F (ker (R.domRestrict U)) :=
    finrank_pos_iff.mpr ⟨⟨⟨v, hv0⟩, 0, fun h ↦ hv.2 (congrArg Subtype.val h)⟩⟩
  refine ⟨c, ?_⟩
  change finrank F (range (R.comp P)) < finrank F U
  rw [range_comp, ← range_domRestrict]
  exact (Nat.lt_add_of_pos_right hpos).trans_eq (R.domRestrict U).finrank_range_add_finrank_ker

/-- A trace obstruction at the sharp length forces every short word combination
commuting with an invertible letter to be a scalar multiple of its power. -/
theorem eq_smul_pow_of_trace_zero [IsAlgClosed F]
    (hA : A ∈ S) (hu : IsUnit A) (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hk : finrank F V ^ 2 - finrank F V + 1 ≤ k)
    (hz : ∀ X ∈ S ^ k, trace F V X = 0)
    (hi : i < finrank F V) (hB : B ∈ S ^ i) (hb : Commute B A) :
    ∃ c : F, B = c • (A ^ i) := by
  by_contra! hne
  let n := finrank F V
  have hlt : i < n := hi
  have hkn : n ^ 2 - n + 1 ≤ k := hk
  have hstep (d : ℕ) : ∀ (P : End F V) (t : ℕ), finrank F (range P) = d →
      t + finrank F (range P) ≤ n → P ∈ S ^ (t * i) → P ≠ 0 → Commute P A →
      Commute P B → False := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro P t hd ht hP hp ha hpb
      subst d
      have hpos := rank_pos_of_ne_zero hp
      have hcap : k + 1 < t * i + n * finrank F (range P) :=
        rank_bound_of_trace_zero hA hu hN hfull hz hP ha hp
      have hge : 2 ≤ finrank F (range P) := by
        by_contra! hsmall
        rw [show finrank F (range P) = 1 by omega, mul_one] at hcap
        have hbnd : t * i + n ≤ n ^ 2 - n + 1 := by
          rw [show finrank F (range P) = 1 by omega] at ht
          have he := Nat.mul_le_mul (show t ≤ n - 1 by omega) (show i ≤ n - 1 by omega)
          have hc : n - 1 + 1 = n := by omega
          have he' : t * i + 2 * n ≤ n ^ 2 + 1 := by
            nlinarith only [he, hc, congrArg (fun x : ℕ ↦ x ^ 2) hc]
          omega
        omega
      obtain ⟨c, hc⟩ := exists_drop (hu.pow i) hp (ha.pow_right i) hpb
      let R := B - c • (A ^ i)
      have hr : R ∈ S ^ i := (S ^ i).sub_mem hB ((S ^ i).smul_mem _ (S.pow_mem_pow hA i))
      have hrA : Commute R A := hb.sub_left (((Commute.refl A).pow_left i).smul_left c)
      have hrB : Commute R B := (Commute.refl B).sub_left ((hb.symm.pow_left i).smul_left c)
      have hrp : R * P ≠ 0 := by
        intro he
        have hrk := Submodule.finrank_mono
          (range_le_ker_iff.mpr (show R.comp P = 0 from he))
        have hs := R.finrank_range_add_finrank_ker
        have ht' : k + 1 < i + n * finrank F (range R) :=
          rank_bound_of_trace_zero hA hu hN hfull hz hr hrA (sub_ne_zero.mpr (hne c))
        have hn : finrank F (range R) + 2 ≤ n := by unfold n; omega
        have hnd : n * (finrank F (range R) + 2) ≤ n ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul_left n hn
        rw [Nat.mul_add, Nat.mul_two] at hnd
        omega
      exact ih _ hc (R * P) (t + 1) rfl (by change finrank F (range (R * P)) < _ at hc; omega)
        (by rw [Nat.add_mul, one_mul, Nat.add_comm, pow_add]; exact Submodule.mul_mem_mul hr hP)
        hrp (hrA.mul_left ha) (hrB.mul_left hpb)
  let : Nontrivial V := (finrank_pos_iff (R := F)).mp (by omega)
  exact hstep _ 1 0 rfl (by rw [zero_add]; exact Submodule.finrank_le _)
    (by rw [zero_mul, pow_zero]; exact Submodule.one_le.mp le_rfl) one_ne_zero
    (Commute.one_left _) (Commute.one_left _)

/-- In the extremal trace case, if no earlier power is normalized by one unit
letter, every word space of length below the dimension grows by just one. -/
theorem finrank_pow_eq_succ_of_trace_zero [IsAlgClosed F]
    (hA : A ∈ S) (hu : IsUnit A) (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hk : finrank F V ^ 2 - finrank F V + 1 ≤ k)
    (hz : ∀ X ∈ S ^ k, trace F V X = 0)
    (hmove : ∀ j : ℕ, 0 < j → j < k →
      ¬ ∀ X ∈ S ^ j, A * X ∈ (S ^ j).map (mulRight F A))
    (hi : i < finrank F V) : finrank F ↥(S ^ i) = i + 1 := by
  let : Nontrivial V := (finrank_pos_iff (R := F)).mp (by omega)
  have hik : i < k := by
    have he : 2 * finrank F V ≤ finrank F V ^ 2 + 1 := by
      nlinarith [Nat.zero_le ((finrank F V - 1) ^ 2), show 1 ≤ finrank F V by omega]
    omega
  apply le_antisymm
  · let L := mulLeft F A - mulRight F A
    let H := L.domRestrict (S ^ i)
    have ht := finrank_inter_add_le_sylvester (k := k - 1) hA hu hA
      (fun j hj hj' ↦ hmove j hj (by omega)) (show i ≤ k - 1 by omega)
    have hr : range H ≤ S ^ (i + 1) ⊓ range L := by
      rintro _ ⟨⟨T, hT⟩, rfl⟩
      refine ⟨?_, T, rfl⟩
      change A * T - T * A ∈ S ^ (i + 1)
      apply Submodule.sub_mem
      · rw [pow_succ']
        exact Submodule.mul_mem_mul hA hT
      rw [pow_succ]
      exact Submodule.mul_mem_mul hT hA
    have hr' := (Submodule.finrank_mono hr)
    have hb := finrank_range_commutator_le A
    have hdim : finrank F (range H) ≤ i := by unfold L at hr'; omega
    let P : ↥(S ^ i) := ⟨A ^ i, S.pow_mem_pow hA i⟩
    have he : ker H ≤ Submodule.span F {P} := by
      rintro ⟨X, hX⟩ hx
      have hc : A * X - X * A = 0 := mem_ker.mp hx
      obtain ⟨c, h⟩ := eq_smul_pow_of_trace_zero hA hu hN hfull hk hz hi hX
        ((sub_eq_zero.mp hc).symm : X * A = A * X)
      exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext h.symm⟩
    have hne : P ≠ 0 := fun h ↦ (hu.pow i).ne_zero (congrArg Subtype.val h)
    have hle := Submodule.finrank_mono he
    rw [finrank_span_singleton hne] at hle
    exact H.finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add hdim hle)
  · have hmid (j : ℕ) (hj : j < k) : j + 1 ≤ finrank F ↥(S ^ j) := by
      induction j with
      | zero =>
        have hm : (1 : End F V) ∈ S ^ 0 := by rw [pow_zero]; exact Submodule.one_le.mp le_rfl
        exact finrank_pos_iff.mpr ⟨⟨⟨1, hm⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩
      | succ j ih =>
        have hne : S ^ j ≠ ⊤ := by
          intro he
          have ht : (S ^ j).map (mulRight F A) ≤ S ^ (j + 1) := by
            rintro _ ⟨Y, hY, rfl⟩
            rw [pow_succ]
            exact Submodule.mul_mem_mul hY hA
          have hsur := (IsUnit.isUnit_iff_mulRight_bijective.mp hu).2
          rw [he, Submodule.map_top, range_eq_top.mpr hsur] at ht
          apply hmove (j + 1) (by omega) hj
          rw [top_unique ht, Submodule.map_top, range_eq_top.mpr hsur]
          exact fun _ _ ↦ Submodule.mem_top
        exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
          (finrank_pow_lt_of_isUnit hA hu hN hfull hne))
    exact hmid i hik

end Wielandt
