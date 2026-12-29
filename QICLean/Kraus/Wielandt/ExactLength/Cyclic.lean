/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Rotation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.Order.Algebra
import Mathlib.RingTheory.LocalRing.Basic

/-!
# A cyclic shift and a single transition

If a spanning space contains a cyclic shift on some basis and one of its
rank-one matrix units, the threshold `n² - n + 1` holds. A word of length `n`
can select one of the `n` coordinates of the basis. Either rotation already
gives a large space of words at length `n`, or each subsequent block of
`n - 1` letters expands the attainable images of each selected vector.
-/

@[expose] public section

namespace Wielandt

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {S : Submodule F (End F V)} {P : End F V} {n k N : ℕ}

private theorem exists_apply_eq_of_growth (hn : 0 < n) (hP : P ∈ S) (hp : P ^ n = 1)
    (hg : ∀ U : Submodule F V, U ≠ ⊥ → U ≠ ⊤ →
      ¬ (S ^ (n - 1)).map (LinearMap.mulRight F P) • U ≤ U)
    {u : V} (hu : u ≠ 0) (y : V) :
    ∃ X ∈ S ^ ((n - 1) * (finrank F V - 1)), X u = y := by
  let Q := P ^ (n - 1)
  let H (i : ℕ) := (S ^ ((n - 1) * i)).map (LinearMap.applyₗ (R := F) (M₂ := V) u)
  have hQ : Q ∈ S ^ (n - 1) := S.pow_mem_pow hP _
  have hPQ : P * Q = 1 := by unfold Q; rwa [← pow_succ', Nat.sub_add_cancel hn]
  have hinj : Function.Injective Q := Function.LeftInverse.injective
    (g := P) (fun v ↦ LinearMap.congr_fun hPQ v)
  have hle (i : ℕ) (A : End F V) (hA : A ∈ S ^ (n - 1)) (v : V) (hv : v ∈ H i) :
      A v ∈ H (i + 1) := by
    obtain ⟨B, hB, rfl⟩ := hv
    refine ⟨A * B, ?_, rfl⟩
    rw [Nat.mul_succ, add_comm, pow_add]
    exact Submodule.mul_mem_mul hA hB
  have hdim (i : ℕ) : i + 1 ≤ finrank F (H i) ∨ H i = ⊤ := by
    induction i with
    | zero =>
      have hm : u ∈ H 0 := by
        refine ⟨1, ?_, rfl⟩
        rw [Nat.mul_zero, pow_zero]
        exact Submodule.one_le.mp le_rfl
      have hpos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr
        (show H 0 ≠ ⊥ from fun h ↦ hu (by rwa [h, Submodule.mem_bot] at hm)))
      rw [finrank_bot] at hpos
      exact Or.inl hpos
    | succ i ih =>
      let W := (H i).map Q
      have he : finrank F W = finrank F (H i) := by
        unfold W
        rw [← LinearMap.range_domRestrict]
        exact LinearMap.finrank_range_of_inj (fun _ _ h ↦ Subtype.ext (hinj h))
      have hsub : W ≤ H (i + 1) := by
        rintro _ ⟨v, hv, rfl⟩
        exact hle i Q hQ v hv
      rcases ih with hi | hi
      · apply or_iff_not_imp_right.mpr
        intro ht
        have hne : W ≠ ⊥ := by
          intro h
          rw [← he, h, finrank_bot] at hi
          omega
        have hlt : W < H (i + 1) := by
          refine lt_of_le_not_ge hsub fun hrev ↦ hg W hne
            (fun h ↦ ht (top_unique (h ▸ hsub))) (Submodule.smul_le.mpr ?_)
          rintro _ ⟨A, hA, rfl⟩ _ ⟨v, hv, rfl⟩
          apply hrev
          change A ((P * Q) v) ∈ H (i + 1)
          rw [hPQ]
          exact hle i A hA v hv
        rw [← he] at hi
        exact Nat.succ_le_of_lt (hi.trans_lt (Submodule.finrank_lt_finrank_of_lt hlt))
      · rw [hi, finrank_top] at he
        exact Or.inr (top_unique ((Submodule.eq_top_of_finrank_eq he).ge.trans hsub))
  have ht : H (finrank F V - 1) = ⊤ := by
    rcases hdim (finrank F V - 1) with h | h
    · by_contra hne
      have hc := Submodule.finrank_lt hne
      omega
    · exact h
  exact ht.ge (Submodule.mem_top (x := y))

omit [Module.Finite F V] in
private theorem sum_projections {b : Fin n → V} (hb : ∀ i, b i ≠ 0)
    (hd : n = finrank F V) (hn : 0 < n) (E : Fin n → End F V)
    (he : ∀ i j, E i (b j) = if i = j then b j else 0) :
    (∑ i, E i) = 1 ∧ finrank F ↥(Submodule.span F (Set.range E)) = n ∧
      Submodule.span F (Set.range b) = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hli : LinearIndependent F b := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hx := congrArg (E i) hc
    simp [map_sum, he] at hx
    exact hx.resolve_right (hb i)
  have htop := hli.span_eq_top_of_card_eq_finrank ((Fintype.card_fin n).trans hd)
  have hli' : LinearIndependent F E := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hx := LinearMap.congr_fun hc (b i)
    simp [LinearMap.sum_apply, he] at hx
    exact hx.resolve_right (hb i)
  refine ⟨LinearMap.ext_on_range htop ?_,
    (finrank_span_eq_card hli').trans (Fintype.card_fin n), htop⟩
  intro i
  simp [LinearMap.sum_apply, he]

omit [Module.Finite F V] in
private theorem span_rotations_le {B : End F V} (hn : 0 < n)
    (hP : P ∈ S) (hp : P ^ n = 1) (hB : B ∈ S)
    (E : Fin n → End F V) (he : ∀ i, E i = P ^ i.val * B * P ^ (n - 1 - i.val))
    (hsum : (∑ i, E i) = 1) :
    Submodule.span F (Set.range E) ≤ (S ^ (n - 1)).map (LinearMap.mulRight F P) := by
  let Y := (S ^ (n - 1)).map (LinearMap.mulRight F P)
  have h₁ : 1 ∈ Y := by
    refine ⟨P ^ (n - 1), S.pow_mem_pow hP _, ?_⟩
    rwa [LinearMap.mulRight_apply, ← pow_succ, Nat.sub_add_cancel hn]
  have hmem (i : Fin n) (hi : i.val < n - 1) : E i ∈ Y := by
    refine ⟨P ^ i.val * B * P ^ (n - 1 - (i.val + 1)), ?_, ?_⟩
    · have hm := Submodule.mul_mem_mul (Submodule.mul_mem_mul (S.pow_mem_pow hP i.val) hB)
        (S.pow_mem_pow hP (n - 1 - (i.val + 1)))
      rwa [← pow_succ, ← pow_add,
        show i.val + 1 + (n - 1 - (i.val + 1)) = n - 1 by omega] at hm
    · rw [LinearMap.mulRight_apply, mul_assoc _ (P ^ _), ← pow_succ,
        show n - 1 - (i.val + 1) + 1 = n - 1 - i.val by omega, he]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  by_cases hi : i.val < n - 1
  · exact hmem i hi
  have hother : ∑ j ∈ Finset.univ.erase i, E j ∈ Y := by
    refine Y.sum_mem ?_
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    exact hmem j (by omega)
  have heq := (Finset.sum_erase_add _ E (Finset.mem_univ i)).trans hsum
  exact (Y.add_mem_iff_right hother).mp (heq.symm ▸ h₁)

omit [Module.Finite F V] in
private theorem span_rotations_stable {B : End F V}
    (hp : P ^ n = 1) (E : Fin n → End F V)
    (he : ∀ i, E i = P ^ i.val * B * P ^ (n - 1 - i.val)) :
    ∀ X ∈ Submodule.span F (Set.range E),
      P * X * P ^ (n - 1) ∈ Submodule.span F (Set.range E) := by
  let L := (LinearMap.mulRight F (P ^ (n - 1))).comp (LinearMap.mulLeft F P)
  suffices Submodule.span F (Set.range E) ≤ (Submodule.span F (Set.range E)).comap L from
    fun _ h ↦ this h
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change P * E i * P ^ (n - 1) ∈ Submodule.span F (Set.range E)
  apply Submodule.subset_span
  rw [he, ← mul_assoc P, ← mul_assoc P, ← pow_succ' P i.val]
  by_cases hi : i.val + 1 < n
  · refine ⟨⟨i.val + 1, hi⟩, ?_⟩
    rw [he, mul_assoc _ (P ^ (n - 1 - i.val)), ← pow_add,
      show n - 1 - i.val + (n - 1) = n - 1 - (i.val + 1) + n by omega,
      pow_add P _ n, hp, mul_one]
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [he, show i.val + 1 = n by omega, hp, show n - 1 - i.val = 0 by omega,
      pow_zero, mul_one]
    simp

/-- If a space contains a cyclic shift `P` of a basis and one of the rank-one
transitions of that shift, the `n² - n + 1` bound holds over any field. -/
theorem pow_eq_top_of_cycle_edge (hd : n = finrank F V) (hn : 2 ≤ n)
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hP : P ∈ S) (hp : P ^ n = 1)
    {B : End F V} (hB : B ∈ S) {u : V} (hu : u ≠ 0)
    (hz : ∀ i < n - 1, B ((P ^ i) u) = 0) (hl : B ((P ^ (n - 1)) u) = u)
    (hk : n ^ 2 - n + 1 ≤ k) : S ^ k = ⊤ := by
  let b (i : Fin n) := (P ^ i.val) u
  let E (i : Fin n) := P ^ i.val * B * P ^ (n - 1 - i.val)
  have hunit := IsUnit.of_pow_eq_one hp (by omega)
  have hb (i : Fin n) : b i ≠ 0 := fun he ↦ hu
    (((End.isUnit_iff _).mp (hunit.pow i.val)).1 (he.trans (map_zero _).symm))
  have he (i j : Fin n) : E i (b j) = if i = j then b j else 0 := by
    change (P ^ i.val) (B (((P ^ (n - 1 - i.val)) * P ^ j.val) u)) = _
    rw [← pow_add]
    rcases lt_trichotomy j i with h | rfl | h
    · rw [hz _ (by omega), map_zero, ite_eq_right (by omega)]
    · rw [show n - 1 - j.val + j.val = n - 1 by omega, hl, ite_eq_left rfl]
    · rw [show n - 1 - i.val + j.val = j.val - (i.val + 1) + n by omega,
        pow_add P _ n, hp, mul_one, hz _ (by omega), map_zero, ite_eq_right (by omega)]
  obtain ⟨hsum, hdim, hspan⟩ := sum_projections hb hd (by omega) E he
  have hD := span_rotations_le (by omega) hP hp hB E (fun _ ↦ rfl) hsum
  have hrot := span_rotations_stable (B := B) hp E (fun _ ↦ rfl)
  have hsq : n ^ 2 = (n - 1) * (n - 1) + n + n - 1 := by
    rw [sq, Nat.sub_mul, Nat.mul_sub, Nat.mul_one, Nat.one_mul]
    have hh := Nat.le_mul_of_pos_left n (by omega : 0 < n)
    have hlt := Nat.mul_le_mul_right n hn
    omega
  rcases finrank_or_growth_of_rotation (by omega) hP hp hN hfull _ hD hrot with hbig | hg
  · rw [hdim] at hbig
    refine pow_eq_top_of_isUnit_of_finrank hP hunit hN hfull (e := n) (by omega) ?_
    rw [← hd]
    omega
  · have ht : S ^ ((n - 1) * (finrank F V - 1) + n) = ⊤ := by
      apply top_unique
      intro X _
      have hm (i : Fin n) : X * E i ∈ S ^ ((n - 1) * (finrank F V - 1) + n) := by
        obtain ⟨Y, hY, hy⟩ := exists_apply_eq_of_growth (by omega) hP hp hg (hb i) (X (b i))
        have hEq : X * E i = Y * E i := by
          refine LinearMap.ext_on_range hspan ?_
          intro j
          change X (E i (b j)) = Y (E i (b j))
          rw [he]
          split_ifs with hij
          · subst j
            exact hy.symm
          · rw [map_zero, map_zero]
        have hei : E i ∈ S ^ n := by
          have h := Submodule.mul_mem_mul (Submodule.mul_mem_mul (S.pow_mem_pow hP i.val) hB)
            (S.pow_mem_pow hP (n - 1 - i.val))
          rwa [← pow_succ, ← pow_add, show i.val + 1 + (n - 1 - i.val) = n by omega] at h
        rw [hEq, pow_add]
        exact Submodule.mul_mem_mul hY hei
      have h := (S ^ ((n - 1) * (finrank F V - 1) + n)).sum_mem
        (t := Finset.univ) (fun i _ ↦ hm i)
      rwa [← Finset.mul_sum, hsum, mul_one] at h
    rw [← hd] at ht
    exact submodule_pow_eq_top_of_le (by omega) ht (by omega)

end Wielandt
