/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Cyclic
public import QICLean.Kraus.Wielandt.ExactLength.Singular
import QICLean.Algebra.Matrix.RankOneFactorization
import QICLean.Spectral.Jordan.FittingDecomposition
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Algebra
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Exact word length for spaces with a rank-one element

For a rank-one letter `B`, a nonzero product `B X B` gives a return of length
one plus the length of `X`. If no such return is shorter than the dimension,
the reachable column spaces from the range of `B` form a complete flag. Over
an infinite field some linear combination of the letters advances every step
of that flag. Subtracting a multiple of `B` makes this combination singular.
If nilpotent it is a shift on a basis, and adding a multiple of `B` closes the cycle.
-/

@[expose] public section

namespace Wielandt

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {S : Submodule F (End F V)} {B : End F V} {n N k : ℕ}

/-- A nonzero `B X B`, with `B` of rank one and `X` of length `j`, gives
the exact word threshold `n + (j + 1) * (n - 1)`. -/
theorem pow_eq_top_of_rank_one_return (hN : 0 < N) (hfull : S ^ N = ⊤) (hB : B ∈ S)
    (hr : finrank F (LinearMap.range B) = 1) {j : ℕ} {X : End F V}
    (hX : X ∈ S ^ j) (hne : B * X * B ≠ 0)
    (hk : finrank F V + (j + 1) * (finrank F V - 1) ≤ k) : S ^ k = ⊤ := by
  have hpos : 0 < finrank F V := by
    have hm := Submodule.finrank_le (LinearMap.range B)
    omega
  have hrow : RowTransition S (j + 1) B B := by
    refine ⟨X * B, by rw [pow_succ]; exact Submodule.mul_mem_mul hX hB, B * X, rfl, ?_⟩
    apply Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _)
    have hh := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr
      (mt LinearMap.range_eq_bot.mp hne))
    rw [finrank_bot] at hh
    rw [hr]
    exact hh
  have hb : B ≠ 0 := by
    intro he
    rw [he, LinearMap.range_zero, finrank_bot] at hr
    contradiction
  refine hrow.pow_eq_top (by omega) (e := 1) (by rwa [pow_one]) hb hN hfull ?_
  rw [hr, mul_one]
  omega

omit [Module.Finite F V] in
private theorem no_short_return
    (h : ∀ j < n - 1, ∀ X ∈ S ^ j, B * X * B = 0) :
    ∀ i < n - 1, (1 ⊔ S) ^ i • LinearMap.range B ≤ LinearMap.ker B := by
  have hle (i j : ℕ) (hij : i + j < n - 1) :
      S ^ j • ((1 ⊔ S) ^ i • LinearMap.range B) ≤ LinearMap.ker B := by
    induction i generalizing j with
    | zero =>
      rw [pow_zero, Submodule.one_smul]
      refine Submodule.smul_le.mpr ?_
      rintro X hX _ ⟨x, rfl⟩
      exact LinearMap.congr_fun (h j (by omega) X hX) x
    | succ i ih =>
      rw [pow_succ' (1 ⊔ S), show ((1 ⊔ S) * (1 ⊔ S) ^ i) • LinearMap.range B =
        (1 ⊔ S) • ((1 ⊔ S) ^ i • LinearMap.range B) from Submodule.smul_assoc _ _ _,
        Submodule.sup_smul, Submodule.one_smul, Submodule.smul_sup]
      apply sup_le (ih j (by omega))
      have hh := ih (j + 1) (by omega)
      rw [pow_succ] at hh
      rwa [← Submodule.smul_assoc]
  intro i hi
  simpa only [pow_zero, Submodule.one_smul] using hle i 0 (by omega)

private theorem flag_finrank (U : ℕ → Submodule F V) (hd : n = finrank F V)
    (h₀ : finrank F (U 0) = 1) (hl : ∀ j < n - 1, U j < U (j + 1)) :
    ∀ j ≤ n - 1, finrank F (U j) = j + 1 := by
  have hstep (j t : ℕ) (ht : j + t ≤ n - 1) :
      finrank F (U j) + t ≤ finrank F (U (j + t)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (Submodule.finrank_lt_finrank_of_lt (hl (j + t) (by omega))))
  intro j hj
  have ha := hstep 0 j (by omega)
  rw [Nat.zero_add, h₀] at ha
  have hb := (hstep j (n - 1 - j) (by omega)).trans (Submodule.finrank_le _)
  omega

private theorem exists_advancing_letter [Infinite F] (U : ℕ → Submodule F V)
    (hstep : ∀ j < n - 1, U j < U (j + 1))
    (hs : ∀ j, U (j + 1) = U j ⊔ S • U j)
    (hr : ∀ j ≤ n - 1, finrank F (U j) = j + 1) :
    ∃ C ∈ S, ∀ j < n - 1, U (j + 1) = U j ⊔ (U j).map C := by
  let T (j : Fin (n - 1)) := ((U j).compatibleMaps (U j)).comap S.subtype
  have hT (j : Fin (n - 1)) : T j ≠ ⊤ := by
    intro heq
    apply (hstep j j.isLt).not_ge
    rw [hs]
    refine sup_le le_rfl (Submodule.smul_le.mpr ?_)
    intro A hA x hx
    have hm : (⟨A, hA⟩ : S) ∈ T j := heq.ge Submodule.mem_top
    exact (show A ∈ (U j).compatibleMaps (U j) from hm) hx
  obtain ⟨C, hC⟩ := Submodule.exists_forall_notMem_of_forall_ne_top T hT
  refine ⟨C, C.property, ?_⟩
  intro j hj
  have hlt : U j < U j ⊔ (U j).map C.val := by
    refine lt_of_le_not_ge le_sup_left fun hle ↦ hC ⟨j, hj⟩ ?_
    exact Submodule.map_le_iff_le_comap.mp (le_sup_right.trans hle)
  have hu : U j ⊔ (U j).map C.val ≤ U (j + 1) := by
    rw [hs]
    refine sup_le_sup le_rfl ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem_smul C.property hx
  apply (Submodule.eq_of_le_of_finrank_le hu ?_).symm
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hr j hj.le] at hdim
  rw [hr _ hj]
  exact hdim

private theorem exists_singular_shift [Infinite F]
    (hn : 2 ≤ n) (hd : n = finrank F V) (hfull : S ^ N = ⊤)
    (hB : B ∈ S) (hr : finrank F (LinearMap.range B) = 1)
    (hs : ∀ j < n - 1, ∀ X ∈ S ^ j, B * X * B = 0)
    {u x : V} (hu : u ≠ 0) (hx : B x = u) :
    ∃ J ∈ S, ¬IsUnit J ∧ (∀ i < n - 1, B ((J ^ i) u) = 0) ∧
      Submodule.span F (Set.range (fun i : Fin n ↦ (J ^ i.val) u)) = ⊤ := by
  let U (i : ℕ) := (1 ⊔ S) ^ i • LinearMap.range B
  have h₀ : U 0 = LinearMap.range B := by unfold U; rw [pow_zero, Submodule.one_smul]
  have hm : u ∈ U 0 := h₀.symm ▸ LinearMap.mem_range.mpr ⟨x, hx⟩
  have hsuc (j : ℕ) : U (j + 1) = U j ⊔ S • U j := by
    unfold U
    rw [pow_succ', show ((1 ⊔ S) * (1 ⊔ S) ^ j) • LinearMap.range B =
      (1 ⊔ S) • ((1 ⊔ S) ^ j • LinearMap.range B) from Submodule.smul_assoc _ _ _,
      Submodule.sup_smul, Submodule.one_smul]
  have hker : ∀ i < n - 1, U i ≤ LinearMap.ker B := no_short_return hs
  have hlt (i : ℕ) (hi : i < n - 1) : U i < U (i + 1) := by
    have ht : U i ≠ ⊤ := fun he ↦ hu
      (hx.symm.trans (hker i hi (he.ge (Submodule.mem_top (x := x)))))
    have hne : U i ≠ ⊥ := by
      have hmon : Monotone U := monotone_nat_of_le_succ fun j ↦ (hsuc j).ge.trans'
        le_sup_left
      exact fun he ↦ hu ((Submodule.mem_bot F).mp (he.le (hmon (Nat.zero_le _) hm)))
    rw [hsuc]
    exact lt_of_le_not_ge le_sup_left fun he ↦
      not_smul_le_of_pow_eq_top hfull hne ht (le_sup_right.trans he)
  have hrank := flag_finrank U hd (h₀.symm ▸ hr) hlt
  have htop : U (n - 1) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((hrank _ le_rfl).trans (by omega))
  obtain ⟨C, hC, hc⟩ := exists_advancing_letter U hlt hsuc hrank
  have hspan (j : ℕ) (hj : j ≤ n - 1) : U j ≤ LinearMap.range B ⊔ (LinearMap.ker B).map C := by
    induction j with
    | zero => rw [h₀]; exact le_sup_left
    | succ j ih =>
      rw [hc j hj]
      exact sup_le (ih (by omega)) ((Submodule.map_mono (hker j hj)).trans le_sup_right)
  obtain ⟨z, hz, _, ⟨y, hy, rfl⟩, he⟩ := Submodule.mem_sup.mp
    (hspan _ le_rfl (htop.ge (Submodule.mem_top (x := C x))))
  have heq : LinearMap.range B = F ∙ u := by
    apply Eq.symm
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (LinearMap.mem_range.mpr ⟨x, hx⟩))) ?_
    rw [hr, finrank_span_singleton hu]
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (heq.le hz)
  let J := C - t • B
  have hJ : J ∈ S := S.sub_mem hC (S.smul_mem _ hB)
  refine ⟨J, hJ, ?_, ?_, ?_⟩
  · intro hj
    have hjx : J (x - y) = 0 := by
      simp [J, hx, show B y = 0 from hy, ← he]
    have he' := ((End.isUnit_iff _).mp hj).1 (hjx.trans (map_zero _).symm)
    exact hu (hx.symm.trans ((congrArg B (sub_eq_zero.mp he')).trans hy))
  · intro i hi
    apply hker i hi
    exact Submodule.smul_mem_smul ((1 ⊔ S).pow_mem_pow
      ((show S ≤ 1 ⊔ S from le_sup_right) hJ) _) ⟨x, hx⟩
  · have hle (j : ℕ) (hj : j ≤ n - 1) :
        U j ≤ Submodule.span F (Set.range (fun i : Fin (j + 1) ↦ (J ^ i.val) u)) := by
      induction j with
      | zero =>
        rw [h₀, heq]
        exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨0, by simp⟩)
      | succ j ih =>
        specialize ih (by omega)
        rw [hc j hj]
        apply sup_le
        · refine ih.trans (Submodule.span_mono ?_)
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨i.val, by omega⟩, rfl⟩
        · rintro _ ⟨v, hv, rfl⟩
          have he' : C v = J v := by simp [J, show B v = 0 from hker j hj hv]
          rw [he']
          refine ((Submodule.span_le.mpr ?_) (ih hv) :
            v ∈ (Submodule.span F _).comap J)
          rintro _ ⟨i, rfl⟩
          refine Submodule.subset_span ⟨⟨i.val + 1, by omega⟩, ?_⟩
          change (J ^ (i.val + 1)) u = J ((J ^ i.val) u)
          rw [pow_succ']
          rfl
    have hfinal := hle (n - 1) le_rfl
    rw [htop, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hfinal
    exact top_unique hfinal

private theorem close_shift (hn : 2 ≤ n) (hd : n = finrank F V)
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hB : B ∈ S)
    {φ : V →ₗ[F] F} {u : V} (hu : u ≠ 0) (hφ : φ ≠ 0) (hb : B = φ.smulRight u)
    {J : End F V} (hJ : J ∈ S) (hj : IsNilpotent J)
    (hz : ∀ i < n - 1, B ((J ^ i) u) = 0)
    (hspan : Submodule.span F (Set.range (fun i : Fin n ↦ (J ^ i.val) u)) = ⊤)
    (hk : n ^ 2 - n + 1 ≤ k) : S ^ k = ⊤ := by
  let c := φ ((J ^ (n - 1)) u)
  have hc : c ≠ 0 := by
    intro he
    apply hφ
    refine LinearMap.ext_on_range hspan ?_
    intro i
    by_cases hi : i.val < n - 1
    · have h := hz i.val hi
      rw [hb, LinearMap.smulRight_apply] at h
      exact (smul_eq_zero.mp h).resolve_right hu
    · rw [show i.val = n - 1 by omega]
      exact he
  let R := c⁻¹ • B
  have hR : R ∈ S := S.smul_mem _ hB
  have hr (i : ℕ) (hi : i < n - 1) : R ((J ^ i) u) = 0 := by simp [R, hz i hi]
  have hl : R ((J ^ (n - 1)) u) = u := by
    change c⁻¹ • B ((J ^ (n - 1)) u) = u
    rw [hb, LinearMap.smulRight_apply]
    exact inv_smul_smul₀ hc _
  let P := J + R
  have he (i : ℕ) (hi : i < n) : (P ^ i) u = (J ^ i) u := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih (by omega)]
      exact (LinearMap.add_apply J R _).trans (by rw [hr i (by omega), add_zero])
  have hret : (P ^ n) u = u := by
    have hpow : J ^ n = 0 := hd.symm ▸ nilpotent_pow_eq_zero_of_finrank J hj
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ', mul_apply_eq_comp,
      he _ (by omega)]
    change J ((J ^ (n - 1)) u) + R ((J ^ (n - 1)) u) = u
    rw [hl, ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n),
      hpow, LinearMap.zero_apply, zero_add]
  have hp : P ^ n = 1 := by
    refine LinearMap.ext_on_range hspan ?_
    intro i
    change (P ^ n) ((J ^ i.val) u) = (J ^ i.val) u
    rw [← he i.val i.isLt, ← mul_apply_eq_comp, ← pow_add, add_comm, pow_add,
      mul_apply_eq_comp, hret]
  refine pow_eq_top_of_cycle_edge hd hn hN hfull (S.add_mem hJ hR) hp hR hu ?_ ?_ hk
  · intro i hi
    rw [he i (by omega)]
    exact hr i hi
  · rw [he _ (by omega)]
    exact hl

/-- Over an infinite field, a space containing a rank-one operator has full
exact word span at length `n² - n + 1` and beyond if any positive power is full. -/
theorem endSubmodule_pow_eq_top_of_rank_one [Infinite F]
    (hn : 2 ≤ finrank F V) (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hB : B ∈ S) (hr : finrank F (LinearMap.range B) = 1)
    (hk : finrank F V ^ 2 - finrank F V + 1 ≤ k) : S ^ k = ⊤ := by
  by_contra hbad
  let n := finrank F V
  have hs (j : ℕ) (hj : j < n - 1) (X : End F V) (hX : X ∈ S ^ j) : B * X * B = 0 := by
    by_contra hne
    apply hbad
    refine pow_eq_top_of_rank_one_return hN hfull hB hr hX hne ?_
    have hle := Nat.mul_le_mul_right (n - 1) (show j + 1 ≤ n - 1 from hj)
    rw [Nat.sub_mul, Nat.mul_sub n n 1, Nat.one_mul, Nat.mul_one] at hle
    rw [sq] at hk
    change 2 ≤ n at hn
    change n * n - n + 1 ≤ k at hk
    change n + (j + 1) * (n - 1) ≤ k
    have hh := Nat.mul_le_mul_right n hn
    omega
  obtain ⟨φ, u, x, hφ, hu, _, hx, hb⟩ := B.exists_smulRight_of_finrank_range_eq_one hr
  obtain ⟨J, hJ, hj, hz, hspan⟩ := exists_singular_shift hn rfl hfull hB hr hs hu hx
  apply hbad
  by_cases hnil : IsNilpotent J
  · exact close_shift hn rfl hN hfull hB hu hφ hb hJ hnil hz hspan hk
  · exact endSubmodule_pow_eq_top_of_singular_letter S hn hN hfull hJ hj (Or.inl hnil) hk

end Wielandt
