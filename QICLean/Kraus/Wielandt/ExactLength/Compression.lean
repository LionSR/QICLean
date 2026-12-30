/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Intertwiners
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith

/-!
# Inserting a low-rank map that commutes with one letter

Split the length `n² - n + 1` as `j + m` with `j > m`. If an input is cyclic for
an invertible letter `A`, inserting a nonzero map `P` of rank at most `n / 2`
commuting with `A` after `m` steps allows the input to reach every output.

The borderline case is rank exactly half. If every vector in `P S^m x` misses
an output after `j` further steps, this space must be at most a line. Counting
the possible images of the cyclic basis would then give `dim (P S^n) ≤ n`.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {S : Submodule F (End F V)} {A P : End F V} {N j m : ℕ} {x : V}

private theorem compression_bounds {n d : ℕ}
    (hk : n ^ 2 - n + 1 ≤ j + m) (hj : m < j) (hd : 2 * d ≤ n) (ht : j + 1 < n * d) :
    n + 1 ≤ n * d ∧ 2 * n ≤ m ∧ ∀ e : ℕ, e < d → n * e ≤ j + 1 := by
  have hsq : 2 * (n * d) ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul_left n hd]
  have hn : 6 ≤ n := by omega
  have hlow : 6 * n ≤ n ^ 2 := by nlinarith
  refine ⟨by omega, by omega, ?_⟩
  intro e he
  have h := Nat.mul_le_mul_left n he
  rw [Nat.mul_succ] at h
  omega

omit [Module.Finite F V] in
private theorem finrank_postcomp_pow_of_cyclic
    (hA : A ∈ S) (hu : IsUnit A) (hc : Commute P A)
    (b : Basis (Fin (finrank F V)) F V) (hb : ∀ i, b i = (A ^ i.val) x)
    (hm : 2 * finrank F V ≤ m) (f : Dual F V)
    (hf : ∀ Y ∈ S ^ m, f (P (Y x)) = 0 → P (Y x) = 0) :
    finrank F ((S ^ finrank F V).map (postcomp V P)) ≤ finrank F V := by
  let n := finrank F V
  let H := (S ^ n).map (postcomp V P)
  let E : H →ₗ[F] Fin n → F := LinearMap.pi fun i ↦
    ((f.comp (A ^ (m - (n + i.val)))).comp (applyₗ (R := F) (b i))).comp H.subtype
  have hi : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    rintro ⟨_, Y, hY, rfl⟩ h
    rw [Submodule.mem_bot]
    apply Subtype.ext
    apply b.ext
    intro i
    let a := m - (n + i.val)
    have he : a + (n + i.val) = m := Nat.sub_add_cancel (by unfold n; omega)
    have ht : A ^ a * (Y * A ^ i.val) ∈ S ^ m := by
      have hz := Submodule.mul_mem_mul (S.pow_mem_pow hA a)
        (Submodule.mul_mem_mul hY (S.pow_mem_pow hA i.val))
      rwa [← pow_add, ← pow_add, he] at hz
    have h0 : f ((A ^ a) (P (Y (b i)))) = 0 := congrFun (LinearMap.mem_ker.mp h) i
    have heq : (A ^ a) (P (Y (b i))) = P ((A ^ a * (Y * A ^ i.val)) x) := by
      rw [hb, mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp P (A ^ a),
        (hc.pow_right a).eq,
        mul_apply_eq_comp]
    rw [heq] at h0
    have hzero := hf _ ht h0
    rw [← heq] at hzero
    exact (map_eq_zero_iff _ ((End.isUnit_iff _).mp (hu.pow a)).1).mp hzero
  simpa only [finrank_fintype_fun_eq_card, Fintype.card_fin] using
    finrank_le_finrank_of_injective hi

private theorem finrank_postcomp_pow_lower
    (hA : A ∈ S) (hu : IsUnit A) (hc : Commute P A) (hp : P ≠ 0)
    (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hd : finrank F V + 1 ≤ finrank F V * finrank F (range P)) :
    finrank F V < finrank F ((S ^ finrank F V).map (postcomp V P)) := by
  have hr : RowTransition S 1 P P := by
    refine ⟨A, by rwa [pow_one], A, hc.eq, ?_⟩
    rw [LinearMap.range_comp, range_eq_top.mpr ((End.isUnit_iff _).mp hu).2, Submodule.map_top]
  have hm : P ∈ (S ^ 0).map (postcomp V P) :=
    ⟨1, by rw [pow_zero]; exact Submodule.one_le.mp le_rfl, rfl⟩
  have hpos : 0 < finrank F ((S ^ 0).map (postcomp V P)) :=
    finrank_pos_iff.mpr ⟨⟨⟨P, hm⟩, 0, fun h ↦ hp (congrArg Subtype.val h)⟩⟩
  have hb := hr.min_le_finrank_map_pow (by decide) hN hfull 0 (finrank F V)
  rw [one_mul, zero_add] at hb
  exact (le_min hd (by omega)).trans hb

private theorem exists_functional_of_invariant [IsAlgClosed F] {U : Submodule F V}
    (hu : U ≠ ⊥) (hinv : ∀ z ∈ U, A z ∈ U) :
    ∃ f : Dual F V, U ⊓ ker f < U ∧ ∀ z ∈ U ⊓ ker f, A z ∈ U ⊓ ker f := by
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  let : Nontrivial U := ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx' (congrArg Subtype.val h)⟩⟩
  let B := A.restrict hinv
  obtain ⟨μ, hμ⟩ := End.exists_eigenvalue B.dualMap
  obtain ⟨g, hg⟩ := hμ.exists_hasEigenvector
  obtain ⟨f, hf⟩ := LinearMap.exists_extend g
  refine ⟨f, lt_of_le_not_ge inf_le_left ?_, ?_⟩
  · intro hle
    apply hg.2
    ext z
    rw [← hf]
    exact (hle z.property).2
  · rintro z ⟨hz, hz'⟩
    refine ⟨hinv _ hz, ?_⟩
    have he : g (B ⟨z, hz⟩) = μ • g ⟨z, hz⟩ := LinearMap.congr_fun hg.apply_eq_smul _
    rw [← hf] at he
    change f (A z) = μ • f z at he
    exact he.trans (by rw [mem_ker.mp hz', smul_zero])

/-- For a cyclic input and an invertible letter, a nonzero commuting map of rank
at most half the dimension, inserted before the midpoint, gives a state that spreads
fully by length `n² - n + 1`. -/
theorem exists_spreading_compression [IsAlgClosed F]
    (hA : A ∈ S) (hu : IsUnit A) (hc : Commute P A) (hp : P ≠ 0)
    (hN : 0 < N) (hfull : S ^ N = ⊤)
    (b : Basis (Fin (finrank F V)) F V) (hb : ∀ i, b i = (A ^ i.val) x)
    (hk : finrank F V ^ 2 - finrank F V + 1 ≤ j + m) (hj : m < j)
    (hd : 2 * finrank F (range P) ≤ finrank F V) :
    ∃ Y ∈ S ^ m, ∀ y : V, ∃ T ∈ S ^ j, T (P (Y x)) = y := by
  have hinv : ∀ z ∈ range P, A z ∈ range P := by
    rintro _ ⟨w, rfl⟩
    exact ⟨A w, LinearMap.congr_fun hc.eq w⟩
  have hx : P x ≠ 0 := by
    intro he
    apply hp
    apply b.ext
    intro i
    rw [hb, ← mul_apply_eq_comp, (hc.pow_right _).eq, mul_apply_eq_comp, he, map_zero,
      LinearMap.zero_apply]
  by_contra hbad
  have hmiss (Y) (hY : Y ∈ S ^ m) : ¬ ∀ y : V, ∃ T ∈ S ^ j, T (P (Y x)) = y :=
    fun h ↦ hbad ⟨Y, hY, h⟩
  have hx' : P ((A ^ m) x) ≠ 0 := by
    rw [← mul_apply_eq_comp, (hc.pow_right _).eq, mul_apply_eq_comp]
    exact (map_ne_zero_iff _ ((End.isUnit_iff _).mp (hu.pow m)).1).mpr hx
  have ht := lt_finrank_mul_of_missing hA hu hN hfull hinv hx'
    (mem_range_self _ _) (hmiss _ (S.pow_mem_pow hA m))
  obtain ⟨hl, hm, he⟩ := compression_bounds hk hj hd ht
  obtain ⟨f, hf, hf'⟩ := exists_functional_of_invariant (mt range_eq_bot.mp hp) hinv
  have hupp := finrank_postcomp_pow_of_cyclic hA hu hc b hb hm f (by
    intro Y hY hzero
    by_contra hne
    exact (not_lt_of_ge (he _ (Submodule.finrank_lt_finrank_of_lt hf)))
      (lt_finrank_mul_of_missing hA hu hN hfull hf' hne
        ⟨mem_range_self _ _, hzero⟩ (hmiss Y hY)))
  exact (not_lt_of_ge hupp) (finrank_postcomp_pow_lower hA hu hc hp hN hfull hl)

/-- If the row space of `P` returns in one step and has dimension at least two,
some nonzero `P X` at length `n` has image inside a proper invariant subspace
of the image of `P`. -/
theorem exists_compressed_word [IsAlgClosed F]
    (hA : A ∈ S) (hu : IsUnit A) (hc : Commute P A) (hp : P ≠ 0)
    (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hd : finrank F V + 1 ≤ finrank F V * finrank F (range P)) :
    ∃ U : Submodule F V, U < range P ∧ (∀ z ∈ U, A z ∈ U) ∧
      ∃ X ∈ S ^ finrank F V, P * X ≠ 0 ∧ range (P * X) ≤ U := by
  have hinv : ∀ z ∈ range P, A z ∈ range P := by
    rintro _ ⟨w, rfl⟩
    exact ⟨A w, LinearMap.congr_fun hc.eq w⟩
  obtain ⟨f, hf, hf'⟩ := exists_functional_of_invariant (mt range_eq_bot.mp hp) hinv
  refine ⟨_, hf, hf', ?_⟩
  let H := (S ^ finrank F V).map (postcomp V P)
  let L := (postcomp V f).domRestrict H
  by_contra! h
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨_, X, hX, rfl⟩ he
    apply Subtype.ext
    change P * X = 0
    by_contra hn
    apply h X hX hn
    apply le_inf
    · exact range_comp_le_range X P
    exact range_le_ker_iff.mpr he
  have hd' := finrank_le_finrank_of_injective hi
  rw [finrank_linearMap, finrank_self, mul_one] at hd'
  exact (not_lt_of_ge hd') (finrank_postcomp_pow_lower hA hu hc hp hN hfull hd)

end Wielandt
