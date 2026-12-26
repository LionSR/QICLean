/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.Shitov.BasicPeriod
public import Mathlib.Data.Matrix.Basic
import QICLean.Kraus.Wielandt.Shitov.HeadQuotients
import Mathlib.Algebra.Order.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.LocalRing.Basic
import QICLean.Kraus.Wielandt.Shitov.BasicLanguage
import QICLean.Kraus.Wielandt.Shitov.OrbitQuotient
import QICLean.Kraus.Wielandt.Shitov.PrefixSpans
import Mathlib.GroupTheory.GroupAction.Ring

/-!
# Shitov's quadratic bound for exact word spans

Let a family of endomorphisms or square matrices over any field span the
full algebra by products of some fixed positive length. Then the products
of each length at least `D² + 2D - 3` span the same algebra, where `D` is
the dimension of the underlying space.

The proof follows Yaroslav Shitov, *Growth in Matrix Algebras and a
Conjecture of Pérez-García, Verstraete, Wolf and Cirac*, Annales Henri
Poincaré (2026), DOI 10.1007/s00023-026-01728-6. It uses the lexicographic
prefix and periodicity argument of the public preprint (viXra:2308.0028, §4)
and implements the shortening of the period in the quotient by a common
kernel.

Adapted from TNLean, `TNLean/Wielandt/Shitov/Quadratic.lean` and
`TNLean/Wielandt/Shitov.lean`, at commit
`314cfa264f6e8cb7ec1cc4d99526c266e83267fd` (Apache-2.0); combined into one
module.
-/

@[expose] public section

namespace Wielandt

open WordLanguage

section EndomorphismFamily

variable {F V W ι : Type*} [Field F] [LinearOrder ι] [WellFoundedLT ι]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable {A : ι → Module.End F V}

omit [WellFoundedLT ι] [LinearOrder ι] in
private theorem repeatWord_add (w : List ι) (m n : ℕ) :
    repeatWord w (m + n) = repeatWord w m ++ repeatWord w n := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, repeatWord_succ, ih, List.append_assoc]

omit [WellFoundedLT ι] [LinearOrder ι] [Module.Finite F V] in
private theorem wordEval_repeatWord (A : ι → Module.End F V) (w : List ι) (m : ℕ) :
    wordEval A (repeatWord w m) = wordEval A w ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [repeatWord_succ, pow_succ']
    change (List.map A (w ++ repeatWord w m)).prod = _
    rw [List.map_append, List.prod_append]
    exact congrArg ((wordEval A w) * ·) ih

omit [WellFoundedLT ι] [LinearOrder ι] [Module.Finite F V] in
private theorem range_postcomp_pow_le (P : V →ₗ[F] W) (R : Module.End F V)
    {b m : ℕ} (hbm : b ≤ m) :
    LinearMap.range (postcomp V (P.comp (R ^ m))) ≤
      LinearMap.range (postcomp V (P.comp (R ^ b))) := by
  have heq : P.comp (R ^ m) = (P.comp (R ^ b)).comp (R ^ (m - b)) := by
    rw [LinearMap.comp_assoc]
    change P.comp (R ^ m) = P.comp (R ^ b * R ^ (m - b))
    rw [← pow_add, Nat.add_sub_of_le hbm]
  rw [heq]
  exact range_postcomp_comp_le _ _

private theorem exists_repeat_count (h r : ℕ) (hr : 0 < r) :
    ∃ b, h ≤ b * r ∧ b * r ≤ h + r - 1 := by
  by_cases hz : h = 0
  · exact ⟨0, by simp [hz], by simp⟩
  · let b := (h - 1) / r + 1
    have hm := Nat.mod_add_div (h - 1) r
    have hl := Nat.mod_lt (h - 1) hr
    have heq : b * r = r * ((h - 1) / r) + r := by
      dsimp [b]
      rw [Nat.add_mul, one_mul, Nat.mul_comm ((h - 1) / r)]
    exact ⟨b, by omega, by omega⟩

private theorem BasicPositions.map_at_persistent_prefix {N : ℕ} (B : BasicPositions A N)
    (hN : 0 < N) (hfull : Submodule.span F (Set.range A) ^ N = ⊤)
    {w u : List ι} (hwlen : w.length = B.head) (hu : IsPersistentPrefix A u)
    (hhead : u.take B.head = w)
    (hlong : N + Module.finrank F V + Module.finrank F V ^ 2 ≤ u.length + B.suffixLength)
    (P : V →ₗ[F] W)
    (hkill : ∀ v : List ι, v.length = w.length → v < w → P.comp (wordEval A v) = 0) :
    (Submodule.span F (Set.range A) ^ B.suffixLength).map
        (postcomp V (P.comp (wordEval A u))) =
      LinearMap.range (postcomp V (P.comp (wordEval A w))) := by
  have hwu : w <+: u := hhead ▸ List.take_prefix _ _
  have hbound := B.head_lt
  apply postcomp_map_eq_range_of_common_prefix (A := A) P hwu
    (submodule_pow_eq_top_of_le hN hfull (by omega)) hkill
  intro v hv heq
  refine B.take_eq_of_persistent hN hfull hlong hv hu (by omega) ?_
  rw [hwlen] at heq
  exact heq.trans hhead.symm

private theorem BasicPositions.earlier_phase_annihilated {N : ℕ} (B : BasicPositions A N)
    (hN : 0 < N) (hfull : Submodule.span F (Set.range A) ^ N = ⊤)
    {w u ρ : List ι} (hwlen : w.length = B.head)
    (hu : u.take B.head = w) (hhu : B.head ≤ u.length)
    (hp : ∀ m, IsPersistentPrefix A (u ++ repeatWord ρ m))
    {b : ℕ} (hb : B.head ≤ b * ρ.length) {v : List ι}
    (hvlen : v.length = B.head) (hv : v < (repeatWord ρ b).take B.head) (j : ℕ) :
    ((((earlierColumns A w).mkQ.comp (wordEval A u)).comp ((wordEval A ρ) ^ j)).comp
      (wordEval A v)) = 0 := by
  let z := (repeatWord ρ b).take B.head
  let u' := u ++ repeatWord ρ j
  let c := u' ++ v
  let t := u ++ repeatWord ρ (j + b)
  let d := Module.finrank F V
  let e := B.suffixLength
  let E := N + d + d ^ 2 + t.length + e
  let P := (earlierColumns A w).mkQ
  have ht : t = u' ++ repeatWord ρ b := by simp [t, u', repeatWord_add, List.append_assoc]
  have htake : t.take c.length = u' ++ z := by
    rw [ht, show c.length = u'.length + B.head by simp [c, hvlen],
      List.take_length_add_append]
  have hclen : c.length ≤ t.length := by
    rw [ht]
    simp [c, hvlen, hb]
  have hcut : c.take w.length = w := by
    rw [hwlen, show c = u ++ (repeatWord ρ j ++ v) by simp [c, u', List.append_assoc],
      List.take_append_of_le_length hhu]
    exact hu
  have htcut : t.take B.head = w := by
    simp only [t]
    rw [List.take_append_of_le_length hhu, hu]
  have hkill : P.comp (wordEval A c) = 0 := by
    apply comp_eval_eq_zero_of_earlier_prefix (A := A) P (w := w) (e := E)
      (by simp only [c, u', hwlen, hvlen, List.length_append]; omega)
      (submodule_pow_eq_top_of_le hN hfull (by dsimp [E]; omega))
      hcut (fun _ hlen hlt => earlierColumns_mkQ_comp_eval_eq_zero hlen hlt)
    intro y hy heq
    have hlong : N + d + d ^ 2 ≤ c.length + E := by dsimp [E]; omega
    have hlen : t.length ≤ c.length + E - e := by dsimp [E]; omega
    have hy' := B.take_eq_of_persistent (z := t) hN hfull hlong hy (hp (j + b)) hlen (by
      rw [hwlen] at heq
      exact heq.trans htcut.symm)
    have hycut :=
      congrArg (List.take c.length) hy'
    simp only [List.take_take, Nat.min_eq_left hclen, htake] at hycut
    rw [hycut]
    exact List.append_left_lt hv
  simpa only [P, c, u', postcomp_eval_append, wordEval_repeatWord] using hkill

private theorem BasicPositions.shortened_head_range {N : ℕ} (B : BasicPositions A N)
    (hN : 0 < N) (hfull : Submodule.span F (Set.range A) ^ N = ⊤)
    {w u ρ : List ι} (hwlen : w.length = B.head) (hu : u.take B.head = w)
    (hhu : B.head ≤ u.length) (hρ : 0 < ρ.length)
    (hp : ∀ m, IsPersistentPrefix A (u ++ repeatWord ρ m))
    {b : ℕ} (hb : B.head ≤ b * ρ.length) :
    LinearMap.range (postcomp V ((earlierColumns A w).mkQ.comp (wordEval A w))) ≤
      (Submodule.span F (Set.range A) ^ B.suffixLength).map
        (postcomp V (((earlierColumns A w).mkQ.comp (wordEval A u)).comp (wordEval A ρ ^ b))) := by
  let d := Module.finrank F V
  let m := b + (N + d + d ^ 2)
  let z := (repeatWord ρ b).take B.head
  let R := wordEval A ρ
  let P := (earlierColumns A w).mkQ
  let M := P.comp (wordEval A u)
  let Q := (orbitKernel M R).mkQ
  have hbm : b ≤ m := by dsimp [m]; omega
  have hlen : N + d + d ^ 2 ≤ (repeatWord ρ m).length := by
    rw [length_repeatWord]
    exact (Nat.le_add_left (N + d + d ^ 2) b).trans (Nat.le_mul_of_pos_right m hρ)
  have hzlen : z.length = B.head := by
    simp only [z, List.length_take, length_repeatWord, Nat.min_eq_left hb]
  have hz : (repeatWord ρ m).take B.head = z := by
    rw [show m = b + (m - b) by omega, repeatWord_add, List.take_append_of_le_length]
    simpa using hb
  have hkill : ∀ v : List ι, v.length = z.length → v < z → Q.comp (wordEval A v) = 0 := by
    intro v hvlen hv
    exact orbitKernel_mkQ_comp_eq_zero M R (wordEval A v) fun j =>
      B.earlier_phase_annihilated hN hfull hwlen hu hhu hp hb (hvlen.trans hzlen) hv j
  have hper (j : ℕ) : IsPersistentPrefix A (repeatWord ρ j) := by
    have hd := (factorClosed_persistentPrefixes hN hfull).drop (hp j) u.length
    simpa only [List.drop_append_length, Set.mem_ofPred_eq] using hd
  have hL := B.map_at_persistent_prefix hN hfull hzlen (hper m) hz
    (hlen.trans (Nat.le_add_right _ _)) Q hkill
  rw [wordEval_repeatWord] at hL
  have hR : LinearMap.range (postcomp V (Q.comp (R ^ b))) =
      LinearMap.range (postcomp V (Q.comp (wordEval A z))) := by
    apply le_antisymm
    · have hpref : z <+: repeatWord ρ b := List.take_prefix _ _
      obtain ⟨t, ht⟩ := hpref
      rw [show R ^ b = wordEval A (repeatWord ρ b) by exact (wordEval_repeatWord A ρ b).symm,
        ← ht, postcomp_eval_append]
      exact range_postcomp_comp_le _ _
    · rw [← hL]
      exact LinearMap.map_le_range.trans (range_postcomp_pow_le Q R hbm)
  have hshort := map_postcomp_pow_shorten M R _ hbm (hL.trans hR.symm)
  have hhead : (u ++ repeatWord ρ m).take B.head = w := by
    rw [List.take_append_of_le_length hhu, hu]
  have hM := B.map_at_persistent_prefix hN hfull hwlen (hp m) hhead
    (hlen.trans (by simp only [List.length_append]; omega)) P
    (fun _ hlen hlt => earlierColumns_mkQ_comp_eval_eq_zero hlen hlt)
  rw [postcomp_eval_append, wordEval_repeatWord] at hM
  rw [hshort, ← hM]
  exact LinearMap.map_le_range.trans (range_postcomp_pow_le M R hbm)

/-- Shitov's quadratic bound for finite families of endomorphisms.
If fixed-length words span at one positive length, they span at every
length at least `D² + 2D - 3` in dimension `D ≥ 2`.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem wordSpan_eq_top_of_shitov_bound (A : ι → Module.End F V)
    {N k : ℕ} (hD : 2 ≤ Module.finrank F V) (hN : 0 < N)
    (hfull : Submodule.span F (Set.range A) ^ N = ⊤)
    (hk : Module.finrank F V ^ 2 + 2 * Module.finrank F V - 3 ≤ k) :
    Submodule.span F (Set.range A) ^ k = ⊤ := by
  obtain ⟨B⟩ := exists_basicPositions (A := A) (by omega) hfull
  have hpt := B.head_le_tail hN hfull
  have hhead := B.head_lt
  have htail := B.tail_lt
  apply pow_eq_top_of_spanning_head_quotients (h := B.head) hN hfull
  intro w hwlen hw
  obtain ⟨u, ρ, hu, hhu, hρ, htrans, hp⟩ := B.exists_periodic_prefix hN hfull hwlen hw
  obtain ⟨b, hb, hb'⟩ := exists_repeat_count B.head ρ.length hρ
  let P := (earlierColumns A w).mkQ
  let y := u ++ repeatWord ρ b
  let S := Submodule.span F (Set.range A)
  let e := B.suffixLength
  have hlen : y.length + e ≤ k := by
    simp only [y, List.length_append, length_repeatWord, e, BasicPositions.suffixLength]
    omega
  let x := k - (y.length + e)
  have hshort := B.shortened_head_range hN hfull hwlen hu hhu hρ hp hb
  rw [← wordEval_repeatWord, ← postcomp_eval_append] at hshort
  have hpad : LinearMap.range (postcomp V ((earlierColumns A w).mkQ.comp (wordEval A w))) ≤
      (S ^ (e + x)).map (postcomp V (P.comp (wordEval A y))) := by
    have ht : (S ^ e).map (postcomp V (P.comp (wordEval A y))) =
        LinearMap.range (postcomp V (P.comp (wordEval A y))) := by
      apply le_antisymm LinearMap.map_le_range
      have hpref : w <+: y := by
        have hcut := List.take_prefix B.head y
        rwa [show y.take B.head = w by
          rw [show y = u ++ repeatWord ρ b from rfl, List.take_append_of_le_length hhu, hu]] at hcut
      obtain ⟨v, hv⟩ := hpref
      have hrange : LinearMap.range (postcomp V (P.comp (wordEval A y))) ≤
          LinearMap.range (postcomp V (P.comp (wordEval A w))) := by
        rw [← hv, postcomp_eval_append]
        exact range_postcomp_comp_le _ _
      exact hrange.trans hshort
    rw [map_pow_add_eq_range _ S hN hfull ht x, ← ht]
    exact hshort
  refine hpad.trans ?_
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨(wordEval A y).comp f, ?_, by ext z; rfl⟩
  have hprod : wordEval A y * f ∈ S ^ (y.length + (e + x)) := by
    rw [pow_add]
    exact Submodule.mul_mem_mul (wordEval_mem_pow A y) hf
  have heq : y.length + (e + x) = k := by dsimp [x]; omega
  rwa [heq] at hprod

end EndomorphismFamily

section SubmoduleAndMatrix

open scoped Pointwise

variable {F V : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]

private theorem one_eq_top_of_finrank_le_one (hD : Module.finrank F V ≤ 1) :
    (1 : Submodule F (Module.End F V)) = ⊤ := by
  by_cases h : Nontrivial (Module.End F V)
  · let := h
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [Submodule.one_eq_span_one_set]
    change Module.finrank F (⊤ : Submodule F (Module.End F V)) ≤
      Module.finrank F (F ∙ (1 : Module.End F V))
    rw [finrank_span_singleton one_ne_zero, finrank_top, Module.finrank_linearMap]
    exact Nat.mul_le_mul hD hD
  · let := not_nontrivial_iff_subsingleton.mp h
    exact Subsingleton.elim _ _

/-- The quadratic bound for powers of a subspace of endomorphisms.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem endSubmodule_pow_eq_top_of_shitov_bound (S : Submodule F (Module.End F V))
    {N k : ℕ} (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hk : Module.finrank F V ^ 2 + 2 * Module.finrank F V - 3 ≤ k) :
    S ^ k = ⊤ := by
  by_cases hD : 2 ≤ Module.finrank F V
  · let b := Module.finBasis F S
    let A := S.subtype ∘ b
    have hS : Submodule.span F (Set.range A) = S := by
      rw [show A = S.subtype ∘ b from rfl, Set.range_comp, ← Submodule.map_span,
        b.span_eq, Submodule.map_top, Submodule.range_subtype]
    simpa only [hS] using wordSpan_eq_top_of_shitov_bound A hD hN (by rwa [hS]) hk
  · have hone := one_eq_top_of_finrank_le_one (F := F) (V := V) (by omega)
    have htop : (⊤ : Submodule F (Module.End F V)) * S = ⊤ := by
      apply top_unique
      calc
        ⊤ = S ^ N := hfull.symm
        _ = S ^ (N - 1) * S := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ ⊤ * S := Submodule.smul_mono_left le_top
    rw [← hone, one_mul] at htop
    rw [htop, one_pow, hone]

/-- The quadratic bound for powers of a subspace of square matrices.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem matrixSubmodule_pow_eq_top_of_shitov_bound {I : Type*} [Fintype I] [DecidableEq I]
    (S : Submodule F (Matrix I I F)) {N k : ℕ} (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hk : Fintype.card I ^ 2 + 2 * Fintype.card I - 3 ≤ k) :
    S ^ k = ⊤ := by
  let e : Matrix I I F ≃ₐ[F] Module.End F (I → F) := Matrix.toLinAlgEquiv'
  let T := S.map e.toLinearMap
  have hpow (n : ℕ) : (S ^ n).map e.toLinearMap = T ^ n :=
    Submodule.map_pow S e.toAlgHom n
  have ht : T ^ N = ⊤ := by
    rw [← hpow, hfull, Submodule.map_top, LinearEquiv.range]
  have hTk : T ^ k = ⊤ := endSubmodule_pow_eq_top_of_shitov_bound T hN ht
    (by simpa only [Module.finrank_fintype_fun_eq_card] using hk)
  have htop : (⊤ : Submodule F (Matrix I I F)).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearEquiv.range]
  exact Submodule.map_injective_of_injective e.injective
    ((hpow k).trans (hTk.trans htop.symm))

/-- Shitov's quadratic quantum Wielandt inequality. If the products of
some positive length of a set of matrices span the full matrix algebra,
the products of every length at least `D² + 2D - 3` do so as well.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem matrixSpan_pow_eq_top_of_shitov_bound {I : Type*} [Fintype I] [DecidableEq I]
    (S : Set (Matrix I I F)) {N k : ℕ} (hN : 0 < N)
    (hfull : Submodule.span F (S ^ N) = ⊤)
    (hk : Fintype.card I ^ 2 + 2 * Fintype.card I - 3 ≤ k) :
    Submodule.span F (S ^ k) = ⊤ := by
  rw [← Submodule.span_pow] at hfull ⊢
  exact matrixSubmodule_pow_eq_top_of_shitov_bound _ hN hfull hk

end SubmoduleAndMatrix

end Wielandt
