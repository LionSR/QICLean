/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.Shitov.HeadQuotients
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.Order.Algebra

/-!
# Growth of a space of rows under a return

Let `S` be a space of endomorphisms of an `n`-dimensional space and `P` a map of rank `d`.
If some `X ∈ S ^ r` maps the row space of `P` onto itself by right multiplication, then
the dimensions of `P S ^ (jr)` grow strictly until they reach `nd`, provided some power
of `S` is the full algebra. This applies also when `X` is singular.

The case `r = 1`, `P = 1` is the dimension argument of Sanz, Pérez-García, Wolf and Cirac,
*A quantum version of Wielandt's inequality*, Theorem 1(2), arXiv:0909.5347.
-/

@[expose] public section

namespace Wielandt

open Module

variable {F V W U Z : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U] [AddCommGroup Z] [Module F Z]

/-- Right multiplication by some `X ∈ S ^ k` takes the rows of `P` to linear combinations of
the rows of `Q` without lowering their rank. -/
def RowTransition (S : Submodule F (End F V)) (k : ℕ) (P : V →ₗ[F] W) (Q : V →ₗ[F] U) : Prop :=
  ∃ X ∈ S ^ k, ∃ T : U →ₗ[F] W, P.comp X = T.comp Q ∧
    LinearMap.range (P.comp X) = LinearMap.range P

namespace RowTransition

variable {S : Submodule F (End F V)} {P : V →ₗ[F] W} {Q : V →ₗ[F] U} {R : V →ₗ[F] Z}
  {r s N : ℕ}

/-- Row transitions compose and their lengths add. -/
theorem trans (h : RowTransition S r P Q) (h' : RowTransition S s Q R) :
    RowTransition S (r + s) P R := by
  obtain ⟨X, hX, T, he, hr⟩ := h
  obtain ⟨Y, hY, U, he', hr'⟩ := h'
  refine ⟨X * Y, by rw [pow_add]; exact Submodule.mul_mem_mul hX hY, T.comp U, ?_, ?_⟩
  · rw [End.mul_eq_comp, ← LinearMap.comp_assoc, he, LinearMap.comp_assoc, he',
      LinearMap.comp_assoc]
  · rw [End.mul_eq_comp, ← LinearMap.comp_assoc, he, LinearMap.comp_assoc,
      LinearMap.range_comp (Q.comp Y), hr', ← LinearMap.range_comp, ← he, hr]

/-- The rank cannot decrease along a row transition. -/
theorem finrank_le [Module.Finite F V] (h : RowTransition S r P Q) :
    finrank F (LinearMap.range P) ≤ finrank F (LinearMap.range Q) := by
  obtain ⟨_, _, T, he, hr⟩ := h
  rw [← hr, he, LinearMap.range_comp]
  exact Submodule.finrank_map_le T _

private theorem mem_range_postcomp_iff [Module.Finite F V] {D : Type*}
    [AddCommGroup D] [Module F D] (M : D →ₗ[F] W) (f : V →ₗ[F] W) :
    f ∈ LinearMap.range (postcomp V M) ↔ LinearMap.range f ≤ LinearMap.range M := by
  simpa only [iSup_const] using mem_iSup_range_postcomp_iff (fun _ : Unit ↦ M) f

private theorem range_postcomp_eq [Module.Finite F V] {D : Type*} [AddCommGroup D] [Module F D]
    {Q : D →ₗ[F] W}
    (h : LinearMap.range P = LinearMap.range Q) :
    LinearMap.range (postcomp V P) = LinearMap.range (postcomp V Q) := by
  ext f
  rw [mem_range_postcomp_iff, mem_range_postcomp_iff, h]

/-- Full spanning from the destination gives full spanning from the source after adding
the length of a transition. -/
theorem map_eq_range [Module.Finite F V] (h : RowTransition S r P Q)
    (hq : (S ^ s).map (postcomp V Q) = LinearMap.range (postcomp V Q)) :
    (S ^ (r + s)).map (postcomp V P) = LinearMap.range (postcomp V P) := by
  obtain ⟨X, hX, T, he, hr⟩ := h
  apply le_antisymm LinearMap.map_le_range
  rw [← range_postcomp_eq hr]
  rintro _ ⟨f, rfl⟩
  obtain ⟨g, hg, heq⟩ := hq.symm ▸ LinearMap.mem_range_self (postcomp V Q) f
  refine ⟨X * g, by rw [pow_add]; exact Submodule.mul_mem_mul hX hg, ?_⟩
  change (P.comp X).comp g = (P.comp X).comp f
  rw [he, LinearMap.comp_assoc, LinearMap.comp_assoc]
  exact congrArg (LinearMap.comp T) heq

end RowTransition

variable {S : Submodule F (End F V)} {P : V →ₗ[F] W} {r N : ℕ}

private theorem map_mul_le_of_map_le {D E B : Submodule F (End F V)}
    {Q : V →ₗ[F] W} (h : D.map (postcomp V P) ≤ E.map (postcomp V Q)) :
    (D * B).map (postcomp V P) ≤ (E * B).map (postcomp V Q) := by
  rintro _ ⟨f, hf, rfl⟩
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro a ha b hb
    obtain ⟨c, hc, he⟩ := h ⟨a, ha, rfl⟩
    exact ⟨c * b, Submodule.mul_mem_mul hc hb, congrArg (fun M : V →ₗ[F] W ↦ M.comp b) he⟩
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

variable [Module.Finite F V]

private theorem finrank_postcomp (P : V →ₗ[F] W) :
    finrank F (LinearMap.range (postcomp V P)) = finrank F V * finrank F (LinearMap.range P) := by
  let U := LinearMap.range P
  have hi : Function.Injective (postcomp V U.subtype) := by
    intro X Y h
    exact LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun h x)
  have hr : LinearMap.range (postcomp V P) = LinearMap.range (postcomp V U.subtype) :=
    RowTransition.range_postcomp_eq (Submodule.range_subtype U).symm
  rw [hr, LinearMap.finrank_range_of_inj hi, Module.finrank_linearMap]

private theorem strict_growth_of_return {e : ℕ}
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hr : 0 < r) (h : RowTransition S r P P)
    (he : (S ^ e).map (postcomp V P) ≠ LinearMap.range (postcomp V P)) :
    finrank F ((S ^ e).map (postcomp V P)) <
      finrank F ((S ^ (r + e)).map (postcomp V P)) := by
  obtain ⟨X, hX, T, hT, hR⟩ := h
  let L := postcomp V T
  let M := postcomp V P
  let H (k : ℕ) := (S ^ k).map M
  have hstable : (LinearMap.range M).map L = LinearMap.range M := by
    rw [← LinearMap.range_comp, postcomp_comp, ← hT]
    exact RowTransition.range_postcomp_eq hR
  have hinj : Set.InjOn L (LinearMap.range M) :=
    (LinearMap.injOn_iff_surjOn (p := LinearMap.range M) (f := L)
      (fun x hx ↦ hstable.le ⟨x, hx, rfl⟩)).mpr fun _ hx ↦ hstable.ge hx
  have hdim : finrank F ((H e).map L) = finrank F (H e) := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj fun a b hab ↦ Subtype.ext
      (hinj (LinearMap.map_le_range a.property) (LinearMap.map_le_range b.property) hab)
  have hle : (H e).map L ≤ H (r + e) := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨X * f, by rw [pow_add]; exact Submodule.mul_mem_mul hX hf, ?_⟩
    change (P.comp X).comp f = (T.comp P).comp f
    rw [hT]
  rw [← hdim]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne hle fun heq ↦ he ?_
  have hstep (q : ℕ) : H (r + e + q) ≤ (H (e + q)).map L := by
    have hbase : (S ^ (r + e)).map M ≤ (S ^ e).map (postcomp V (T.comp P)) := by
      rw [← postcomp_comp, Submodule.map_comp]
      exact heq.ge
    simp only [H, pow_add (S) (r + e), pow_add (S) e q, ← Submodule.map_comp,
      M, L, postcomp_comp]
    exact map_mul_le_of_map_le hbase
  have hbound (i : ℕ) : finrank F (H (e + r * i)) ≤ finrank F (H e) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, show e + (r * i + r) = r + e + r * i by omega]
      exact (Submodule.finrank_mono (hstep _)).trans ((Submodule.finrank_map_le _ _).trans ih)
  have hh := hbound N
  have hlarge : N ≤ e + r * N := (Nat.le_mul_of_pos_left N hr).trans (Nat.le_add_left _ _)
  unfold H at hh
  rw [submodule_pow_eq_top_of_le hN hfull hlarge, Submodule.map_top] at hh
  exact Submodule.eq_of_le_of_finrank_le LinearMap.map_le_range hh

/-- When a return has length `r`, each step of `r` letters after any starting
length `e` fills at least one more dimension of the rectangular space until full. -/
theorem RowTransition.min_le_finrank_map_pow
    (h : RowTransition S r P P) (hr : 0 < r) (hN : 0 < N) (hfull : S ^ N = ⊤) (e i : ℕ) :
    min (finrank F V * finrank F (LinearMap.range P))
      (finrank F ((S ^ e).map (postcomp V P)) + i) ≤
      finrank F ((S ^ (e + r * i)).map (postcomp V P)) := by
  let H (j : ℕ) := (S ^ (e + r * j)).map (postcomp V P)
  have hdim (j : ℕ) (hj : H j ≠ LinearMap.range (postcomp V P)) :
      finrank F ((S ^ e).map (postcomp V P)) + j ≤ finrank F (H j) := by
    induction j with
    | zero => simp [H]
    | succ j ih =>
      have he : e + r * (j + 1) = r + (e + r * j) := by rw [Nat.mul_succ]; omega
      have hne : H j ≠ LinearMap.range (postcomp V P) := by
        intro hc
        apply hj
        unfold H
        rw [he]
        exact h.map_eq_range hc
      have hlt := strict_growth_of_return hN hfull hr h hne
      unfold H
      rw [he]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hne) hlt)
  by_cases ht : H i = LinearMap.range (postcomp V P)
  · change _ ≤ finrank F (H i)
    rw [ht, finrank_postcomp]
    exact min_le_left _ _
  exact (min_le_right _ _).trans (hdim i ht)

/-- The starting dimension and the number of returns suffice to certify fullness. -/
theorem RowTransition.map_pow_eq_range_of_finrank
    (h : RowTransition S r P P) (hr : 0 < r) (hN : 0 < N) (hfull : S ^ N = ⊤)
    {e i : ℕ} (hcap : finrank F V * finrank F (LinearMap.range P) ≤
      finrank F ((S ^ e).map (postcomp V P)) + i) :
    (S ^ (e + r * i)).map (postcomp V P) = LinearMap.range (postcomp V P) := by
  apply Submodule.eq_of_le_of_finrank_le LinearMap.map_le_range
  rw [finrank_postcomp]
  simpa only [min_eq_left hcap] using h.min_le_finrank_map_pow hr hN hfull e i

/-- A return of length `r` on the row space of a nonzero map of rank `d` gives every
map into its range at suffix length `r * (n * d - 1)`. -/
theorem RowTransition.map_pow_eq_range
    (h : RowTransition S r P P) (hr : 0 < r) (hP : P ≠ 0)
    (hN : 0 < N) (hfull : S ^ N = ⊤) :
    (S ^ (r * (finrank F V * finrank F (LinearMap.range P) - 1))).map (postcomp V P) =
      LinearMap.range (postcomp V P) := by
  have hm : P ∈ (S ^ 0).map (postcomp V P) := by
    refine ⟨1, ?_, ?_⟩
    · rw [pow_zero]
      exact Submodule.one_le.mp le_rfl
    ext
    rfl
  have hx : (⊥ : Submodule F (V →ₗ[F] W)) < (S ^ 0).map (postcomp V P) :=
    bot_lt_iff_ne_bot.mpr fun heq ↦ hP (by rwa [heq, Submodule.mem_bot] at hm)
  have ht := Submodule.finrank_lt_finrank_of_lt hx
  rw [finrank_bot] at ht
  nth_rw 1 [← zero_add (r * _)]
  exact h.map_pow_eq_range_of_finrank hr hN hfull (by omega)

omit [Module.Finite F V] in
private theorem id_transition_of_isUnit {A : End F V} (hA : A ∈ S) (hu : IsUnit A) :
    RowTransition S 1 LinearMap.id (LinearMap.id : End F V) := by
  refine ⟨A, by rwa [pow_one], A, rfl, ?_⟩
  rw [LinearMap.id_comp, LinearMap.range_id]
  exact LinearMap.range_eq_top.mpr ((End.isUnit_iff _).mp hu).2

/-- In the presence of an invertible letter the dimension grows strictly until fullness. -/
theorem finrank_pow_lt_of_isUnit {A : End F V} (hA : A ∈ S) (hu : IsUnit A)
    (hN : 0 < N) (hfull : S ^ N = ⊤) {k : ℕ} (hk : S ^ k ≠ ⊤) :
    finrank F ↥(S ^ k) < finrank F ↥(S ^ (k + 1)) := by
  have hid : postcomp V (LinearMap.id : End F V) = LinearMap.id := by ext; rfl
  have h := strict_growth_of_return hN hfull (by decide) (id_transition_of_isUnit hA hu)
    (e := k)
  rwa [hid, Submodule.map_id, LinearMap.range_id, add_comm 1,
    Submodule.map_id, imp_iff_right hk] at h

/-- Starting from the dimension of any power, each extra letter fills at least one
dimension until the full algebra is reached. -/
theorem pow_eq_top_of_isUnit_of_finrank {A : End F V} (hA : A ∈ S) (hu : IsUnit A)
    (hN : 0 < N) (hfull : S ^ N = ⊤) {e k : ℕ} (he : e ≤ k)
    (hk : finrank F V ^ 2 ≤ finrank F ↥(S ^ e) + (k - e)) : S ^ k = ⊤ := by
  have hr := id_transition_of_isUnit hA hu
  have hid : postcomp V (LinearMap.id : End F V) = LinearMap.id := by ext; rfl
  have hm := hr.map_pow_eq_range_of_finrank (e := e) (i := k - e) (by decide) hN hfull
  rw [hid, Submodule.map_id, LinearMap.range_id, finrank_top, one_mul,
    Nat.add_sub_of_le he, Submodule.map_id, LinearMap.range_id] at hm
  exact hm (by rwa [sq] at hk)

end Wielandt
