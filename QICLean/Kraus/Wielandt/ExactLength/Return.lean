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

private theorem range_postcomp_eq [Module.Finite F V] {Q : V →ₗ[F] W}
    (h : LinearMap.range P = LinearMap.range Q) :
    LinearMap.range (postcomp V P) = LinearMap.range (postcomp V Q) := by
  ext f
  have he (M : V →ₗ[F] W) : f ∈ LinearMap.range (postcomp V M) ↔
      LinearMap.range f ≤ LinearMap.range M := by
    simpa only [iSup_const] using mem_iSup_range_postcomp_iff (fun _ : Unit ↦ M) f
  rw [he, he, h]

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

private theorem finrank_postcomp_le (P : V →ₗ[F] W) :
    finrank F (LinearMap.range (postcomp V P)) ≤ finrank F V * finrank F (LinearMap.range P) := by
  have he : postcomp V P = (postcomp V (LinearMap.range P).subtype).comp
      (postcomp V P.rangeRestrict) := by ext; rfl
  rw [he, ← Module.finrank_linearMap F F V (LinearMap.range P)]
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
    (LinearMap.finrank_range_le _)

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

/-- A return of length `r` on the row space of a nonzero map of rank `d` gives every
left multiple of the map at suffix length `r * (n * d - 1)`. -/
theorem RowTransition.map_pow_eq_range
    (h : RowTransition S r P P) (hr : 0 < r) (hP : P ≠ 0)
    (hN : 0 < N) (hfull : S ^ N = ⊤) :
    (S ^ (r * (finrank F V * finrank F (LinearMap.range P) - 1))).map (postcomp V P) =
      LinearMap.range (postcomp V P) := by
  let H (i : ℕ) := (S ^ (r * i)).map (postcomp V P)
  have hdim (i : ℕ) (hi : H i ≠ LinearMap.range (postcomp V P)) :
      i + 1 ≤ finrank F (H i) := by
    induction i with
    | zero =>
      have hm : P ∈ H 0 := by
        refine ⟨1, ?_, ?_⟩
        · rw [Nat.mul_zero, pow_zero]
          exact Submodule.one_le.mp le_rfl
        ext
        rfl
      have hx : (⊥ : Submodule F (V →ₗ[F] W)) < H 0 :=
        bot_lt_iff_ne_bot.mpr fun heq ↦ hP (by simpa [heq] using hm)
      have ht := Submodule.finrank_lt_finrank_of_lt hx
      rw [finrank_bot] at ht
      exact ht
    | succ i ih =>
      have hne : H i ≠ LinearMap.range (postcomp V P) := by
        intro he
        apply hi
        simpa only [H, Nat.mul_succ, add_comm (r * i)] using h.map_eq_range he
      have hlt := strict_growth_of_return hN hfull hr h hne
      unfold H
      rw [Nat.mul_succ, add_comm (r * i)]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hne) hlt)
  by_contra hne
  have hl := hdim _ hne
  have hu := finrank_postcomp_le P
  apply hne
  exact Submodule.eq_of_le_of_finrank_le LinearMap.map_le_range (hu.trans (le_trans (by omega) hl))

end Wielandt
