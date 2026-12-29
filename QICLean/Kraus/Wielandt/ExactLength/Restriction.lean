/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Return
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Testing words on an invariant subspace of one letter

Let an invertible letter preserve a subspace of dimension `d`. Under restriction
to that subspace, the word spans fill the rectangular space after at most
`n * d - 1` letters. The subspace need not be invariant under the other letters.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {S : Submodule F (End F V)} {A : End F V} {N k : ℕ} {U : Submodule F V}

/-- The restrictions of the words to any nonzero invariant subspace of an
invertible letter span all maps from it once the word length reaches `nd - 1`. -/
theorem pow_restrict_eq_top (hA : A ∈ S) (hu : IsUnit A) (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hinv : ∀ x ∈ U, A x ∈ U) (hne : U ≠ ⊥)
    (hk : finrank F V * finrank F U ≤ k + 1) :
    (S ^ k).map (lcomp F V U.subtype) = ⊤ := by
  let B := A.restrict hinv
  let R := lcomp F V U.subtype
  let L := lcomp F V B
  let H (j : ℕ) := (S ^ j).map R
  have hi : Function.Injective B :=
    fun _ _ h ↦ Subtype.ext (((End.isUnit_iff _).mp hu).1 (congrArg Subtype.val h))
  have hs := (LinearMap.injective_iff_surjective (f := B)).mp hi
  have hiL : Function.Injective L := by
    intro X Y h
    ext u
    obtain ⟨v, rfl⟩ := hs u
    exact LinearMap.congr_fun h v
  have hle (j : ℕ) : (H j).map L ≤ H (j + 1) := by
    rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨X * A, by rw [pow_succ]; exact Submodule.mul_mem_mul hX hA, rfl⟩
  have hdim (j : ℕ) : finrank F ((H j).map L) = finrank F (H j) := by
    rw [← range_domRestrict]
    exact finrank_range_of_inj fun _ _ h ↦ Subtype.ext (hiL h)
  have hlt (j : ℕ) (ht : H j ≠ ⊤) : finrank F (H j) < finrank F (H (j + 1)) := by
    rw [← hdim]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (hle j) fun he ↦ ht ?_
    have hstep (q : ℕ) : H (q + (j + 1)) ≤ (H (q + j)).map L := by
      rintro _ ⟨X, hX, rfl⟩
      rw [pow_add] at hX
      refine Submodule.mul_induction_on hX ?_ ?_
      · intro Y hY Z hZ
        obtain ⟨_, ⟨T, hT, rfl⟩, ht'⟩ := he.ge (show R Z ∈ H (j + 1) from ⟨Z, hZ, rfl⟩)
        exact ⟨_, ⟨Y * T, by rw [pow_add]; exact Submodule.mul_mem_mul hY hT, rfl⟩,
          congrArg (fun M : U →ₗ[F] V ↦ Y.comp M) ht'⟩
      · intro X Y hX hY
        rw [map_add]
        exact Submodule.add_mem _ hX hY
    have hb (q : ℕ) : finrank F (H (q + j)) ≤ finrank F (H j) := by
      induction q with
      | zero => rw [zero_add]
      | succ q ih =>
        rw [show q + 1 + j = q + (j + 1) by omega]
        exact (Submodule.finrank_mono (hstep q)).trans ((hdim _).le.trans ih)
    have htop : H (N + j) = ⊤ := by
      unfold H
      rw [submodule_pow_eq_top_of_le hN hfull (by omega), Submodule.map_top]
      exact range_eq_top.mpr fun f ↦ LinearMap.exists_extend f
    exact Submodule.eq_of_le_of_finrank_le le_top (htop ▸ hb N)
  have hg (j : ℕ) (ht : H j ≠ ⊤) : j + 1 ≤ finrank F (H j) := by
    induction j with
    | zero =>
      obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hm : R 1 ∈ H 0 := ⟨1, by rw [pow_zero]; exact Submodule.one_le.mp le_rfl, rfl⟩
      exact finrank_pos_iff.mpr
        ⟨⟨⟨R 1, hm⟩, 0, fun h ↦ hx' (LinearMap.congr_fun (congrArg Subtype.val h) ⟨x, hx⟩)⟩⟩
    | succ j ih =>
      have ht' : H j ≠ ⊤ := by
        intro he
        have hd := Submodule.finrank_mono (hle j)
        rw [hdim, he] at hd
        exact ht (Submodule.eq_of_le_of_finrank_le le_top hd)
      exact Nat.succ_le_of_lt ((ih ht').trans_lt (hlt j ht'))
  by_contra ht
  have hb := Submodule.finrank_lt ht
  rw [finrank_linearMap, mul_comm] at hb
  exact (not_lt_of_ge (hk.trans (hg k ht))) hb

/-- A vector missing an output after `k` steps cannot lie in a small invariant
subspace of an invertible letter. -/
theorem lt_finrank_mul_of_missing (hA : A ∈ S) (hu : IsUnit A) (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hinv : ∀ x ∈ U, A x ∈ U) {x : V} (hx : x ≠ 0) (hxU : x ∈ U)
    (hbad : ¬ ∀ y : V, ∃ T ∈ S ^ k, T x = y) :
    k + 1 < finrank F V * finrank F U := by
  by_contra! hle
  apply hbad
  intro y
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one F hx
  have hne : U ≠ ⊥ := fun h ↦ hx (by rwa [h, Submodule.mem_bot] at hxU)
  obtain ⟨T, hT, he⟩ := (pow_restrict_eq_top hA hu hN hfull hinv hne hle).ge
    (Submodule.mem_top (x := (φ.smulRight y).comp U.subtype))
  refine ⟨T, hT, ?_⟩
  have he' : T x = φ x • y := LinearMap.congr_fun he ⟨x, hxU⟩
  rwa [hφ, one_smul] at he'

end Wielandt
