/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.ExactLength.Support

/-!
# Joining two nonzero operators by a short word

The orbit of a subspace grows under words of bounded length. Inserting a
word of length at most the codimension of the initial range therefore makes
a product nonzero. A commuting unit on either end allows exact padding.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {S : Submodule F (End F V)} {A P Q : End F V} {N m : ℕ}

private theorem vanish_through_sup
    (h : ∀ i ≤ m, ∀ X ∈ S ^ i, P * X * Q = 0) :
    ∀ X ∈ (1 ⊔ S) ^ m, P * X * Q = 0 := by
  induction m generalizing P with
  | zero =>
    rw [pow_zero]
    exact fun X hx ↦ h 0 le_rfl X (by rwa [pow_zero])
  | succ m ih =>
    rw [pow_succ', Submodule.sup_mul, one_mul]
    intro X hx
    obtain ⟨Y, hy, Z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_add, add_mul, ih (fun i hi ↦ h i (by omega)) Y hy, zero_add]
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro B hB T ht
      rw [← mul_assoc]
      apply ih _ T ht
      intro i hi U hu
      rw [mul_assoc P B U]
      exact h (i + 1) (by omega) _ (by rw [pow_succ']; exact Submodule.mul_mem_mul hB hu)
    intro B Y hB hY
    rw [mul_add, add_mul, hB, hY, zero_add]

variable [Module.Finite F V]

/-- A short word links any two nonzero endomorphisms. -/
theorem exists_short_mul_ne_zero (hfull : S ^ N = ⊤) (hp : P ≠ 0) (hq : Q ≠ 0) :
    ∃ i ≤ finrank F V - finrank F (range Q), ∃ X ∈ S ^ i, P * X * Q ≠ 0 := by
  by_contra! h
  have hg (U : Submodule F V) (hu : U ≠ ⊥) (ht : U ≠ ⊤) : ¬ (1 ⊔ S) • U ≤ U :=
    fun hle ↦ not_smul_le_of_pow_eq_top hfull hu ht
      ((Submodule.smul_mono le_sup_right le_rfl).trans hle)
  have ht := pow_smul_eq_top_of_growth le_sup_left hg (mt range_eq_bot.mp hq)
  apply hp
  apply ker_eq_top.mp
  apply top_unique
  rw [← ht]
  apply Submodule.smul_le.mpr
  rintro X hX _ ⟨y, rfl⟩
  exact LinearMap.congr_fun (vanish_through_sup h X hX) y

/-- If a unit letter commutes with either operator, the joining word can be
padded to any prescribed length past the codimension threshold. -/
theorem exists_mul_ne_zero_of_commute (hA : A ∈ S) (hu : IsUnit A)
    (hfull : S ^ N = ⊤) (hp : P ≠ 0) (hq : Q ≠ 0) (hc : Commute P A ∨ Commute Q A)
    (hm : finrank F V - finrank F (range Q) ≤ m) : ∃ X ∈ S ^ m, P * X * Q ≠ 0 := by
  obtain ⟨i, hi, X, hX, hn⟩ := exists_short_mul_ne_zero hfull hp hq
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (hi.trans hm)
  rcases hc with h | h
  · refine ⟨A ^ t * X, ?_, ?_⟩
    · rw [Nat.add_comm, pow_add]
      exact Submodule.mul_mem_mul (S.pow_mem_pow hA t) hX
    intro he
    apply hn
    apply (IsUnit.isUnit_iff_mulLeft_bijective.mp (hu.pow t)).1
    change A ^ t * (P * X * Q) = A ^ t * 0
    rwa [← mul_assoc, ← mul_assoc, ← (h.pow_right t).eq, mul_assoc P, mul_zero]
  · refine ⟨X * A ^ t, by rw [pow_add]; exact Submodule.mul_mem_mul hX (S.pow_mem_pow hA t),
      ?_⟩
    intro he
    apply hn
    apply (IsUnit.isUnit_iff_mulRight_bijective.mp (hu.pow t)).1
    change P * X * Q * A ^ t = 0 * A ^ t
    rwa [mul_assoc, (h.pow_right t).eq, ← mul_assoc, mul_assoc P X, zero_mul]

end Wielandt
