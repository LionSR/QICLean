/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.ExactLength.Return
public import QICLean.Algebra.Module.CommutatorRank
import Mathlib.Algebra.Order.Algebra

/-!
# Growth inside the space of commutators

For an invertible letter `A`, keep track of `S ^ j ∩ [A, End V]` instead of the whole
word span. Right multiplication by `A` preserves the commutator space. A step with no
dimension gain forces `A S ^ j ⊆ S ^ j A`.

This cannot happen before fullness when `S A⁻¹` is an algebra. One example is a
projective measurement after an invertible evolution, regardless of outcome ranks.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {S : Submodule F (End F V)} {N k : ℕ}

/-- Start the Sylvester count at an arbitrary positive length. Each subsequent
step increases the dimension by at least one unless the translates agree. -/
theorem finrank_inter_add_le_sylvester {A B : End F V}
    (hA : A ∈ S) (hu : IsUnit A) (hB : B ∈ S)
    (hmove : ∀ j : ℕ, 0 < j → j ≤ k →
      ¬ ∀ X ∈ S ^ j, B * X ∈ (S ^ j).map (mulRight F A))
    {i : ℕ} (hi : i ≤ k) :
    finrank F ↥(S ^ (i + 1) ⊓ range (mulLeft F B - mulRight F A)) + k ≤
      finrank F (range (mulLeft F B - mulRight F A)) + i := by
  let D := range (mulLeft F B - mulRight F A)
  let C (j : ℕ) := S ^ j ⊓ D
  have hinc (j : ℕ) (hj : 0 < j) (hj' : j ≤ k) :
      finrank F (C j) < finrank F (C (j + 1)) := by
    have hi : Function.Injective (mulRight F A) := (IsUnit.isUnit_iff_mulRight_bijective.mp hu).1
    have hdim : finrank F ((C j).map (mulRight F A)) = finrank F (C j) := by
      rw [← LinearMap.range_domRestrict]
      exact finrank_range_of_inj fun _ _ he ↦ Subtype.ext (hi he)
    rw [← hdim]
    apply Submodule.finrank_lt_finrank_of_lt
    apply lt_of_le_of_ne
    · rintro _ ⟨X, ⟨hX, Y, rfl⟩, rfl⟩
      refine ⟨by rw [pow_succ]; exact Submodule.mul_mem_mul hX hA, Y * A, ?_⟩
      change B * (Y * A) - Y * A * A = (B * Y - Y * A) * A
      rw [sub_mul, mul_assoc B]
    · intro he
      apply hmove j hj hj'
      intro X hX
      have hmem : B * X - X * A ∈ C (j + 1) := by
        refine ⟨Submodule.sub_mem _ ?_ ?_, X, rfl⟩
        · rw [pow_succ']
          exact Submodule.mul_mem_mul hB hX
        · rw [pow_succ]
          exact Submodule.mul_mem_mul hX hA
      obtain ⟨Y, hY, hYX⟩ := he.ge hmem
      refine ⟨Y + X, Submodule.add_mem _ hY.1 hX, ?_⟩
      rw [map_add, hYX, mulRight_apply, sub_add_cancel]
  have hdim (r : ℕ) (hr : r ≤ k) (hri : i ≤ r) :
      finrank F (C (i + 1)) + r ≤ finrank F (C (r + 1)) + i := by
    induction r with
    | zero => rw [show i = 0 by omega]
    | succ r ih =>
      rcases eq_or_lt_of_le hri with he | hl
      · rw [he]
      have h := hinc (r + 1) (Nat.succ_pos _) hr
      have h' := ih (by omega) (by omega)
      omega
  exact (hdim k le_rfl hi).trans (Nat.add_le_add_right (Submodule.finrank_mono inf_le_right) _)

/-- Count dimensions in the range of the Sylvester operator `X ↦ B X - X A`.
If the translates by the two letters never agree, the span fills in at most
one step more than the rank of this operator. -/
theorem pow_eq_top_of_sylvester {A B : End F V} (hA : A ∈ S) (hu : IsUnit A) (hB : B ∈ S)
    (hmove : ∀ j : ℕ, 0 < j → j ≤ k → S ^ j ≠ ⊤ →
      ¬ ∀ X ∈ S ^ j, B * X ∈ (S ^ j).map (mulRight F A))
    (hk : finrank F (range (mulLeft F B - mulRight F A)) < k) : S ^ k = ⊤ := by
  by_contra hbad
  have h (j : ℕ) (hj : 0 < j) (hj' : j ≤ k) :=
    hmove j hj hj' (fun he ↦ hbad (submodule_pow_eq_top_of_le hj he hj'))
  have hb := finrank_inter_add_le_sylvester hA hu hB h (Nat.zero_le _)
  omega

/-- If conjugation by a fixed invertible letter moves every proper positive power,
the first full power is at most one more than the rank of its commutator map. -/
theorem pow_eq_top_of_not_normalized {A : End F V} (hA : A ∈ S) (hu : IsUnit A)
    (hmove : ∀ j : ℕ, 0 < j → S ^ j ≠ ⊤ →
      ¬ ∀ X ∈ S ^ j, A * X ∈ (S ^ j).map (mulRight F A))
    (hk : finrank F (range (mulLeft F A - mulRight F A)) < k) : S ^ k = ⊤ :=
  pow_eq_top_of_sylvester hA hu hA (fun j hj _ ↦ hmove j hj) hk

/-- The sharp quadratic bound for any right translate of a unital algebra.
The condition `S A⁻¹ S ⊆ S` says that `S A⁻¹` is closed under products. -/
theorem pow_eq_top_of_algebra_translate {A : (End F V)ˣ} (hA : A.val ∈ S)
    (hclosed : ∀ B ∈ S, ∀ C ∈ S, B * (↑A⁻¹ : End F V) * C ∈ S)
    (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hk : finrank F V ^ 2 - finrank F V + 1 ≤ k) : S ^ k = ⊤ := by
  apply pow_eq_top_of_not_normalized hA A.isUnit _ <|
    lt_of_le_of_lt (finrank_range_commutator_le _) hk
  intro j hj hne hnorm
  have hle : S ^ (j + 1) ≤ (S ^ j).map (mulRight F A.val) := by
    rw [pow_succ']
    apply Submodule.mul_le.mpr
    intro B hB X hX
    obtain ⟨Y, hY, hYX⟩ := hnorm X hX
    refine ⟨B * (↑A⁻¹ : End F V) * Y, ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [pow_succ'] at hY ⊢
      refine Submodule.mul_induction_on hY ?_ ?_
      · intro C hC Z hZ
        rw [← mul_assoc]
        exact Submodule.mul_mem_mul (hclosed B hB C hC) hZ
      · intro U W hU hW
        rw [mul_add]
        exact Submodule.add_mem _ hU hW
    · change Y * A.val = A.val * X at hYX
      rw [mulRight_apply, mul_assoc, hYX, ← mul_assoc, mul_assoc B, Units.inv_mul, mul_one]
  exact (Nat.not_le_of_gt (finrank_pow_lt_of_isUnit hA A.isUnit hN hfull hne))
    ((Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _))

end Wielandt
