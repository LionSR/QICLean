/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Intertwiners

/-!
# A long power normalized by a letter

If a vector misses a direction at the target length, every invertible letter `A`
normalizes a positive power. Its largest multiple within the target length lies
beyond the midpoint. The set of inputs missing an output under this long power
is preserved by `A`, its inverse and scalar multiplication.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {S W : Submodule F (End F V)} {A : End F V} {x : V} {N k : ℕ}

private theorem normalize_pow (hn : ∀ X ∈ W, A * X ∈ W.map (mulRight F A)) (m : ℕ) :
    ∀ X ∈ W ^ m, A * X ∈ (W ^ m).map (mulRight F A) := by
  induction m with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span]
    intro X hX
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hX
    exact ⟨a • 1, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, by
      rw [mulRight_apply, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]⟩
  | succ m ih =>
    rw [pow_succ]
    intro X hX
    refine Submodule.mul_induction_on hX ?_ ?_
    · intro Y hY Z hZ
      obtain ⟨T, hT, ht⟩ := ih Y hY
      obtain ⟨U, hU, hu⟩ := hn Z hZ
      refine ⟨T * U, Submodule.mul_mem_mul hT hU, ?_⟩
      change T * A = A * Y at ht
      change U * A = A * Z at hu
      rw [mulRight_apply, mul_assoc, hu, ← mul_assoc, ht, mul_assoc]
    · intro Y Z hY hZ
      rw [mul_add]
      exact Submodule.add_mem _ hY hZ

variable [Module.Finite F V]

/-- A missing direction at or beyond the sharp threshold forces every invertible
letter to normalize a word space of length strictly past the midpoint. -/
theorem exists_long_normalized_pow (hA : A ∈ S) (hu : IsUnit A)
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hx : x ≠ 0)
    (hk : finrank F V ^ 2 - finrank F V + 1 ≤ k)
    (hbad : ¬ ∀ y : V, ∃ T ∈ S ^ k, T x = y) :
    ∃ j m : ℕ, j + m = k ∧ m < j ∧
      (S ^ j).map (mulLeft F A) = (S ^ j).map (mulRight F A) := by
  obtain ⟨r, hr, hrk, hn⟩ := exists_pow_translate_of_charpoly_eq
    hA hu hA rfl hN hfull hx hk hbad
  have hdiv := Nat.mod_add_div k r
  refine ⟨r * (k / r), k % r, by omega, ?_, ?_⟩
  · exact (Nat.mod_lt k hr).trans_le (Nat.le_mul_of_pos_right _ (Nat.div_pos hrk hr))
  rw [pow_mul]
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨X, hX, rfl⟩
    exact normalize_pow hn _ _ hX
  refine (Submodule.finrank_map_le _ _).trans ?_
  rw [← range_domRestrict, finrank_range_of_inj]
  exact fun _ _ h ↦ Subtype.ext ((IsUnit.isUnit_iff_mulLeft_bijective.mp hu).1 h)

omit [Module.Finite F V] in
/-- The inputs missing some output of a space normalized by an invertible
operator are invariant under that operator in both directions. -/
theorem missing_apply_iff_of_normalized (hu : IsUnit A)
    (hn : W.map (mulLeft F A) = W.map (mulRight F A)) (z : V) :
    (¬ ∀ y : V, ∃ T ∈ W, T (A z) = y) ↔ (¬ ∀ y : V, ∃ T ∈ W, T z = y) := by
  have h := (End.isUnit_iff _).mp hu
  apply not_congr
  constructor
  · intro he y
    obtain ⟨T, hT, ht⟩ := he (A y)
    obtain ⟨X, hX, hx⟩ := hn.ge (show T * A ∈ W.map (mulRight F A) from ⟨T, hT, rfl⟩)
    exact ⟨X, hX, h.1 ((LinearMap.congr_fun hx z).trans ht)⟩
  · intro he y
    obtain ⟨v, rfl⟩ := h.2 y
    obtain ⟨T, hT, ht⟩ := he v
    obtain ⟨X, hX, hx⟩ := hn.le (show A * T ∈ W.map (mulLeft F A) from ⟨T, hT, rfl⟩)
    exact ⟨X, hX, (LinearMap.congr_fun hx z).trans (congrArg A ht)⟩

end Wielandt
