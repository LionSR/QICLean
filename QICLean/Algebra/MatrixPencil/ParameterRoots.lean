/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.MatrixPencil.Eliminant
import Mathlib.Tactic.Ring

/-!
# Completeness of enumerations of the primitive equation

Root transport between a number field and any other field
of characteristic zero only needs the degree bound.
-/

@[expose] public section

open Polynomial

namespace MatrixPencil

variable {K : Type*} [Field K]

/-- Equation before passing to the integral generator. -/
def IsParameter (t : K) : Prop := (leading : K) * t ^ 20 = IntHorner.value t lowerTerms

/-- A solution lifts to the monic equation along the change of variables of the eliminant. -/
theorem IsParameter.root [CharZero K] {t : K} (ht : IsParameter t) :
    (leading : K) * t ∈ eliminant.rootSet K := by
  refine mem_rootSet.mpr ⟨eliminant_monic.ne_zero, ?_⟩
  rw [aeval_def, ← eval_map, eliminant, IntHorner.monicPolynomial, Polynomial.map_sub,
    Polynomial.map_pow, map_X, IntHorner.map_value_X, eval_sub, eval_pow, eval_X,
    IntHorner.eval_value_X, sub_eq_zero]
  have hn : (leading : K) ≠ 0 := by exact_mod_cast (by decide : leading ≠ 0)
  apply mul_left_cancel₀ hn
  rw [IntHorner.value_scale, mul_pow, ← show (leading : K) * t ^ lowerTerms.length =
    IntHorner.value t lowerTerms from ht]
  ring

/-- An integral equation passes through every field embedding. -/
theorem IsParameter.map {L : Type*} [Field L] {t : K}
    (ht : IsParameter t) (φ : K →+* L) : IsParameter (φ t) := by
  unfold IsParameter at *
  simpa only [map_mul, map_intCast, map_pow, IntHorner.map_value] using congrArg φ ht

/-- Twenty distinct solutions exhaust all solutions over the same field. -/
theorem parameter_iff_mem_range [CharZero K] {t : Fin 20 → K} (ht : Function.Injective t)
    (he : ∀ i, IsParameter (t i)) (x : K) : IsParameter x ↔ x ∈ Set.range t := by
  classical
  let u : Fin 20 → eliminant.rootSet K := fun i => ⟨(leading : K) * t i, (he i).root⟩
  have hd : (leading : K) ≠ 0 := by exact_mod_cast (by decide : leading ≠ 0)
  have hu : Function.Injective u := fun i j h =>
    ht (mul_left_cancel₀ hd (congrArg Subtype.val h))
  have hc : Fintype.card (eliminant.rootSet K) ≤ 20 := by
    rw [← eliminant_degree]
    simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using eliminant.ncard_rootSet_le K
  have hb := (Fintype.bijective_iff_injective_and_card u).mpr
    ⟨hu, (Fintype.card_le_of_injective u hu).antisymm (by simpa using hc)⟩
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := hb.2 ⟨(leading : K) * x, hx.root⟩
    exact ⟨i, mul_left_cancel₀ hd (congrArg Subtype.val hi)⟩
  · rintro ⟨i, rfl⟩
    exact he i

end MatrixPencil
