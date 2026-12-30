/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.ExactLength.Restriction
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Trace witnesses for missing matrices

The trace pairing identifies the annihilator of an exact word span with a space of
endomorphisms. A nonzero witness cannot have image or row space lying in a small
invariant subspace of one invertible letter.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {S W : Submodule F (End F V)} {A T : End F V} {N k : ℕ}

private theorem ne_zero_trace_test (h : T ≠ 0) :
    ∃ X : End F V, trace F V (T * X) ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! hz
    exact h (LinearMap.ext hz)
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one F hx
  have he : T * f.smulRight x = f.smulRight (T x) := by
    ext y
    simp [mul_apply_eq_comp]
  exact ⟨f.smulRight x, by rw [he, trace_smulRight, hf]; exact one_ne_zero⟩

/-- The trace annihilator, using the bilinear pairing without an adjoint. -/
noncomputable def traceAnnihilator (W : Submodule F (End F V)) : Submodule F (End F V) :=
  W.dualAnnihilator.comap ((LinearMap.mul F (End F V)).compr₂ (trace F V))

omit [Module.Finite F V] in
/-- Membership of the trace annihilator is tested against every element. -/
theorem mem_traceAnnihilator :
    T ∈ traceAnnihilator W ↔ ∀ X ∈ W, trace F V (T * X) = 0 :=
  Submodule.mem_dualAnnihilator _

/-- The dimension of the trace annihilator is the codimension of the word space. -/
theorem finrank_add_traceAnnihilator (W : Submodule F (End F V)) :
    finrank F W + finrank F (traceAnnihilator W) = finrank F V ^ 2 := by
  let L := (LinearMap.mul F (End F V)).compr₂ (trace F V)
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro T hT
    rw [Submodule.mem_bot]
    by_contra hn
    obtain ⟨X, hx⟩ := ne_zero_trace_test hn
    exact hx (LinearMap.congr_fun (mem_ker.mp hT) X)
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi
  have he := (Submodule.equivMapOfInjective L hi (traceAnnihilator W)).finrank_eq
  change _ = finrank F ((W.dualAnnihilator.comap L).map L) at he
  rw [Submodule.map_comap_eq_of_surjective hs] at he
  rw [he, Subspace.finrank_add_finrank_dualAnnihilator_eq, finrank_linearMap, sq]

/-- A trace witness with image in an invariant subspace of dimension `d`
must vanish from length `nd - 1` onwards. -/
theorem eq_zero_of_traceAnnihilator_range_le
    (hA : A ∈ S) (hu : IsUnit A) (hN : 0 < N) (hfull : S ^ N = ⊤)
    {U : Submodule F V} (hinv : ∀ x ∈ U, A x ∈ U)
    (hk : finrank F V * finrank F U ≤ k + 1)
    (hT : T ∈ traceAnnihilator (S ^ k)) (hr : range T ≤ U) : T = 0 := by
  by_contra hn
  have hne : U ≠ ⊥ := fun he ↦ hn (range_eq_bot.mp (bot_unique (hr.trans he.le)))
  obtain ⟨X, hx⟩ := ne_zero_trace_test hn
  obtain ⟨Y, hY, hy⟩ := (pow_restrict_eq_top hA hu hN hfull hinv hne hk).ge
    (Submodule.mem_top (x := X.comp U.subtype))
  have he : Y * T = X * T := LinearMap.ext fun z ↦
    LinearMap.congr_fun hy ⟨T z, hr (mem_range_self T z)⟩
  apply hx
  rw [trace_mul_comm, ← he, trace_mul_comm]
  exact mem_traceAnnihilator.mp hT Y hY

/-- The dual test uses a quotient on which the word space acts on the left. -/
theorem eq_zero_of_traceAnnihilator_le_ker
    (hA : A ∈ S) (hu : IsUnit A) (hN : 0 < N) (hfull : S ^ N = ⊤)
    {U : Submodule F V} (hinv : ∀ x ∈ U, A x ∈ U)
    (hk : finrank F V * finrank F (V ⧸ U) ≤ k + 1)
    (hT : T ∈ traceAnnihilator (S ^ k)) (hr : U ≤ ker T) : T = 0 := by
  by_contra hn
  let P := U.mkQ
  have hp : P ≠ 0 := by
    intro he
    apply hn
    apply LinearMap.ext
    intro z
    apply mem_ker.mp
    apply hr
    exact (Submodule.Quotient.mk_eq_zero U).mp (show P z = 0 by rw [he]; rfl)
  have htr : RowTransition S 1 P P := by
    refine ⟨A, by rwa [pow_one], U.mapQ U A hinv, rfl, ?_⟩
    rw [LinearMap.range_comp, range_eq_top.mpr ((End.isUnit_iff _).mp hu).2, Submodule.map_top]
  have hpos : 0 < finrank F ((S ^ 0).map (postcomp V P)) := by
    have hm : P ∈ (S ^ 0).map (postcomp V P) :=
      ⟨1, by rw [pow_zero]; exact Submodule.one_le.mp le_rfl, rfl⟩
    exact finrank_pos_iff.mpr ⟨⟨⟨P, hm⟩, 0, fun h ↦ hp (congrArg Subtype.val h)⟩⟩
  have hc : finrank F V * finrank F (range P) ≤ finrank F ((S ^ 0).map (postcomp V P)) + k :=
    (Nat.mul_le_mul_left _ (Submodule.finrank_le _)).trans (hk.trans (by omega))
  have hf := htr.map_pow_eq_range_of_finrank (by decide) hN hfull hc
  rw [one_mul, zero_add] at hf
  obtain ⟨X, hx⟩ := ne_zero_trace_test hn
  obtain ⟨Y, hY, hy⟩ := hf.ge (mem_range_self (postcomp V P) X)
  have he : T * Y = T * X := congrArg (fun Z ↦ (U.liftQ T hr).comp Z) hy
  exact hx (he ▸ mem_traceAnnihilator.mp hT Y hY)

omit [Module.Finite F V] in
/-- A witness at a longer length can be shortened by inserting words on both sides. -/
theorem mul_mem_traceAnnihilator {a b j : ℕ} {X Y : End F V}
    (hT : T ∈ traceAnnihilator (S ^ k)) (hX : X ∈ S ^ a) (hY : Y ∈ S ^ b)
    (he : a + b + j = k) : X * T * Y ∈ traceAnnihilator (S ^ j) := by
  apply mem_traceAnnihilator.mpr
  intro Z hZ
  rw [mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, ← mul_assoc Y]
  apply mem_traceAnnihilator.mp hT
  rw [← he, show a + b + j = b + j + a by omega, pow_add, pow_add]
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hY hZ) hX

omit [Module.Finite F V] in
/-- A symmetry of a word space acts by conjugation on its trace witnesses. -/
theorem conj_mem_traceAnnihilator {U : (End F V)ˣ}
    (hn : W.map (mulLeft F U.val) = W.map (mulRight F U.val))
    (hT : T ∈ traceAnnihilator W) :
    U.val * T * (U⁻¹).val ∈ traceAnnihilator W := by
  apply mem_traceAnnihilator.mpr
  intro Z hZ
  obtain ⟨Y, hY, he⟩ := hn.ge (show Z * U.val ∈ W.map (mulRight F U.val) from ⟨Z, hZ, rfl⟩)
  change U.val * Y = Z * U.val at he
  rw [mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc,
    ← he, ← mul_assoc (U⁻¹).val, Units.inv_mul, one_mul]
  exact mem_traceAnnihilator.mp hT Y hY

end Wielandt
