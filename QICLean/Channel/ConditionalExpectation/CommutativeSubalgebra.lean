/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Basic
import QICLean.Channel.ConditionalExpectation.DirectSumConditionalExpectation
import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Channel.Schwarz.AbstractMultiplicativeDomain
import QICLean.Channel.Schwarz.PositiveOnAbelian

/-!
# Positive maps between subalgebras, one of them commutative (Wolf Proposition 1.6)

A positive map between unital `*`-subalgebras of matrix algebras is completely positive when
one of the two algebras is commutative. The trace-preserving conditional expectation onto the
domain reduces this to the statement for full matrix algebras in
`QICLean/Channel/Schwarz/PositiveOnAbelian.lean`.

## Main statements

* `PositiveOnAbelian.exists_isCPMap_extension_of_commute`: such a map is the restriction of a
  completely positive map between the ambient matrix algebras.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Proposition 1.6][Wolf2012QChannels]
-/

public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

namespace PositiveOnAbelian

variable {D D' : ℕ}

/-- **Wolf Proposition 1.6** for maps between unital `*`-subalgebras of matrix algebras: a
positive linear map `S : 𝒜 → ℬ` is the restriction of a completely positive map between the
ambient matrix algebras, hence completely positive, whenever `𝒜` or `ℬ` is commutative.

Compose `S` with the trace-preserving conditional expectation `E` onto `𝒜`. The range of
`T = S ∘ E` lies in `ℬ`. Since `E` is an `𝒜`-module map, it is its own trace adjoint, so the
range of `T*` lies in `𝒜`; now apply `isCPMap_of_isPositiveMap_of_commutingRange_or`.

Local source: `Notes/WolfNoteTexSource/ch01_deconstructing_quantum.tex`, lines 600--614. -/
theorem exists_isCPMap_extension_of_commute
    {𝒜 : StarSubalgebra ℂ (Matrix (Fin D) (Fin D) ℂ)}
    {ℬ : StarSubalgebra ℂ (Matrix (Fin D') (Fin D') ℂ)} (S : 𝒜 →ₗ[ℂ] ℬ)
    (hS : ∀ a : 𝒜, (a : Matrix (Fin D) (Fin D) ℂ).PosSemidef →
      (S a : Matrix (Fin D') (Fin D') ℂ).PosSemidef)
    (hcomm : (∀ a b : 𝒜, Commute a b) ∨ ∀ a b : ℬ, Commute a b) :
    ∃ T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D') (Fin D') ℂ,
      IsCPMap T ∧ ∀ a : 𝒜, T a = S a := by
  obtain ⟨E, hE, hcond⟩ := 𝒜.exists_channel_conditionalExpectation
  let T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D') (Fin D') ℂ :=
    ℬ.toSubalgebra.val.toLinearMap ∘ₗ S ∘ₗ
      E.codRestrict (Subalgebra.toSubmodule 𝒜.toSubalgebra) hcond.range_subset
  have hTapp (X) : T X = S ⟨E X, hcond.range_subset X⟩ := rfl
  have hTE (X) : T (E X) = T X := by simp only [hTapp, hcond.idempotent]
  have hT : IsPositiveMap T := fun X hX ↦ hS _ (hcond.positive X hX)
  refine ⟨T, isCPMap_of_isPositiveMap_of_commutingRange_or hT (hcomm.symm.imp ?_ ?_),
    fun a ↦ by simp only [hTapp, hcond.fixes a a.property]⟩
  · exact fun h X Y ↦ congrArg Subtype.val (h _ _)
  · intro h X Y
    -- `E` is a module map over `𝒜`, so it is its own trace adjoint and `T*` has range in `𝒜`.
    obtain ⟨r, K, hK, -⟩ := hE.exists_kraus_normalized
    have hEK : E = Kraus.mapLM K := LinearMap.ext fun X ↦ hK X
    have hSch : IsSchwarzMap E := hEK ▸ Kraus.mapLM_isSchwarzMap K (by
      simpa [Kraus.IsUnital, hK] using hcond.unital)
    have hmem {A : Matrix (Fin D) (Fin D) ℂ} (hA : A ∈ 𝒜) :
        A ∈ SchwarzMap.multiplicativeDomain E := by
      have hA' : Aᴴ ∈ 𝒜 := star_mem hA
      rw [SchwarzMap.mem_multiplicativeDomain_iff E hSch, hcond.fixes _ (mul_mem hA' hA),
        hcond.fixes _ (mul_mem hA hA'), hcond.fixes _ hA, hcond.fixes _ hA']
      exact ⟨rfl, rfl⟩
    have hrange (W : Matrix (Fin D') (Fin D') ℂ) : traceAdjointMap T W ∈ 𝒜 := by
      set A := traceAdjointMap T W
      suffices E A = A from this ▸ hcond.range_subset A
      refine Matrix.ext_iff_trace_mul_right.2 fun Z ↦ ?_
      calc (E A * Z).trace = (E (E A * Z)).trace := (hE.tp _).symm
        _ = (E A * E Z).trace := by
          rw [(hmem (hcond.range_subset A)).2, hcond.idempotent]
        _ = (E (A * E Z)).trace := by
          rw [(hmem (hcond.range_subset Z)).1, hcond.idempotent]
        _ = (A * E Z).trace := hE.tp _
        _ = (A * Z).trace := by simp only [A, trace_traceAdjointMap_mul, hTE]
    exact congrArg Subtype.val (h ⟨_, hrange X⟩ ⟨_, hrange Y⟩)

end PositiveOnAbelian
