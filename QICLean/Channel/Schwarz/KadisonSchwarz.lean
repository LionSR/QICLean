/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.Schwarz.Basic
import QICLean.Channel.Schwarz.AbstractMultiplicativeDomain

/-!
# Kadison–Schwarz bridge for `Fin D` Kraus maps

The canonical polymorphic Kraus Kadison–Schwarz inequality, gap decomposition, and
Kraus-level commutation lemmas live in `QICLean.Channel.Schwarz.Basic` under
`Kraus.*`, while the abstract multiplicative-domain theorems live in
`QICLean.Channel.Schwarz.AbstractMultiplicativeDomain` under `SchwarzMap.*`.

This file retains the `KadisonSchwarz` bridge lemmas used by downstream
developments:

* `KadisonSchwarz.mapLM_isSchwarzMap`: a unital Kraus map satisfies `IsSchwarzMap`.
* `KadisonSchwarz.kraus_commute_of_ks_equality`: vanishing of the Kadison–Schwarz
  gap implies Kraus-level commutation `X * (K i)ᴴ = (K i)ᴴ * Kraus.map K X`.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5,
  Equation (5.2) and Theorem 5.7][Wolf2012QChannels]
-/

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Finset

variable {ι : Type*} [Fintype ι] {D : ℕ}

namespace KadisonSchwarz

/-- A unital Kraus map satisfies Wolf's abstract Schwarz inequality.

Source: Wolf, Equation (5.2), local source
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex`, lines 156--164. -/
theorem mapLM_isSchwarzMap
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (h_unital : Kraus.IsUnital K) :
    IsSchwarzMap (Kraus.mapLM K) := by
  intro X
  change (Kraus.map K (Xᴴ * X) - Kraus.map K Xᴴ * Kraus.map K X).PosSemidef
  rw [← Kraus.map_conjTranspose K X]
  exact Kraus.kadison_schwarz K h_unital X

/-- **From KS equality to Kraus-level identity**.

If the KS gap vanishes (`E(X†X) = E(X)†E(X)`), then each Kraus operator
commutes with `X` in the sense `XKᵢ† = Kᵢ†E(X)` for all `i`. -/
theorem kraus_commute_of_ks_equality (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (h_unital : Kraus.IsUnital K) (X : Matrix (Fin D) (Fin D) ℂ)
    (h_eq : Kraus.map K (Xᴴ * X) = (Kraus.map K X)ᴴ * Kraus.map K X) :
    ∀ i : ι, X * (K i)ᴴ = (K i)ᴴ * Kraus.map K X := by
  have h_gap := Kraus.ks_gap_eq_sum_squares K h_unital X
  simp only at h_gap
  have h_sum_zero : ∑ i : ι,
      (X * (K i)ᴴ - (K i)ᴴ * Kraus.map K X)ᴴ *
        (X * (K i)ᴴ - (K i)ᴴ * Kraus.map K X) = 0 := by
    have := sub_eq_zero.mpr h_eq
    rw [h_gap] at this
    exact this
  have h_each := Matrix.eq_zero_of_sum_conjTranspose_mul_self_eq_zero
    (fun i => X * (K i)ᴴ - (K i)ᴴ * Kraus.map K X) h_sum_zero
  intro i
  exact sub_eq_zero.mp (h_each i)

end KadisonSchwarz
