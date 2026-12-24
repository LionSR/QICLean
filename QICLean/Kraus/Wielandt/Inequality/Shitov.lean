/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.QuantumWielandt
import QICLean.Kraus.Wielandt.Shitov.Quadratic
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive

/-!
# Shitov's quadratic bound for Kraus word spans

Shitov's matrix-algebra bound implies that a normal Kraus family of
`D × D` complex matrices has full word span at every length at least
`D² + 2D - 3`, and hence quantum Wielandt index at most `D² + 2D - 3`.

Source: Yaroslav Shitov, *Growth in Matrix Algebras and a Conjecture of
Pérez-García, Verstraete, Wolf and Cirac*, Annales Henri Poincaré (2026),
DOI 10.1007/s00023-026-01728-6.

Adapted from TNLean, `TNLean/Wielandt/Inequality/Shitov.lean`, at commit
`314cfa264f6e8cb7ec1cc4d99526c266e83267fd` (Apache-2.0); generalized from
`Fin d`-indexed families to arbitrary index types `ι` and added the
normality and primitive-channel corollaries matching
`QICLean.Kraus.Wielandt.QuantumWielandt`.
-/

@[expose] public section

open scoped Matrix

namespace Kraus

/-- The exact word span at length `k` is the `k`-th power of the one-letter span. -/
theorem wordSpan_eq_span_range_pow {ι n : Type*} [Fintype n] [DecidableEq n]
    (K : ι → Matrix n n ℂ) (k : ℕ) :
    wordSpan K k = Submodule.span ℂ (Set.range K) ^ k := by
  induction k with
  | zero =>
    rw [wordSpan_zero, pow_zero, Submodule.one_eq_span_one_set]
    rfl
  | succ k ih => rw [wordSpan_succ, ih, wordSpan_one, pow_succ]

variable {ι : Type*} {D : ℕ}

/-- Shitov's quadratic bound for fixed-length word spans of a complex matrix family:
if some positive word length spans `M_D(ℂ)`, then every length `k ≥ D² + 2D - 3` does.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem wordSpan_eq_top_of_shitov_bound (K : ι → Matrix (Fin D) (Fin D) ℂ)
    {N k : ℕ} (hN : 0 < N) (hfull : wordSpan K N = ⊤)
    (hk : D ^ 2 + 2 * D - 3 ≤ k) : wordSpan K k = ⊤ := by
  rw [wordSpan_eq_span_range_pow] at hfull ⊢
  exact Wielandt.matrixSubmodule_pow_eq_top_of_shitov_bound _ hN hfull
    (by simpa only [Fintype.card_fin] using hk)

/-- A normal complex matrix family of size `D` has full exact word span at
every length at least `D² + 2D - 3`.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem wordSpan_eq_top_of_isNormal_of_shitov_bound
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hK : IsNormal K)
    {k : ℕ} (hk : D ^ 2 + 2 * D - 3 ≤ k) : wordSpan K k = ⊤ := by
  obtain ⟨N, hN, hfull⟩ := hK
  exact wordSpan_eq_top_of_shitov_bound K hN hfull hk

/-- A normal complex matrix family of size `D` has quantum Wielandt index at
most `D² + 2D - 3`.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem wielandtIndex_le_shitov (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hK : IsNormal K) : wielandtIndex K ≤ D ^ 2 + 2 * D - 3 :=
  wielandtIndex_minimal K fun _ hk =>
    wordSpan_eq_top_of_isNormal_of_shitov_bound K hK hk

/-- Every irreducible primitive trace-preserving finite Kraus family on `M_D(ℂ)`
has quantum Wielandt index at most `D² + 2D - 3`.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem wielandtIndex_le_shitov_of_isPrimitive [Fintype ι] [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : IsTP K)
    (hIrr : IsIrreducibleMap (mapLM K))
    (hPrim : IsPrimitive (mapLM K)) :
    wielandtIndex K ≤ D ^ 2 + 2 * D - 3 :=
  wielandtIndex_le_shitov K
    (isNormal_of_isIrreducibleMap_of_isPrimitive K hTP hIrr hPrim)

end Kraus
