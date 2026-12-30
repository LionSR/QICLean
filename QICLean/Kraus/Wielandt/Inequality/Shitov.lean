/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Kraus
import QICLean.Kraus.Wielandt.ExactLength.Matrix
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive

/-!
# Shitov's quadratic bound for Kraus word spans

A normal Kraus family of `D × D` complex matrices has full word span at
every length at least `D² - 1`. This follows by counting the dimensions
of the right multiples of deterministic heads. Shitov's `D² + 2D - 3`
bound follows as a corollary.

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

variable {ι : Type*} {D : ℕ}

/-- For a family indexed by any type, one full positive word span implies
full span at every length from `D² - 1` onwards. -/
theorem wordSpan_eq_top_of_sq_sub_one (K : ι → Matrix (Fin D) (Fin D) ℂ)
    {N k : ℕ} (hN : 0 < N) (hfull : wordSpan K N = ⊤)
    (hk : D ^ 2 - 1 ≤ k) : wordSpan K k = ⊤ := by
  exact wordSpan_eq_top_of_isNormal_of_sq_sub_one K ⟨N, hN, hfull⟩ (by simpa using hk)

/-- A normal family of matrices spans at every length `k ≥ D² - 1`. -/
theorem IsNormal.wordSpan_eq_top_of_sq_sub_one
    {K : ι → Matrix (Fin D) (Fin D) ℂ} (hK : IsNormal K)
    {k : ℕ} (hk : D ^ 2 - 1 ≤ k) : wordSpan K k = ⊤ := by
  obtain ⟨N, hN, hfull⟩ := hK
  exact Kraus.wordSpan_eq_top_of_sq_sub_one K hN hfull hk

/-- A single exact-length test for normality in dimension at least two. -/
theorem isNormal_iff_wordSpan_sq_sub_one_eq_top (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hD : 2 ≤ D) : IsNormal K ↔ wordSpan K (D ^ 2 - 1) = ⊤ :=
  ⟨fun h ↦ h.wordSpan_eq_top_of_sq_sub_one le_rfl, fun h ↦
    ⟨_, Nat.sub_pos_of_lt (by nlinarith), h⟩⟩

/-- The `D² - 1` threshold for irreducible primitive quantum channels. -/
theorem wielandtIndex_le_sq_sub_one_of_isPrimitive [Fintype ι] [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : IsTP K)
    (hIrr : IsIrreducibleMap (mapLM K))
    (hPrim : IsPrimitive (mapLM K)) :
    wielandtIndex K ≤ D ^ 2 - 1 :=
  wielandtIndex_le_sq_sub_one K
    (isNormal_of_isIrreducibleMap_of_isPrimitive K hTP hIrr hPrim)

/-- A singular, nonnilpotent element in the one-letter span gives the
shorter bound `D² - D + 1`. No channel normalization is needed. -/
theorem wielandtIndex_le_of_singular_nonnilpotent
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hK : IsNormal K)
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : X ∈ wordSpan K 1)
    (hs : ¬ IsUnit X) (hn : ¬ IsNilpotent X) :
    wielandtIndex K ≤ D ^ 2 - D + 1 := by
  obtain ⟨N, hN, hfull⟩ := hK
  change wordSpan K N = ⊤ at hfull
  rw [wordSpan_one] at hX
  apply wielandtIndex_minimal
  intro k hk
  rw [wordSpan_eq_span_range_pow] at hfull ⊢
  exact Wielandt.matrixSubmodule_pow_eq_top_of_singular_nonnilpotent _ hN hfull hX hs hn
    (by simpa only [Fintype.card_fin] using hk)

/-- If the one-step span has dimension at least `D`, the entirely
singular and invertible-element bounds both give `D² - D + 1`. -/
theorem wielandtIndex_le_of_dim_le_krausRank (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hK : IsNormal K) (hd : D ≤ krausRank K) :
    wielandtIndex K ≤ D ^ 2 - D + 1 := by
  by_cases h : ∀ X ∈ wordSpan K 1, ¬IsUnit X
  · exact wielandtIndex_le_of_singular K hK (by rwa [wordSpan_one] at h)
  push Not at h
  obtain ⟨X, hX, hu⟩ := h
  have hs := wielandtIndex_le_of_isUnit_at K hK hX hu (show 0 < 1 by decide)
  change wielandtIndex K ≤ 1 + (D ^ 2 - krausRank K) at hs
  omega

/-- Shitov's quadratic bound for fixed-length word spans of a complex matrix family:
if some positive word length spans `M_D(ℂ)`, then every length `k ≥ D² + 2D - 3` does.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem wordSpan_eq_top_of_shitov_bound (K : ι → Matrix (Fin D) (Fin D) ℂ)
    {N k : ℕ} (hN : 0 < N) (hfull : wordSpan K N = ⊤)
    (hk : D ^ 2 + 2 * D - 3 ≤ k) : wordSpan K k = ⊤ := by
  apply wordSpan_eq_top_of_sq_sub_one K hN hfull
  by_cases hz : D = 0
  · simp [hz]
  · omega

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
