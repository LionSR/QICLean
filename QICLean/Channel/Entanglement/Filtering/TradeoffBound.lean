/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Filtering.XState

/-!
# Supporting inequalities for one-shot singlet extraction

A positive-map test bounds the excess Bell overlap minus a multiple of
the acceptance probability. We give explicit certificates for oriented
two-qubit X-states. The certificates also cover vanishing populations
in the odd block and complex odd-block coherence.
-/

@[expose] public section

noncomputable section

namespace QuantumInfo.XState

open Matrix Finset
open scoped Matrix Kronecker ComplexOrder

variable {Φ : Pair →ₗ[ℂ] Pair} {t : ℝ}

/-- A supporting-line certificate. The success probability of an event
can be replaced by an excess-overlap test on any operator between
minus and plus the enlarged input. The residual is tested by PPT. -/
theorem Allowed.support (h : Allowed Φ) (ht : 0 ≤ t) (A S U V : Pair)
    (hu : U.PosSemidef) (hv : V.PosSemidef)
    (hp : (A + U + S).PosSemidef) (hm : (A + U - S).PosSemidef)
    (hs : (A - t • S + (1 + t) • V).PosSemidef)
    (hx : (A - t • S + (1 + t) • V).IsPPT) :
    excess (Φ A) - t * mass (Φ A) ≤ t * mass U + (1 + t) * mass V := by
  have h₁ := (h.bounds hp).2
  have h₂ := (h.bounds hm).1
  have h₃ := h.ppt_le hs hx
  simp only [map_add, map_sub, LinearMap.map_smul_of_tower, map_smul, smul_eq_mul] at h₁ h₂ h₃
  have h₄ : excess (Φ S) ≤ mass (Φ A) + mass U := by linarith [h.le hu]
  have h₅ : -mass V ≤ excess (Φ V) := (neg_le_neg (h.le hv)).trans (h.bounds hv).1
  linarith [mul_le_mul_of_nonneg_left h₄ ht,
    mul_le_mul_of_nonneg_left h₅ (by linarith : 0 ≤ 1 + t)]

private def point (i : Fin 2 × Fin 2) (x : ℝ) : Pair :=
  (x : ℂ) • single i i 1

private theorem point_mass (i : Fin 2 × Fin 2) (x : ℝ) : mass (point i x) = x := by
  change (trace (point i x)).re = x
  rw [point, trace_smul, trace_single_eq_same, smul_eq_mul, mul_one, Complex.ofReal_re]

private theorem point_pos (i : Fin 2 × Fin 2) {x : ℝ} (hx : 0 ≤ x) :
    (point i x).PosSemidef :=
  (point_psd i).smul (Complex.zero_le_real.mpr hx)

private theorem even_add (a b k a' b' k' : ℝ) :
    even a b k + even a' b' k' = even (a + a') (b + b') (k + k') := by
  simp only [even, tile, Complex.ofReal_add, map_add, Complex.star_def, Complex.conj_ofReal]
  module

private theorem even_sub (a b k a' b' k' : ℝ) :
    even a b k - even a' b' k' = even (a - a') (b - b') (k - k') := by
  simp only [even, tile, Complex.ofReal_sub, map_sub, Complex.star_def, Complex.conj_ofReal]
  module

private theorem even_scale (t a b k : ℝ) :
    t • even a b k = even (t * a) (t * b) (t * k) := by
  rw [← Complex.coe_smul]
  simp only [even, tile, Complex.ofReal_mul, map_mul, Complex.star_def, Complex.conj_ofReal]
  module

private theorem odd_scale (t c d : ℝ) (z : ℂ) :
    t • odd c d z = odd (t * c) (t * d) (t * z) := by
  rw [← Complex.coe_smul]
  simp only [odd, tile, Complex.ofReal_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  module

private theorem enlarge_even (a b b' k : ℝ) :
    even a b k + point (1, 1) (b' - b) = even a b' k := by
  simp only [even, point, tile, Complex.ofReal_sub]
  module

private theorem enlarge_odd (c d d' : ℝ) (z : ℂ) :
    odd c d z + point (1, 0) (d' - d) = odd c d' z := by
  simp only [odd, point, tile, Complex.ofReal_sub]
  module

namespace Data

variable (X : Data) {r u : ℝ}

private theorem above (hr : 0 < r) (hb : X.b ≤ X.a * r ^ 2) : X.k ≤ X.a * r := by
  have hv := mul_le_mul_of_nonneg_left hb X.ha
  have hn := mul_nonneg X.ha hr.le
  nlinarith [X.evenPSD]

private theorem tests (hr : 0 < r) (hb : X.b ≤ X.a * r ^ 2) :
    let B := even X.a (X.a * r ^ 2) X.k
    let S := even (X.k / r) (X.k * r) (X.a * r)
    (B + S).PosSemidef ∧ (B - S).PosSemidef := by
  have hh := X.above hr hb
  have hp := X.a_pos
  have hk := X.hk
  dsimp only
  rw [even_add, even_sub]
  constructor
  · apply even_psd (by positivity) (by positivity)
    apply le_of_eq
    field_simp
    ring
  apply even_psd (sub_nonneg.mpr ((div_le_iff₀ hr).mpr hh))
    (sub_nonneg.mpr (by simpa only [sq, mul_assoc] using
      mul_le_mul_of_nonneg_right hh hr.le))
  apply le_of_eq
  field_simp
  ring

private theorem remainder (hr : 0 < r) (hb : X.b ≤ X.a * r ^ 2)
    (ht : 0 ≤ t) (htk : t * (X.a * r) ≤ X.k) :
    0 ≤ X.a - t * (X.k / r) ∧ 0 ≤ X.b - t * (X.k * r) ∧
    (X.k - t * (X.a * r)) ^ 2 ≤
      (X.a - t * (X.k / r)) * (X.b - t * (X.k * r)) := by
  have h := X.above hr hb
  have har := mul_pos X.a_pos hr
  have htk' : t * X.k ≤ X.a * r :=
    ((mul_le_mul_of_nonneg_left h ht).trans htk).trans h
  have h₁ : 0 ≤ X.a - t * (X.k / r) := by
    rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ hr]
    exact htk'
  have h₂ : 0 ≤ X.b - t * (X.k * r) := by
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_left _ X.a_pos
    calc X.a * (t * (X.k * r)) = t * (X.a * r) * X.k := by ring
      _ ≤ X.k * X.k := mul_le_mul_of_nonneg_right htk X.hk.le
      _ ≤ X.a * X.b := by simpa only [sq] using X.evenPSD
  refine ⟨h₁, h₂, ?_⟩
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left har]
  have he : X.a * r * ((X.a - t * (X.k / r)) * (X.b - t * (X.k * r)) -
      (X.k - t * (X.a * r)) ^ 2) =
      (X.a * r - t * X.k) * (X.a * X.b - X.k ^ 2) +
      t * ((X.a * r) ^ 2 - X.k ^ 2) * (X.k - t * (X.a * r)) := by
    field_simp
    ring
  rw [he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr htk') (sub_nonneg.mpr X.evenPSD))
    (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr (pow_le_pow_left₀ X.hk.le h 2)))
      (sub_nonneg.mpr htk))


private theorem feasible (hr : 0 < r) (hb : X.b ≤ X.a * r ^ 2)
    (hu : 0 ≤ u) (hd : X.d ≤ X.c * u ^ 2) (ht : 0 ≤ t)
    (he : X.k - t * (X.a * r) = (1 + t) * (X.c * u)) :
    let S := even (X.k / r) (X.k * r) (X.a * r) - odd X.c X.d X.z
    let V := point (1, 0) (X.c * u ^ 2 - X.d)
    let R := X.state - t • S + (1 + t) • V
    R.PosSemidef ∧ R.IsPPT := by
  have hct := X.hc
  have hp : 0 ≤ (1 + t) * X.c := by positivity
  have hq : 0 ≤ (1 + t) * (X.c * u ^ 2) := by positivity
  have hk : t * (X.a * r) ≤ X.k := by
    rw [← sub_nonneg, he]
    positivity
  obtain ⟨ha', hb', hr'⟩ := X.remainder hr hb ht hk
  have h1 : (X.k - t * (X.a * r)) ^ 2 = (1 + t) * X.c * ((1 + t) * (X.c * u ^ 2)) := by
    rw [he]
    ring
  have h2 : Complex.normSq ((↑(1 + t : ℝ) : ℂ) * X.z) ≤
      (1 + t) * X.c * ((1 + t) * (X.c * u ^ 2)) := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal]
    calc
      _ ≤ (1 + t) * (1 + t) * (X.c * (X.c * u ^ 2)) :=
        mul_le_mul_of_nonneg_left (X.oddPSD.trans (mul_le_mul_of_nonneg_left hd X.hc))
          (by positivity)
      _ = _ := by ring
  dsimp only
  have hform : X.state - t • (even (X.k / r) (X.k * r) (X.a * r) - odd X.c X.d X.z) +
      (1 + t) • point (1, 0) (X.c * u ^ 2 - X.d) =
      (even X.a X.b X.k - t • even (X.k / r) (X.k * r) (X.a * r)) +
      (1 + t) • (odd X.c X.d X.z + point (1, 0) (X.c * u ^ 2 - X.d)) := by
    unfold state
    module
  rw [hform, even_scale, even_sub, enlarge_odd, odd_scale]
  exact ⟨(even_psd ha' hb' hr').add (tile_psd _ _ hp hq h2),
    blocks_ppt ha' hb' hp hq h1.le (h2.trans (h1.symm.le.trans hr'))⟩

/-- Dual bound for the entire curved part of the tradeoff. Both
diagonal gaps are complementary slack variables of the local filters. -/
theorem support (h : Allowed Φ) (hr : 0 < r) (hb : X.b ≤ X.a * r ^ 2)
    (hu : 0 ≤ u) (hd : X.d ≤ X.c * u ^ 2) (ht : 0 ≤ t)
    (he : X.k - t * (X.a * r) = (1 + t) * (X.c * u)) :
    excess (Φ X.state) - t * mass (Φ X.state) ≤
      t * (X.a * r ^ 2 - X.b) + (1 + t) * (X.c * u ^ 2 - X.d) := by
  let S := even (X.k / r) (X.k * r) (X.a * r)
  let N := odd X.c X.d X.z
  let U := point (1, 1) (X.a * r ^ 2 - X.b)
  let V := point (1, 0) (X.c * u ^ 2 - X.d)
  let B := even X.a (X.a * r ^ 2) X.k
  have hform : X.state + U = B + N := by
    unfold state U B N
    rw [add_right_comm, enlarge_even]
  have hz : N.PosSemidef := tile_psd _ _ X.hc X.hd X.oddPSD
  obtain ⟨h₁, h₂⟩ := X.tests hr hb
  obtain ⟨hs, hx⟩ := X.feasible hr hb hu hd ht he
  have hplus : (X.state + U + (S - N)).PosSemidef := by
    rw [hform, show B + N + (S - N) = B + S by abel]
    exact h₁
  have hminus : (X.state + U - (S - N)).PosSemidef := by
    rw [hform, show B + N - (S - N) = B - S + (N + N) by abel]
    exact h₂.add (hz.add hz)
  have hh := h.support ht X.state (S - N) U V (point_pos _ (sub_nonneg.mpr hb))
    (point_pos _ (sub_nonneg.mpr hd)) hplus hminus hs hx
  simpa only [U, V, point_mass] using hh

end Data

end QuantumInfo.XState
