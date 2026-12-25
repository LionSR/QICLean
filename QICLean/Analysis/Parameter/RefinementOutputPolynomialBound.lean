/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QICLean.Analysis.Parameter.ReferencePolynomialBound
public import QICLean.Init.EmptyIndex
import QICLean.Analysis.Parameter.InterleavedOutputPolynomialBound
import QICLean.Analysis.Parameter.ViableRefinementParameters
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Ring.Star

/-!
# A polynomial bound for the complete scalar refinement cost

The coefficient and integer exponent depend only on fixed reference-profile and gap
parameters. Length, multiplicity and inverse accuracy enter one common monomial.
The bound is the interleaved one with a constant local dimension.
These are numerical auxiliaries to ALVV, arXiv:1602.08828v2, `t:alg1`,
lines 1777–1817. No physical output, probability or running time is asserted here.
-/

@[expose] public section

namespace Real

/-- Fixed scalar reference and gap parameters give a uniform polynomial bound for the
complete recorded refinement cost. Length, multiplicity and inverse requested accuracy are
not used when choosing the coefficient or natural exponent. Numerical auxiliary to ALVV,
arXiv:1602.08828v2, `t:alg1`, lines 1777–1817; the actual physical output is separate. -/
theorem exists_refinement_output_polynomial_bound
    (gamma g u Ktree Kref : ℝ) (D : ℕ)
    (hgamma : 0 < gamma) (hg : 0 < g) (hg1 : g ≤ 1) (hu : 0 ≤ u)
    (hKtree : 0 ≤ Ktree) (hKref : 0 ≤ Kref) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (L r : ℕ) (A eta : ℝ),
      1 ≤ r → gamma ≤ A → A ≤ (L : ℝ) + 1 → 0 < eta →
      let c := gamma / A
      let rho := eta * gamma / (2 * A + eta * gamma)
      let epsilon := c ^ 2 * rho / 32768
      let btree := 16 + log (1 / g) + log (32 * (r : ℝ) * ((L : ℝ) + 1) / (1 / 10000))
      let bref := 16 + log (1 / g) + log (32 * (r : ℝ) * ((L : ℝ) + 1) / epsilon)
      ∀ Btree B : ℕ, 1 ≤ Btree → 1 ≤ B →
        log (Btree : ℝ) ≤ Ktree *
          (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * btree ^ (3 / 4 : ℝ) * u) *
          (1 + log btree) →
        log (B : ℝ) ≤ Kref *
          (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * bref ^ (3 / 4 : ℝ) * u) *
          (1 + log bref) →
        ∀ s : ℕ, (s : ℝ) ≤
          4097 * (r : ℝ) * (1 + log (r : ℝ) + log (D : ℝ) + log 2) →
        let common := max (r ^ 2 * Btree) (r ^ 2 * B)
        let N := Nat.ceil (100 * (D : ℝ) ^ 12 / (c * rho))
        let count := D ^ 6 * s ^ 3
        ((1000000 * (common * N) ^ 2 * (L + 1) * count ^ 2 : ℕ) : ℝ) ≤
          C * (((L : ℝ) + 1) * ((r : ℝ) + 1) * (1 + 1 / eta)) ^ k := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hlogD : 0 ≤ log (D : ℝ) := log_nonneg (by exact_mod_cast hD)
  have hlog2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hD' : log ((2 * D : ℕ) : ℝ) = log 2 + log (D : ℝ) := by
    push_cast
    exact log_mul (by norm_num) hD0.ne'
  obtain ⟨C, hC, -, k, -, h⟩ := exists_interleaved_output_polynomial_bound_with_constants
    gamma g u Ktree Kref (log 2 + log (D : ℝ)) hgamma hg hg1 hu hKtree hKref (by positivity)
  refine ⟨C, hC, k, fun L r A eta hr hgammaA hAL heta ↦ ?_⟩
  intro c rho epsilon btree bref Btree B hBtree hB hlogTree hlogRef s hs common N count
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA : 0 < A := hgamma.trans_le hgammaA
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := le_add_of_nonneg_left L.cast_nonneg
  have hlogr := log_nonneg hrR
  have hlogL := log_nonneg hL1
  have hs1 : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
  have hDs : (1 : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * D)
  set a : ℝ := 3 / (32 * ((2 * D : ℕ) : ℝ) ^ 12 * ((max s 1 : ℕ) : ℝ) ^ 5) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]
    nlinarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ hDs (n := 12))
      (one_le_pow₀ hs1 (n := 5))]
  have htau : a ^ 2 / 1048576 ≤ 1 / 10000 := by
    linarith only [pow_le_one₀ ha0.le ha1 (n := 2)]
  have hgInv : 0 ≤ log (1 / g) := log_nonneg ((le_div_iff₀ hg).mpr (by simpa using hg1))
  have hrL : 1 ≤ (r : ℝ) * ((L : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hrR hL1
  have hbtree : 1 ≤ btree := by
    have := log_nonneg (show 1 ≤ 32 * (r : ℝ) * ((L : ℝ) + 1) / (1 / 10000) by
      linarith only [hrL])
    dsimp only [btree]
    linarith only [this, hgInv]
  have hle : btree ≤ 16 + log (1 / g) +
      log (32 * (r : ℝ) * ((L : ℝ) + 1) / (a ^ 2 / 1048576)) := by
    dsimp only [btree]
    gcongr
  have hlogb := log_nonneg hbtree
  have hb0 : 0 ≤ btree := zero_le_one.trans hbtree
  have hprofile {b' : ℝ} (hb' : btree ≤ b') :
      Ktree * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * btree ^ (3 / 4 : ℝ) * u) * (1 + log btree) ≤
        Ktree * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b' ^ (3 / 4 : ℝ) * u) * (1 + log b') := by
    have hb0' := hb0.trans hb'
    gcongr
  have hbound := h L r (2 * D) (max s 1) A eta hr (by omega) (le_max_right _ _) hgammaA hAL heta
    (by
      rw [hD']
      exact le_mul_of_one_le_right (by positivity) (by linarith only [hlogr, hlogL]))
    (by
      rw [Nat.cast_max, hD', Nat.cast_one]
      refine max_le (hs.trans ?_) ?_
      · exact mul_le_mul_of_nonneg_left (by linarith only [hlogL]) (by positivity)
      · exact one_le_mul_of_one_le_of_one_le (by linarith only [hrR])
          (by linarith only [hlogD, hlog2, hlogr, hlogL]))
    Btree B hBtree hB (hlogTree.trans (hprofile hle)) hlogRef
  have hrho : 0 < c * rho := by positivity
  refine le_trans (Nat.cast_le.mpr ?_) hbound
  have hceil : 1 ≤ Nat.ceil (1 / a) := Nat.one_le_ceil_iff.mpr (one_div_pos.mpr ha0)
  have hDD : D ≤ 2 * D := by omega
  have hcommon : common ≤ max (r ^ 2 * Btree * Nat.ceil (1 / a)) (r ^ 2 * B) :=
    max_le_max (Nat.le_mul_of_pos_right _ hceil) le_rfl
  dsimp only [N, count]
  gcongr
  exact le_max_left s 1

end Real
