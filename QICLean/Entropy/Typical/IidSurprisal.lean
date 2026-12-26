/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.VonNeumann.Entropy
public import QICLean.Channel.Schmidt.SurprisalMoment
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.FiniteKroneckerPowers
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Analysis.Real.IndependentSums

/-!
# Concentration of the surprisal of independent copies

The spectral distribution of a finite tensor power consists of products of
one-copy eigenvalue weights. Its surprisal has variance linear in the number
of copies. Chebyshev's inequality therefore gives a shrinking tail at a
window of width `k ^ (3 / 4)`.

Zero eigenvalues carry no probability. The logarithm of a product is expanded
only on its positive support; no positive-definiteness hypothesis is used.

OpenAI, *A two-dimensional area law from a global spectral gap* (September 24,
2026), `07-comparators.tex`, lines 255–281, `comparator:high-label`, at
commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
The joint label selection and its polynomial mass bound are separate results.

Independently formalized; no upstream Lean proof text reused.

It also contains the following results.

* `Entropy.surprisalMoment_pi`: exact surprisal moments of independent copies.
* `Entropy.exists_surprisal_upper_tail_pi_le_exp`,
  `Matrix.PosSemidef.exists_re_trace_surprisal_upper_tail_piKronecker_le_exp`: exponential upper
  tails of finite independent-copy surprisal.
* `Matrix.IsHermitian.exp_smul_sub_smul_one_eq_cfc`,
  `Matrix.PosSemidef.re_trace_piKronecker_exp_centered_surprisal`: exact centered exponential
  moments of tensor-power densities.
-/

@[expose] public section

section IidSurprisal

/-
Source: September 24, 2026.
Independently formalized; no upstream Lean proof text reused.
Manuscript: preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/
build/sections/07-comparators.tex
Labels: comparator:high-label.
-/

open scoped BigOperators Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator

noncomputable section
namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}

/-- The actual tensor-power surprisal has the product eigenvalue distribution.
OpenAI area-law manuscript, `07-comparators.tex`, lines 255–263,
`comparator:high-label`. The function is arbitrary because all spectra are finite. -/
theorem PosSemidef.re_trace_piKronecker_mul_cfc_surprisal (hρ : ρ.PosSemidef)
    (k : ℕ) (f : ℝ → ℝ) :
    let p := hρ.isHermitian.eigenvalues
    let ρk := Matrix.piKronecker (fun _ : Fin k ↦ ρ)
    (ρk * cfc f (-CFC.log ρk)).trace.re =
      ∑ x : Fin k → n, (∏ j, p (x j)) * f (-Real.log (∏ j, p (x j))) := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let Uk : unitary (Matrix (Fin k → n) (Fin k → n) ℂ) :=
    ⟨Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix n n ℂ)),
      piKronecker_mem_unitaryGroup fun _ : Fin k ↦ U.property⟩
  let q : (Fin k → n) → ℝ := fun x ↦ ∏ j, hρ.isHermitian.eigenvalues (x j)
  have hconj : Matrix.piKronecker (fun _ : Fin k ↦ ρ) =
      (Uk : Matrix (Fin k → n) (Fin k → n) ℂ) * diagonal (fun x ↦ (q x : ℂ)) *
        star (Uk : Matrix (Fin k → n) (Fin k → n) ℂ) :=
    piKronecker_spectral_form fun _ ↦ hρ.isHermitian
  have hk : (Matrix.piKronecker (fun _ : Fin k ↦ ρ)).IsHermitian :=
    (PosSemidef.piKronecker (fun _ ↦ hρ)).isHermitian
  have hcomp : cfc f (-CFC.log (Matrix.piKronecker (fun _ : Fin k ↦ ρ))) =
      cfc (fun t ↦ f (-Real.log t)) (Matrix.piKronecker (fun _ : Fin k ↦ ρ)) := by
    rw [CFC.log, ← cfc_neg]
    exact (cfc_comp' f (fun t : ℝ ↦ -Real.log t) (Matrix.piKronecker (fun _ : Fin k ↦ ρ))
      (((Matrix.piKronecker (fun _ : Fin k ↦ ρ)).finite_real_spectrum.image _).continuousOn f)
      ((Matrix.piKronecker (fun _ : Fin k ↦ ρ)).finite_real_spectrum.continuousOn _)
      hk.isSelfAdjoint).symm
  have hD : (diagonal (fun x ↦ (q x : ℂ))).IsHermitian := by
    simp [isHermitian_diagonal_iff, IsSelfAdjoint]
  change ((Matrix.piKronecker (fun _ : Fin k ↦ ρ)) *
    cfc f (-CFC.log (Matrix.piKronecker (fun _ : Fin k ↦ ρ)))).trace.re =
      ∑ x, q x * f (-Real.log (q x))
  rw [hcomp, hk.cfc_eq, hk.self_mul_cfc, ← hk.cfc_eq, hconj]
  rw [cfc_conj_unitary hD _ Uk,
    cfc_diagonal q (fun t ↦ t * f (-Real.log t)) ((Set.finite_range q).continuousOn _)]
  rw [trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]

end Matrix

namespace Entropy

variable {n : Type*} [Fintype n]

omit [Fintype n] in
private theorem sum_neg_log_sub {p : n → ℝ} {k : ℕ} {x : Fin k → n} {c : ℝ}
    (hx : ∏ j, p (x j) ≠ 0) :
    ∑ j, (-Real.log (p (x j)) - c) = -Real.log (∏ j, p (x j)) - k * c := by
  simp [Real.log_prod (Finset.prod_ne_zero_iff.mp hx), Finset.sum_sub_distrib]

/-- Chebyshev concentration for independent copies of a finite surprisal law.
OpenAI area-law manuscript, `07-comparators.tex`, lines 255–263,
`comparator:high-label`. Zero weights are permitted. -/
theorem surprisalTail_pi_le_variance {p : n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (k : ℕ) {w : ℝ} (hw : 0 < w) :
    surprisalTail (fun x : Fin k → n ↦ ∏ j, p (x j))
      ((k : ℝ) * ∑ i, Real.negMulLog (p i)) w ≤
        (k : ℝ) * (∑ i, p i * (-Real.log (p i) - ∑ a, Real.negMulLog (p a)) ^ 2) / w ^ 2 := by
  classical
  set H := ∑ i, Real.negMulLog (p i) with hH
  have hd : ∑ i, p i * (-Real.log (p i) - H) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, hH, Real.negMulLog]
    simp
  rw [surprisalTail, ← Finset.sum_filter, ← Finset.sum_filter_ne_zero]
  refine Fintype.sum_prod_le_div_sq_of_le_abs hp hs hd hw _ fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [sum_neg_log_sub hx.2]
  exact hx.1.le

end Entropy

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}

/-- The spectral mass outside an entropy window for an actual tensor-power density matrix.
OpenAI area-law manuscript, `07-comparators.tex`, lines 255–263,
`comparator:high-label`. The logarithm is interpreted on the support; zero eigenvalues
contribute no mass. -/
theorem PosSemidef.re_trace_surprisalTail_piKronecker_le (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (k : ℕ) {w : ℝ} (hw : 0 < w) :
    let S := vonNeumannEntropy ρ hρ.isHermitian
    let p := hρ.isHermitian.eigenvalues
    let ρk := Matrix.piKronecker (fun _ : Fin k ↦ ρ)
    (ρk * cfc (fun t : ℝ ↦ if w < |t - (k : ℝ) * S| then 1 else 0)
      (-CFC.log ρk)).trace.re ≤
        (k : ℝ) * (∑ i, p i * (-Real.log (p i) - S) ^ 2) / w ^ 2 := by
  dsimp only
  rw [hρ.re_trace_piKronecker_mul_cfc_surprisal]
  simp only [mul_ite, mul_one, mul_zero]
  exact Entropy.surprisalTail_pi_le_variance hρ.eigenvalues_nonneg
    (hρ.isHermitian.sum_eigenvalues_eq_one htr) k hw

/-- At a window of width `k ^ (3 / 4)`, the tail mass is at most the one-copy
surprisal variance divided by `sqrt k`. OpenAI area-law manuscript,
`07-comparators.tex`, lines 255–263, `comparator:high-label`. -/
theorem PosSemidef.re_trace_surprisalTail_piKronecker_three_quarters_le
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {k : ℕ} (hk : 0 < k) :
    let S := vonNeumannEntropy ρ hρ.isHermitian
    let p := hρ.isHermitian.eigenvalues
    let ρk := Matrix.piKronecker (fun _ : Fin k ↦ ρ)
    (ρk * cfc (fun t : ℝ ↦ if (k : ℝ) ^ (3 / 4 : ℝ) < |t - (k : ℝ) * S|
      then 1 else 0) (-CFC.log ρk)).trace.re ≤
        (∑ i, p i * (-Real.log (p i) - S) ^ 2) / Real.sqrt k := by
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have h := hρ.re_trace_surprisalTail_piKronecker_le htr k
    (Real.rpow_pos_of_pos hkR (3 / 4 : ℝ))
  dsimp only at h ⊢
  apply h.trans_eq
  have hden : ((k : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (k : ℝ) * Real.sqrt k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkR.le]
    norm_num
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hkR,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hden, mul_div_mul_left _ _ hkR.ne']

end Matrix

end

end IidSurprisal

section SurprisalProductMoment

/-!
## Exact surprisal moments of independent copies

The moment of a finite product law is the corresponding power of the
one-copy moment. Zero weights contribute zero before logarithms are
expanded. The identity also holds for zero copies and does not require
normalization of the weights.

Source: *A two-dimensional area law from a global spectral gap*,
September 24, 2026, `07-comparators.tex`, lines 218--238,
`comparator:signed-label-moments`, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

open scoped BigOperators

namespace Entropy

/-- Independent finite copies have multiplicative surprisal moments.
The weights may vanish and need not sum to one. Source:
`07-comparators.tex`, lines 218--238. -/
theorem surprisalMoment_pi {n : Type*} [Fintype n]
    (p : n → ℝ) (k : ℕ) (u : ℝ) :
    surprisalMoment (fun x : Fin k → n ↦ ∏ j, p (x j)) u =
      surprisalMoment p u ^ k := by
  unfold surprisalMoment
  trans ∑ x : Fin k → n, ∏ j, p (x j) * Real.exp (u * -Real.log (p (x j)))
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : ∏ j, p (x j) = 0
    · simp only [Finset.prod_mul_distrib, hx, zero_mul]
    · rw [Real.log_prod (Finset.prod_ne_zero_iff.mp hx),
        ← Finset.sum_neg_distrib, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Fintype.prod_sum (fun (_ : Fin k) i ↦ p i * Real.exp (u * -Real.log (p i)))).symm

end Entropy

end SurprisalProductMoment

section IidSurprisalExponential

/-!
## Exponential upper tails of finite independent-copy surprisal

A finite probability law has bounded surprisal on its positive support.
Hoeffding's inequality therefore bounds the probability that the surprisal
of `k` independent copies exceeds `k` times the entropy plus one by an
exponentially decreasing function of `k`. The rate depends on the fixed
one-copy law. Zero weights are permitted and contribute zero probability.

The matrix consequence concerns the actual tensor power of a positive
semidefinite trace-one matrix. It uses its exact spectral distribution,
without a positive-definiteness or moment-generating-function hypothesis.

### References

OpenAI, *A two-dimensional area law from a global spectral gap*, September
24, 2026, `07-comparators.tex`, lines 332–343, at commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

open scoped BigOperators Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace Entropy

variable {n : Type*} [Fintype n]

/-- The upper surprisal tail of the actual finite product law decreases
exponentially at entropy plus one. The rate is derived from the fixed finite
law, and zero weights are allowed.

OpenAI area-law manuscript, `07-comparators.tex`, lines 339–343. -/
theorem exists_surprisal_upper_tail_pi_le_exp {p : n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      (∑ x : Fin k → n,
        if (k : ℝ) * ((∑ i, Real.negMulLog (p i)) + 1) <
            -Real.log (∏ j, p (x j)) then ∏ j, p (x j) else 0) ≤
        Real.exp (-c * (k : ℝ)) := by
  classical
  set H := ∑ i, Real.negMulLog (p i) with hH
  let d (i : n) : ℝ := -Real.log (p i) - H - 1
  -- the moment generating function of `d` is below one at some `s > 0`, its slope at `0` being `-1`
  let φ (s : ℝ) : ℝ := ∑ i, p i * Real.exp (s * d i)
  have hφ : HasDerivAt φ (-1) 0 := by
    have hd : ∑ i, p i * d i = -1 := by
      simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, hH, Real.negMulLog]
      simp
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((hasDerivAt_mul_const (x := 0) (d i)).exp.const_mul (p i))).congr_deriv ?_
    simpa only [zero_mul, Real.exp_zero, one_mul] using hd
  have hφ0 : φ 0 = 1 := by simp [φ, hs]
  obtain ⟨s, hs1, hs0⟩ := ((hφ.tendsto_slope_zero_right.eventually_lt_const
    (by norm_num : (-1 : ℝ) < 0)).and self_mem_nhdsWithin).exists
  replace hs0 : 0 < s := hs0
  have hφs : φ s < 1 := by
    rw [zero_add, hφ0, smul_eq_mul] at hs1
    linarith [neg_of_mul_neg_right hs1 (inv_pos.2 hs0).le]
  have hφpos : 0 < φ s := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hp i) (Real.exp_pos _).le)
      ⟨i, Finset.mem_univ i, mul_pos ((hp i).lt_of_ne' hi) (Real.exp_pos _)⟩
  refine ⟨-Real.log (φ s), neg_pos.2 (Real.log_neg hφpos hφs), fun k _ ↦ ?_⟩
  rw [neg_neg, mul_comm (Real.log _), Real.exp_natCast_mul, Real.exp_log hφpos, Fintype.sum_pow]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hprod : 0 ≤ ∏ j, p (x j) := Finset.prod_nonneg fun j _ ↦ hp _
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  split_ifs with h
  · by_cases hzero : ∏ j, p (x j) = 0
    · simp [hzero]
    · refine le_mul_of_one_le_right hprod (Real.one_le_exp (mul_nonneg hs0.le ?_))
      have := sum_neg_log_sub (p := p) (c := H) hzero
      simp only [d, Finset.sum_sub_distrib (g := fun _ ↦ (1 : ℝ)), this, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
  · positivity

end Entropy

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}

/-- For an actual positive semidefinite trace-one matrix, the upper surprisal
tail of its tensor powers decreases exponentially at entropy plus one.
The rate depends on the fixed matrix; singular densities are included.

OpenAI area-law manuscript, `07-comparators.tex`, lines 339–343. -/
theorem PosSemidef.exists_re_trace_surprisal_upper_tail_piKronecker_le_exp
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      let S := vonNeumannEntropy ρ hρ.isHermitian
      let ρk := Matrix.piKronecker (fun _ : Fin k ↦ ρ)
      (ρk * cfc (fun t : ℝ ↦ if (k : ℝ) * (S + 1) < t then 1 else 0)
        (-CFC.log ρk)).trace.re ≤ Real.exp (-c * (k : ℝ)) := by
  obtain ⟨c, hc, htail⟩ := Entropy.exists_surprisal_upper_tail_pi_le_exp
    hρ.eigenvalues_nonneg (hρ.isHermitian.sum_eigenvalues_eq_one htr)
  refine ⟨c, hc, ?_⟩
  intro k hk
  dsimp only
  rw [hρ.re_trace_piKronecker_mul_cfc_surprisal]
  simp only [mul_ite, mul_one, mul_zero]
  exact htail k hk

end Matrix

end

end IidSurprisalExponential

section IidSurprisalMomentExponential

/-!
## Exact centered exponential moments of tensor-power densities

The weighted exponential of the actual tensor-power surprisal has the
product moment of the original eigenvalue weights. A scalar center is
arbitrary. Neither invertibility nor trace-one normalization is required
for this identity; zero eigenvalues carry zero weight.

Source: *A two-dimensional area law from a global spectral gap*,
September 24, 2026, `07-comparators.tex`, lines 218--238,
`comparator:signed-label-moments`, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

noncomputable section
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Centering and scaling a Hermitian matrix in the exponential agree
with the corresponding scalar functional calculus. Source:
`07-comparators.tex`, lines 218--238. -/
theorem IsHermitian.exp_smul_sub_smul_one_eq_cfc
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (u s : ℝ) :
    NormedSpace.exp ((u : ℂ) • (A - (s : ℂ) • 1)) =
      cfc (fun x : ℝ ↦ Real.exp (u * (x - s))) A := by
  simp only [Complex.coe_smul]
  rw [cfc_comp' Real.exp (fun x : ℝ ↦ u * (x - s)) A (ha := hA.isSelfAdjoint)]
  rw [cfc_const_mul u (fun x : ℝ ↦ x - s) A (by fun_prop),
    cfc_sub (fun x : ℝ ↦ x) (fun _ ↦ s) A (by fun_prop) (by fun_prop),
    cfc_id' ℝ A hA.isSelfAdjoint,
    cfc_const s A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  exact (CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all u).smul
    (hA.isSelfAdjoint.sub ((IsSelfAdjoint.all s).smul
      (IsSelfAdjoint.one (Matrix n n ℂ)))))).symm

/-- The actual centered tensor-power surprisal moment is the power of
the one-copy moment times its scalar centering factor. Singular and zero
densities, arbitrary centers and zero copies are included. Source:
`07-comparators.tex`, lines 218--238. -/
theorem PosSemidef.re_trace_piKronecker_exp_centered_surprisal
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ) (u s : ℝ) :
    let ρk := Matrix.piKronecker (fun _ : Fin k ↦ ρ)
    (ρk * NormedSpace.exp ((u : ℂ) • (-CFC.log ρk - (s : ℂ) • 1))).trace.re =
      Real.exp (-u * s) * Entropy.surprisalMoment hρ.isHermitian.eigenvalues u ^ k := by
  intro ρk
  rw [(show (-CFC.log ρk).IsHermitian from IsSelfAdjoint.log.neg).exp_smul_sub_smul_one_eq_cfc,
    hρ.re_trace_piKronecker_mul_cfc_surprisal k (fun x ↦ Real.exp (u * (x - s)))]
  rw [← Entropy.surprisalMoment_pi hρ.isHermitian.eigenvalues k u]
  simp_rw [Entropy.surprisalMoment, Finset.mul_sum, mul_sub, sub_eq_add_neg, Real.exp_add]
  simp only [mul_neg, mul_comm, mul_left_comm]

end Matrix

end

end IidSurprisalMomentExponential
