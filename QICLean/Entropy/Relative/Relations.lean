/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Entropy.Relative.KleinInequality
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Relations among relative entropies

Wolf, *Quantum Channels & Operations*, Section 8.4, Theorem "Relation among
relative entropies", Equations (8.36)–(8.39),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 491–519.

For positive-semidefinite `ρ, σ` Wolf sets
`S⁽ᵅ⁾(ρ|σ) = tr[ρ - ρᵅ σ¹⁻ᵅ] / (1 - α)` and proves, for `α ≤ 1 ≤ β`,
`S⁽ᵅ⁾(ρ|σ) ≤ S(ρ|σ) ≤ S⁽ᵝ⁾(ρ|σ)` (Equation (8.38)), where
`S(ρ|σ) = tr[ρ(log ρ - log σ)]`.

## Proof

Following Wolf, write `ρ = ∑ᵢ λᵢ |xᵢ⟩⟨xᵢ|`, `σ = ∑ⱼ μⱼ |yⱼ⟩⟨yⱼ|` and
`Pᵢⱼ = |⟨xᵢ|yⱼ⟩|²`. Every trace `Re tr[f(ρ) g(σ)]` equals
`∑ᵢⱼ f(λᵢ) g(μⱼ) Pᵢⱼ` (`Matrix.re_trace_cfc_mul_cfc_eq_double_sum`), which is
Equations (8.36)–(8.37). For every real `a` the scalar bound
`λ - λᵃ μ¹⁻ᵃ ≤ (1 - a) λ (log λ - log μ)` for `λ, μ > 0` comes from
`log x ≤ x - 1` at `x = (μ/λ)¹⁻ᵃ`; this is Equation (8.39) with
`s = 1 - α` or `s = β - 1`. Summing gives
`tr ρ - tr[ρᵃ σ¹⁻ᵃ] ≤ (1 - a) S(ρ|σ)`
(`Matrix.re_trace_sub_le_mul_quantumRelativeEntropy`), and dividing by `1 - a`
gives both halves of Equation (8.38).

## Conventions and scope

Powers are the continuous functional calculus: negative powers invert on the
support and vanish on the kernel, and `X ^ (0 : ℝ) = 1`. The relative entropy is
`quantumRelativeEntropy`, which uses the totalized logarithm `log 0 = 0`.

These are the finite cases: `ker σ ⊆ ker ρ`, which makes `S(ρ|σ)` finite, and
`α, β ≠ 1`. The statement for all positive-semidefinite `ρ, σ` and all
`α ≤ 1 ≤ β`, with Wolf's value `+∞` (footnote, lines 473–475), is
`Matrix.extendedTsallisRelativeEntropy_le_extendedRelativeEntropy_le` in
`QICLean/Entropy/Relative/RelationsExtended.lean`. For `α < 0` the statement uses the
support-inverse convention without Wolf's assignment `S⁽ᵅ⁾ = ∞` when `ker ρ ⊄ ker σ`;
under that assignment the left inequality is false. See
`docs/paper-gaps/wolf_ch8_relative_entropy_relations.tex` and
`docs/paper-gaps/wolf_ch8_tsallis_negative_exponent_footnote.tex`.

## Main results

* `Matrix.tsallisRelativeEntropy`: Wolf's `S⁽ᵅ⁾` in Equation (8.38).
* `Matrix.tsallisRelativeEntropy_le_quantumRelativeEntropy`: left half of
  Equation (8.38).
* `Matrix.quantumRelativeEntropy_le_tsallisRelativeEntropy`: right half of
  Equation (8.38).
* `Matrix.tendsto_tsallisRelativeEntropy_one`: `S⁽ᵅ⁾(ρ|σ) → S(ρ|σ)` as `α → 1`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.L2Operator
open Finset Filter

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Wolf's Tsallis-type relative entropy for positive-semidefinite matrices,
`S⁽ᵅ⁾(ρ|σ) = tr[ρ - ρᵅ σ¹⁻ᵅ] / (1 - α)`, with powers by the continuous
functional calculus.

Wolf, Theorem "Relation among relative entropies",
`ch08_distance_measures.tex`, lines 503–504. -/
def tsallisRelativeEntropy (α : ℝ) (ρ σ : Matrix n n ℂ) : ℝ :=
  (ρ - ρ ^ α * σ ^ (1 - α)).trace.re / (1 - α)

/-- The numerator of the Tsallis relative entropy in the two eigenbases,
`tr[ρ - ρᵃ σ¹⁻ᵃ] = ∑ᵢⱼ (λᵢ - λᵢᵃ μⱼ¹⁻ᵃ) Pᵢⱼ` (Wolf, Equations (8.36)–(8.37)). -/
theorem re_trace_sub_rpow_mul_rpow_eq_double_sum {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (a : ℝ) :
    (ρ - ρ ^ a * σ ^ (1 - a)).trace.re =
      ∑ i, ∑ j,
        (hρ.isHermitian.eigenvalues i -
          hρ.isHermitian.eigenvalues i ^ a * hσ.isHermitian.eigenvalues j ^ (1 - a)) *
        Complex.normSq (((star (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) *
          (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
  have hρh := hρ.isHermitian
  have hσh := hσ.isHermitian
  have hone : (1 : Matrix n n ℂ) = hσh.cfc (fun _ ↦ 1) := by
    rw [← hσh.cfc_eq, cfc_const_one ℝ σ]
  have htrρ : ρ.trace.re =
      ∑ i, ∑ j, id (hρh.eigenvalues i) * 1 *
        Complex.normSq (((star (hρh.eigenvectorUnitary : Matrix n n ℂ)) *
          (hσh.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
    rw [← re_trace_cfc_mul_cfc_eq_double_sum hρh hσh id (fun _ ↦ 1), hρh.cfc_id, ← hone,
      Matrix.mul_one]
  have hpow : (ρ ^ a * σ ^ (1 - a)).trace.re =
      ∑ i, ∑ j, hρh.eigenvalues i ^ a * hσh.eigenvalues j ^ (1 - a) *
        Complex.normSq (((star (hρh.eigenvectorUnitary : Matrix n n ℂ)) *
          (hσh.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
    rw [← re_trace_cfc_mul_cfc_eq_double_sum hρh hσh (· ^ a) (· ^ (1 - a)),
      CFC.rpow_eq_cfc_real hρ.nonneg, CFC.rpow_eq_cfc_real hσ.nonneg, hρh.cfc_eq, hσh.cfc_eq]
  rw [trace_sub, Complex.sub_re, htrρ, hpow]
  simp only [id, mul_one, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The scalar form of Equation (8.39): for `λ, μ ≥ 0` with `λ = 0` or `μ > 0`
and every real `a`, `λ - λᵃ μ¹⁻ᵃ ≤ (1 - a)(λ log λ - λ log μ)`.

Wolf, proof of Theorem "Relation among relative entropies",
`ch08_distance_measures.tex`, lines 510–519. -/
theorem sub_rpow_mul_rpow_le_mul_log {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hlm : m = 0 → l = 0) (a : ℝ) :
    l - l ^ a * m ^ (1 - a) ≤ (1 - a) * (l * Real.log l - l * Real.log m) := by
  rcases hl.eq_or_lt with rfl | hl
  · simp only [zero_sub, zero_mul, sub_zero, mul_zero, neg_nonpos]
    exact mul_nonneg (Real.rpow_nonneg le_rfl a) (Real.rpow_nonneg hm _)
  rcases hm.eq_or_lt with rfl | hm
  · exact absurd (hlm rfl) hl.ne'
  set x := (m / l) ^ (1 - a) with hx
  have hxpos : 0 < x := Real.rpow_pos_of_pos (div_pos hm hl) _
  have hlog : Real.log x = (1 - a) * (Real.log m - Real.log l) := by
    rw [hx, Real.log_rpow (div_pos hm hl), Real.log_div hm.ne' hl.ne']
  have hlx : l * x = l ^ a * m ^ (1 - a) := by
    calc l * x = l * (m ^ (1 - a) / l ^ (1 - a)) := by rw [hx, Real.div_rpow hm.le hl.le]
      _ = (l ^ (1 : ℝ) / l ^ (1 - a)) * m ^ (1 - a) := by rw [Real.rpow_one]; ring
      _ = l ^ a * m ^ (1 - a) := by rw [← Real.rpow_sub hl, sub_sub_cancel]
  have h := Real.log_le_sub_one_of_pos hxpos
  rw [hlog] at h
  have h' := mul_le_mul_of_nonneg_left h hl.le
  linarith [h', hlx]

/-- **The common bound behind Equation (8.38).** For positive-semidefinite
`ρ, σ` with `ker σ ⊆ ker ρ` and every real `a`,
`tr ρ - tr[ρᵃ σ¹⁻ᵃ] ≤ (1 - a) S(ρ|σ)`.

Wolf, proof of Theorem "Relation among relative entropies",
`ch08_distance_measures.tex`, lines 510–519. -/
theorem re_trace_sub_le_mul_quantumRelativeEntropy {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) (a : ℝ) :
    (ρ - ρ ^ a * σ ^ (1 - a)).trace.re ≤ (1 - a) * quantumRelativeEntropy ρ σ := by
  rw [re_trace_sub_rpow_mul_rpow_eq_double_sum hρ hσ,
    quantumRelativeEntropy_eq_double_sum hρ.isHermitian hσ.isHermitian]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  set P := Complex.normSq (((star (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) *
    (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i j) with hP
  by_cases hPz : P = 0
  · simp [hPz]
  have hlm : hσ.isHermitian.eigenvalues j = 0 → hρ.isHermitian.eigenvalues i = 0 := fun hj ↦
    (mul_eq_zero.mp (eigenvalues_mul_normSq_eq_zero_of_ker_le hρ hσ.isHermitian hsupp i j
      hj)).resolve_right hPz
  have h := mul_le_mul_of_nonneg_right (sub_rpow_mul_rpow_le_mul_log (hρ.eigenvalues_nonneg i)
    (hσ.eigenvalues_nonneg j) hlm a) (hP ▸ Complex.normSq_nonneg _ : 0 ≤ P)
  linarith

/-- **Left half of Equation (8.38).** For positive-semidefinite `ρ, σ` with
`ker σ ⊆ ker ρ` and `α < 1`, `S⁽ᵅ⁾(ρ|σ) ≤ S(ρ|σ)`.

Wolf, Theorem "Relation among relative entropies", Equation (8.38),
`ch08_distance_measures.tex`, lines 502–508. -/
theorem tsallisRelativeEntropy_le_quantumRelativeEntropy {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) {α : ℝ} (hα : α < 1) :
    tsallisRelativeEntropy α ρ σ ≤ quantumRelativeEntropy ρ σ := by
  rw [tsallisRelativeEntropy, div_le_iff₀ (sub_pos.mpr hα), mul_comm]
  exact re_trace_sub_le_mul_quantumRelativeEntropy hρ hσ hsupp α

/-- **Right half of Equation (8.38).** For positive-semidefinite `ρ, σ` with
`ker σ ⊆ ker ρ` and `β > 1`, `S(ρ|σ) ≤ S⁽ᵝ⁾(ρ|σ)`.

Wolf, Theorem "Relation among relative entropies", Equation (8.38),
`ch08_distance_measures.tex`, lines 502–508. -/
theorem quantumRelativeEntropy_le_tsallisRelativeEntropy {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) {β : ℝ} (hβ : 1 < β) :
    quantumRelativeEntropy ρ σ ≤ tsallisRelativeEntropy β ρ σ := by
  rw [tsallisRelativeEntropy, le_div_iff_of_neg (sub_neg.mpr hβ), mul_comm]
  exact re_trace_sub_le_mul_quantumRelativeEntropy hρ hσ hsupp β

/-! ### The limit `α → 1` -/

/-- The scalar limit `(λ - λᵅ μ¹⁻ᵅ) / (1 - α) → λ (log λ - log μ)` as `α → 1`. -/
private theorem tendsto_sub_rpow_mul_rpow_div_one_sub {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    Tendsto (fun α : ℝ ↦ (l - l ^ α * m ^ (1 - α)) / (1 - α))
      (𝓝[≠] 1) (𝓝 (l * (Real.log l - Real.log m))) := by
  let f : ℝ → ℝ := fun α ↦ l ^ α * m ^ (1 - α)
  have hf1 : f 1 = l := by
    simp [f]
  have hderiv1 : HasDerivAt (fun α : ℝ ↦ l ^ α) (l * Real.log l) 1 := by
    simpa [Real.rpow_one] using (Real.hasStrictDerivAt_const_rpow hl 1).hasDerivAt
  have hderiv2 : HasDerivAt (fun α : ℝ ↦ m ^ (1 - α)) (-Real.log m) 1 := by
    have hlin : HasDerivAt (fun α : ℝ ↦ (1 : ℝ) - α) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)
    simpa [sub_self, Real.rpow_zero] using hlin.const_rpow hm
  have hf_deriv : HasDerivAt f (l * (Real.log l - Real.log m)) 1 := by
    convert hderiv1.mul hderiv2 using 1
    simp only [sub_self, Real.rpow_zero, Real.rpow_one]
    ring
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf_deriv
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hne' : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  simp only [slope_def_field, hf1, f]
  field_simp [hne, hne']
  ring

/-- **Finite limit at \(\alpha = 1\) (Wolf Section 8.4, lines 472–473).**
For positive-semidefinite \(\rho, \sigma\) satisfying
\(\ker\sigma \subseteq \ker\rho\),
\(S^{(\alpha)}(\rho \vert \sigma) \to D(\rho \Vert \sigma)\) as
\(\alpha \to 1\) (\(\alpha \ne 1\)). -/
theorem tendsto_tsallisRelativeEntropy_one {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    Tendsto (fun α : ℝ ↦ tsallisRelativeEntropy α ρ σ)
      (𝓝[≠] 1) (𝓝 (quantumRelativeEntropy ρ σ)) := by
  have hρh := hρ.isHermitian
  have hσh := hσ.isHermitian
  set P : n → n → ℝ := fun i j ↦ Complex.normSq
    (((star (hρh.eigenvectorUnitary : Matrix n n ℂ)) *
      (hσh.eigenvectorUnitary : Matrix n n ℂ)) i j)
  have htsallis : ∀ α : ℝ,
      tsallisRelativeEntropy α ρ σ =
        ∑ i, ∑ j,
          ((hρh.eigenvalues i - hρh.eigenvalues i ^ α * hσh.eigenvalues j ^ (1 - α)) /
            (1 - α)) * P i j := fun α ↦ by
    rw [tsallisRelativeEntropy, re_trace_sub_rpow_mul_rpow_eq_double_sum hρ hσ α,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_div_right_comm]
  simp_rw [htsallis]
  rw [quantumRelativeEntropy_eq_double_sum hρh hσh]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hPz : P i j = 0
  · simp [hPz, show Complex.normSq (((star (hρh.eigenvectorUnitary : Matrix n n ℂ)) *
        (hσh.eigenvectorUnitary : Matrix n n ℂ)) i j) = 0 from hPz]
  rcases (hρ.eigenvalues_nonneg i).eq_or_lt with hli | hli
  · rw [← hli]
    simp only [zero_mul]
    refine tendsto_const_nhds.congr' ?_
    have hIoi : Set.Ioi (0 : ℝ) ∈ 𝓝[≠] (1 : ℝ) :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    filter_upwards [hIoi] with α hα
    have hαne : α ≠ 0 := ne_of_gt hα
    simp [Real.zero_rpow hαne]
  · have hμpos : 0 < hσh.eigenvalues j := by
      rcases (hσ.eigenvalues_nonneg j).eq_or_lt with hmj | hmj
      · exfalso
        have hzero := eigenvalues_mul_normSq_eq_zero_of_ker_le hρ hσh hsupp i j hmj.symm
        exact hli.ne' ((mul_eq_zero.mp hzero).resolve_right hPz)
      · exact hmj
    exact (tendsto_sub_rpow_mul_rpow_div_one_sub hli hμpos).mul_const (P i j)

end Matrix
