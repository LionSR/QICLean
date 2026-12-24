/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import QICLean.Entropy.Relative.Relations
public import QICLean.Entropy.Relative.RootFidelityRelativeEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Entropy.Relative.KleinInequality

/-!
# Extended-real relations among relative entropies

Wolf, *Quantum Channels & Operations*, Section 8.4, Equations (8.33)–(8.39) and
the footnote on line 474, `Notes/WolfNoteTexSource/ch08_distance_measures.tex`,
lines 466–519.

This module lifts the finite-valued Tsallis–Umegaki comparison in
`QICLean/Entropy/Relative/Relations.lean` to the extended real line
\([-\infty, +\infty]\), removing both the support hypothesis
\(\ker\sigma \subseteq \ker\rho\) and the exponent restrictions
\(\alpha \ne 1\), \(\beta \ne 1\).

## Definitions and conventions

* `Matrix.extendedRelativeEntropy` (defined in
  `QICLean/Entropy/Relative/RootFidelityRelativeEntropy.lean`) is the extended
  Umegaki relative entropy \(\widehat{D}(\rho \Vert \sigma)\): it equals
  `Matrix.quantumRelativeEntropy` when \(\ker\sigma \subseteq \ker\rho\) and
  \(+\infty\) otherwise.
* `Matrix.extendedTsallisRelativeEntropy` is the extended Tsallis relative
  entropy \(\widehat{S}^{(\alpha)}(\rho \vert \sigma)\):
  - at \(\alpha = 1\), it equals \(\widehat{D}(\rho \Vert \sigma)\);
  - for \(\alpha > 1\), it equals `Matrix.tsallisRelativeEntropy` when
    \(\ker\sigma \subseteq \ker\rho\) and \(+\infty\) otherwise, matching
    Wolf's footnote (line 474) since \(\sigma\) carries the negative power;
  - for \(\alpha < 1\), it equals `Matrix.tsallisRelativeEntropy` with the
    support-inverse convention for negative exponents, without the footnote's
    \(+\infty\) assignment when \(\ker\rho \not\subseteq \ker\sigma\) (under
    which the left inequality of Equation (8.38) is false as printed; see
    `docs/paper-gaps/wolf_ch8_tsallis_negative_exponent_footnote.tex`).

## Limit at \(\alpha = 1\) and full Equation (8.38)

For every pair of positive-semidefinite matrices \(\rho, \sigma\):

* When \(\ker\sigma \subseteq \ker\rho\),
  \(S^{(\alpha)}(\rho \vert \sigma) \to D(\rho \Vert \sigma)\) in \(\mathbb{R}\)
  as \(\alpha \to 1\) (`Matrix.tendsto_tsallisRelativeEntropy_one`), by
  differentiating the spectral double sum at \(\alpha = 1\).
* When \(\ker\sigma \not\subseteq \ker\rho\), the total mass of \(\rho\) on
  \(\ker\sigma\) is strictly positive, so
  \(\operatorname{Re}\operatorname{tr}[\rho - \rho^\alpha \sigma^{1-\alpha}]\)
  converges to that positive mass as \(\alpha \to 1^-\); dividing by
  \(1 - \alpha \to 0^+\) forces \(S^{(\alpha)}(\rho \vert \sigma) \to +\infty\)
  (`Matrix.tendsto_tsallisRelativeEntropy_nhdsLT_one_atTop`), while
  \(\widehat{S}^{(\alpha)}(\rho \vert \sigma) = +\infty\) for all \(\alpha \ge 1\).
* Consequently, unconditionally for all positive-semidefinite \(\rho, \sigma\),
  \(\widehat{S}^{(\alpha)}(\rho \vert \sigma) \to \widehat{D}(\rho \Vert \sigma)\)
  in \([-\infty, +\infty]\) as \(\alpha \to 1\)
  (`Matrix.tendsto_extendedTsallisRelativeEntropy_nhdsNE_one` and
  `Matrix.tendsto_extendedTsallisRelativeEntropy_one`), justifying the
  endpoint value at \(\alpha = 1\).
* For all positive-semidefinite \(\rho, \sigma\) and all
  \(\alpha \le 1 \le \beta\),
  \(\widehat{S}^{(\alpha)}(\rho \vert \sigma) \le \widehat{D}(\rho \Vert \sigma)
  \le \widehat{S}^{(\beta)}(\rho \vert \sigma)\)
  (`Matrix.extendedTsallisRelativeEntropy_le_extendedRelativeEntropy`,
  `Matrix.extendedRelativeEntropy_le_extendedTsallisRelativeEntropy`,
  `Matrix.extendedTsallisRelativeEntropy_le_extendedRelativeEntropy_le`).

See `docs/paper-gaps/wolf_ch8_relative_entropy_relations.tex` and
`docs/paper-gaps/wolf_ch8_tsallis_negative_exponent_footnote.tex`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.L2Operator
open Finset Filter

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Extended-real Tsallis relative entropy -/

open Classical in
/-- Extended-real Tsallis relative entropy \(\widehat{S}^{(\alpha)}(\rho \vert \sigma)\)
for positive-semidefinite matrices \(\rho, \sigma\):

* at \(\alpha = 1\), equals `Matrix.extendedRelativeEntropy`;
* for \(\alpha > 1\), equals `Matrix.tsallisRelativeEntropy` when
  \(\ker\sigma \subseteq \ker\rho\) and \(+\infty\) otherwise;
* for \(\alpha < 1\), equals `Matrix.tsallisRelativeEntropy` (with the
  support-inverse convention for negative exponents; see
  `docs/paper-gaps/wolf_ch8_tsallis_negative_exponent_footnote.tex`).

Wolf, *Quantum Channels & Operations*, Section 8.4, Equations (8.33) and (8.38)
and footnote on line 474, `Notes/WolfNoteTexSource/ch08_distance_measures.tex`,
lines 466–508. -/
def extendedTsallisRelativeEntropy (α : ℝ) (ρ σ : Matrix n n ℂ) : EReal :=
  if α = 1 then
    extendedRelativeEntropy ρ σ
  else if 1 < α then
    if ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0 then
      (tsallisRelativeEntropy α ρ σ : EReal)
    else
      ⊤
  else
    (tsallisRelativeEntropy α ρ σ : EReal)

/-- At \(\alpha = 1\), the extended Tsallis relative entropy coincides with the
extended Umegaki relative entropy. -/
@[simp]
theorem extendedTsallisRelativeEntropy_one (ρ σ : Matrix n n ℂ) :
    extendedTsallisRelativeEntropy 1 ρ σ = extendedRelativeEntropy ρ σ := by
  simp [extendedTsallisRelativeEntropy]

/-- For \(\alpha < 1\), the extended Tsallis relative entropy is the real value
`Matrix.tsallisRelativeEntropy` coerced into `EReal`. -/
theorem extendedTsallisRelativeEntropy_of_lt_one {α : ℝ} (hα : α < 1)
    (ρ σ : Matrix n n ℂ) :
    extendedTsallisRelativeEntropy α ρ σ = (tsallisRelativeEntropy α ρ σ : EReal) := by
  unfold extendedTsallisRelativeEntropy
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα.ne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hα.le))]

/-- For \(\alpha > 1\) under \(\ker\sigma \subseteq \ker\rho\), the extended
Tsallis relative entropy is the real value `Matrix.tsallisRelativeEntropy`
coerced into `EReal`. -/
theorem extendedTsallisRelativeEntropy_of_one_lt_of_ker_le {α : ℝ} (hα : 1 < α)
    {ρ σ : Matrix n n ℂ} (hsupp : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    extendedTsallisRelativeEntropy α ρ σ = (tsallisRelativeEntropy α ρ σ : EReal) := by
  classical
  unfold extendedTsallisRelativeEntropy
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα.ne'),
    ite_eq_left_iff.mpr (fun h ↦ absurd hα h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hsupp h)]

/-- For \(\alpha > 1\) when \(\ker\sigma \not\subseteq \ker\rho\), the extended
Tsallis relative entropy equals \(+\infty\). -/
theorem extendedTsallisRelativeEntropy_of_one_lt_of_not_ker_le {α : ℝ} (hα : 1 < α)
    {ρ σ : Matrix n n ℂ} (hnsupp : ¬ ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    extendedTsallisRelativeEntropy α ρ σ = ⊤ := by
  classical
  unfold extendedTsallisRelativeEntropy
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα.ne'),
    ite_eq_left_iff.mpr (fun h ↦ absurd hα h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnsupp)]

/-! ### Spectral double sums and kernel mass -/

private theorem re_trace_sub_rpow_mul_rpow_eq_double_sum {ρ σ : Matrix n n ℂ}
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

private theorem quantumRelativeEntropy_eq_double_sum {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    quantumRelativeEntropy ρ σ =
      ∑ i, ∑ j,
        hρ.isHermitian.eigenvalues i *
          (Real.log (hρ.isHermitian.eigenvalues i) - Real.log (hσ.isHermitian.eigenvalues j)) *
        Complex.normSq (((star (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) *
          (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
  have hρh := hρ.isHermitian
  have hσh := hσ.isHermitian
  have hone : (1 : Matrix n n ℂ) = hσh.cfc (fun _ ↦ 1) := by
    rw [← hσh.cfc_eq, cfc_const_one ℝ σ]
  have hlogρ : (ρ * CFC.log ρ).trace.re =
      ∑ i, ∑ j, (hρh.eigenvalues i * Real.log (hρh.eigenvalues i)) * 1 *
        Complex.normSq (((star (hρh.eigenvectorUnitary : Matrix n n ℂ)) *
          (hσh.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
    rw [← re_trace_cfc_mul_cfc_eq_double_sum hρh hσh (fun x ↦ x * Real.log x) (fun _ ↦ 1),
      ← hone, Matrix.mul_one]
    congr 2
    calc ρ * CFC.log ρ = hρh.cfc id * hρh.cfc Real.log := by
          rw [hρh.cfc_id, CFC.log, hρh.cfc_eq]
      _ = hρh.cfc (fun x ↦ id x * Real.log x) := (hρh.cfc_mul id Real.log).symm
  have hlogσ : (ρ * CFC.log σ).trace.re =
      ∑ i, ∑ j, id (hρh.eigenvalues i) * Real.log (hσh.eigenvalues j) *
        Complex.normSq (((star (hρh.eigenvectorUnitary : Matrix n n ℂ)) *
          (hσh.eigenvectorUnitary : Matrix n n ℂ)) i j) := by
    rw [← re_trace_cfc_mul_cfc_eq_double_sum hρh hσh id Real.log, hρh.cfc_id, CFC.log,
      hσh.cfc_eq]
  rw [quantumRelativeEntropy_eq_trace_mul_log_sub, hlogρ, hlogσ]
  simp only [id, mul_one, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- When \(\ker\sigma \not\subseteq \ker\rho\) for positive-semidefinite
\(\rho, \sigma\), the spectral mass of \(\rho\) on \(\ker\sigma\) is strictly
positive. -/
theorem sum_eigenvalues_mul_normSq_ker_pos_of_not_ker_le {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hnsupp : ¬ ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    0 < ∑ i, ∑ j,
      (if hσ.isHermitian.eigenvalues j = 0 then
        hρ.isHermitian.eigenvalues i *
          Complex.normSq (((star (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) *
            (hσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i j)
      else 0) := by
  have hρh := hρ.isHermitian
  have hσh := hσ.isHermitian
  set g : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  have hsum_eq :
      (ρ * hσh.cfc g).trace.re =
        ∑ i, ∑ j,
          (if hσh.eigenvalues j = 0 then
            hρh.eigenvalues i *
              Complex.normSq (((star (hρh.eigenvectorUnitary : Matrix n n ℂ)) *
                (hσh.eigenvectorUnitary : Matrix n n ℂ)) i j)
          else 0) := by
    rw [KleinInequality.re_trace_mul_cfc_eq_double_sum hρh hσh g]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : hσh.eigenvalues j = 0 <;> simp [g, hj]
  rw [← hsum_eq]
  have hnn : 0 ≤ (ρ * hσh.cfc g).trace.re := by
    rw [hsum_eq]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact mul_nonneg (hρ.eigenvalues_nonneg i) (Complex.normSq_nonneg _)
    · exact le_rfl
  refine lt_of_le_of_ne hnn (Ne.symm fun hzero ↦ hnsupp ?_)
  set Uσ : Matrix n n ℂ := (hσh.eigenvectorUnitary : Matrix n n ℂ)
  set M : Matrix n n ℂ := star Uσ * ρ * Uσ
  have hUσl : star Uσ * Uσ = 1 := by
    rw [Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hσh.eigenvectorUnitary
  have hUσr : Uσ * star Uσ = 1 := by
    rw [Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hσh.eigenvectorUnitary.prop
  have hMpsd : M.PosSemidef := by
    simpa only [M, Matrix.star_eq_conjTranspose] using hρ.conjTranspose_mul_mul_same Uσ
  have hMdiag_nn : ∀ j, 0 ≤ (M j j).re := fun j ↦
    (Complex.nonneg_iff.mp hMpsd.diag_nonneg).1
  rw [KleinInequality.re_trace_mul_cfc_eq_diag_sum hσh g] at hzero
  have hterm_nn : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ (M j j).re * g (hσh.eigenvalues j) :=
    fun j _ ↦ mul_nonneg (hMdiag_nn j) (by simp only [g]; split_ifs <;> norm_num)
  have hMcol_zero : ∀ j, hσh.eigenvalues j = 0 → M *ᵥ Pi.single j (1 : ℂ) = 0 := by
    intro j hj
    have hre : (M j j).re = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero j (Finset.mem_univ j)
      simpa [g, hj] using h
    have him : (M j j).im = 0 := (Complex.nonneg_iff.mp hMpsd.diag_nonneg).2.symm
    have hMjj : M j j = 0 := Complex.ext hre him
    refine (hMpsd.dotProduct_mulVec_zero_iff (x := Pi.single j (1 : ℂ))).mp ?_
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hMjj
  intro v hσv
  set w : n → ℂ := star Uσ *ᵥ v
  have hv_eq : v = Uσ *ᵥ w := by
    simp [w, Matrix.mulVec_mulVec, hUσr]
  set Dσ : Matrix n n ℂ := Matrix.diagonal (fun j ↦ ((hσh.eigenvalues j : ℝ) : ℂ))
  have hdiag_w : Dσ *ᵥ w = 0 := by
    have hσeq : σ = Uσ * Dσ * star Uσ := hσh.spectral_form
    have hstarUσ_σ : star Uσ * σ = Dσ * star Uσ := by
      conv_lhs => rw [hσeq]
      simp only [← Matrix.mul_assoc, hUσl, Matrix.one_mul]
    calc Dσ *ᵥ w
        = (Dσ * star Uσ) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = (star Uσ * σ) *ᵥ v := by rw [← hstarUσ_σ]
      _ = star Uσ *ᵥ (σ *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hσv, Matrix.mulVec_zero]
  have hw_zero : ∀ j, hσh.eigenvalues j ≠ 0 → w j = 0 := by
    intro j hj
    have hj0 := congrFun hdiag_w j
    simp only [Dσ, Matrix.mulVec_diagonal, Pi.zero_apply] at hj0
    exact (mul_eq_zero.mp hj0).resolve_left (Complex.ofReal_ne_zero.mpr hj)
  have hMw : M *ᵥ w = 0 := by
    have hw_decomp : w = ∑ j, w j • Pi.single j (1 : ℂ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw_decomp, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.mulVec_smul]
    by_cases hj : hσh.eigenvalues j = 0
    · rw [hMcol_zero j hj, smul_zero]
    · rw [hw_zero j hj, zero_smul]
  calc ρ *ᵥ v = Uσ *ᵥ (M *ᵥ w) := by
        rw [hv_eq]
        simp only [M, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUσr, Matrix.one_mul]
    _ = 0 := by rw [hMw, Matrix.mulVec_zero]

/-! ### Limit at \(\alpha = 1\) -/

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
  rw [quantumRelativeEntropy_eq_double_sum hρ hσ]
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

/-- **Divergence from the left at \(\alpha = 1\) outside the support domain.**
For positive-semidefinite \(\rho, \sigma\) with
\(\ker\sigma \not\subseteq \ker\rho\),
\(S^{(\alpha)}(\rho \vert \sigma) \to +\infty\) as \(\alpha \to 1^-\). -/
theorem tendsto_tsallisRelativeEntropy_nhdsLT_one_atTop {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hnsupp : ¬ ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    Tendsto (fun α : ℝ ↦ tsallisRelativeEntropy α ρ σ) (𝓝[<] 1) atTop := by
  have hρh := hρ.isHermitian
  have hσh := hσ.isHermitian
  set P : n → n → ℝ := fun i j ↦ Complex.normSq
    (((star (hρh.eigenvectorUnitary : Matrix n n ℂ)) *
      (hσh.eigenvectorUnitary : Matrix n n ℂ)) i j)
  set c : ℝ := ∑ i, ∑ j,
    if hσh.eigenvalues j = 0 then hρh.eigenvalues i * P i j else 0
  have hc_pos : 0 < c := sum_eigenvalues_mul_normSq_ker_pos_of_not_ker_le hρ hσ hnsupp
  have hnum :
      Tendsto (fun α : ℝ ↦ (ρ - ρ ^ α * σ ^ (1 - α)).trace.re) (𝓝[<] 1) (𝓝 c) := by
    simp_rw [re_trace_sub_rpow_mul_rpow_eq_double_sum hρ hσ]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hmj : hσh.eigenvalues j = 0
    · simp only [hmj, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α hα
      have hpos : 0 < 1 - α := sub_pos.mpr hα
      simp [P, Real.zero_rpow hpos.ne']
    · simp only [hmj, ↓reduceIte]
      have hμpos : 0 < hσh.eigenvalues j :=
        lt_of_le_of_ne (hσ.eigenvalues_nonneg j) (Ne.symm hmj)
      rcases (hρ.eigenvalues_nonneg i).eq_or_lt with hli | hli
      · rw [← hli]
        refine tendsto_const_nhds.congr' ?_
        have hIoi : Set.Ioi (0 : ℝ) ∈ 𝓝[<] (1 : ℝ) :=
          nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
        filter_upwards [hIoi] with α hα
        simp [Real.zero_rpow (ne_of_gt hα)]
      · have hcont : ContinuousAt
            (fun α : ℝ ↦
              (hρh.eigenvalues i -
                hρh.eigenvalues i ^ α * hσh.eigenvalues j ^ (1 - α)) * P i j) 1 := by
          have h1 : ContinuousAt (fun α : ℝ ↦ hρh.eigenvalues i ^ α) 1 :=
            (Real.hasStrictDerivAt_const_rpow hli 1).hasDerivAt.continuousAt
          have h2 : ContinuousAt (fun α : ℝ ↦ hσh.eigenvalues j ^ (1 - α)) 1 :=
            ((Real.hasStrictDerivAt_const_rpow hμpos (1 - 1)).hasDerivAt.continuousAt).comp
              (continuous_const.sub continuous_id).continuousAt
          exact (continuousAt_const.sub (h1.mul h2)).mul continuousAt_const
        have hval :
            (hρh.eigenvalues i -
              hρh.eigenvalues i ^ (1 : ℝ) * hσh.eigenvalues j ^ (1 - (1 : ℝ))) *
              P i j = 0 := by
          simp
        rw [← hval]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun α : ℝ ↦ (1 : ℝ) - α) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Tendsto (fun α : ℝ ↦ (1 : ℝ) - α) (𝓝 1) (𝓝 ((1 : ℝ) - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      simpa using hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact sub_pos.mpr (Set.mem_Iio.mp hα)
  have hinv : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hprod := hnum.pos_mul_atTop hc_pos hinv
  simpa only [tsallisRelativeEntropy, div_eq_mul_inv] using hprod

/-- **Unconditional punctured limit at \(\alpha = 1\) in \([-\infty, +\infty]\).**
For arbitrary positive-semidefinite matrices \(\rho, \sigma\) (with no support
assumption), \(\widehat{S}^{(\alpha)}(\rho \vert \sigma) \to
\widehat{D}(\rho \Vert \sigma)\) as \(\alpha \to 1\) (\(\alpha \ne 1\)).

Wolf, *Quantum Channels & Operations*, Section 8.4, lines 472–475. -/
theorem tendsto_extendedTsallisRelativeEntropy_nhdsNE_one {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Tendsto (fun α : ℝ ↦ extendedTsallisRelativeEntropy α ρ σ)
      (𝓝[≠] 1) (𝓝 (extendedRelativeEntropy ρ σ)) := by
  classical
  by_cases hsupp : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0
  · have hlim : extendedRelativeEntropy ρ σ = (quantumRelativeEntropy ρ σ : EReal) := by
      unfold extendedRelativeEntropy
      exact ite_eq_left_iff.mpr fun h ↦ absurd hsupp h
    rw [hlim]
    have hcoe : Tendsto (fun α : ℝ ↦ (tsallisRelativeEntropy α ρ σ : EReal))
        (𝓝[≠] 1) (𝓝 (quantumRelativeEntropy ρ σ : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        (tendsto_tsallisRelativeEntropy_one hρ hσ hsupp)
    refine hcoe.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    rcases lt_or_gt_of_ne hα with hlt | hgt
    · exact (extendedTsallisRelativeEntropy_of_lt_one hlt ρ σ).symm
    · exact (extendedTsallisRelativeEntropy_of_one_lt_of_ker_le hgt hsupp).symm
  · have hlim : extendedRelativeEntropy ρ σ = ⊤ := by
      unfold extendedRelativeEntropy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hsupp
    rw [hlim, ← nhdsLT_sup_nhdsGT (1 : ℝ)]
    refine Filter.Tendsto.sup ?_ ?_
    · have hleft : Tendsto (fun α : ℝ ↦ (tsallisRelativeEntropy α ρ σ : EReal))
          (𝓝[<] 1) (𝓝 ⊤) :=
        EReal.tendsto_coe_atTop.comp
          (tendsto_tsallisRelativeEntropy_nhdsLT_one_atTop hρ hσ hsupp)
      refine hleft.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α hα
      exact (extendedTsallisRelativeEntropy_of_lt_one hα ρ σ).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α hα
      exact (extendedTsallisRelativeEntropy_of_one_lt_of_not_ker_le hα hsupp).symm

/-- **Unconditional continuity at \(\alpha = 1\) in \([-\infty, +\infty]\).**
For arbitrary positive-semidefinite matrices \(\rho, \sigma\),
\(\widehat{S}^{(\alpha)}(\rho \vert \sigma) \to \widehat{D}(\rho \Vert \sigma)\)
as \(\alpha \to 1\), showing that setting
\(\widehat{S}^{(1)}(\rho \vert \sigma) = \widehat{D}(\rho \Vert \sigma)\) is the
unique continuous extension at \(\alpha = 1\).

Wolf, *Quantum Channels & Operations*, Section 8.4, lines 472–475. -/
theorem tendsto_extendedTsallisRelativeEntropy_one {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Tendsto (fun α : ℝ ↦ extendedTsallisRelativeEntropy α ρ σ)
      (𝓝 1) (𝓝 (extendedRelativeEntropy ρ σ)) := by
  rw [← nhdsNE_sup_pure (1 : ℝ)]
  refine (tendsto_extendedTsallisRelativeEntropy_nhdsNE_one hρ hσ).sup ?_
  rw [tendsto_pure_left]
  intro s hs
  rw [extendedTsallisRelativeEntropy_one]
  exact mem_of_mem_nhds hs

/-! ### Full Wolf Equation (8.38) in extended reals -/

/-- **Left half of Wolf Equation (8.38) in extended reals.**
For arbitrary positive-semidefinite matrices \(\rho, \sigma\) and every
\(\alpha \le 1\),
\(\widehat{S}^{(\alpha)}(\rho \vert \sigma) \le \widehat{D}(\rho \Vert \sigma)\).

For \(\alpha < 0\), the support-inverse convention without the source footnote's
\(+\infty\) assignment is used; see
`docs/paper-gaps/wolf_ch8_tsallis_negative_exponent_footnote.tex`.

Wolf, Theorem "Relation among relative entropies", Equation (8.38),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 502–508. -/
theorem extendedTsallisRelativeEntropy_le_extendedRelativeEntropy {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {α : ℝ} (hα : α ≤ 1) :
    extendedTsallisRelativeEntropy α ρ σ ≤ extendedRelativeEntropy ρ σ := by
  classical
  rcases hα.eq_or_lt with rfl | hlt
  · simp
  · rw [extendedTsallisRelativeEntropy_of_lt_one hlt]
    by_cases hsupp : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0
    · unfold extendedRelativeEntropy
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsupp h), EReal.coe_le_coe_iff]
      exact tsallisRelativeEntropy_le_quantumRelativeEntropy hρ hσ hsupp hlt
    · unfold extendedRelativeEntropy
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsupp)]
      exact le_top

/-- **Right half of Wolf Equation (8.38) in extended reals.**
For arbitrary positive-semidefinite matrices \(\rho, \sigma\) and every
\(\beta \ge 1\),
\(\widehat{D}(\rho \Vert \sigma) \le \widehat{S}^{(\beta)}(\rho \vert \sigma)\).

Wolf, Theorem "Relation among relative entropies", Equation (8.38),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 502–508. -/
theorem extendedRelativeEntropy_le_extendedTsallisRelativeEntropy {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {β : ℝ} (hβ : 1 ≤ β) :
    extendedRelativeEntropy ρ σ ≤ extendedTsallisRelativeEntropy β ρ σ := by
  classical
  rcases hβ.eq_or_lt with rfl | hgt
  · simp
  · by_cases hsupp : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0
    · rw [extendedTsallisRelativeEntropy_of_one_lt_of_ker_le hgt hsupp]
      unfold extendedRelativeEntropy
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsupp h), EReal.coe_le_coe_iff]
      exact quantumRelativeEntropy_le_tsallisRelativeEntropy hρ hσ hsupp hgt
    · rw [extendedTsallisRelativeEntropy_of_one_lt_of_not_ker_le hgt hsupp]
      exact le_top

/-- **Full Wolf Equation (8.38) in extended reals.**
For arbitrary positive-semidefinite matrices \(\rho, \sigma\) and all
\(\alpha \le 1 \le \beta\),
\(\widehat{S}^{(\alpha)}(\rho \vert \sigma) \le \widehat{D}(\rho \Vert \sigma)
\le \widehat{S}^{(\beta)}(\rho \vert \sigma)\).

Covers both finite and infinite relative entropy as well as the limit endpoints
\(\alpha = 1\) and \(\beta = 1\). For \(\alpha < 0\), the support-inverse
convention without the source footnote's \(+\infty\) assignment is used; see
`docs/paper-gaps/wolf_ch8_tsallis_negative_exponent_footnote.tex`.

Wolf, Theorem "Relation among relative entropies", Equation (8.38),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 502–508. -/
theorem extendedTsallisRelativeEntropy_le_extendedRelativeEntropy_le {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {α β : ℝ} (hα : α ≤ 1) (hβ : 1 ≤ β) :
    extendedTsallisRelativeEntropy α ρ σ ≤ extendedRelativeEntropy ρ σ ∧
      extendedRelativeEntropy ρ σ ≤ extendedTsallisRelativeEntropy β ρ σ :=
  ⟨extendedTsallisRelativeEntropy_le_extendedRelativeEntropy hρ hσ hα,
    extendedRelativeEntropy_le_extendedTsallisRelativeEntropy hρ hσ hβ⟩

end Matrix
