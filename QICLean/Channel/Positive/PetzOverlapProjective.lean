/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.KrausMap.ProjectivePairInterpolation
public import QICLean.Channel.Positive.QuantumChernoffConverse
public import QICLean.Analysis.TraceInequality.RootFidelity
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import QICLean.Analysis.TraceNorm.PowerBound
import QICLean.Channel.KrausMap.ConditionNumberInterpolation
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Analysis.Real.PowerMeanCosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Overlaps of two states and Hilbert's projective metric

Let \(\rho,\sigma\) be density matrices at Hilbert distance \(h\) in the positive semidefinite
cone. For every \(s\in[0,1]\),
\[\operatorname{tr}(\rho^s\sigma^{1-s})\ge\frac1{\cosh(h/4)}.\]
This is the inequality conjectured by Reeb, Kastoryano and Wolf, arXiv:1102.5170, in the remark
after Proposition 20. It contains their Proposition 18 for the fidelity (\(s=1/2\)) and improves
the bound of their Proposition 20 for the Chernoff exponent from \(h/2\) to \(h/4\).

The proof writes \(\rho=\sigma^{1/2}X\sigma^{1/2}\) and decomposes \(X\) spectrally. Lieb
concavity reduces the claim to a probability distribution on the spectrum of \(X\) with mean one;
that case follows from the concavity of \(x\mapsto x^s\) and one inequality for hyperbolic
functions.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Matrix

/-- The ordinary overlap of finite sums is at least the sum of the overlaps. -/
theorem sum_petzOverlap_le {n ι : Type} [Fintype n] [DecidableEq n] {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (S : Finset ι) {A B : ι → Matrix n n ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef) :
    ∑ i ∈ S, petzOverlap s (A i) (B i) ≤
      petzOverlap s (∑ i ∈ S, A i) (∑ i ∈ S, B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using petzOverlap_nonneg s 0 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (petzOverlap_add_le hs (hA i)
      (posSemidef_sum _ fun j _ ↦ hA j) (hB i) (posSemidef_sum _ fun j _ ↦ hB j))

/-- If \(\sigma=SS^\dagger\) and \(\rho=SXS^\dagger\) are density matrices and the spectrum of
\(X\) lies in \([m,M]\) with \(m>0\), then
\(\operatorname{tr}(\rho^s\sigma^{1-s})\ge1/\cosh(\tfrac14\log(M/m))\) for \(s\in[0,1]\). -/
theorem one_le_cosh_mul_petzOverlap_of_conj {n : Type} [Fintype n] [DecidableEq n]
    {S X : Matrix n n ℂ} {m M s : ℝ} (hX : X.PosSemidef) (hm : 0 < m)
    (hXmM : ∀ i, hX.isHermitian.eigenvalues i ∈ Set.Icc m M)
    (hσ1 : (S * Sᴴ).trace = 1) (hρ1 : (S * X * Sᴴ).trace = 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ Real.cosh (Real.log (M / m) / 4) *
      petzOverlap s (S * X * Sᴴ) (S * Sᴴ) := by
  let x := hX.isHermitian.eigenvalues
  let U : Matrix n n ℂ := hX.isHermitian.eigenvectorUnitary
  let E (i : n) : Matrix n n ℂ := vecMulVec (fun p ↦ U p i) (fun p ↦ star (U p i))
  let R (i : n) : Matrix n n ℂ := S * E i * Sᴴ
  have hR i : (R i).PosSemidef :=
    (posSemidef_vecMulVec_self_star fun p ↦ U p i).mul_mul_conjTranspose_same S
  have hE1 : ∑ i, E i = 1 := by
    have hU : U * Uᴴ = 1 := (mem_unitaryGroup_iff.1 hX.isHermitian.eigenvectorUnitary.property)
    ext p r
    rw [← hU, Matrix.sum_apply, Matrix.mul_apply]
    rfl
  have hXE : X = ∑ i, (x i : ℂ) • E i := hX.eq_sum_eigenvalue_smul_eigenprojector
  have hσ : S * Sᴴ = ∑ i, R i := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hE1, Matrix.mul_one]
  have hρ : S * X * Sᴴ = ∑ i, x i • R i := by
    conv_lhs => rw [hXE]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, R,
      Complex.coe_smul]
  have hx i : 0 ≤ x i := hm.le.trans (hXmM i).1
  have hterm i : petzOverlap s (x i • R i) (R i) = (R i).trace.re * x i ^ s := by
    have h := petzOverlap_smul (hR i) (hR i) (hx i) zero_le_one s
    rw [one_smul, Real.one_rpow, mul_one] at h
    rw [h, petzOverlap, (hR i).rpow_mul_rpow_one_sub hs, mul_comm]
  have hle := sum_petzOverlap_le hs Finset.univ (fun i ↦ (hR i).smul (hx i)) hR
  rw [← hρ, ← hσ] at hle
  simp only [hterm] at hle
  refine (Real.one_le_cosh_mul_sum_mul_rpow hm
    (fun i ↦ (Complex.nonneg_iff.1 (hR i).trace_nonneg).1) ?_ hXmM ?_ hs).trans
    (mul_le_mul_of_nonneg_left hle (Real.cosh_pos _).le)
  · rw [← Complex.re_sum, ← trace_sum, ← hσ, hσ1, Complex.one_re]
  · have h := congrArg Complex.re (congrArg trace hρ)
    rw [hρ1] at h
    simpa [trace_sum, trace_smul, mul_comm] using h.symm

variable {d : ℕ}

/-- For density matrices at finite Hilbert distance \(h\) and every \(s\in[0,1]\),
\(\cosh(h/4)\operatorname{tr}(\rho^s\sigma^{1-s})\ge1\). -/
theorem one_le_cosh_mul_petzOverlap {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    (hfin : psdProjectiveEDist σ ρ hσ hρ ≠ ⊤) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ Real.cosh ((psdProjectiveEDist σ ρ hσ hρ).toReal / 4) *
      petzOverlap s ρ σ := by
  classical
  have hd := psdProjectiveEDist_eq_log_conditionNumber_or_top hσ hρ hσ1 hρ1
  have hk : ∀ v : Fin d → ℂ, σ *ᵥ v = 0 ↔ ρ *ᵥ v = 0 := by
    by_contra h
    exact hfin (hd.trans (ite_eq_right h))
  rw [ite_eq_left hk] at hd
  let X := projectivePairNormalize hσ ρ
  have hX : X.PosDef := (projectivePairNormalize_posDef_and_conditionNumber hσ hρ hσ1 hk).1
  let S := hσ.isHermitian.cfc Real.sqrt
  have hSσ : S * Sᴴ = σ := by
    rw [hσ.cfc_sqrt_isHermitian.eq, hσ.cfc_sqrt_mul_self]
  have hSρ : S * X * Sᴴ = ρ := by
    rw [← singleKrausMap_apply]
    exact singleKrausMap_cfc_sqrt_projectivePairNormalize hσ hρ fun v ↦ (hk v).1
  have hne : Nonempty (Fin d) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [trace] at hσ1
  have hinv : 0 < ‖X⁻¹‖ := norm_pos_iff.2 hX.inv.isUnit.ne_zero
  have hbounds i : hX.posSemidef.isHermitian.eigenvalues i ∈ Set.Icc ‖X⁻¹‖⁻¹ ‖X‖ := by
    have : NeZero d := ⟨fun h ↦ hne.elim fun i ↦ (h ▸ i).elim0⟩
    have hsp : hX.posSemidef.isHermitian.eigenvalues i ∈ spectrum ℝ X := by
      rw [hX.posSemidef.isHermitian.spectrum_real_eq_range_eigenvalues]
      exact ⟨i, rfl⟩
    have h₁ := hX.inv_norm_inv_spec.2.1
    have h₂ := hX.posSemidef.isHermitian.le_norm_smul_one
    rw [← Algebra.algebraMap_eq_smul_one] at h₁ h₂
    exact ⟨(algebraMap_le_iff_le_spectrum (a := X) hX.posSemidef.isHermitian.isSelfAdjoint).1 h₁ _
      hsp, (le_algebraMap_iff_spectrum_le (a := X)
        hX.posSemidef.isHermitian.isSelfAdjoint).1 h₂ _ hsp⟩
  have h := one_le_cosh_mul_petzOverlap_of_conj hX.posSemidef (inv_pos.2 hinv) hbounds
    (hSσ ▸ hσ1) (hSρ ▸ hρ1) hs
  rw [hSσ, hSρ, div_inv_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (petzOverlap_nonneg s ρ σ))
  have hc : 1 ≤ ‖X‖ * ‖X⁻¹‖ := by
    have hm := norm_mul_le X X⁻¹
    rwa [mul_nonsing_inv X ((isUnit_iff_isUnit_det _).1 hX.isUnit), norm_one] at hm
  have hd' : psdProjectiveEDist σ ρ hσ hρ = ENNReal.ofReal (Real.log (‖X‖ * ‖X⁻¹‖)) := hd
  rw [hd', ENNReal.toReal_ofReal (Real.log_nonneg hc)]

/-- The least overlap \(q=\inf_{0\le s\le1}\operatorname{tr}(\rho^s\sigma^{1-s})\) satisfies
\(\sqrt{1-q^2}\le\tanh(h/4)\), where \(h\) is the Hilbert distance. The bound is one when the
supports differ. Conjectured in arXiv:1102.5170, in the remark after Proposition 20. -/
theorem sqrt_one_sub_chernoffOverlapInf_sq_le {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    √(1 - chernoffOverlapInf ρ σ ^ 2) ≤
      (ProperCone.projectiveContractionFactor (psdProjectiveEDist ρ σ hρ hσ)).toReal := by
  have hcomm : psdProjectiveEDist ρ σ hρ hσ = psdProjectiveEDist σ ρ hσ hρ :=
    ProperCone.projectiveEDist_comm _ _ _
  rw [hcomm]
  by_cases hfin : psdProjectiveEDist σ ρ hσ hρ = ⊤
  · rw [hfin]
    simpa [ProperCone.projectiveContractionFactor] using
      Real.sqrt_le_one.2 (sub_le_self 1 (sq_nonneg (chernoffOverlapInf ρ σ)))
  rw [ProperCone.projectiveContractionFactor, ite_eq_right hfin]
  set t := (psdProjectiveEDist σ ρ hσ hρ).toReal / 4
  have ht : 0 ≤ t := div_nonneg ENNReal.toReal_nonneg zero_le_four
  have htanh : 0 ≤ Real.tanh t := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 ht) (Real.cosh_pos t).le
  rw [ENNReal.toReal_ofReal htanh]
  have hq : (Real.cosh t)⁻¹ ≤ chernoffOverlapInf ρ σ := by
    refine le_csInf ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (inv_le_iff_one_le_mul₀' (Real.cosh_pos t)).2
      (one_le_cosh_mul_petzOverlap hρ hσ hρ1 hσ1 hfin hs)
  refine Real.sqrt_le_iff.2 ⟨htanh, ?_⟩
  have h₁ : Real.tanh t ^ 2 = 1 - (Real.cosh t)⁻¹ ^ 2 := by
    have hc := (Real.cosh_pos t).ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith [Real.cosh_sq t]
  rw [h₁]
  exact sub_le_sub_left (pow_le_pow_left₀ (inv_nonneg.2 (Real.cosh_pos t).le) hq 2) 1

/-- Reeb–Kastoryano–Wolf, arXiv:1102.5170, Proposition 18: the fidelity satisfies
\(\sqrt{1-F(\rho,\sigma)^2}\le\tanh(h/4)\). -/
theorem sqrt_one_sub_rootFidelity_sq_le {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    √(1 - rootFidelity ρ σ ^ 2) ≤
      (ProperCone.projectiveContractionFactor (psdProjectiveEDist ρ σ hρ hσ)).toReal := by
  refine le_trans (Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀
    (chernoffOverlapInf_nonneg ρ σ) ?_ 2) 1))
    (sqrt_one_sub_chernoffOverlapInf_sq_le hρ hσ hρ1 hσ1)
  refine (chernoffOverlapInf_le_petzOverlap ρ σ (s := 1 / 2) ⟨by norm_num, by norm_num⟩).trans
    (((Complex.re_le_norm _).trans (le_of_eq ?_)).trans
      (norm_trace_sqrt_mul_sqrt_le_rootFidelity ρ σ))
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

/-- The Chernoff exponent of two density matrices is at most a quarter of their Hilbert
distance. Reeb–Kastoryano–Wolf, arXiv:1102.5170, Proposition 20, has one half in place of one
quarter. -/
theorem neg_log_chernoffOverlapInf_le {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    (hfin : psdProjectiveEDist ρ σ hρ hσ ≠ ⊤) :
    -Real.log (chernoffOverlapInf ρ σ) ≤ (psdProjectiveEDist ρ σ hρ hσ).toReal / 4 := by
  have hcomm : psdProjectiveEDist ρ σ hρ hσ = psdProjectiveEDist σ ρ hσ hρ :=
    ProperCone.projectiveEDist_comm _ _ _
  rw [hcomm] at hfin ⊢
  set t := (psdProjectiveEDist σ ρ hσ hρ).toReal / 4
  have ht : 0 ≤ t := div_nonneg ENNReal.toReal_nonneg zero_le_four
  have hq : Real.exp (-t) ≤ chernoffOverlapInf ρ σ := by
    refine le_csInf ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h := one_le_cosh_mul_petzOverlap hρ hσ hρ1 hσ1 hfin hs
    have hc : Real.cosh t ≤ Real.exp t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.2 (neg_le_self ht)]
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀' (Real.exp_pos t)).2
      (h.trans (mul_le_mul_of_nonneg_right hc (petzOverlap_nonneg s ρ σ)))
  rw [neg_le, ← Real.log_exp (-t)]
  exact Real.log_le_log (Real.exp_pos _) hq

end Matrix
