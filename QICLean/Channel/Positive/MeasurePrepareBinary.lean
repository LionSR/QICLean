/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.TraceMemoryCoefficient
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
public import QICLean.Algebra.PartialTrace
import QICLean.Channel.KrausMap.SupportCompletion
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.JordanSupport
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Binary measure-and-prepare channels

The expectation of a Hermitian observable over density matrices fills the closed interval
between its extreme eigenvalues. In a binary measure-and-prepare channel the corresponding
effect is an observable between zero and the identity, so the output states fill a subsegment
of the segment joining the two preparations. Its endpoint distance gives the exact
trace-memory coefficient by the output-diameter identity (Pathirana, arXiv:2605.00157,
Proposition 2.2).
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Set

noncomputable section

namespace Matrix

variable {a b : ℕ}

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ

private theorem trace_mul_pureStateProj_of_eigenvector {H : Mat a} {v : Fin a → ℂ}
    {c : ℝ} (hv : IsUnitVector v) (he : H *ᵥ v = (c : ℂ) • v) :
    (H * pureStateProj v).trace = c := by
  change (fun i ↦ star (v i)) ⬝ᵥ v = 1 at hv
  rw [pureStateProj, mul_vecMulVec, trace_vecMulVec, he, dotProduct_comm,
    dotProduct_smul, hv, smul_eq_mul, mul_one]

private theorem exists_density_trace_mul_eq_eigenvalue {H : Mat a} (hH : H.IsHermitian)
    (i : Fin a) :
    ∃ ρ ∈ densityMatrices a, (H * ρ).trace = (hH.eigenvalues i : ℂ) := by
  let v : Fin a → ℂ := ⇑(hH.eigenvectorBasis i)
  have hv : IsUnitVector v := by
    have h := hH.eigenvectorBasis.inner_eq_one i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    change (star v) ⬝ᵥ v = 1
    rw [dotProduct_comm]
    exact h
  have he : H *ᵥ v = (hH.eigenvalues i : ℂ) • v := by
    rw [show v = ⇑(hH.eigenvectorBasis i) from rfl, hH.mulVec_eigenvectorBasis]
    simp [Complex.coe_smul]
  exact ⟨_, pureStateProj_mem_densityMatrices hv, trace_mul_pureStateProj_of_eigenvector hv he⟩

private theorem density_weighted_add {P Q : Mat a} {p q : ℝ}
    (hP : P ∈ densityMatrices a) (hQ : Q ∈ densityMatrices a)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) :
    (p : ℂ) • P + (q : ℂ) • Q ∈ densityMatrices a := by
  simpa only [Complex.coe_smul] using (densityMatrices_isConvex (D := a)) hP hQ hp hq hs

/-- The state expectation of a Hermitian matrix ranges over the entire interval of extreme
eigenvalues, including its endpoints. No positivity assumption is needed on the observable. -/
theorem IsHermitian.image_re_trace_mul_densityMatrices [Nonempty (Fin a)]
    {H : Mat a} (hH : H.IsHermitian) :
    (fun ρ : Mat a ↦ (H * ρ).trace.re) '' densityMatrices a =
      Icc (minEigenvalue hH) (maxEigenvalue hH) := by
  obtain ⟨i, hi⟩ := minEigenvalue_achieved hH
  obtain ⟨j, hj⟩ := maxEigenvalue_achieved hH
  obtain ⟨P, hP, hEP⟩ := exists_density_trace_mul_eq_eigenvalue hH i
  obtain ⟨Q, hQ, hEQ⟩ := exists_density_trace_mul_eq_eigenvalue hH j
  rw [hi] at hEP
  rw [hj] at hEQ
  ext t
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have hlo := (sub_minEigenvalue_smul_one_posSemidef hH).re_trace_mul_nonneg hρ.1
    have hhi := (maxEigenvalue_smul_one_sub_posSemidef hH).re_trace_mul_nonneg hρ.1
    simp only [sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, hρ.2, smul_eq_mul,
      mul_one, Complex.sub_re, Complex.ofReal_re, sub_nonneg] at hlo hhi
    exact ⟨hlo, hhi⟩
  · intro ht
    by_cases h : minEigenvalue hH = maxEigenvalue hH
    · have heq : t = minEigenvalue hH := le_antisymm (h ▸ ht.2) ht.1
      exact ⟨P, hP, by change (H * P).trace.re = t; rw [hEP, Complex.ofReal_re, heq]⟩
    · have hd : 0 < maxEigenvalue hH - minEigenvalue hH :=
        sub_pos.mpr (lt_of_le_of_ne (ht.1.trans ht.2) h)
      let p := (maxEigenvalue hH - t) / (maxEigenvalue hH - minEigenvalue hH)
      let q := (t - minEigenvalue hH) / (maxEigenvalue hH - minEigenvalue hH)
      have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr ht.2) hd.le
      have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr ht.1) hd.le
      have hs : p + q = 1 := by dsimp [p, q]; field_simp; ring
      refine ⟨(p : ℂ) • P + (q : ℂ) • Q, density_weighted_add hP hQ hp hq hs, ?_⟩
      simp only [mul_add, mul_smul_comm, trace_add, trace_smul, hEP, hEQ, smul_eq_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
      dsimp [p, q]
      field_simp
      ring

/-- Measure the positive effect `E), preparing `B` on success and `A` otherwise.
The formula defines a complex-linear map even before positivity or normalization is imposed. -/
def binaryMeasurePrepare (E : Mat a) (A B : Mat b) : Mat a →ₗ[ℂ] Mat b :=
  (tracePrepareMap A).comp (LinearMap.mulLeft ℂ (1 - E)) +
    (tracePrepareMap B).comp (LinearMap.mulLeft ℂ E)

@[simp] theorem binaryMeasurePrepare_apply (E : Mat a) (A B : Mat b) (X : Mat a) :
    binaryMeasurePrepare E A B X = ((1 - E) * X).trace • A + (E * X).trace • B := by
  simp [binaryMeasurePrepare, LinearMap.mulLeft_apply]

/-- Unit-trace preparations make the binary map trace preserving. -/
theorem trace_binaryMeasurePrepare (E : Mat a) {A B : Mat b}
    (hA : A.trace = 1) (hB : B.trace = 1) (X : Mat a) :
    (binaryMeasurePrepare E A B X).trace = X.trace := by
  simp [sub_mul, hA, hB]

private theorem tracePrepareMap_comp_mulLeft_isCPMap {E : Mat a} {A : Mat b}
    (hE : E.PosSemidef) (hA : A.PosSemidef) :
    IsCPMap ((tracePrepareMap A).comp (LinearMap.mulLeft ℂ E)) := by
  let K := CFC.sqrt E
  have hK : Kᴴ * K = E := by
    rw [show Kᴴ = K from (CFC.sqrt_nonneg E).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self E hE.nonneg
  have heq : (tracePrepareMap A).comp (LinearMap.mulLeft ℂ E) =
      (tracePrepareMap A).comp (singleKrausMap K) := by
    ext X : 1
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, tracePrepareMap_apply,
      singleKrausMap_apply]
    rw [Matrix.trace_mul_cycle, hK]
  rw [heq]
  exact (tracePrepareMap_isCPMap _ hA).comp (singleKrausMap_isCPMap _)

/-- A positive effect bounded by the identity and two density preparations define a channel. -/
theorem binaryMeasurePrepare_isChannel {E : Mat a} {A B : Mat b}
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef)
    (hA : A ∈ densityMatrices b) (hB : B ∈ densityMatrices b) :
    IsChannel (binaryMeasurePrepare E A B) :=
  IsChannel.mk
    ((tracePrepareMap_comp_mulLeft_isCPMap hEc hA.1).add
      (tracePrepareMap_comp_mulLeft_isCPMap hE hB.1)) (trace_binaryMeasurePrepare E hA.2 hB.2)

/-- The output for a density input is the affine mixture at the real effect expectation. -/
theorem binaryMeasurePrepare_apply_density {E ρ : Mat a} (hE : E.PosSemidef)
    (hρ : ρ ∈ densityMatrices a) (A B : Mat b) :
    binaryMeasurePrepare E A B ρ =
      ((1 - (E * ρ).trace.re : ℝ) : ℂ) • A + ((E * ρ).trace.re : ℂ) • B := by
  have ht : ((E * ρ).trace.re : ℂ) = (E * ρ).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp (hE.trace_mul_nonneg hρ.1)).2
  rw [binaryMeasurePrepare_apply, sub_mul, one_mul, trace_sub, hρ.2,
    Complex.ofReal_sub, Complex.ofReal_one, ht]

/-- The exact set of output states is the segment of mixtures with parameter between the
extreme eigenvalues of the measuring effect. -/
theorem image_binaryMeasurePrepare_densityMatrices [Nonempty (Fin a)] {E : Mat a}
    (hE : E.PosSemidef) (A B : Mat b) :
    binaryMeasurePrepare E A B '' densityMatrices a =
      (fun p : ℝ ↦ ((1 - p : ℝ) : ℂ) • A + (p : ℂ) • B) ''
        Icc (minEigenvalue hE.isHermitian) (maxEigenvalue hE.isHermitian) := by
  rw [← hE.isHermitian.image_re_trace_mul_densityMatrices, image_image]
  exact image_congr (fun _ hρ ↦ binaryMeasurePrepare_apply_density hE hρ A B)

private theorem traceNorm_sub_binaryMixture (A B : Mat b) (p q : ℝ) :
    traceNorm ((((1 - p : ℝ) : ℂ) • A + (p : ℂ) • B) -
      (((1 - q : ℝ) : ℂ) • A + (q : ℂ) • B)) =
      |p - q| * traceNorm (B - A) := by
  rw [show (((1 - p : ℝ) : ℂ) • A + (p : ℂ) • B) -
      (((1 - q : ℝ) : ℂ) • A + (q : ℂ) • B) =
      ((p - q : ℝ) : ℂ) • (B - A) by
        push_cast
        module,
    traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- The trace-norm diameter of the output image is attained at the two spectral endpoints. -/
theorem isGreatest_outputStateTraceNorms_binaryMeasurePrepare [Nonempty (Fin a)] {E : Mat a}
    (hE : E.PosSemidef) (A B : Mat b) :
    IsGreatest (outputStateTraceNorms (binaryMeasurePrepare E A B))
      ((maxEigenvalue hE.isHermitian - minEigenvalue hE.isHermitian) * traceNorm (B - A)) := by
  let m := minEigenvalue hE.isHermitian
  let M := maxEigenvalue hE.isHermitian
  have horder : m ≤ M := (minEigenvalue_le hE.isHermitian (Classical.choice inferInstance)).trans
    (le_maxEigenvalue hE.isHermitian _)
  let V := outputStateTraceNorms (binaryMeasurePrepare E A B)
  have hbound : ∀ t ∈ V, t ≤ (M - m) * traceNorm (B - A) := by
    rintro t ⟨P, hP, Q, hQ, rfl⟩
    rw [binaryMeasurePrepare_apply_density hE hP, binaryMeasurePrepare_apply_density hE hQ,
      traceNorm_sub_binaryMixture]
    have hr := hE.isHermitian.image_re_trace_mul_densityMatrices
    have hp : (E * P).trace.re ∈ Icc m M := hr ▸ mem_image_of_mem _ hP
    have hq : (E * Q).trace.re ∈ Icc m M := hr ▸ mem_image_of_mem _ hQ
    apply mul_le_mul_of_nonneg_right _ (traceNorm_nonneg _)
    exact abs_le.mpr ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩
  have hreach : (M - m) * traceNorm (B - A) ∈ V := by
    have hr := hE.isHermitian.image_re_trace_mul_densityMatrices
    obtain ⟨P, hP, hp⟩ := (show M ∈ (fun ρ : Mat a ↦ (E * ρ).trace.re) '' densityMatrices a
      from hr.symm ▸ (show M ∈ Icc m M from ⟨horder, le_rfl⟩))
    obtain ⟨Q, hQ, hq⟩ := (show m ∈ (fun ρ : Mat a ↦ (E * ρ).trace.re) '' densityMatrices a
      from hr.symm ▸ (show m ∈ Icc m M from ⟨le_rfl, horder⟩))
    change (E * P).trace.re = M at hp
    change (E * Q).trace.re = m at hq
    refine ⟨P, hP, Q, hQ, ?_⟩
    rw [binaryMeasurePrepare_apply_density hE hP, binaryMeasurePrepare_apply_density hE hQ,
      traceNorm_sub_binaryMixture, hp, hq, abs_of_nonneg (sub_nonneg.mpr horder)]
  exact ⟨hreach, hbound⟩

/-- The exact trace-memory coefficient is half the spectral width of the effect times
the trace-norm separation of the preparations. The formula includes scalar effects and
identical preparations. -/
theorem traceMemoryCoefficient_binaryMeasurePrepare [Nonempty (Fin a)] {E : Mat a}
    (hE : E.PosSemidef) (A B : Mat b) :
    traceMemoryCoefficient (binaryMeasurePrepare E A B) =
      (maxEigenvalue hE.isHermitian - minEigenvalue hE.isHermitian) * traceNorm (B - A) / 2 := by
  have heq := (isGreatest_outputStateTraceNorms_binaryMeasurePrepare hE A B).csSup_eq
  rw [sSup_outputStateTraceNorms] at heq
  linarith

/-- For an effect between zero and the identity, the closed spectral interval is a
subinterval of the probability interval. -/
theorem spectralInterval_subset_Icc_of_effect [Nonempty (Fin a)] {E : Mat a}
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef) :
    Icc (minEigenvalue hE.isHermitian) (maxEigenvalue hE.isHermitian) ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  rw [← hE.isHermitian.image_re_trace_mul_densityMatrices] at ht
  obtain ⟨ρ, hρ, rfl⟩ := ht
  refine ⟨hE.re_trace_mul_nonneg hρ.1, ?_⟩
  have hc := hEc.re_trace_mul_nonneg hρ.1
  simpa only [sub_mul, one_mul, trace_sub, hρ.2, Complex.sub_re, Complex.one_re,
    sub_nonneg] using hc

/-- The mixture at the midpoint of the spectral interval is a minimax replacement state.
The exact worst-case trace-norm error is the trace-memory coefficient; even allowing an
arbitrary matrix as the center cannot improve that radius. -/
theorem binaryMeasurePrepare_midpoint_minimax [Nonempty (Fin a)] {E : Mat a} {A B : Mat b}
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef)
    (hA : A ∈ densityMatrices b) (hB : B ∈ densityMatrices b) :
    let T := binaryMeasurePrepare E A B
    let m := minEigenvalue hE.isHermitian
    let M := maxEigenvalue hE.isHermitian
    let C := ((1 - (m + M) / 2 : ℝ) : ℂ) • A + (((m + M) / 2 : ℝ) : ℂ) • B
    C ∈ densityMatrices b ∧
      IsLeast {r : ℝ | ∃ D : Mat b, ∀ ρ ∈ densityMatrices a, traceNorm (T ρ - D) ≤ r}
        (traceMemoryCoefficient T) ∧
      ∀ ρ ∈ densityMatrices a, traceNorm (T ρ - C) ≤ traceMemoryCoefficient T := by
  dsimp only
  let m := minEigenvalue hE.isHermitian
  let M := maxEigenvalue hE.isHermitian
  let c := (m + M) / 2
  have hmM : m ≤ M := (minEigenvalue_le hE.isHermitian (Classical.choice inferInstance)).trans
    (le_maxEigenvalue hE.isHermitian _)
  have hc : c ∈ Icc m M := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hc01 := spectralInterval_subset_Icc_of_effect hE hEc hc
  have hC := density_weighted_add hA hB (sub_nonneg.mpr hc01.2) hc01.1 (sub_add_cancel 1 c)
  have hcoef := traceMemoryCoefficient_binaryMeasurePrepare hE A B
  have hRange := hE.isHermitian.image_re_trace_mul_densityMatrices
  have hcenter (ρ : Mat a) (hρ : ρ ∈ densityMatrices a) :
      traceNorm (binaryMeasurePrepare E A B ρ -
        (((1 - c : ℝ) : ℂ) • A + (c : ℂ) • B)) ≤
        traceMemoryCoefficient (binaryMeasurePrepare E A B) := by
    have hp : (E * ρ).trace.re ∈ Icc m M := hRange ▸ mem_image_of_mem _ hρ
    rw [binaryMeasurePrepare_apply_density hE hρ, traceNorm_sub_binaryMixture, hcoef]
    change _ ≤ (M - m) * traceNorm (B - A) / 2
    rw [show (M - m) * traceNorm (B - A) / 2 = (M - m) / 2 * traceNorm (B - A) by ring]
    apply mul_le_mul_of_nonneg_right _ (traceNorm_nonneg _)
    apply abs_le.mpr
    dsimp [c]
    constructor <;> linarith [hp.1, hp.2]
  refine ⟨hC, ⟨⟨_, hcenter⟩, ?_⟩, hcenter⟩
  rintro r ⟨D, hD⟩
  let T := binaryMeasurePrepare E A B
  obtain ⟨P, hP, Q, hQ, hdiam⟩ :=
    (isGreatest_outputStateTraceNorms_binaryMeasurePrepare hE A B).1
  have htri := traceNorm_sub_le_add (T P - D) (T Q - D)
  rw [sub_sub_sub_cancel_right, ← hdiam] at htri
  linarith [hD P hP, hD Q hQ]

end Matrix
