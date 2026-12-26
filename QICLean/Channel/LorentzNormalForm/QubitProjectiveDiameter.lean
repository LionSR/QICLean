/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.ProjectiveDiameterConventions
public import QICLean.Analysis.TraceNorm.TraceDistance
public import QICLean.Channel.LorentzNormalForm.QubitHilbertMetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
import QICLean.Analysis.Optimization.ProjectiveTraceGeometry
import QICLean.Analysis.Real.BirkhoffContractionScalar
import QICLean.Analysis.Real.BirkhoffProjectiveGeometry
import QICLean.Analysis.TraceNorm.TraceNormAbs
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Trace-norm contraction and projective diameter for qubits

A trace-preserving linear map on Hermitian \(2\times2\) matrices acts on Bloch vectors as
\(\vec r\mapsto\Lambda\vec r+\vec v\), and its trace-norm contraction coefficient is
\(\lVert\Lambda\rVert\). For a positive map \(T\) one has
\(\lVert\Lambda\rVert\le\tanh(\Delta(T)/4)\), with equality exactly when \(T\) is unital
(\(\vec v=0\)) or constant (\(\Lambda=0\)).

These are Equation (A1) and Proposition 22 of Reeb, Kastoryano and Wolf, arXiv:1102.5170,
Appendix A.
-/

@[expose] public section

open Matrix SemidefiniteProgram
open scoped ENNReal RealInnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Wolf

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₊" => HermitianMatrix.psdCone (Fin 2)

/-- The Pauli coordinates of \((1+\vec r\cdot\vec\sigma)/2\). -/
noncomputable def blochCoordinates (r : E₃) : MinkowskiSpace := ![1 / 2, r 0 / 2, r 1 / 2, r 2 / 2]

/-- The Hermitian matrix \((1+\vec r\cdot\vec\sigma)/2\) with Bloch vector \(\vec r\). -/
noncomputable def blochHermitian (r : E₃) : HermitianMatrix (Fin 2) :=
  pauliHermitian (blochCoordinates r)

theorem minkowskiForm_blochCoordinates (r t : E₃) :
    minkowskiForm (blochCoordinates r) (blochCoordinates t) = (1 - ⟪r, t⟫) / 4 := by
  simp [minkowskiForm_eq, blochCoordinates, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem minkowskiQuadratic_blochCoordinates (r : E₃) :
    minkowskiQuadratic (blochCoordinates r) = (1 - ‖r‖ ^ 2) / 4 := by
  rw [minkowskiQuadratic_eq_minkowskiForm_self, minkowskiForm_blochCoordinates,
    real_inner_self_eq_norm_sq]

/-- A Bloch vector gives a density matrix exactly when it lies in the closed unit ball. -/
theorem blochHermitian_mem_iff {r : E₃} : blochHermitian r ∈ S₊ ↔ ‖r‖ ≤ 1 := by
  rw [blochHermitian, pauliHermitian_mem_iff, InFutureCone, minkowskiQuadratic_blochCoordinates]
  constructor
  · rintro ⟨_, h⟩
    nlinarith [norm_nonneg r]
  · intro h
    exact ⟨by simp [blochCoordinates], by nlinarith [norm_nonneg r]⟩

theorem blochHermitian_ne_zero (r : E₃) : blochHermitian r ≠ 0 :=
  pauliHermitian_ne_zero (by simp [blochCoordinates])

/-- Hilbert's projective distance of two qubit density matrices in terms of their Bloch vectors
(arXiv:1102.5170, Equation (A1)). -/
theorem projectiveEDist_blochHermitian {r t : E₃} (hr : ‖r‖ < 1) (ht : ‖t‖ < 1) :
    S₊.projectiveEDist (blochHermitian r) (blochHermitian t) = ENNReal.ofReal (Real.log
      ((1 - ⟪r, t⟫ + √((1 - ⟪r, t⟫) ^ 2 - (1 - ‖r‖ ^ 2) * (1 - ‖t‖ ^ 2))) /
        (1 - ⟪r, t⟫ - √((1 - ⟪r, t⟫) ^ 2 - (1 - ‖r‖ ^ 2) * (1 - ‖t‖ ^ 2))))) := by
  have h₀ (r : E₃) : 0 < blochCoordinates r 0 := by simp [blochCoordinates]
  have hq {r : E₃} (hr : ‖r‖ < 1) : 0 < minkowskiQuadratic (blochCoordinates r) := by
    rw [minkowskiQuadratic_blochCoordinates]
    nlinarith [norm_nonneg r]
  rw [blochHermitian, blochHermitian, projectiveEDist_pauliHermitian (h₀ r) (hq hr) (h₀ t) (hq ht),
    lorentzGap, minkowskiForm_blochCoordinates, minkowskiQuadratic_blochCoordinates,
    minkowskiQuadratic_blochCoordinates]
  set P := 1 - ⟪r, t⟫
  set Q := (1 - ‖r‖ ^ 2) * (1 - ‖t‖ ^ 2) with hQ
  have hs : √((P / 4) ^ 2 - (1 - ‖r‖ ^ 2) / 4 * ((1 - ‖t‖ ^ 2) / 4)) = √(P ^ 2 - Q) / 4 := by
    rw [show (P / 4) ^ 2 - (1 - ‖r‖ ^ 2) / 4 * ((1 - ‖t‖ ^ 2) / 4) = (P ^ 2 - Q) / 4 ^ 2 by
      rw [hQ]; ring, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hs, ← add_div, ← sub_div, div_div_div_cancel_right₀ (by norm_num)]

/-- The distance from the maximally mixed state. -/
theorem projectiveEDist_blochHermitian_zero {r : E₃} (hr : ‖r‖ < 1) :
    S₊.projectiveEDist (blochHermitian r) (blochHermitian 0) =
      ENNReal.ofReal (Real.log ((1 + ‖r‖) / (1 - ‖r‖))) := by
  rw [projectiveEDist_blochHermitian hr (by simp)]
  simp [Real.sqrt_sq (norm_nonneg r)]

/-- Distinct density matrices of which one is pure are at infinite distance. -/
theorem projectiveEDist_blochHermitian_eq_top {r t : E₃} (hr : ‖r‖ = 1) (ht : ‖t‖ ≤ 1)
    (hne : r ≠ t) : S₊.projectiveEDist (blochHermitian r) (blochHermitian t) = ⊤ := by
  have hs := HermitianMatrix.psdCone_salient (n := Fin 2)
  by_contra h
  have hpos := ((ProperCone.projectiveEDist_ne_top_iff (blochHermitian_ne_zero r)
    (blochHermitian_ne_zero t)).1 h).1
  have hm := (ProperCone.lowerRatio_mem_of_salient hs
    (blochHermitian_mem_iff.2 hr.le) (blochHermitian_mem_iff.2 ht) (blochHermitian_ne_zero t)).2
  rw [blochHermitian, blochHermitian, pauliHermitian_sub_smul, pauliHermitian_mem_iff] at hm
  have hr' : InFutureCone (blochCoordinates r) :=
    pauliHermitian_mem_iff.1 (blochHermitian_mem_iff.2 hr.le)
  have h₁ := hr'.minkowskiForm_nonneg hm
  rw [minkowskiForm_sub_right, minkowskiForm_smul_right, minkowskiForm_blochCoordinates,
    minkowskiForm_blochCoordinates, real_inner_self_eq_norm_sq, hr] at h₁
  have h₂ : 1 ≤ ⟪r, t⟫ := by
    by_contra! hlt
    have := mul_pos hpos (by linarith : 0 < (1 - ⟪r, t⟫) / 4)
    simp only [blochHermitian] at this
    linarith
  refine hne (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm ?_ (sq_nonneg _)))))
  rw [norm_sub_sq_real, hr]
  nlinarith [norm_nonneg t]

/-- The trace distance of two qubit density matrices is half the Euclidean distance of their Bloch
vectors. -/
theorem traceDistance_blochHermitian (r t : E₃) :
    traceDistance (HermitianMatrix.toMatrix (Fin 2) (blochHermitian r))
      (HermitianMatrix.toMatrix (Fin 2) (blochHermitian t)) = ‖r - t‖ / 2 := by
  set A := HermitianMatrix.toMatrix (Fin 2) (blochHermitian r) -
    HermitianMatrix.toMatrix (Fin 2) (blochHermitian t) with hA
  set c := ‖r - t‖ / 2 with hc
  have hc₀ : 0 ≤ c := by positivity
  have hc2 : c * c = ((r 0 - t 0) ^ 2 + (r 1 - t 1) ^ 2 + (r 2 - t 2) ^ 2) / 4 := by
    rw [hc, div_mul_div_comm, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    norm_num
  have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  have hsq : star A * A = ((c : ℂ) • 1) * ((c : ℂ) • 1) := by
    rw [smul_mul_smul_comm, Matrix.one_mul, ← Complex.ofReal_mul, hc2]
    simp only [hA, blochHermitian, pauliHermitian, HermitianMatrix.toMatrix_ofMatrix,
      pauliMatrixOfMinkowski, blochCoordinates, pauliMatrices]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose, h2] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have habs : CFC.abs A = (c : ℂ) • 1 := by
    rw [CFC.abs, hsq]
    exact CFC.sqrt_unique rfl (smul_nonneg (by exact_mod_cast hc₀) zero_le_one)
  rw [traceDistance, traceNorm_eq_re_trace_abs, ← hA, habs, trace_smul, trace_one]
  simp

private theorem tanh_quarter_log {k R : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) :
    (((1 + k) / (1 - k)) ^ 2 ≤ R → k ≤ Real.tanh (Real.log R / 4)) ∧
      (((1 + k) / (1 - k)) ^ 2 < R → k < Real.tanh (Real.log R / 4)) := by
  have hb : 0 < (1 + k) / (1 - k) := div_pos (by linarith) (by linarith)
  have hk' : Real.artanh k = Real.log (((1 + k) / (1 - k)) ^ 2) / 4 := by
    rw [Real.artanh_eq_half_log ⟨by linarith, hk1.le⟩, Real.log_pow]
    push_cast
    ring
  constructor <;> intro h
  · by_contra! hlt
    have := Real.artanh_lt_artanh (Real.neg_one_lt_tanh _) hk1 hlt
    rw [Real.artanh_tanh, hk'] at this
    linarith [Real.log_le_log (by positivity) h]
  · by_contra! hle
    have := Real.artanh_le_artanh (Real.neg_one_lt_tanh _) hk1 hle
    rw [Real.artanh_tanh, hk'] at this
    linarith [Real.log_lt_log (by positivity) h]

/-- For two density matrices with Bloch vectors \(\vec v\pm\vec a\), the number
\(\lVert\vec a\rVert\) is at most \(\tanh(\mathfrak h/4)\), strictly unless one of the two vectors
vanishes. -/
theorem norm_le_projectiveContractionFactor {v a : E₃} (h₁ : ‖v + a‖ ≤ 1) (h₂ : ‖v - a‖ ≤ 1) :
    let τ := (ProperCone.projectiveContractionFactor
      (S₊.projectiveEDist (blochHermitian (v + a)) (blochHermitian (v - a)))).toReal
    ‖a‖ ≤ τ ∧ (v ≠ 0 → a ≠ 0 → ‖a‖ < τ) := by
  intro τ
  have hn₁ := norm_add_sq_real v a
  have hn₂ := norm_sub_sq_real v a
  have hsum : ‖v‖ ^ 2 + ‖a‖ ^ 2 + 2 * |⟪v, a⟫| ≤ 1 := by
    have h₁' : ‖v + a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h₁
    have h₂' : ‖v - a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h₂
    rcases abs_cases ⟪v, a⟫ with h | h <;> linarith
  have ha₀ := norm_nonneg a
  have hv₀ := sq_nonneg ‖v‖
  have hd₀ := abs_nonneg ⟪v, a⟫
  have ha1 : ‖a‖ ≤ 1 := by nlinarith
  have hstrict (hv : v ≠ 0) : ‖a‖ < 1 := by
    have : 0 < ‖v‖ ^ 2 := by positivity
    nlinarith
  by_cases ha : a = 0
  · exact ⟨by rw [ha, norm_zero]; exact ENNReal.toReal_nonneg, fun _ h ↦ absurd ha h⟩
  have hne : v + a ≠ v - a := by
    intro h
    have h' : (2 : ℝ) • a = 0 := by
      rw [show (2 : ℝ) • a = (v + a) - (v - a) by module, h, sub_self]
    exact ha ((smul_eq_zero.1 h').resolve_left two_ne_zero)
  have htop (h : S₊.projectiveEDist (blochHermitian (v + a)) (blochHermitian (v - a)) = ⊤) :
      ‖a‖ ≤ τ ∧ (v ≠ 0 → a ≠ 0 → ‖a‖ < τ) := by
    have hτ : τ = 1 := by simp [τ, h, ProperCone.projectiveContractionFactor]
    rw [hτ]
    exact ⟨ha1, fun hv _ ↦ hstrict hv⟩
  rcases h₁.eq_or_lt with hb₁ | hb₁
  · exact htop (projectiveEDist_blochHermitian_eq_top hb₁ h₂ hne)
  rcases h₂.eq_or_lt with hb₂ | hb₂
  · refine htop ?_
    rw [ProperCone.projectiveEDist_comm]
    exact projectiveEDist_blochHermitian_eq_top hb₂ h₁ hne.symm
  have hinner : ⟪v + a, v - a⟫ = ‖v‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm a v]
    ring
  set k := ‖a‖
  set w := ‖v‖ ^ 2 with hw
  set d := ⟪v, a⟫
  set S := √((1 - ⟪v + a, v - a⟫) ^ 2 - (1 - ‖v + a‖ ^ 2) * (1 - ‖v - a‖ ^ 2)) with hS
  have hdisc : (1 - ⟪v + a, v - a⟫) ^ 2 - (1 - ‖v + a‖ ^ 2) * (1 - ‖v - a‖ ^ 2) =
      4 * k ^ 2 * (1 - w) + 4 * d ^ 2 := by
    rw [hinner, hn₁, hn₂]
    ring
  have hw1 : k ^ 2 ≤ 1 - w := by linarith
  have hS2 : S ^ 2 = 4 * k ^ 2 * (1 - w) + 4 * d ^ 2 := by
    rw [hS, Real.sq_sqrt (by rw [hdisc]; nlinarith [sq_nonneg k, sq_nonneg d]), hdisc]
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have hp : 0 < 1 - ⟪v + a, v - a⟫ := by
    have := real_inner_le_norm (v + a) (v - a)
    nlinarith [norm_nonneg (v + a), norm_nonneg (v - a)]
  have hSp : S < 1 - ⟪v + a, v - a⟫ := by
    refine lt_of_pow_lt_pow_left₀ 2 hp.le ?_
    have := mul_pos (by nlinarith [norm_nonneg (v + a)] : 0 < 1 - ‖v + a‖ ^ 2)
      (by nlinarith [norm_nonneg (v - a)] : 0 < 1 - ‖v - a‖ ^ 2)
    rw [hS2, ← hdisc]
    linarith
  have hk1 : k < 1 := by
    have : 2 * k = ‖(v + a) - (v - a)‖ := by
      rw [show (v + a) - (v - a) = (2 : ℝ) • a by module, norm_smul]
      norm_num [k]
    linarith [norm_sub_le (v + a) (v - a)]
  set p := 1 - ⟪v + a, v - a⟫ with hpdef
  have hpval : p = 1 - w + k ^ 2 := by rw [hpdef, hinner]; ring
  have hR1 : 1 ≤ (p + S) / (p - S) := (one_le_div (by linarith)).2 (by linarith)
  have hτ : τ = Real.tanh (Real.log ((p + S) / (p - S)) / 4) := by
    simp only [τ, projectiveEDist_blochHermitian hb₁ hb₂, ProperCone.projectiveContractionFactor,
      ENNReal.ofReal_ne_top, ite_false, ← hS, ← hpdef]
    rw [ENNReal.toReal_ofReal (Real.log_nonneg hR1), ENNReal.toReal_ofReal]
    simpa using Real.birkhoff_tanh_quarter_mono (Real.log_nonneg hR1)
  have hkey : ((1 + k ^ 2) * S) ^ 2 - (2 * k * p) ^ 2 =
      4 * k ^ 2 * (w * (1 - w - k ^ 4)) + 4 * d ^ 2 * (1 + k ^ 2) ^ 2 := by
    rw [mul_pow, hS2, hpval]
    ring
  have hk4 : k ^ 4 ≤ k ^ 2 := pow_le_pow_of_le_one ha₀ hk1.le (by norm_num)
  have hiff : ((1 + k) / (1 - k)) ^ 2 - (p + S) / (p - S) =
      2 * (2 * k * p - (1 + k ^ 2) * S) / ((1 - k) ^ 2 * (p - S)) := by
    have : 1 - k ≠ 0 := by linarith
    have : p - S ≠ 0 := by linarith
    field_simp
    ring
  have hden : 0 < (1 - k) ^ 2 * (p - S) :=
    mul_pos (pow_pos (by linarith) 2) (by linarith)
  rw [hτ]
  refine ⟨(tanh_quarter_log ha₀ hk1).1 (sub_nonpos.1 ?_), fun hv _ ↦
    (tanh_quarter_log ha₀ hk1).2 (sub_neg.1 ?_)⟩
  · rw [hiff]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hden.le
    have : 2 * k * p ≤ (1 + k ^ 2) * S := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have : 0 ≤ 4 * k ^ 2 * (w * (1 - w - k ^ 4)) + 4 * d ^ 2 * (1 + k ^ 2) ^ 2 := by
        have : 0 ≤ 1 - w - k ^ 4 := by linarith
        positivity
      linarith
    linarith
  · rw [hiff]
    refine div_neg_of_neg_of_pos ?_ hden
    have hk₀ : 0 < k := norm_pos_iff.2 ha
    have : 2 * k * p < (1 + k ^ 2) * S := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      have : 0 < 4 * k ^ 2 * (w * (1 - w - k ^ 4)) + 4 * d ^ 2 * (1 + k ^ 2) ^ 2 := by
        have h₁ : k ^ 4 < k ^ 2 := pow_lt_pow_right_of_lt_one₀ hk₀ hk1 (by norm_num)
        have h₂ : 0 < 1 - w - k ^ 4 := by linarith
        have h₃ : 0 < w := by positivity
        positivity
      linarith
    linarith

private theorem exists_smul_blochHermitian {A : HermitianMatrix (Fin 2)} (hA : A ∈ S₊)
    (hA₀ : A ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∃ r : E₃, ‖r‖ ≤ 1 ∧ A = c • blochHermitian r := by
  obtain ⟨x, rfl⟩ : ∃ x, A = pauliHermitian x := by
    refine ⟨pauliMinkowskiCoordinate ⟨HermitianMatrix.toMatrix _ A,
      HermitianMatrix.toMatrix_isHermitian _ A⟩, HermitianMatrix.toMatrix_injective ?_⟩
    rw [pauliHermitian, HermitianMatrix.toMatrix_ofMatrix,
      pauliMatrixOfMinkowski_pauliMinkowskiCoordinate]
  have hx := pauliHermitian_mem_iff.1 hA
  have hx₀ : 0 < x 0 := by
    refine hx.1.lt_of_ne' fun h ↦ hA₀ ?_
    have hq := hx.2
    rw [minkowskiQuadratic, h] at hq
    have h₁ : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h₂ : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h₃ : x 3 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    apply HermitianMatrix.toMatrix_injective
    simp [pauliHermitian, pauliMatrixOfMinkowski, Fin.sum_univ_four, h, h₁, h₂, h₃]
  let r : E₃ := !₂[x 1 / x 0, x 2 / x 0, x 3 / x 0]
  have hxr : pauliHermitian x = (2 * x 0) • blochHermitian r := by
    have h := pauliHermitian_sub_smul (x := x) (y := blochCoordinates r) (2 * x 0)
    have hz : x - (2 * x 0) • blochCoordinates r = 0 := by
      ext i
      fin_cases i <;> simp [blochCoordinates, r] <;> field_simp <;> ring
    rw [hz] at h
    have h0 : pauliHermitian 0 = 0 := by
      apply HermitianMatrix.toMatrix_injective
      simp [pauliHermitian, pauliMatrixOfMinkowski]
    rw [h0] at h
    exact sub_eq_zero.1 h
  refine ⟨2 * x 0, by linarith, r, blochHermitian_mem_iff.1 ?_, hxr⟩
  rw [hxr] at hA
  have := S₊.smul_mem hA (by positivity : 0 ≤ (2 * x 0)⁻¹)
  rwa [inv_smul_smul₀ (by positivity)] at this

private theorem projectiveContractionFactor_le_opNorm
    {T : HermitianMatrix (Fin 2) →ₗ[ℝ] HermitianMatrix (Fin 2)} (hT : ∀ A ∈ S₊, T A ∈ S₊)
    {Λ : E₃ →L[ℝ] E₃} {v : E₃} (hΛ : ∀ r, T (blochHermitian r) = blochHermitian (Λ r + v))
    (h : v = 0 ∨ Λ = 0) :
    (ProperCone.projectiveContractionFactor
      (S₊.projectiveDiameterNonzeroInputs S₊ T)).toReal ≤ ‖Λ‖ := by
  have hs := HermitianMatrix.psdCone_salient (n := Fin 2)
  rcases le_or_gt 1 ‖Λ‖ with h1 | h1
  · refine le_trans ?_ h1
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      ((ProperCone.projectiveContractionFactor_mono le_top).trans_eq
        (by simp [ProperCone.projectiveContractionFactor]))
  have hk := norm_nonneg Λ
  set b := (1 + ‖Λ‖) / (1 - ‖Λ‖) with hb
  have hb1 : 1 ≤ b := (one_le_div (by linarith)).2 (by linarith)
  have hzero {r : E₃} (hr : ‖r‖ ≤ 1) : S₊.projectiveEDist (blochHermitian (Λ r))
      (blochHermitian 0) ≤ ENNReal.ofReal (Real.log b) := by
    have hle : ‖Λ r‖ ≤ ‖Λ‖ := Λ.unit_le_opNorm r hr
    have hn := norm_nonneg (Λ r)
    rw [projectiveEDist_blochHermitian_zero (hle.trans_lt h1)]
    refine ENNReal.ofReal_le_ofReal (Real.log_le_log (div_pos (by linarith) (by linarith)) ?_)
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have hpair {r t : E₃} (hr : ‖r‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
      S₊.projectiveEDist (blochHermitian (Λ r + v)) (blochHermitian (Λ t + v)) ≤
        ENNReal.ofReal (Real.log b) + ENNReal.ofReal (Real.log b) := by
    have hmem {r : E₃} (hr : ‖r‖ ≤ 1) : blochHermitian (Λ r + v) ∈ S₊ := by
      rw [← hΛ]
      exact hT _ (blochHermitian_mem_iff.2 hr)
    rcases h with rfl | rfl
    · simp only [add_zero] at hmem ⊢
      refine (ProperCone.projectiveEDist_triangle hs (hmem hr)
        (blochHermitian_mem_iff.2 (by simp)) (hmem ht)).trans (add_le_add (hzero hr) ?_)
      rw [ProperCone.projectiveEDist_comm]
      exact hzero ht
    · have h0 := (ProperCone.projectiveEDist_eq_zero_iff_exists_pos_smul hs (hmem hr) (hmem hr)
        (blochHermitian_ne_zero _) (blochHermitian_ne_zero _)).2
        ⟨1, one_pos, (one_smul ℝ _).symm⟩
      simp only [zero_apply] at h0 ⊢
      rw [h0]
      exact bot_le
  have hdiam : S₊.projectiveDiameterNonzeroInputs S₊ T ≤ ENNReal.ofReal (2 * Real.log b) := by
    rw [two_mul, ENNReal.ofReal_add (Real.log_nonneg hb1) (Real.log_nonneg hb1)]
    refine iSup_le fun ⟨A, hA, hA₀⟩ ↦ iSup_le fun ⟨B, hB, hB₀⟩ ↦ ?_
    obtain ⟨c, hc, r, hr, rfl⟩ := exists_smul_blochHermitian hA hA₀
    obtain ⟨d, hd, t, ht, rfl⟩ := exists_smul_blochHermitian hB hB₀
    have hr' := hT _ (blochHermitian_mem_iff.2 hr)
    have ht' := hT _ (blochHermitian_mem_iff.2 ht)
    rw [hΛ] at hr' ht'
    change S₊.projectiveEDist (T _) (T _) ≤ _
    rw [map_smul, map_smul, hΛ, hΛ, ProperCone.projectiveEDist_pos_smul_pos_smul hs hr' ht'
      (blochHermitian_ne_zero _) (blochHermitian_ne_zero _) hc hd]
    exact hpair hr ht
  refine (ENNReal.toReal_mono (ProperCone.projectiveContractionFactor_ne_top _)
    (ProperCone.projectiveContractionFactor_mono hdiam)).trans (le_of_eq ?_)
  have hlog : 0 ≤ 2 * Real.log b := by linarith [Real.log_nonneg hb1]
  rw [ProperCone.projectiveContractionFactor, ite_eq_right ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hlog, ENNReal.toReal_ofReal (by
      simpa using Real.birkhoff_tanh_quarter_mono hlog),
    show 2 * Real.log b / 4 = 1 / 2 * Real.log b by ring,
    ← Real.artanh_eq_half_log ⟨by linarith, h1.le⟩, Real.tanh_artanh ⟨by linarith, h1⟩]

/-- **Trace-norm contraction versus projective diameter for qubits** (arXiv:1102.5170,
Proposition 22). Let \(T\) be a positive linear map of Hermitian qubit matrices acting on Bloch
vectors as \(\vec r\mapsto\Lambda\vec r+\vec v\). Then
\(\lVert\Lambda\rVert\le\tanh(\Delta(T)/4)\), and equality holds exactly when \(T\) is unital
or constant. By `traceDistance_blochHermitian` the operator norm \(\lVert\Lambda\rVert\) is the
trace-norm contraction coefficient of \(T\). -/
theorem opNorm_le_projectiveContractionFactor_and_eq_iff
    {T : HermitianMatrix (Fin 2) →ₗ[ℝ] HermitianMatrix (Fin 2)} (hT : ∀ A ∈ S₊, T A ∈ S₊)
    {Λ : E₃ →L[ℝ] E₃} {v : E₃} (hΛ : ∀ r, T (blochHermitian r) = blochHermitian (Λ r + v)) :
    let τ := (ProperCone.projectiveContractionFactor
      (S₊.projectiveDiameterNonzeroInputs S₊ T)).toReal
    ‖Λ‖ ≤ τ ∧ (‖Λ‖ = τ ↔ v = 0 ∨ Λ = 0) := by
  intro τ
  have hball {r : E₃} (hr : ‖r‖ ≤ 1) : ‖Λ r + v‖ ≤ 1 := by
    rw [← blochHermitian_mem_iff, ← hΛ]
    exact hT _ (blochHermitian_mem_iff.2 hr)
  obtain ⟨u, hu, hmax⟩ := (isCompact_closedBall (0 : E₃) 1).exists_isMaxOn
    ⟨0, by simp⟩ (Λ.continuous.norm.continuousOn)
  rw [mem_closedBall_zero_iff] at hu
  have hnorm : ‖Λ u‖ = ‖Λ‖ := by
    refine le_antisymm (Λ.unit_le_opNorm u hu) (Λ.opNorm_le_of_unit_norm (norm_nonneg _)
      fun r hr ↦ hmax (by simp [hr]))
  have h₁ : ‖v + Λ u‖ ≤ 1 := by rw [add_comm]; exact hball hu
  have h₂ : ‖v - Λ u‖ ≤ 1 := by
    have := hball (r := -u) (by rwa [norm_neg])
    rwa [map_neg, neg_add_eq_sub] at this
  have hpair := norm_le_projectiveContractionFactor h₁ h₂
  have hτ : (ProperCone.projectiveContractionFactor (S₊.projectiveEDist
      (blochHermitian (v + Λ u)) (blochHermitian (v - Λ u)))).toReal ≤ τ := by
    refine ENNReal.toReal_mono (ProperCone.projectiveContractionFactor_ne_top _)
      (ProperCone.projectiveContractionFactor_mono ?_)
    have h := ProperCone.projectiveEDist_map_le_diameter_nonzero_inputs (C := S₊) (K := S₊)
      (T := T) (blochHermitian_mem_iff.2 hu) (blochHermitian_ne_zero u)
      (blochHermitian_mem_iff.2 ((norm_neg u).trans_le hu)) (blochHermitian_ne_zero (-u))
    rwa [hΛ, hΛ, map_neg, neg_add_eq_sub, add_comm (Λ u)] at h
  rw [hnorm] at hpair
  refine ⟨hpair.1.trans hτ, fun h ↦ ?_, fun h ↦ (hpair.1.trans hτ).antisymm ?_⟩
  · by_contra! hne
    have hu₀ : Λ u ≠ 0 := fun h0 ↦ hne.2 (norm_eq_zero.1 (by rw [← hnorm, h0, norm_zero]))
    exact ((hpair.2 hne.1 hu₀).trans_le hτ).ne h
  · exact projectiveContractionFactor_le_opNorm hT hΛ h

end Wolf
