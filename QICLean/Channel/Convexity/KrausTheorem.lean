/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.DuhamelExponential
public import QICLean.Channel.Convexity.OperatorConvexJensen
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Convex.Continuous
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Kraus's theorem on divided differences of operator-convex functions

Let `f` be operator convex on an open interval `I` containing `0`, with `f 0 = 0` and `f`
differentiable at `0`. Then the divided difference `x ↦ dividedDiff f x 0`, which is `f x / x` for
`x ≠ 0`, is operator monotone on `I`.

## Proof

The argument is not the one of the references, which differentiate `f(A + t H)` twice at `t = 0`.

Let `A ≤ B` be invertible with `B⁻¹ ≤ A⁻¹`, and write `P, M` for the functions `x ^ (-1/2)` on
`x > 0` and `(-x) ^ (-1/2)` on `x < 0` of `A`, and `P', M'` for those of `B`. Then
`(P² + M'²) - (M² + P'²) = A⁻¹ - B⁻¹ ≥ 0` and `P A P + M' B M' = M A M + P' B P'`. Since `A ≤ B`,
the ranges of `P` and `M'` are complementary, so Jensen's inequality for the compression by `M` and
`P'` gives `P f(A) P + M' f(B) M' ≤ M f(A) M + P' f(B) P'`, which is `f(A) A⁻¹ ≤ f(B) B⁻¹`.

For `A ≤ B` with `A` invertible, the matrices `A + t (B - A)` are invertible for all but finitely
many `t ∈ [0, 1]`. Between two consecutive exceptions the inverse is decreasing in `t`, so the first
step applies, and continuity in `t` passes over the exceptions. A shift `A + η`, `B + η` with
`η → 0` removes the assumption on `A`.

## Main results

* `Matrix.IsOperatorConvexOn.convexOn`: an operator-convex function is convex.
* `Matrix.IsOperatorConvexOn.isOperatorMonotoneOn_dividedDiff`: Kraus's theorem.

## References

* F. Kraus, *Über konvexe Matrixfunktionen*, Math. Z. 41 (1936), 18–42.
* R. Bhatia, *Matrix Analysis*, Springer (1997), Chapter V.
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem cfc_mul_cfc (A : Matrix n n ℂ) (f g h : ℝ → ℝ)
    (hfg : ∀ x ∈ spectrum ℝ A, f x * g x = h x) : cfc f A * cfc g A = cfc h A := by
  rw [← cfc_mul f g A (A.finite_real_spectrum.continuousOn f)
    (A.finite_real_spectrum.continuousOn g)]
  exact cfc_congr hfg

/-- For an invertible Hermitian `A`, the functions `P`, `M`, `E`, `F` of `A` given by
`x ^ (-1/2)` and `1` on `x > 0`, and by `(-x) ^ (-1/2)` and `1` on `x < 0`. -/
private theorem exists_signed_sqrt {A : Matrix n n ℂ} (hA : A.IsHermitian) (hA0 : IsUnit A) :
    ∃ P M E F : Matrix n n ℂ, P.IsHermitian ∧ M.IsHermitian ∧ E * P = P ∧ F * M = M ∧
      E + F = 1 ∧ P * A * P = E ∧ M * A * M = -F ∧ P * P - M * M = A⁻¹ ∧
      (P * P + M * M).PosDef ∧ A * P = P * A ∧ A * M = M * A ∧
      ∀ f : ℝ → ℝ, P * cfc f A * P - M * cfc f A * M = cfc (fun x ↦ f x / x) A := by
  have h0 (x : ℝ) (hx : x ∈ spectrum ℝ A) : x ≠ 0 := by
    rintro rfl
    exact (spectrum.zero_notMem_iff ℝ).mpr hA0 hx
  let p : ℝ → ℝ := fun x ↦ if 0 < x then (√x)⁻¹ else 0
  let m : ℝ → ℝ := fun x ↦ if x < 0 then (√(-x))⁻¹ else 0
  let e : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
  let e' : ℝ → ℝ := fun x ↦ if x < 0 then 1 else 0
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have hid : cfc (fun x : ℝ ↦ x) A = A := cfc_id' ℝ A hA
  have hpm (x : ℝ) (hx : x ∈ spectrum ℝ A) :
      (0 < x ∧ p x * p x = x⁻¹ ∧ m x = 0 ∧ e x = 1 ∧ e' x = 0) ∨
      (x < 0 ∧ m x * m x = -x⁻¹ ∧ p x = 0 ∧ e x = 0 ∧ e' x = 1) := by
    rcases (h0 x hx).lt_or_gt with h | h
    · right
      simp only [p, m, e, e', h, h.not_gt, ite_true, ite_false, true_and, and_true]
      rw [← mul_inv, Real.mul_self_sqrt (neg_nonneg.mpr h.le), inv_neg]
    · left
      simp only [p, m, e, e', h, h.not_gt, ite_true, ite_false, true_and, and_true]
      rw [← mul_inv, Real.mul_self_sqrt h.le]
  have hsand (q f h : ℝ → ℝ) (hq : ∀ x ∈ spectrum ℝ A, q x * f x * q x = h x) :
      cfc q A * cfc f A * cfc q A = cfc h A := by
    rw [cfc_mul_cfc A q f (fun x ↦ q x * f x) fun _ _ ↦ rfl]
    exact cfc_mul_cfc A _ _ _ hq
  have hcomm (q : ℝ → ℝ) : A * cfc q A = cfc q A * A := by
    have h := (cfc_commute_cfc (fun x : ℝ ↦ x) q A).eq
    rwa [hid] at h
  refine ⟨cfc p A, cfc m A, cfc e A, cfc e' A, cfc_predicate _ _, cfc_predicate _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcomm p, hcomm m, fun f ↦ ?_⟩
  · refine cfc_mul_cfc A _ _ _ fun x hx ↦ ?_
    rcases hpm x hx with h | h <;> simp [h]
  · refine cfc_mul_cfc A _ _ _ fun x hx ↦ ?_
    rcases hpm x hx with h | h <;> simp [h]
  · rw [← cfc_add A _ _ (hc _) (hc _), ← cfc_one ℝ A hA]
    refine cfc_congr fun x hx ↦ ?_
    rcases hpm x hx with h | h <;> simp [h]
  · conv_lhs => enter [1, 2]; rw [← hid]
    refine hsand _ _ _ fun x hx ↦ ?_
    rcases hpm x hx with h | h
    · rw [mul_right_comm, h.2.1, h.2.2.2.1, inv_mul_cancel₀ (h0 x hx)]
    · simp [h]
  · conv_lhs => enter [1, 2]; rw [← hid]
    rw [← cfc_neg]
    refine hsand _ _ _ fun x hx ↦ ?_
    rcases hpm x hx with h | h
    · simp [h]
    · rw [mul_right_comm, h.2.1, h.2.2.2.2, neg_mul, inv_mul_cancel₀ (h0 x hx)]
  · rw [cfc_mul_cfc A p p _ fun _ _ ↦ rfl, cfc_mul_cfc A m m _ fun _ _ ↦ rfl,
      ← cfc_sub _ _ A (hc _) (hc _)]
    symm
    refine Matrix.inv_eq_right_inv ?_
    conv_lhs => enter [1]; rw [← hid]
    rw [← cfc_one ℝ A hA]
    refine cfc_mul_cfc A _ _ _ fun x hx ↦ ?_
    rcases hpm x hx with h | h <;> simp [h, h0 x hx]
  · rw [cfc_mul_cfc A p p _ fun _ _ ↦ rfl, cfc_mul_cfc A m m _ fun _ _ ↦ rfl,
      ← cfc_add A _ _ (hc _) (hc _), ← isStrictlyPositive_iff_posDef,
      cfc_isStrictlyPositive_iff _ A (hc _)]
    intro x hx
    rcases hpm x hx with h | h
    · simp [h]
    · simp [h]
  · rw [hsand p f (fun x ↦ p x * f x * p x) fun _ _ ↦ rfl,
      hsand m f (fun x ↦ m x * f x * m x) fun _ _ ↦ rfl, ← cfc_sub _ _ A (hc _) (hc _)]
    refine cfc_congr fun x hx ↦ ?_
    rw [mul_right_comm, mul_right_comm (m x)]
    rcases hpm x hx with h | h
    · rw [h.2.1, h.2.2.1]; ring
    · rw [h.2.1, h.2.2.1]; ring

/-- If `A ≤ B` and the segment from `A` to `B` consists of invertible matrices, then
`B⁻¹ ≤ A⁻¹`. -/
private theorem inv_le_inv_of_isUnit_path {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hAB : A ≤ B) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A + t • (B - A))) : B⁻¹ ≤ A⁻¹ := by
  obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hAB)
  rw [star_eq_conjTranspose] at hQ
  have hA0 : IsUnit A := by simpa using h 0 ⟨le_rfl, zero_le_one⟩
  let M := Q * A⁻¹ * Qᴴ
  have hM : M.IsHermitian := isHermitian_mul_mul_conjTranspose Q hA.inv
  have hunit (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsUnit (1 + t • M) := by
    have h1 := h t ht
    rw [hQ, Matrix.isUnit_iff_isUnit_det] at h1
    have h2 : A + t • (Qᴴ * Q) = A * (1 + (A⁻¹ * Qᴴ) * (t • Q)) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA0), Matrix.one_mul,
        Matrix.mul_smul]
    rw [h2, det_mul, det_one_add_mul_comm] at h1
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [M, Matrix.smul_mul, Matrix.mul_assoc] using isUnit_of_mul_isUnit_right h1
  have hpos : (1 + M).PosDef := by
    rw [← isStrictlyPositive_iff_posDef]
    have hH : IsSelfAdjoint (1 + M) := (isHermitian_one.add hM)
    refine CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mpr ⟨hH, ?_⟩
    intro x hx
    by_contra hx0
    have hx1 : 0 < 1 - x := by linarith [not_lt.mp hx0]
    refine hx ?_
    have h1 := (hunit (1 - x)⁻¹
      ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [not_lt.mp hx0])⟩).smul
      (Units.mk0 (x - 1) (by linarith))
    change IsUnit (algebraMap ℝ (Matrix n n ℂ) x - (1 + M))
    convert h1 using 1
    rw [Units.smul_mk0, smul_add, smul_smul, Algebra.algebraMap_eq_smul_one,
      show (x - 1) * (1 - x)⁻¹ = -1 by rw [← neg_sub 1 x, neg_mul, mul_inv_cancel₀ hx1.ne']]
    module
  have hB : B = A + Qᴴ * 1 * Q := by rw [Matrix.mul_one, ← hQ, add_sub_cancel]
  rw [Matrix.le_iff, hB, Matrix.add_mul_mul_inv_eq_sub A Qᴴ 1 Q hA0 isUnit_one
    (by simpa [M] using hpos.isUnit), sub_sub_cancel]
  have := hpos.inv.posSemidef.conjTranspose_mul_mul_same (Q * A⁻¹)
  simpa [M, hA.inv.eq, Matrix.mul_assoc] using this

/-- Kraus's inequality `f(A) A⁻¹ ≤ f(B) B⁻¹` for invertible `A ≤ B` with `B⁻¹ ≤ A⁻¹`. -/
private theorem IsOperatorConvexOn.cfc_div_le_cfc_div_of_inv_le {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) (h0 : (0 : ℝ) ∈ I) (hf0 : f 0 ≤ 0) {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I)
    (hA0 : IsUnit A) (hB0 : IsUnit B) (hAB : A ≤ B) (hinv : B⁻¹ ≤ A⁻¹) :
    cfc (fun x ↦ f x / x) A ≤ cfc (fun x ↦ f x / x) B := by
  obtain ⟨P, M, E, F, hP, hM, hEP, hFM, hEF, hPAP, hMAM, hPM, hPMp, hAP, hAM, hcA⟩ :=
    exists_signed_sqrt hA hA0
  obtain ⟨P', M', E', F', hP', hM', -, hFM', hEF', hPBP, hMBM, hPM', hPMp', -, hBM, hcB⟩ :=
    exists_signed_sqrt hB hB0
  -- `S = P² + M'²` dominates `M² + P'²`
  set S := P * P + M' * M' with hS
  have hle : M * M + P' * P' ≤ S := by
    have h : S - (M * M + P' * P') = A⁻¹ - B⁻¹ := by rw [← hPM, ← hPM', hS]; abel
    rw [← sub_nonneg, h]
    exact sub_nonneg.mpr hinv
  have hSpos : S.PosDef := by
    have h : (S + (M * M + P' * P')).PosDef := by
      convert hPMp.add hPMp' using 1
      rw [hS]; abel
    have h2 : (S + S).PosDef := by
      convert h.add_posSemidef (Matrix.le_iff.mp hle) using 1
      abel
    have h3 := h2.smul (by norm_num : (0 : ℝ) < 1 / 2)
    convert h3 using 1
    module
  obtain ⟨C, hC, hSC⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hSpos.isStrictlyPositive
  rw [star_eq_conjTranspose] at hSC
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hC
  set R := C⁻¹
  have hCR : C * R = 1 := Matrix.mul_nonsing_inv C hCdet
  have hRC : R * C = 1 := Matrix.nonsing_inv_mul C hCdet
  have hRSR : Rᴴ * S * R = 1 := by
    rw [hSC, ← Matrix.mul_assoc, ← conjTranspose_mul, hCR, conjTranspose_one, Matrix.one_mul, hCR]
  have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hSpos.isUnit
  have hRR : R * Rᴴ = S⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [hSC, Matrix.mul_assoc, ← Matrix.mul_assoc C, hCR, Matrix.one_mul, ← conjTranspose_mul,
      hRC, conjTranspose_one]
  -- the ranges of `P` and `M'` are complementary
  have hz : M' * S⁻¹ * P = 0 := by
    let Z₁ := E - P * S⁻¹ * P
    let Z₂ := M' * S⁻¹ * P
    have hr : P * Z₁ = M' * Z₂ := by
      have h1 : S * (S⁻¹ * P) = P := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hSdet, Matrix.one_mul]
      have hPE : P * E = P := by
        have := congrArg conjTranspose hEP
        have hE : E.IsHermitian := by
          rw [← hPAP]
          have := isHermitian_mul_mul_conjTranspose P hA
          rwa [hP.eq] at this
        rwa [conjTranspose_mul, hP.eq, hE.eq] at this
      rw [hS, Matrix.add_mul] at h1
      simp only [Z₁, Z₂, Matrix.mul_sub, hPE, Matrix.mul_assoc] at h1 ⊢
      nth_rewrite 1 [← h1]
      abel
    have h1 : (P * Z₁)ᴴ * A * (P * Z₁) = Z₁ᴴ * Z₁ := by
      have hEZ : E * Z₁ = Z₁ := by
        have hEE : E * E = E := by
          nth_rewrite 2 [← hPAP]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEP, hPAP]
        simp only [Z₁, Matrix.mul_sub, ← Matrix.mul_assoc, hEP, hEE]
      rw [conjTranspose_mul, hP.eq, show Z₁ᴴ * P * A * (P * Z₁) = Z₁ᴴ * ((P * A * P) * Z₁) by
        simp only [Matrix.mul_assoc], hPAP, hEZ]
    have h2 : (P * Z₁)ᴴ * B * (P * Z₁) = -(Z₂ᴴ * Z₂) := by
      have hFZ : F' * Z₂ = Z₂ := by simp only [Z₂, ← Matrix.mul_assoc, hFM']
      rw [hr, conjTranspose_mul, hM'.eq, show Z₂ᴴ * M' * B * (M' * Z₂) =
        Z₂ᴴ * ((M' * B * M') * Z₂) by simp only [Matrix.mul_assoc], hMBM, Matrix.neg_mul, hFZ,
        Matrix.mul_neg]
    have h3 : Z₁ᴴ * Z₁ ≤ -(Z₂ᴴ * Z₂) := by
      rw [← h1, ← h2, Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
      exact (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same _
    have h4 := (posSemidef_conjTranspose_mul_self Z₁).nonneg
    have h5 := (posSemidef_conjTranspose_mul_self Z₂).nonneg
    have h7 : Z₂ᴴ * Z₂ = 0 := le_antisymm (neg_nonneg.mp (h4.trans h3)) h5
    exact conjTranspose_mul_self_eq_zero.mp h7
  have hz' : P * S⁻¹ * M' = 0 := by
    have := congrArg conjTranspose hz
    rwa [conjTranspose_mul, conjTranspose_mul, hP.eq, hM'.eq, hSpos.isHermitian.inv.eq,
      conjTranspose_zero, ← Matrix.mul_assoc] at this
  have hPP : P * S⁻¹ * P * P = P := by
    have h : P * S⁻¹ * S = P := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul S hSdet, Matrix.mul_one]
    rwa [hS, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hz', Matrix.zero_mul,
      add_zero] at h
  have hMM : M' * S⁻¹ * M' * M' = M' := by
    have h : M' * S⁻¹ * S = M' := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul S hSdet, Matrix.mul_one]
    rwa [hS, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.zero_mul,
      zero_add] at h
  -- the compression `Z` is an orthogonal sum of parts of `A` and `B`
  let Z := (P * R)ᴴ * A * (P * R) + (M' * R)ᴴ * B * (M' * R)
  have hZ : Z.IsHermitian :=
    (isHermitian_conjTranspose_mul_mul _ hA).add (isHermitian_conjTranspose_mul_mul _ hB)
  have hZA : A * (P * R) = P * R * Z := by
    simp only [Z, conjTranspose_mul, hP.eq, hM'.eq]
    calc A * (P * R) = (P * S⁻¹ * P * P) * A * R + (P * S⁻¹ * M') * B * M' * R := by
          rw [hPP, hz', ← hAP]; simp [Matrix.mul_assoc]
      _ = _ := by
          rw [← hRR, Matrix.mul_assoc _ P A, ← hAP]
          simp only [Matrix.mul_add, Matrix.mul_assoc]
  have hZB : B * (M' * R) = M' * R * Z := by
    simp only [Z, conjTranspose_mul, hP.eq, hM'.eq]
    calc B * (M' * R) = (M' * S⁻¹ * P) * A * P * R + (M' * S⁻¹ * M' * M') * B * R := by
          rw [hMM, hz, ← hBM]; simp [Matrix.mul_assoc]
      _ = _ := by
          rw [← hRR, Matrix.mul_assoc _ M' B, ← hBM]
          simp only [Matrix.mul_add, Matrix.mul_assoc]
  have hfZ : cfc f Z = (P * R)ᴴ * cfc f A * (P * R) + (M' * R)ᴴ * cfc f B * (M' * R) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ (cfc f B),
      ConditionalMovement.QuantumSSA.cfc_intertwine hA hZ _ hZA,
      ConditionalMovement.QuantumSSA.cfc_intertwine hB hZ _ hZB, ← Matrix.mul_assoc _ (P * R),
      ← Matrix.mul_assoc _ (M' * R), ← Matrix.add_mul]
    have h : (P * R)ᴴ * (P * R) + (M' * R)ᴴ * (M' * R) = 1 := by
      rw [← hRSR, hS]
      simp only [conjTranspose_mul, hP.eq, hM'.eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [h, Matrix.one_mul]
  have hZ' : Z = (M * R)ᴴ * A * (M * R) + (P' * R)ᴴ * B * (P' * R) := by
    have h : P * A * P + M' * B * M' = M * A * M + P' * B * P' := by
      rw [hPAP, hMBM, hMAM, hPBP, eq_sub_of_add_eq hEF, eq_sub_of_add_eq hEF']
      abel
    have h' := congrArg (fun X ↦ Rᴴ * X * R) h
    simpa only [Z, conjTranspose_mul, hP.eq, hM.eq, hP'.eq, hM'.eq, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc] using h'
  let T (K : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    LinearMap.mulLeftRight ℂ (Kᴴ, K)
  have hT (K X : Matrix n n ℂ) : T K X = Kᴴ * X * K := rfl
  have hjensen : cfc f Z ≤
      (M * R)ᴴ * cfc f A * (M * R) + (P' * R)ᴴ * cfc f B * (P' * R) := by
    have h := hf.jensen_sum_subunital h0 hf0 (ι := Fin 2) (T := ![T (M * R), T (P' * R)])
      (A := ![A, B]) (fun i ↦ ?_) ?_ (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [hZ']
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hT] using h
    · fin_cases i <;> exact fun X hX ↦ hX.conjTranspose_mul_mul_same _
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hT, Matrix.mul_one]
      have h := (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same R
      rw [Matrix.mul_sub, Matrix.sub_mul, hRSR] at h
      rw [Matrix.le_iff]
      simpa only [conjTranspose_mul, hM.eq, hP'.eq, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc] using h
    · fin_cases i
      exacts [hA, hB]
    · fin_cases i
      exacts [hspA, hspB]
  rw [hfZ, Matrix.le_iff] at hjensen
  have h := hjensen.conjTranspose_mul_mul_same C
  have hKC (K X : Matrix n n ℂ) (hK : K.IsHermitian) :
      Cᴴ * ((K * R)ᴴ * X * (K * R)) * C = K * X * K := by
    have h1 : K * R * C = K := by rw [Matrix.mul_assoc, hRC, Matrix.mul_one]
    calc _ = (K * R * C)ᴴ * X * (K * R * C) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [h1, hK.eq]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul, hKC _ _ hM, hKC _ _ hP', hKC _ _ hP, hKC _ _ hM'] at h
  rw [← hcA, ← hcB, Matrix.le_iff]
  convert h using 1
  abel


/-- A continuous function on `[a, b]` that is increasing between any two points with no element of a
finite set between them satisfies `φ a ≤ φ b`. -/
private theorem le_of_le_off_finset {E : Type*} [TopologicalSpace E] [Preorder E]
    [OrderClosedTopology E] {φ : ℝ → E} (R : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → ContinuousOn φ (Set.Icc a b) →
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t → (∀ r ∈ R, r ∉ Set.Icc s t) → φ s ≤ φ t) →
      φ a ≤ φ b := by
  induction R using Finset.induction_on with
  | empty => exact fun hab _ h ↦ h _ ⟨le_rfl, hab⟩ _ ⟨hab, le_rfl⟩ hab (by simp)
  | insert r R _ ih =>
    intro a b hab hc h
    have key {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t)
        (hr : r ∉ Set.Icc s t) : φ s ≤ φ t := by
      have hsub : Set.Icc s t ⊆ Set.Icc a b := Set.Icc_subset_Icc hs.1 ht.2
      refine ih hst (hc.mono hsub) fun u hu v hv huv hR ↦ h u (hsub hu) v (hsub hv) huv ?_
      simp only [Finset.mem_insert, forall_eq_or_imp]
      exact ⟨fun hru ↦ hr ⟨hu.1.trans hru.1, hru.2.trans hv.2⟩, hR⟩
    have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    by_cases hr : r ∈ Set.Icc a b
    · trans φ r
      · rcases hr.1.eq_or_lt with rfl | har
        · exact le_rfl
        have : (𝓝[Set.Ico a r] r).NeBot := right_nhdsWithin_Ico_neBot har
        refine ge_of_tendsto ((hc r hr).mono
          (show Set.Ico a r ⊆ Set.Icc a b from fun u hu ↦ ⟨hu.1, hu.2.le.trans hr.2⟩)) ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact key ha ⟨hu.1, hu.2.le.trans hr.2⟩ hu.1 fun h ↦ h.2.not_gt hu.2
      · rcases hr.2.eq_or_lt with rfl | hrb
        · exact le_rfl
        have : (𝓝[Set.Ioc r b] r).NeBot := left_nhdsWithin_Ioc_neBot hrb
        refine le_of_tendsto ((hc r hr).mono
          (show Set.Ioc r b ⊆ Set.Icc a b from fun u hu ↦ ⟨hr.1.trans hu.1.le, hu.2⟩)) ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact key ⟨hr.1.trans hu.1.le, hu.2⟩ hb hu.2 fun h ↦ h.1.not_gt hu.1
    · exact key ha hb hab hr

/-- `A + t K` is invertible for all but finitely many real `t` if `A` is invertible. -/
private theorem finite_not_isUnit_path {A K : Matrix n n ℂ} (hA : IsUnit A) :
    {t : ℝ | ¬IsUnit (A + t • K)}.Finite := by
  refine ((Matrix.finite_real_spectrum (A := A⁻¹ * K)).image fun x ↦ -x⁻¹).subset fun t ht ↦ ?_
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp [hA] at ht
  refine ⟨-t⁻¹, fun h ↦ ht ?_, by simp⟩
  have h1 := hA.mul (h.smul (Units.mk0 (-t) (neg_ne_zero.mpr ht0)))
  convert h1 using 1
  rw [Units.smul_mk0, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, neg_mul_neg,
    mul_inv_cancel₀ ht0, one_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mul]
  module

/-- An operator-convex function on a convex set is convex: apply the definition to `1 × 1`
matrices. -/
theorem IsOperatorConvexOn.convexOn {I : Set ℝ} {f : ℝ → ℝ} (hf : IsOperatorConvexOn I f)
    (hI : Convex ℝ I) : ConvexOn ℝ I f := by
  refine ⟨hI, fun x hx y hy s t hs ht hst ↦ ?_⟩
  have hsp {z : ℝ} (hz : z ∈ I) :
      spectrum ℝ (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) z) ⊆ I := by
    rw [spectrum.scalar_eq]
    exact Set.singleton_subset_iff.mpr hz
  have h := hf 1 (algebraMap ℝ _ x) (algebraMap ℝ _ y) (IsSelfAdjoint.algebraMap _ (.all x))
    (IsSelfAdjoint.algebraMap _ (.all y)) (hsp hx) (hsp hy) s ⟨hs, by linarith⟩
  rw [show 1 - s = t by linarith] at h
  simp only [Algebra.smul_def, ← map_mul, ← map_add, cfc_algebraMap] at h
  exact (algebraMap_le_algebraMap (β := Matrix (Fin 1) (Fin 1) ℂ)).mp h

/-- Kraus's theorem for `A ≤ B` with `A` invertible. -/
private theorem cfc_dividedDiff_le_of_isUnit {I : Set ℝ} {f : ℝ → ℝ} (hf : IsOperatorConvexOn I f)
    (hfc : ContinuousOn f I) (h0 : (0 : ℝ) ∈ I) (hI : I ∈ 𝓝 0) (hf0 : f 0 = 0)
    (hfd : DifferentiableAt ℝ f 0) {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hA0 : IsUnit A) (hAB : A ≤ B) {c d : ℝ} (hcd : Set.Icc c d ⊆ I)
    (hc : algebraMap ℝ (Matrix n n ℂ) c ≤ A) (hd : B ≤ algebraMap ℝ (Matrix n n ℂ) d) :
    cfc (fun x ↦ dividedDiff f x 0) A ≤ cfc (fun x ↦ dividedDiff f x 0) B := by
  have hK : 0 ≤ B - A := sub_nonneg.mpr hAB
  let X : ℝ → Matrix n n ℂ := fun t ↦ A + t • (B - A)
  have hKh : (B - A).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hK).isHermitian
  have hX (t : ℝ) : (X t).IsHermitian := hA.add (hKh.smul (.all t))
  have hmono {s t : ℝ} (hst : s ≤ t) : X s ≤ X t :=
    add_le_add_right (smul_le_smul_of_nonneg_right hst hK) A
  have hX0 : X 0 = A := by simp [X]
  have hX1 : X 1 = B := by simp [X]
  have hsp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : spectrum ℝ (X t) ⊆ Set.Icc c d := fun x hx ↦
    ⟨(algebraMap_le_iff_le_spectrum (hX t).isSelfAdjoint).mp
      (hc.trans (hX0 ▸ hmono ht.1)) x hx,
    (le_algebraMap_iff_spectrum_le (hX t).isSelfAdjoint).mp
      ((hmono ht.2).trans (hX1.trans_le hd)) x hx⟩
  have hg : ContinuousOn (fun x ↦ dividedDiff f x 0) (Set.Icc c d) :=
    ((continuousOn_dslope hI).mpr ⟨hfc, hfd⟩).mono hcd
  have hdiv {t : ℝ} (ht : IsUnit (X t)) :
      cfc (fun x ↦ dividedDiff f x 0) (X t) = cfc (fun x ↦ f x / x) (X t) :=
    cfc_congr fun x hx ↦ by
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact (spectrum.zero_notMem_iff ℝ).mpr ht hx
      simp [dividedDiff_of_ne f hx0, hf0]
  have h := le_of_le_off_finset (φ := fun t ↦ cfc (fun x ↦ dividedDiff f x 0) (X t))
    (finite_not_isUnit_path (K := B - A) hA0).toFinset zero_le_one
    (ContinuousOn.cfc' isCompact_Icc _ (by fun_prop) hsp fun t _ ↦ hX t) fun s hs t ht hst hR ↦ ?_
  · simpa only [hX0, hX1] using h
  · have hu (u : ℝ) (hu : u ∈ Set.Icc s t) : IsUnit (X u) := by
      by_contra h
      exact hR u (by simpa using h) hu
    have hs' := hu s ⟨le_rfl, hst⟩
    have ht' := hu t ⟨hst, le_rfl⟩
    rw [hdiv hs', hdiv ht']
    refine hf.cfc_div_le_cfc_div_of_inv_le h0 hf0.le (hX s) (hX t) ((hsp s hs).trans hcd)
      ((hsp t ht).trans hcd) hs' ht' (hmono hst)
      (inv_le_inv_of_isUnit_path (hX s) (hmono hst) fun u hu' ↦ ?_)
    convert hu (s + u * (t - s)) ⟨by nlinarith [hu'.1], by nlinarith [hu'.2]⟩ using 1
    simp only [X]
    module

/-- **Kraus's theorem:** If `f` is operator convex on an open convex set `I ⊆ ℝ` containing `0`,
differentiable at `0`, and `f 0 = 0`, then `x ↦ dividedDiff f x 0` is operator monotone on `I`. -/
theorem IsOperatorConvexOn.isOperatorMonotoneOn_dividedDiff {I : Set ℝ} {f : ℝ → ℝ}
    (hf_conv : IsOperatorConvexOn I f) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) (hfd : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0) :
    IsOperatorMonotoneOn I (fun x ↦ dividedDiff f x 0) := by
  intro m A B hA hB hspA hspB hAB
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · exact le_of_eq (Subsingleton.elim _ _)
  have hfc : ContinuousOn f I := (hf_conv.convexOn hI_conv).continuousOn hI_open
  have hspc := (Matrix.finite_real_spectrum (A := A)).union (Matrix.finite_real_spectrum (A := B))
  obtain ⟨c, hcs, hc⟩ := Set.exists_min_image _ id hspc
    ⟨_, .inl (hA.eigenvalues_mem_spectrum_real (Classical.arbitrary _))⟩
  obtain ⟨d, hds, hd⟩ := Set.exists_max_image _ id hspc
    ⟨_, .inl (hA.eigenvalues_mem_spectrum_real (Classical.arbitrary _))⟩
  have hcI : c ∈ I := hcs.elim (@hspA c) (@hspB c)
  have hdI : d ∈ I := hds.elim (@hspA d) (@hspB d)
  have hcA : algebraMap ℝ _ c ≤ A :=
    (algebraMap_le_iff_le_spectrum hA.isSelfAdjoint).mpr fun x hx ↦ hc x (.inl hx)
  have hcB : algebraMap ℝ _ c ≤ B :=
    (algebraMap_le_iff_le_spectrum hB.isSelfAdjoint).mpr fun x hx ↦ hc x (.inr hx)
  have hAd : A ≤ algebraMap ℝ _ d :=
    (le_algebraMap_iff_spectrum_le hA.isSelfAdjoint).mpr fun x hx ↦ hd x (.inl hx)
  have hBd : B ≤ algebraMap ℝ _ d :=
    (le_algebraMap_iff_spectrum_le hB.isSelfAdjoint).mpr fun x hx ↦ hd x (.inr hx)
  -- shift by a small `η > 0` for which `A + η` is invertible
  obtain ⟨δ, hδ, hδI⟩ : ∃ δ > 0, Set.Icc c (d + δ) ⊆ I := by
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp hI_open d hdI
    refine ⟨δ / 2, half_pos hδ, hI_conv.ordConnected.out hcI (h ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hη {η : ℝ} (h : 0 ≤ η) (M : Matrix (Fin m) (Fin m) ℂ) : M ≤ M + η • 1 :=
    le_add_of_nonneg_right (smul_nonneg h zero_le_one)
  have hd' {M : Matrix (Fin m) (Fin m) ℂ} (hMd : M ≤ algebraMap ℝ _ d) {η : ℝ} (h : η ≤ δ) :
      M + η • 1 ≤ algebraMap ℝ _ (d + δ) := by
    rw [map_add, Algebra.algebraMap_eq_smul_one δ]
    exact add_le_add hMd (smul_le_smul_of_nonneg_right h zero_le_one)
  have hherm {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) (η : ℝ) :
      (M + η • (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian :=
    hM.add (isHermitian_one.smul (.all η))
  have hg : ContinuousOn (fun x ↦ dividedDiff f x 0) (Set.Icc c (d + δ)) :=
    ((continuousOn_dslope (hI_open.mem_nhds h0)).mpr ⟨hfc, hfd⟩).mono hδI
  have hlim {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) (hcM : algebraMap ℝ _ c ≤ M)
      (hMd : M ≤ algebraMap ℝ _ d) :
      Tendsto (fun η : ℝ ↦ cfc (fun x ↦ dividedDiff f x 0) (M + η • 1)) (𝓝[Set.Ioc 0 δ] 0)
        (𝓝 (cfc (fun x ↦ dividedDiff f x 0) M)) := by
    have h := ContinuousOn.cfc' (t := Set.Icc 0 δ) isCompact_Icc (fun x ↦ dividedDiff f x 0)
      (a := fun η : ℝ ↦ M + η • (1 : Matrix (Fin m) (Fin m) ℂ)) (by fun_prop)
      (fun η h x hx ↦
        ⟨(algebraMap_le_iff_le_spectrum (hherm hM η).isSelfAdjoint).mp (hcM.trans (hη h.1 M)) x hx,
        (le_algebraMap_iff_spectrum_le (hherm hM η).isSelfAdjoint).mp (hd' hMd h.2) x hx⟩)
      (fun η _ ↦ hherm hM η) hg 0 ⟨le_rfl, hδ.le⟩
    have h' := h.tendsto.mono_left (nhdsWithin_mono _ Set.Ioc_subset_Icc_self)
    rwa [zero_smul, add_zero] at h'
  have : (𝓝[Set.Ioc 0 δ] (0 : ℝ)).NeBot := left_nhdsWithin_Ioc_neBot hδ
  have hunit : ∀ᶠ η : ℝ in 𝓝[Set.Ioc 0 δ] 0, IsUnit (A + η • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    have hfin := ((Matrix.finite_real_spectrum (A := A)).image Neg.neg).subset
      (Set.sdiff_subset (t := {0}))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (hfin.isClosed.isOpen_compl.mem_nhds (by simp : (0 : ℝ) ∈ _))] with η hη' h
    have h1 : -η ∉ spectrum ℝ A := fun h' ↦ h ⟨⟨-η, h', neg_neg η⟩, hη'.1.ne'⟩
    have h2 := (spectrum.notMem_iff.mp h1).neg
    rwa [map_neg, neg_sub, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one] at h2
  refine le_of_tendsto_of_tendsto (hlim hA hcA hAd) (hlim hB hcB hBd) ?_
  filter_upwards [self_mem_nhdsWithin, hunit] with η h hu
  exact cfc_dividedDiff_le_of_isUnit hf_conv hfc h0 (hI_open.mem_nhds h0) hf0 hfd (hherm hA η) hu
    (add_le_add_left hAB _) hδI (hcA.trans (hη h.1.le A)) (hd' hBd h.2)

end Matrix
