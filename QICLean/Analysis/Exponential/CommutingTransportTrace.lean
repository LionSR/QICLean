/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Analysis.Exponential.HermitianUnitaryPath
import Mathlib.Analysis.Real.Pi.Bounds
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Exponential.CommutingTransport
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.ProjectedEvolution
import QICLean.Analysis.Exponential.ProjectionCompression
import QICLean.Analysis.Exponential.UnitaryEvolution
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.MatrixL2Contraction

/-!
# Integrality of the transport for a projection of finite rank

This is the version of the integrality theorem for the transport between two commuting algebras in
which a vector is replaced by a projection `P` of rank `p`. The projection is almost invariant
under the unitary matrix `U` and under `Q - K₁ - K₂`, and correlations between the two algebras
factorize through `P`. Then the trace `tr(P T₁)`, and not the expectation in a single vector, is
close to an integer; the average expectation in the range of `P` is close to a multiple of `1 / p`.

The compression `Z(φ)` of `e^{iφ(Q₁ + T₁ - K₁')} e^{-iφ(Q₁ - K₁)}` to the range of `P` solves,
approximately, a differential equation whose solution has determinant `e^{iφ tr(P T₁)}`. At
`φ = 2π` it is close to a product of the form `u* x u x*`, whose determinant is close to one.

## Main results

* `Matrix.exists_int_norm_trace_transport_sub_le` — the integrality of the trace.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Section `Sec: Main`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Nat

namespace Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

local notation "e" => hermitianUnitaryPath

private theorem unitary_path {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    e A t ∈ unitaryGroup n ℂ := SpectralFilter.hermitianUnitaryPath_mem_unitary hA t

private theorem norm_path_le {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) : ‖e A t‖ ≤ 1 :=
  CStarRing.norm_le_one_of_mem_unitary (unitary_path hA t)

private theorem path_neg_mul (A : Matrix n n ℂ) (t : ℝ) : e A (-t) * e A t = 1 := by
  rw [← hermitianUnitaryPath_add, neg_add_cancel, hermitianUnitaryPath_zero]

private theorem path_mul_neg (A : Matrix n n ℂ) (t : ℝ) : e A t * e A (-t) = 1 := by
  rw [← hermitianUnitaryPath_add, add_neg_cancel, hermitianUnitaryPath_zero]

private theorem commute_path {Q X : Matrix n n ℂ} (h : Commute Q X) (t : ℝ) :
    Commute (e Q t) X := by
  rw [hermitianUnitaryPath]
  exact ((h.smul_left Complex.I).smul_left t).exp_left

private theorem norm_mul_le_one {X Y : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖X * Y‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hX).trans hY)

/-- A Hermitian matrix that almost commutes with a projection is close to one that commutes with it
and has the same compression. -/
private theorem exists_commuting_approximation {V : Matrix n p ℂ} (hV : Vᴴ * V = 1)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) {κ : ℝ} (h : ‖Q * (V * Vᴴ) - V * Vᴴ * Q‖ ≤ κ) :
    ∃ Q' : Matrix n n ℂ, Q'.IsHermitian ∧ ‖Q - Q'‖ ≤ 2 * κ ∧ Q' * V = V * (Vᴴ * Q * V) ∧
      Commute Q' (V * Vᴴ) := by
  set P := V * Vᴴ with hP
  have hPH : Pᴴ = P := by rw [hP, conjTranspose_mul, conjTranspose_conjTranspose]
  have hPP : P * P = P := by
    rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  have hPV : P * V = V := by rw [hP, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hP1 : ‖P‖ ≤ 1 := by
    have h1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hV
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h1
  refine ⟨P * Q * P + (1 - P) * Q * (1 - P), ?_, ?_, ?_, ?_⟩
  · refine IsHermitian.add ?_ ?_
    · rw [IsHermitian, conjTranspose_mul (P * Q), conjTranspose_mul P, hPH, hQ.eq, mul_assoc]
    · rw [IsHermitian, conjTranspose_mul (_ * Q), conjTranspose_mul (1 - P), conjTranspose_sub,
        conjTranspose_one, hPH, hQ.eq, mul_assoc]
  · have h1 : Q - (P * Q * P + (1 - P) * Q * (1 - P)) =
        (Q * P - P * Q) * P - P * (Q * P - P * Q) := by
      have h2 : Q * P * P = Q * P := by rw [mul_assoc, hPP]
      have h3 : P * (P * Q) = P * Q := by rw [← mul_assoc, hPP]
      rw [sub_mul (Q * P), h2, mul_sub P, h3]
      noncomm_ring
    rw [h1]
    have hκ : 0 ≤ κ := (norm_nonneg _).trans h
    refine (norm_sub_le _ _).trans ?_
    have h4 : ‖(Q * P - P * Q) * P‖ ≤ κ * 1 := (norm_mul_le _ _).trans (by gcongr)
    have h5 : ‖P * (Q * P - P * Q)‖ ≤ 1 * κ := (norm_mul_le _ _).trans (by gcongr)
    linarith
  · have h1 : (1 - P) * V = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPV, sub_self]
    rw [Matrix.add_mul, Matrix.mul_assoc _ (1 - P) V, h1, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc _ P V, hPV, hP]
    simp only [Matrix.mul_assoc]
  · rw [Commute, SemiconjBy, add_mul, mul_add]
    have h1 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
    have h2 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
    rw [mul_assoc _ (1 - P) P, h1, mul_zero, add_zero, mul_assoc _ P P, hPP, mul_assoc (1 - P),
      ← mul_assoc P (1 - P), h2, zero_mul, add_zero, mul_assoc P Q P, ← mul_assoc P P, hPP]

/-- **The differential equation for the compressed transport.** Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, eq. `veryfirst`. -/
private theorem norm_compression_transport_sub_le {V : Matrix n p ℂ} (hV : Vᴴ * V = 1)
    {A A' R : Matrix n n ℂ} (hA : A.IsHermitian) (hA' : A'.IsHermitian) (hR : R.IsHermitian)
    (hAR : Commute A R) (hDR : Commute (A' - A) R) {κ μ s : ℝ} (hs : 0 ≤ s)
    (hκ : ‖(A + R) * (V * Vᴴ) - V * Vᴴ * (A + R)‖ ≤ κ)
    (hμ : ∀ t ∈ Set.Icc 0 s, ‖leakage V (e A t * e A' (-t))‖ ≤ μ) :
    ‖Vᴴ * (e A' s * e A (-s)) * V -
      e (Vᴴ * (A + R) * V + Vᴴ * (A' - A) * V) s * e (Vᴴ * (A + R) * V) (-s)‖ ≤
      (μ + 4 * s * κ) * ‖A' - A‖ * s := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
  have hAR' : (A + R).IsHermitian := hA.add hR
  obtain ⟨Q', hQ', hQQ', hint, -⟩ := exists_commuting_approximation hV hAR' hκ
  set D := A' - A with hD
  set q := Vᴴ * (A + R) * V with hq
  set d := Vᴴ * D * V with hd
  have hcomp {X : Matrix n n ℂ} (hX : X.IsHermitian) : (Vᴴ * X * V).IsHermitian :=
    isHermitian_conjTranspose_mul_mul V hX
  have hqH : q.IsHermitian := hcomp hAR'
  have hdH : d.IsHermitian := hcomp (hA'.sub hA)
  -- the linear map of compression
  let comp : Matrix n n ℂ →ₗ[ℝ] Matrix p p ℂ :=
    { toFun := fun M ↦ Vᴴ * M * V
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  set E : ℝ → Matrix n n ℂ := fun t ↦ e A t * D * e A (-t) with hE
  set G : ℝ → Matrix p p ℂ := fun t ↦ e q t * d * e q (-t) with hG
  set Y : ℝ → Matrix p p ℂ := fun t ↦ e q t * e (q + d) (-t) with hY
  set Z : ℝ → Matrix n n ℂ := fun t ↦ e A' t * e A (-t) with hZ
  have hderiv (t : ℝ) : HasDerivAt (fun t ↦ Vᴴ * Z t * V * Y t)
      (Complex.I • ((Vᴴ * (Z t * E t) * V - Vᴴ * Z t * V * G t) * Y t)) t := by
    have h1 := (LinearMap.toContinuousLinearMap comp).hasFDerivAt.comp_hasDerivAt t
      (MatrixEvolution.hasDerivAt_hermitianUnitaryPath_mul_neg A' A t)
    have h2 := MatrixEvolution.hasDerivAt_hermitianUnitaryPath_mul_neg q (q + d) t
    refine (h1.mul h2).congr_deriv ?_
    have h3 : (Complex.I • (e A' t * (A' - A) * e A' (-t))) * (e A' t * e A (-t)) =
        Complex.I • (Z t * E t) := by
      rw [smul_mul_assoc, hZ, hE]
      congr 1
      calc e A' t * (A' - A) * e A' (-t) * (e A' t * e A (-t)) =
          e A' t * D * (e A' (-t) * e A' t) * e A (-t) := by simp only [mul_assoc, hD]
        _ = e A' t * (e A (-t) * e A t) * D * e A (-t) := by
            rw [path_neg_mul, path_neg_mul, mul_one, mul_one]
        _ = _ := by simp only [mul_assoc]
    have h4 : (Complex.I • (e q t * (q - (q + d)) * e q (-t))) * (e q t * e (q + d) (-t)) =
        -(Complex.I • (G t * Y t)) := by
      rw [sub_add_cancel_left, mul_neg, neg_mul, smul_neg, neg_mul, smul_mul_assoc]
    change comp ((Complex.I • (e A' t * (A' - A) * e A' (-t))) * (e A' t * e A (-t))) * Y t +
      Vᴴ * Z t * V * ((Complex.I • (e q t * (q - (q + d)) * e q (-t))) *
        (e q t * e (q + d) (-t))) = _
    rw [h3, h4]
    change Vᴴ * (Complex.I • (Z t * E t)) * V * Y t + _ = _
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_mul_assoc, mul_neg, mul_smul_comm, sub_mul,
      smul_sub, ← sub_eq_add_neg, mul_assoc _ (G t)]
  have hYu (t : ℝ) : ‖Y t‖ ≤ 1 := norm_mul_le_one (norm_path_le hqH _)
    (norm_path_le (hqH.add hdH) _)
  have hZu (t : ℝ) : ‖Z t‖ ≤ 1 := norm_mul_le_one (norm_path_le hA' _) (norm_path_le hA _)
  have hEn (t : ℝ) : ‖E t‖ ≤ ‖D‖ := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_path_le hA _)).trans ((norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_path_le hA _))))
  have hEQ (t : ℝ) : E t = e (A + R) t * D * e (A + R) (-t) := by
    have hRD : e R t * D = D * e R t := (commute_path hDR.symm t).eq
    rw [hE, hermitianUnitaryPath_add_of_commute _ _ hAR, add_comm A R,
      hermitianUnitaryPath_add_of_commute _ _ hAR.symm]
    calc e A t * D * e A (-t) = e A t * (D * (e R t * e R (-t))) * e A (-t) := by
          rw [path_mul_neg, mul_one]
      _ = _ := by
          rw [← mul_assoc D, ← hRD]
          simp only [mul_assoc]
  have hGE (t : ℝ) (ht : t ∈ Set.Icc 0 s) : ‖Vᴴ * E t * V - G t‖ ≤ 4 * s * κ * ‖D‖ := by
    have hr : e Q' (-t) * V = V * e q (-t) := hermitianUnitaryPath_mul_of_intertwine hint _
    have hl : Vᴴ * e Q' t = e q t * Vᴴ := by
      have h := congrArg conjTranspose hr
      rwa [conjTranspose_mul, conjTranspose_mul,
        SpectralFilter.hermitianUnitaryPath_conjTranspose hQ',
        SpectralFilter.hermitianUnitaryPath_conjTranspose hqH, neg_neg] at h
    have h1 : G t = Vᴴ * (e Q' t * D * e Q' (-t)) * V := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.mul_assoc _ (e Q' (-t)), hr, hG, hd]
      simp only [Matrix.mul_assoc]
    have hd1 (r : ℝ) (hr : |r| ≤ s) : ‖e (A + R) r - e Q' r‖ ≤ 2 * κ * s :=
      (norm_hermitianUnitaryPath_sub_le hAR' hQ' r).trans (by gcongr)
    have ht' : |t| ≤ s := by rw [abs_of_nonneg ht.1]; exact ht.2
    have h2 : E t - e Q' t * D * e Q' (-t) = (e (A + R) t - e Q' t) * D * e (A + R) (-t) +
        e Q' t * D * (e (A + R) (-t) - e Q' (-t)) := by
      rw [hEQ]
      noncomm_ring
    have h3 : ‖(e (A + R) t - e Q' t) * D * e (A + R) (-t)‖ ≤ 2 * κ * s * ‖D‖ * 1 := by
      refine (norm_mul_le _ _).trans ?_
      have := norm_path_le hAR' (-t)
      have := hd1 t ht'
      gcongr
      exact (norm_mul_le _ _).trans (by gcongr)
    have h4 : ‖e Q' t * D * (e (A + R) (-t) - e Q' (-t))‖ ≤ 1 * ‖D‖ * (2 * κ * s) := by
      refine (norm_mul_le _ _).trans ?_
      have := norm_path_le hQ' t
      have := hd1 (-t) (by rwa [abs_neg])
      gcongr
      exact (norm_mul_le _ _).trans (by gcongr)
    have h5 : Vᴴ * E t * V - G t = Vᴴ * (E t - e Q' t * D * e Q' (-t)) * V := by
      rw [h1, Matrix.mul_sub Vᴴ, Matrix.sub_mul]
    rw [h5]
    refine (l2_opNorm_isometricCompression_le _ hV _).trans ?_
    rw [h2]
    linarith [norm_add_le ((e (A + R) t - e Q' t) * D * e (A + R) (-t))
      (e Q' t * D * (e (A + R) (-t) - e Q' (-t)))]
  have hbound (t : ℝ) (ht : t ∈ Set.Icc 0 s) :
      ‖Complex.I • ((Vᴴ * (Z t * E t) * V - Vᴴ * Z t * V * G t) * Y t)‖ ≤
        (μ + 4 * s * κ) * ‖D‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hYu t)).trans ?_)
    have h1 := norm_compression_mul_sub_le' hV (Z t) (E t)
    have h2 : (Z t)ᴴ = e A t * e A' (-t) := by
      rw [hZ, conjTranspose_mul, SpectralFilter.hermitianUnitaryPath_conjTranspose hA,
        SpectralFilter.hermitianUnitaryPath_conjTranspose hA', neg_neg]
    rw [h2] at h1
    have h3 : ‖Vᴴ * Z t * V * (Vᴴ * E t * V) - Vᴴ * Z t * V * G t‖ ≤ 1 * (4 * s * κ * ‖D‖) := by
      rw [← mul_sub]
      refine (norm_mul_le _ _).trans ?_
      have := (l2_opNorm_isometricCompression_le _ hV (Z t)).trans (hZu t)
      have := hGE t ht
      gcongr
    have h4 : ‖leakage V (e A t * e A' (-t))‖ * ‖E t‖ ≤ μ * ‖D‖ :=
      mul_le_mul (hμ t ht) (hEn t) (norm_nonneg _) ((norm_nonneg _).trans (hμ t ht))
    have h5 := norm_sub_le_norm_sub_add_norm_sub (Vᴴ * (Z t * E t) * V)
      (Vᴴ * Z t * V * (Vᴴ * E t * V)) (Vᴴ * Z t * V * G t)
    linarith
  have hmv := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound (Set.left_mem_Icc.mpr hs)
    (Set.right_mem_Icc.mpr hs)
  have h0 : Vᴴ * Z 0 * V * Y 0 = 1 := by
    simp only [hZ, hY, neg_zero, hermitianUnitaryPath_zero, mul_one, Matrix.mul_one, hV]
  rw [h0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs] at hmv
  have hW : Y s * (e (q + d) s * e q (-s)) = 1 := by
    rw [hY, mul_assoc, ← mul_assoc (e (q + d) (-s)), path_neg_mul, one_mul, path_mul_neg]
  have hfin : Vᴴ * (e A' s * e A (-s)) * V - e (q + d) s * e q (-s) =
      (Vᴴ * Z s * V * Y s - 1) * (e (q + d) s * e q (-s)) := by
    rw [sub_mul, mul_assoc _ (Y s), hW, mul_one, one_mul]
  rw [hfin]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans hmv)
  exact norm_mul_le_one (norm_path_le (hqH.add hdH) _) (norm_path_le hqH _)

/-- The determinant at `2π`: if `z` is close to `u* x u x*`, where the compressions `u` and `x` of
unitary matrices are almost unitary, then the determinant of `w ≈ z` is close to one. Bachmann,
Bols, De Roeck and Fraas, arXiv:2001.06458, after eq. `eq: res as product`. -/
private theorem norm_det_sub_one_le {u x w : Matrix p p ℂ} (hu : ‖u‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) {a b c : ℝ} (hwz : ‖w - uᴴ * x * u * xᴴ‖ ≤ a) (hu1 : ‖uᴴ * u - 1‖ ≤ b)
    (hx1 : ‖xᴴ * x - 1‖ ≤ c) :
    ‖w.det - 1‖ ≤ (Fintype.card p)! * Fintype.card p * (a + (b + c)) := by
  have hu' : ‖uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hx' : ‖xᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have h1 := norm_det_sub_det_le hw
    (norm_mul_le_one (norm_mul_le_one (norm_mul_le_one hu' hx) hu) hx')
  have h2 := norm_det_sub_det_le (norm_mul_le_one (norm_mul_le_one hu' hu) (norm_mul_le_one hx' hx))
    (CStarRing.norm_le_one_of_mem_unitary (one_mem (unitaryGroup p ℂ)))
  have hdet : (uᴴ * x * u * xᴴ).det = (uᴴ * u * (xᴴ * x)).det := by
    simp only [det_mul]
    ring
  have h3 : ‖uᴴ * u * (xᴴ * x) - 1‖ ≤ b + c := by
    have h4 : uᴴ * u * (xᴴ * x) - 1 = (uᴴ * u - 1) * (xᴴ * x) + (xᴴ * x - 1) := by noncomm_ring
    rw [h4]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) hx1)
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_mul_le_one hx' hx)).trans hu1
  rw [det_one, ← hdet] at h2
  have h5 := norm_sub_le_norm_sub_add_norm_sub w.det (uᴴ * x * u * xᴴ).det 1
  have h6 : ((Fintype.card p)! * Fintype.card p : ℝ) * ‖w - uᴴ * x * u * xᴴ‖ ≤
      (Fintype.card p)! * Fintype.card p * a := by gcongr
  have h7 : ((Fintype.card p)! * Fintype.card p : ℝ) * ‖uᴴ * u * (xᴴ * x) - 1‖ ≤
      (Fintype.card p)! * Fintype.card p * (b + c) := by gcongr
  linarith

/-- The trace of a compression hardly changes under conjugation by a unitary matrix that almost
commutes with the projection. -/
private theorem norm_trace_compression_sub_le {V : Matrix n p ℂ} (hV : Vᴴ * V = 1)
    {U K K' : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) {ν εU M : ℝ} (hν : ‖leakage V U‖ ≤ ν)
    (hν' : ‖leakage V Uᴴ‖ ≤ ν) (hK' : ‖Uᴴ * K * U - K'‖ ≤ εU) (hK : ‖K‖ ≤ M) :
    ‖(Vᴴ * K * V).trace - (Vᴴ * K' * V).trace‖ ≤
      Fintype.card p * (εU + (2 * M * ν + M * ν ^ 2)) := by
  set u := Vᴴ * U * V with hu
  set k := Vᴴ * K * V with hk
  have hM : 0 ≤ M := (norm_nonneg _).trans hK
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hν
  have hUn := CStarRing.norm_le_one_of_mem_unitary hU
  have hun : ‖u‖ ≤ 1 := (l2_opNorm_isometricCompression_le _ hV U).trans hUn
  have huU : Vᴴ * Uᴴ * V = uᴴ := by
    rw [hu, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h1 : ‖Vᴴ * (Uᴴ * K * U) * V - uᴴ * k * u‖ ≤ 2 * M * ν := by
    have h2 := norm_compression_mul_sub_le hV (Uᴴ * K) U
    have h3 := norm_compression_mul_sub_le' hV Uᴴ K
    rw [conjTranspose_conjTranspose, huU] at h3
    have h4 : ‖Vᴴ * (Uᴴ * K) * V * u - uᴴ * k * u‖ ≤ ν * M := by
      rw [← sub_mul]
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hun).trans
        (h3.trans ?_))
      gcongr
    have h5 : ‖Uᴴ * K‖ * ‖leakage V U‖ ≤ M * ν := by
      gcongr
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans hK)
      rwa [l2_opNorm_conjTranspose]
    linarith [norm_sub_le_norm_sub_add_norm_sub (Vᴴ * (Uᴴ * K * U) * V)
      (Vᴴ * (Uᴴ * K) * V * u) (uᴴ * k * u)]
  have h2 : ‖k * (1 - u * uᴴ)‖ ≤ M * ν ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    have h3 := norm_compression_conjTranspose_mul_self_sub_one hV (Unitary.star_mem hU)
    rw [star_eq_conjTranspose, huU, conjTranspose_conjTranspose, norm_sub_rev] at h3
    rw [h3]
    have := (l2_opNorm_isometricCompression_le _ hV K).trans hK
    gcongr
  have h3 : (Vᴴ * K * V).trace - (Vᴴ * K' * V).trace =
      (Vᴴ * (Uᴴ * K * U - K') * V + (-(Vᴴ * (Uᴴ * K * U) * V - uᴴ * k * u) +
        k * (1 - u * uᴴ))).trace := by
    have h4 : (uᴴ * k * u).trace = (k * (u * uᴴ)).trace := by
      rw [mul_assoc, trace_mul_comm, mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_sub, mul_one, trace_add, trace_add, trace_neg,
      trace_sub, trace_sub, trace_sub, h4]
    ring
  rw [h3]
  refine (norm_trace_le_card_mul_norm _).trans ?_
  gcongr
  refine (norm_add_le _ _).trans (add_le_add ((l2_opNorm_isometricCompression_le _ hV _).trans hK')
    ((norm_add_le _ _).trans (add_le_add ?_ h2)))
  rwa [norm_neg]

/-- The exponentials of a Hermitian matrix that almost commutes with the projection almost preserve
its range. -/
private theorem norm_leakage_path_le {V : Matrix n p ℂ} (hV : Vᴴ * V = 1) {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) {κ s : ℝ} (h : ‖Q * (V * Vᴴ) - V * Vᴴ * Q‖ ≤ κ) {t : ℝ} (ht : |t| ≤ s) :
    ‖leakage V (e Q t)‖ ≤ 2 * κ * s := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans h
  obtain ⟨Q', hQ', hQQ', -, hc⟩ := exists_commuting_approximation hV hQ h
  refine (norm_leakage_le_add hV _ (e Q' t)).trans ?_
  rw [leakage_eq_zero hV (commute_path hc t), norm_zero, add_zero]
  exact (norm_hermitianUnitaryPath_sub_le hQ hQ' t).trans (by gcongr)

/-- If `X` in `𝓐` and `W` in `𝓑` are unitary, the product `X W` almost preserves the range of `V`
and correlations factorize, then `X` almost preserves the range. Bachmann, Bols, De Roeck and
Fraas, arXiv:2001.06458, Lemma `lemma: V- Invariance`. -/
private theorem norm_leakage_le_of_clustering {𝓐 𝓑 : StarSubalgebra ℂ (Matrix n n ℂ)}
    (hcomm : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑, Commute A B) {V : Matrix n p ℂ} (hV : Vᴴ * V = 1) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hclus : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑,
      ‖Vᴴ * (A * B) * V - Vᴴ * A * V * (Vᴴ * B * V)‖ ≤ ζ * (‖A‖ * ‖B‖))
    {X W : Matrix n n ℂ} (hX : X ∈ 𝓐) (hW : W ∈ 𝓑) (hXu : X ∈ unitaryGroup n ℂ)
    (hWu : W ∈ unitaryGroup n ℂ) {η : ℝ} (hη : ‖leakage V (X * W)‖ ≤ η) :
    ‖leakage V X‖ ≤ η + √(2 * ζ) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have h1 : ‖Vᴴ * (W * X) * V - Vᴴ * W * V * (Vᴴ * X * V)‖ ≤ ζ := by
    have h2 := hclus Xᴴ (star_mem hX) Wᴴ (star_mem hW)
    rw [← l2_opNorm_conjTranspose] at h2
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      l2_opNorm_conjTranspose] at h2
    simp only [Matrix.mul_assoc] at h2 ⊢
    refine h2.trans (mul_le_of_le_one_right hζ ?_)
    exact (mul_le_of_le_one_left (norm_nonneg _) (CStarRing.norm_le_one_of_mem_unitary hXu)).trans
      (CStarRing.norm_le_one_of_mem_unitary hWu)
  rw [(hcomm X hX W hW).eq] at hη
  have h3 := norm_leakage_sq_le_of_mul hV hXu hWu hη h1
  refine abs_le_of_sq_le_sq' (h3.trans ?_) (by positivity) |>.2
  have h4 := Real.sq_sqrt (show 0 ≤ 2 * ζ by positivity)
  nlinarith [mul_nonneg hη0 (Real.sqrt_nonneg (2 * ζ))]

private theorem path_add_add {𝓐 𝓑 : StarSubalgebra ℂ (Matrix n n ℂ)}
    (hcomm : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑, Commute A B) {Qm X Y : Matrix n n ℂ}
    (hm₁ : ∀ A ∈ 𝓐, Commute A Qm) (hm₂ : ∀ B ∈ 𝓑, Commute Qm B) (hX : X ∈ 𝓐) (hY : Y ∈ 𝓑)
    (t : ℝ) : e (X + Qm + Y) t = e X t * e Qm t * e Y t := by
  rw [hermitianUnitaryPath_add_of_commute _ _ ((hcomm X hX Y hY).add_left (hm₂ Y hY)),
    hermitianUnitaryPath_add_of_commute _ _ (hm₁ X hX)]

/-- **Invariance along the path.** The unitary matrix `e^{itA} e^{-itA'}` of one side almost
preserves the range of the projection. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Lemma
`lemma: V- Invariance`. -/
private theorem norm_leakage_transport_le {𝓐 𝓑 : StarSubalgebra ℂ (Matrix n n ℂ)}
    (hcomm : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑, Commute A B) {V : Matrix n p ℂ} (hV : Vᴴ * V = 1) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hclus : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑,
      ‖Vᴴ * (A * B) * V - Vᴴ * A * V * (Vᴴ * B * V)‖ ≤ ζ * (‖A‖ * ‖B‖))
    {A A' B B' Qm U : Matrix n n ℂ} (hA : A ∈ 𝓐) (hA' : A' ∈ 𝓐) (hB : B ∈ 𝓑) (hB' : B' ∈ 𝓑)
    (hm₁ : ∀ A ∈ 𝓐, Commute A Qm) (hm₂ : ∀ B ∈ 𝓑, Commute Qm B) (hAH : A.IsHermitian)
    (hAH' : A'.IsHermitian) (hBH : B.IsHermitian) (hBH' : B'.IsHermitian) (hQmH : Qm.IsHermitian)
    (hU : U ∈ unitaryGroup n ℂ) {ν κ δ s : ℝ} (hν : ‖leakage V U‖ ≤ ν) (hν' : ‖leakage V Uᴴ‖ ≤ ν)
    (hK : ‖(A + Qm + B) * (V * Vᴴ) - V * Vᴴ * (A + Qm + B)‖ ≤ κ)
    (hPU : ‖A' + Qm + B' - Uᴴ * (A + Qm + B) * U‖ ≤ δ) {t : ℝ} (ht : |t| ≤ s) :
    ‖leakage V (e A t * e A' (-t))‖ ≤ s * δ + (2 * ν + 4 * κ * s) + √(2 * ζ) := by
  have hPH : (A + Qm + B).IsHermitian := (hAH.add hQmH).add hBH
  have hPH' : (A' + Qm + B').IsHermitian := (hAH'.add hQmH).add hBH'
  have hU1 : ‖U‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hU
  have hU1' : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have ht' : |-t| ≤ s := by rwa [abs_neg]
  have hX : e A t * e A' (-t) ∈ 𝓐 :=
    mul_mem (hermitianUnitaryPath_mem 𝓐 hA _) (hermitianUnitaryPath_mem 𝓐 hA' _)
  refine norm_leakage_le_of_clustering (W := e B t * e B' (-t)) hcomm hV hζ hclus hX
    (mul_mem (hermitianUnitaryPath_mem 𝓑 hB _) (hermitianUnitaryPath_mem 𝓑 hB' _))
    (mul_mem (unitary_path hAH t) (unitary_path hAH' (-t)))
    (mul_mem (unitary_path hBH t) (unitary_path hBH' (-t))) ?_
  have hQmA' : Commute (e Qm t) (e A' (-t)) :=
    commute_path (hm₁ _ (hermitianUnitaryPath_mem 𝓐 hA' (-t))).symm t
  have hQmB : Commute (e Qm (-t)) (e B t) :=
    commute_path (hm₂ _ (hermitianUnitaryPath_mem 𝓑 hB t)) (-t)
  have hA'B : Commute (e A' (-t)) (e B t) :=
    hcomm _ (hermitianUnitaryPath_mem 𝓐 hA' _) _ (hermitianUnitaryPath_mem 𝓑 hB _)
  have h1 : e A t * e A' (-t) * (e B t * e B' (-t)) =
      e (A + Qm + B) t * e (A' + Qm + B') (-t) := by
    rw [path_add_add hcomm hm₁ hm₂ hA hB, path_add_add hcomm hm₁ hm₂ hA' hB']
    calc e A t * e A' (-t) * (e B t * e B' (-t)) =
        e A t * e A' (-t) * (e Qm t * e Qm (-t)) * e B t * e B' (-t) := by
          rw [path_mul_neg, mul_one, mul_assoc _ (e B t)]
      _ = e A t * (e A' (-t) * e Qm t) * (e Qm (-t) * e B t) * e B' (-t) := by
          simp only [mul_assoc]
      _ = e A t * e Qm t * (e A' (-t) * e B t) * e Qm (-t) * e B' (-t) := by
          rw [← hQmA'.eq, hQmB.eq]
          simp only [mul_assoc]
      _ = _ := by
          rw [hA'B.eq]
          simp only [mul_assoc]
  rw [h1]
  refine (norm_leakage_le_add hV _ (e (A + Qm + B) t * (Uᴴ * e (A + Qm + B) (-t) * U))).trans
    (add_le_add ?_ ?_)
  · rw [← mul_sub]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_path_le hPH _)).trans ?_)
    rw [← hermitianUnitaryPath_conjTranspose_mul_mul hU]
    refine (norm_hermitianUnitaryPath_sub_le hPH'
      (isHermitian_conjTranspose_mul_mul U hPH) _).trans ?_
    rw [mul_comm]
    exact mul_le_mul ht' hPU (norm_nonneg _) ((abs_nonneg _).trans ht')
  · have h2 := norm_path_le hPH t
    have h3 := norm_path_le hPH (-t)
    have h4 := norm_leakage_mul_le_add hV h2 (norm_mul_le_one (norm_mul_le_one hU1' h3) hU1)
    have h5 := norm_leakage_mul_le_add hV (norm_mul_le_one hU1' h3) hU1
    have h6 := norm_leakage_mul_le_add hV hU1' h3
    linarith [norm_leakage_path_le hV hPH hK ht, norm_leakage_path_le hV hPH hK ht']

/-- The compression of `Uᴴ X U Xᴴ` is close to the product of the compressions. Bachmann, Bols, De
Roeck and Fraas, arXiv:2001.06458, eq. `eq: res as product`. -/
private theorem norm_compression_two_pi_sub_le {V : Matrix n p ℂ} (hV : Vᴴ * V = 1)
    {W U X : Matrix n n ℂ} (hU1 : ‖U‖ ≤ 1) (hX1 : ‖X‖ ≤ 1) {a ν μ : ℝ}
    (h : ‖W - Uᴴ * X * U‖ ≤ a) (hν : ‖leakage V U‖ ≤ ν) (hX : ‖leakage V X‖ ≤ μ)
    (hX' : ‖leakage V Xᴴ‖ ≤ μ) :
    ‖Vᴴ * (W * Xᴴ) * V - (Vᴴ * U * V)ᴴ * (Vᴴ * X * V) * (Vᴴ * U * V) * (Vᴴ * X * V)ᴴ‖ ≤
      a + (2 * μ + ν) := by
  have hstar (Y : Matrix n n ℂ) : Vᴴ * Yᴴ * V = (Vᴴ * Y * V)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hU1' : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hX1' : ‖Xᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  set u := Vᴴ * U * V with hu
  set x := Vᴴ * X * V with hx
  have hu1 : ‖u‖ ≤ 1 := (l2_opNorm_isometricCompression_le _ hV U).trans hU1
  have hx1 : ‖xᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact (l2_opNorm_isometricCompression_le _ hV X).trans hX1
  have h1 : ‖Vᴴ * (W * Xᴴ) * V - Vᴴ * (Uᴴ * X * U * Xᴴ) * V‖ ≤ a := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← sub_mul]
    exact (l2_opNorm_isometricCompression_le _ hV _).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hX1').trans h))
  have h2 := norm_compression_mul_sub_le hV (Uᴴ * X * U) Xᴴ
  have h3 := norm_compression_mul_sub_le hV (Uᴴ * X) U
  have h4 := norm_compression_mul_sub_le hV Uᴴ X
  have h5 : ‖Uᴴ * X * U‖ * ‖leakage V Xᴴ‖ ≤ μ := (mul_le_of_le_one_left (norm_nonneg _)
    (norm_mul_le_one (norm_mul_le_one hU1' hX1) hU1)).trans hX'
  have h6 : ‖Uᴴ * X‖ * ‖leakage V U‖ ≤ ν := (mul_le_of_le_one_left (norm_nonneg _)
    (norm_mul_le_one hU1' hX1)).trans hν
  have h7 : ‖Uᴴ‖ * ‖leakage V X‖ ≤ μ := (mul_le_of_le_one_left (norm_nonneg _) hU1').trans hX
  rw [hstar X] at h2
  rw [hstar U] at h4
  have h8 : ‖Vᴴ * (Uᴴ * X * U) * V * xᴴ - Vᴴ * (Uᴴ * X) * V * u * xᴴ‖ ≤ ν := by
    rw [← sub_mul]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx1).trans
      (h3.trans h6))
  have h9 : ‖Vᴴ * (Uᴴ * X) * V * u * xᴴ - uᴴ * x * u * xᴴ‖ ≤ μ := by
    rw [← sub_mul, ← sub_mul, mul_assoc _ u]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_mul_le_one hu1 hx1)).trans (h4.trans h7))
  have h10 := norm_sub_le_norm_sub_add_norm_sub (Vᴴ * (W * Xᴴ) * V)
    (Vᴴ * (Uᴴ * X * U * Xᴴ) * V) (uᴴ * x * u * xᴴ)
  have h11 := norm_sub_le_norm_sub_add_norm_sub (Vᴴ * (Uᴴ * X * U * Xᴴ) * V)
    (Vᴴ * (Uᴴ * X * U) * V * xᴴ) (uᴴ * x * u * xᴴ)
  have h12 := norm_sub_le_norm_sub_add_norm_sub (Vᴴ * (Uᴴ * X * U) * V * xᴴ)
    (Vᴴ * (Uᴴ * X) * V * u * xᴴ) (uᴴ * x * u * xᴴ)
  linarith [h2.trans h5]

/-- **The determinant at `2π`.** The number `e^{2πi tr(P (A' - A))}` is close to one. Bachmann,
Bols, De Roeck and Fraas, arXiv:2001.06458, proof of Theorem `thm:Index`. -/
private theorem norm_exp_trace_sub_one_le {𝓐 𝓑 : StarSubalgebra ℂ (Matrix n n ℂ)}
    (hcomm : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑, Commute A B) {V : Matrix n p ℂ} (hV : Vᴴ * V = 1) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hclus : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑,
      ‖Vᴴ * (A * B) * V - Vᴴ * A * V * (Vᴴ * B * V)‖ ≤ ζ * (‖A‖ * ‖B‖))
    {A A' B B' Qm U : Matrix n n ℂ} (hA : A ∈ 𝓐) (hA' : A' ∈ 𝓐) (hB : B ∈ 𝓑) (hB' : B' ∈ 𝓑)
    (hm₁ : ∀ A ∈ 𝓐, Commute A Qm) (hm₂ : ∀ B ∈ 𝓑, Commute Qm B) (hAH : A.IsHermitian)
    (hAH' : A'.IsHermitian) (hBH : B.IsHermitian) (hBH' : B'.IsHermitian) (hQmH : Qm.IsHermitian)
    (hU : U ∈ unitaryGroup n ℂ) {ν κ δ a s : ℝ} (hs : s = 2 * Real.pi)
    (hν : ‖leakage V U‖ ≤ ν) (hν' : ‖leakage V Uᴴ‖ ≤ ν)
    (hK : ‖(A + Qm + B) * (V * Vᴴ) - V * Vᴴ * (A + Qm + B)‖ ≤ κ)
    (hPU : ‖A' + Qm + B' - Uᴴ * (A + Qm + B) * U‖ ≤ δ) (hQmi : e Qm s = 1)
    (h2π : ‖e A' s - Uᴴ * e A s * U‖ ≤ a) :
    ‖Complex.exp (2 * Real.pi * (Vᴴ * (A' - A) * V).trace * Complex.I) - 1‖ ≤
      (Fintype.card p)! * Fintype.card p *
        ((s * δ + (2 * ν + 4 * κ * s) + √(2 * ζ) + 4 * s * κ) * ‖A' - A‖ * s +
          (a + (2 * (2 * κ * s + √(2 * ζ)) + ν)) + (ν ^ 2 + (2 * κ * s + √(2 * ζ)) ^ 2)) := by
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hR : (Qm + B).IsHermitian := hQmH.add hBH
  have hPH : (A + Qm + B).IsHermitian := (hAH.add hQmH).add hBH
  have hU1 : ‖U‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hU
  have hode := norm_compression_transport_sub_le (κ := κ) hV hAH hAH' hR
    ((hm₁ A hA).add_right (hcomm A hA B hB))
    ((hm₁ _ (sub_mem hA' hA)).add_right (hcomm _ (sub_mem hA' hA) B hB)) hs0
    (by rwa [← add_assoc]) fun t ht ↦
      norm_leakage_transport_le hcomm hV hζ hclus hA hA' hB hB' hm₁ hm₂ hAH hAH' hBH hBH' hQmH hU
        hν hν' hK hPU (t := t) (s := s) (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have hQmi' : e Qm (-s) = 1 := by
    rw [← SpectralFilter.hermitianUnitaryPath_conjTranspose hQmH, hQmi, conjTranspose_one]
  have hlA (t : ℝ) (ht : |t| ≤ s) (hm : e Qm t = 1) :
      ‖leakage V (e A t)‖ ≤ 2 * κ * s + √(2 * ζ) := by
    refine norm_leakage_le_of_clustering hcomm hV hζ hclus (hermitianUnitaryPath_mem 𝓐 hA t)
      (hermitianUnitaryPath_mem 𝓑 hB t) (unitary_path hAH t) (unitary_path hBH t) ?_
    have h1 := norm_leakage_path_le hV hPH hK ht
    rwa [path_add_add hcomm hm₁ hm₂ hA hB, hm, mul_one] at h1
  have hlX := hlA s (abs_of_nonneg hs0).le hQmi
  have hlX' := hlA (-s) (by rw [abs_neg, abs_of_nonneg hs0]) hQmi'
  have hXH := SpectralFilter.hermitianUnitaryPath_conjTranspose hAH s
  have hz := norm_compression_two_pi_sub_le hV hU1 (norm_path_le hAH s) h2π hν hlX
    (by rwa [hXH])
  rw [hXH] at hz
  rw [norm_sub_rev] at hode
  have hqH : (Vᴴ * (A + (Qm + B)) * V).IsHermitian :=
    isHermitian_conjTranspose_mul_mul V (hAH.add hR)
  have hdH : (Vᴴ * (A' - A) * V).IsHermitian :=
    isHermitian_conjTranspose_mul_mul V (hAH'.sub hAH)
  have hdet := norm_det_sub_one_le ((l2_opNorm_isometricCompression_le _ hV U).trans hU1)
    ((l2_opNorm_isometricCompression_le _ hV _).trans (norm_path_le hAH s))
    (norm_mul_le_one (norm_path_le (hqH.add hdH) s) (norm_path_le hqH (-s)))
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hode hz))
    ((norm_compression_conjTranspose_mul_self_sub_one hV hU).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) hν 2))
    ((norm_compression_conjTranspose_mul_self_sub_one hV (unitary_path hAH s)).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) hlX 2))
  rw [det_mul, det_hermitianUnitaryPath (hqH.add hdH), det_hermitianUnitaryPath hqH,
    ← Complex.exp_add, trace_add] at hdet
  refine Eq.trans_le ?_ hdet
  congr 3
  rw [hs]
  push_cast
  ring

/-- The numerical constants of the integrality of the trace. -/
private theorem error_le {M εT εc εU ν κ ζ s μ₁ μ₂ d : ℝ} (hM : 0 ≤ M) (hεT : 0 ≤ εT)
    (hεc : 0 ≤ εc) (hεU : 0 ≤ εU) (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hs0 : 0 ≤ s)
    (hs : s ≤ 6.3) (hσ : εT + εc + εU + ν + κ + √ζ ≤ 1)
    (hμ₁ : μ₁ = s * (εT + εU + εU) + (2 * ν + 4 * κ * s) + √(2 * ζ))
    (hμ₂ : μ₂ = 2 * κ * s + √(2 * ζ)) (hd0 : 0 ≤ d) (hd : d ≤ 2 * M + (M + εU)) :
    (μ₁ + 4 * s * κ) * d * s + ((s * εT + εc) + s * (εT + εU) + (2 * μ₂ + ν)) +
        (ν ^ 2 + μ₂ ^ 2) ≤ 1500 * (1 + M) * (εT + εc + εU + ν + κ + √ζ) ∧
      εU + (2 * M * ν + M * ν ^ 2) ≤ 3 * (1 + M) * (εT + εc + εU + ν + κ + √ζ) := by
  have hz : √(2 * ζ) ≤ 1.5 * √ζ := by
    rw [Real.sqrt_mul (by norm_num)]
    have : √2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    gcongr
  have hz0 := Real.sqrt_nonneg ζ
  set σ := εT + εc + εU + ν + κ + √ζ with hσdef
  have hσ0 : 0 ≤ σ := by positivity
  have h1 : s * εT ≤ 6.3 * εT := by gcongr
  have h2 : s * εU ≤ 6.3 * εU := by gcongr
  have h3 : κ * s ≤ 6.3 * κ := by rw [mul_comm]; gcongr
  have hμ₁' : μ₁ + 4 * s * κ ≤ 51 * σ := by rw [hμ₁]; linarith
  have hμ₂' : μ₂ ≤ 13 * σ := by rw [hμ₂]; linarith
  have hμ₂0 : 0 ≤ μ₂ := by rw [hμ₂]; positivity
  have hd' : d ≤ 3 * (1 + M) := by linarith
  have h4 : (μ₁ + 4 * s * κ) * d * s ≤ 51 * σ * (3 * (1 + M)) * 6.3 := by gcongr
  have h5 : μ₂ ^ 2 ≤ 169 * σ := by
    have : μ₂ ^ 2 ≤ (13 * σ) ^ 2 := by gcongr
    nlinarith
  have h6 : ν ^ 2 ≤ ν := by nlinarith
  have h7 : 0 ≤ M * σ := by positivity
  constructor
  · nlinarith
  · have h8 : M * ν ^ 2 ≤ M * ν := by gcongr
    have h9 : M * ν ≤ M * σ := by gcongr; linarith
    nlinarith

/-- **Integrality of the transport for a projection of finite rank.** Let `𝓐` and `𝓑` be commuting
`*`-algebras of matrices, `Q₁` in `𝓐`, `Q₂` in `𝓑` and `Q_m` commuting with both, all Hermitian with
integer eigenvalues, which is stated as `e^{2πi Q} = 1`, and `Q = Q₁ + Q_m + Q₂`. Let `V` be an
isometry from a space of dimension `p` and `P = V Vᴴ` the projection onto its range. Assume

* the transported quantity splits: `‖Uᴴ Q U - Q - T₁ - T₂‖ ≤ ε_T`, with `T₁` in `𝓐` and `T₂` in `𝓑`
  chosen so that `‖e^{2πi (Q + T₁)} - 1‖ ≤ ε_c`;
* `‖[U, P]‖ ≤ ν` and `‖[Q - K₁ - K₂, P]‖ ≤ κ` for some `K₁` in `𝓐` and `K₂` in `𝓑`;
* `Uᴴ K₁ U` and `Uᴴ K₂ U` are within `ε_U` of elements `K₁'` of `𝓐` and `K₂'` of `𝓑`;
* correlations between `𝓐` and `𝓑` factorize through `P`:
  `‖Vᴴ A B V - (Vᴴ A V) (Vᴴ B V)‖ ≤ ζ ‖A‖ ‖B‖`.

Then `tr(P T₁) = tr(Vᴴ T₁ V)` is within `400 p! p (1 + M) (ε_T + ε_c + ε_U + ν + κ + √ζ)` of an
integer, for any bound `M` on the norms of `T₁` and `K₁`. Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, proof of Theorem `thm:Index`. -/
theorem exists_int_norm_trace_transport_sub_le {𝓐 𝓑 : StarSubalgebra ℂ (Matrix n n ℂ)}
    (hcomm : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑, Commute A B) {Q₁ Qm Q₂ U T₁ T₂ K₁ K₂ K₁' K₂' : Matrix n n ℂ}
    (hQ₁ : Q₁ ∈ 𝓐) (hQ₂ : Q₂ ∈ 𝓑) (hm₁ : ∀ A ∈ 𝓐, Commute A Qm) (hm₂ : ∀ B ∈ 𝓑, Commute Qm B)
    (hQ₁H : Q₁.IsHermitian) (hQmH : Qm.IsHermitian) (hQ₂H : Q₂.IsHermitian)
    (hQ₁i : e Q₁ (2 * Real.pi) = 1) (hQmi : e Qm (2 * Real.pi) = 1)
    (hQ₂i : e Q₂ (2 * Real.pi) = 1)
    (hU : U ∈ unitaryGroup n ℂ) (hT₁ : T₁ ∈ 𝓐) (hT₂ : T₂ ∈ 𝓑) (hK₁ : K₁ ∈ 𝓐) (hK₂ : K₂ ∈ 𝓑)
    (hK₁' : K₁' ∈ 𝓐) (hK₂' : K₂' ∈ 𝓑) (hT₁H : T₁.IsHermitian) (hT₂H : T₂.IsHermitian)
    (hK₁H : K₁.IsHermitian) (hK₂H : K₂.IsHermitian) (hK₁H' : K₁'.IsHermitian)
    (hK₂H' : K₂'.IsHermitian) {V : Matrix n p ℂ} (hV : Vᴴ * V = 1)
    {M εT εc εU ν κ ζ : ℝ} (hMT : ‖T₁‖ ≤ M) (hMK : ‖K₁‖ ≤ M)
    (hT : ‖Uᴴ * (Q₁ + Qm + Q₂) * U - (Q₁ + Qm + Q₂) - T₁ - T₂‖ ≤ εT)
    (hc : ‖e (Q₁ + Qm + Q₂ + T₁) (2 * Real.pi) - 1‖ ≤ εc)
    (hU₁ : ‖Uᴴ * K₁ * U - K₁'‖ ≤ εU) (hU₂ : ‖Uᴴ * K₂ * U - K₂'‖ ≤ εU)
    (hinv : ‖U * (V * Vᴴ) - V * Vᴴ * U‖ ≤ ν)
    (hK : ‖(Q₁ + Qm + Q₂ - K₁ - K₂) * (V * Vᴴ) - V * Vᴴ * (Q₁ + Qm + Q₂ - K₁ - K₂)‖ ≤ κ)
    (hζ : 0 ≤ ζ) (hclus : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑,
      ‖Vᴴ * (A * B) * V - Vᴴ * A * V * (Vᴴ * B * V)‖ ≤ ζ * (‖A‖ * ‖B‖)) :
    ∃ m : ℤ, ‖(Vᴴ * T₁ * V).trace - m‖ ≤ 400 * ((Fintype.card p)! * Fintype.card p) *
      (1 + M) * (εT + εc + εU + ν + κ + √ζ) := by
  have hεT : 0 ≤ εT := (norm_nonneg _).trans hT
  have hεc : 0 ≤ εc := (norm_nonneg _).trans hc
  have hεU : 0 ≤ εU := (norm_nonneg _).trans hU₁
  have hM : 0 ≤ M := (norm_nonneg _).trans hMT
  have hν : 0 ≤ ν := (norm_nonneg _).trans hinv
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hK
  have hcompH {X : Matrix n n ℂ} (hX : X.IsHermitian) : (Vᴴ * X * V).IsHermitian :=
    isHermitian_conjTranspose_mul_mul V hX
  have hreal {X : Matrix p p ℂ} (hX : X.IsHermitian) : ∃ x : ℝ, X.trace = x := by
    refine ⟨X.trace.re, (Complex.conj_eq_iff_re.mp ?_).symm⟩
    rw [starRingEnd_apply, ← trace_conjTranspose, hX.eq]
  obtain ⟨τ, hτ⟩ := hreal (hcompH hT₁H)
  rcases isEmpty_or_nonempty p with hp | hp
  · refine ⟨0, ?_⟩
    simp [trace]
  have hp1 : (1 : ℝ) ≤ Fintype.card p := by exact_mod_cast Fintype.card_pos
  have hf1 : (1 : ℝ) ≤ (Fintype.card p)! := by exact_mod_cast Nat.factorial_pos _
  set N : ℝ := (Fintype.card p)! * Fintype.card p with hN
  have hpN : (Fintype.card p : ℝ) ≤ N := le_mul_of_one_le_left (by positivity) hf1
  have hN1 : 1 ≤ N := hp1.trans hpN
  set σ : ℝ := εT + εc + εU + ν + κ + √ζ with hσdef
  have hσ0 : 0 ≤ σ := by positivity
  rcases lt_or_ge 1 σ with hσ | hσ
  · refine ⟨round τ, ?_⟩
    rw [hτ, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 1 ≤ 400 * N * (1 + M) * σ := by
      have h2 : 1 * 1 * 1 ≤ N * (1 + M) * σ := by gcongr; linarith
      nlinarith
    linarith [abs_sub_round τ]
  set s : ℝ := 2 * Real.pi with hs
  have hs0 : 0 ≤ s := by positivity
  have hs6 : s ≤ 6.3 := by linarith [Real.pi_lt_d2]
  -- the decomposed charges and their commutation relations
  set A := Q₁ - K₁ with hAdef
  set B := Q₂ - K₂ with hBdef
  set A' := Q₁ + T₁ - K₁' with hAdef'
  set B' := Q₂ + T₂ - K₂' with hBdef'
  have hA : A ∈ 𝓐 := sub_mem hQ₁ hK₁
  have hB : B ∈ 𝓑 := sub_mem hQ₂ hK₂
  have hA' : A' ∈ 𝓐 := sub_mem (add_mem hQ₁ hT₁) hK₁'
  have hB' : B' ∈ 𝓑 := sub_mem (add_mem hQ₂ hT₂) hK₂'
  have hAH : A.IsHermitian := hQ₁H.sub hK₁H
  have hBH : B.IsHermitian := hQ₂H.sub hK₂H
  have hAH' : A'.IsHermitian := (hQ₁H.add hT₁H).sub hK₁H'
  have hBH' : B'.IsHermitian := (hQ₂H.add hT₂H).sub hK₂H'
  rw [show Q₁ + Qm + Q₂ - K₁ - K₂ = A + Qm + B by rw [hAdef, hBdef]; abel] at hK
  -- the leakage of `U` and of the exponentials of `Q - K₁ - K₂`
  have hU1 : ‖U‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hU
  have hU1' : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hlU : ‖leakage V U‖ ≤ ν := (norm_leakage_le_commutator hV U).trans hinv
  have hlU' : ‖leakage V Uᴴ‖ ≤ ν :=
    (norm_leakage_conjTranspose_le_commutator hV U).trans hinv
  have hPU : ‖A' + Qm + B' - Uᴴ * (A + Qm + B) * U‖ ≤ εT + εU + εU := by
    have h1 : A' + Qm + B' - Uᴴ * (A + Qm + B) * U =
        -(Uᴴ * (Q₁ + Qm + Q₂) * U - (Q₁ + Qm + Q₂) - T₁ - T₂) + (Uᴴ * K₁ * U - K₁') +
          (Uᴴ * K₂ * U - K₂') := by
      rw [hAdef, hBdef, hAdef', hBdef']
      noncomm_ring
    rw [h1]
    exact (norm_add₃_le).trans (by rw [norm_neg]; gcongr)
  have h2π := norm_path_two_pi_sub_le hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hs0 hQ₁i hQmi hQ₂i hU hT₁
    hT₂ hK₁ hK₁' hT₁H hT₂H hK₁H hK₁H' hT hc hU₁
  have hdet := norm_exp_trace_sub_one_le hcomm hV hζ hclus hA hA' hB hB' hm₁ hm₂ hAH hAH' hBH hBH'
    hQmH hU hs hlU hlU' hK hPU hQmi h2π
  obtain ⟨δ, hδ⟩ := hreal (hcompH (hAH'.sub hAH))
  set D := A' - A with hD
  have hDn : ‖D‖ ≤ 2 * M + (M + εU) := by
    have h1 : ‖K₁'‖ ≤ M + εU := by
      have h2 : ‖Uᴴ * K₁ * U‖ ≤ M := by
        refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hU1).trans
          ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hU1').trans hMK)))
      have h3 := norm_sub_norm_le K₁' (Uᴴ * K₁ * U)
      rw [norm_sub_rev] at h3
      linarith
    have h2 : D = T₁ - K₁' + K₁ := by rw [hD, hAdef, hAdef']; abel
    rw [h2]
    linarith [norm_add_le (T₁ - K₁') K₁, norm_sub_le T₁ K₁']
  obtain ⟨herr1, herr2⟩ := error_le hM hεT hεc hεU hν hκ hs0 hs6 hσ rfl rfl (norm_nonneg D) hDn
  rw [hδ] at hdet
  obtain ⟨m, hm⟩ := Complex.exists_int_abs_sub_le_of_norm_exp_sub_one_le hdet
  refine ⟨m, ?_⟩
  have htr := norm_trace_compression_sub_le hV hU hlU hlU' hU₁ hMK
  have hdtr : (Vᴴ * T₁ * V).trace - m = ((δ - m : ℝ) : ℂ) -
      ((Vᴴ * K₁ * V).trace - (Vᴴ * K₁' * V).trace) := by
    push_cast
    have h1 : Vᴴ * D * V = Vᴴ * T₁ * V - Vᴴ * K₁' * V + Vᴴ * K₁ * V := by
      rw [← Matrix.sub_mul, ← Matrix.add_mul, ← Matrix.mul_sub, ← Matrix.mul_add]
      congr 2
      rw [hD, hAdef, hAdef']
      abel
    rw [← hδ, h1, trace_add, trace_sub]
    ring
  rw [hdtr]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_left herr1 (zero_le_one.trans hN1)
  have h2 : (Fintype.card p : ℝ) * (εU + (2 * M * ν + M * ν ^ 2)) ≤ N * (3 * (1 + M) * σ) := by
    gcongr
  have h3 : 0 ≤ N * ((1 + M) * σ) := by positivity
  linarith

end Matrix
