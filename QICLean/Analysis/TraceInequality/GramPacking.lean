/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.Isometry
public import QICLean.Analysis.Norm.FrobeniusHilbert
public import QICLean.Analysis.TraceNorm.Variational
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.Order.DensityMatrix
import QICLean.Analysis.TraceNorm.WeightedRectangular
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Packing a subspace of approximate isometries

If every linear combination of an orthonormal family of rectangular
matrices is close to a scaled isometry in Hilbert--Schmidt norm,
their stacked Gram matrix has small nullity. The proof tests the
Gram matrix against its own kernel projection. The linear dependence
on nullity uses both the operator norm and the Hilbert--Schmidt norm
of each test block.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix.ProductIsometry

variable {X L Y R I : Type}

section Kernel

variable [Fintype X] [Fintype L]

/-- A matrix kernel in orthonormal coordinates, with its dimensional lower bound. -/
theorem kernel (M : Matrix L X ℂ) :
    ∃ k, Fintype.card X ≤ Fintype.card L + k ∧
      ∃ W : Matrix X (Fin k) ℂ, Wᴴ * W = 1 ∧ M * W = 0 := by
  classical
  let K := LinearMap.ker (toEuclideanLin M)
  let k := Module.finrank ℂ K
  let f := stdOrthonormalBasis ℂ K
  let v : Fin k → EuclideanSpace ℂ X := fun i ↦ (f i).val
  have hv : Orthonormal ℂ v := f.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  refine ⟨k, ?_, Matrix.of (fun j i ↦ v i j), ?_, ?_⟩
  · have hr := (LinearMap.range (toEuclideanLin M)).finrank_le
    have he := LinearMap.finrank_range_add_finrank_ker (toEuclideanLin M)
    rw [finrank_euclideanSpace] at he hr
    exact he.ge.trans (Nat.add_le_add_right hr _)
  · rw [← gram_eq_one_iff_orthonormal.mpr hv]
    simpa only [EuclideanSpace.basisFun_repr] using
      (gram_eq_conjTranspose_mul (EuclideanSpace.basisFun X ℂ) v).symm
  ext l i
  have he : toEuclideanLin M (v i) = 0 := LinearMap.mem_ker.mp (f i).property
  exact congrArg (fun z ↦ z l) he

theorem frobenius_gram (M : Matrix L X ℂ) :
    frobeniusNormSq M = (Mᴴ * M).trace.re := by
  rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose, trace_mul_comm]

theorem gram_trace (M : Matrix L X ℂ) :
    (Mᴴ * M).trace = ((frobeniusNormSq M : ℝ) : ℂ) := by
  rw [frobenius_gram]
  exact Complex.ext rfl (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self M).trace_nonneg).2.symm

end Kernel

section Gram

variable [Fintype R] [Fintype Y] [DecidableEq Y]

/-- The centered block of a Gram matrix, normalized to have zero trace. -/
def deviation (B C : Matrix R Y ℂ) : Matrix Y Y ℂ :=
  (Fintype.card Y : ℂ) • (Bᴴ * C) - (Bᴴ * C).trace • 1

/-- Squared trace-norm deficit for each Hilbert--Schmidt unit of mass. -/
def Deficit (B : Matrix R Y ℂ) (e : ℝ) : Prop :=
  Fintype.card Y * frobeniusNormSq B - traceNorm B ^ 2 ≤ e * frobeniusNormSq B

private theorem center (B : Matrix R Y ℂ) [Nonempty Y] :
    ∃ (J : Matrix Y Y ℂ) (c : ℝ), Jᴴ = J ∧ 0 ≤ c ∧
      (Fintype.card Y : ℝ) * frobeniusNormSq J =
        Fintype.card Y * frobeniusNormSq B - traceNorm B ^ 2 ∧
      frobeniusNormSq J + (Fintype.card Y : ℝ) * c ^ 2 = frobeniusNormSq B ∧
      deviation B B =
        (Fintype.card Y : ℂ) • (Jᴴ * J) +
        ((2 * (Fintype.card Y : ℝ) * c : ℝ) : ℂ) • J -
        ((frobeniusNormSq J : ℝ) : ℂ) • 1 := by
  let H := CFC.sqrt (Bᴴ * B)
  let n := (Fintype.card Y : ℝ)
  let c := traceNorm B / n
  let J := H - (c : ℂ) • (1 : Matrix Y Y ℂ)
  have hn : 0 < n := by unfold n; positivity
  have hc : 0 ≤ c := div_nonneg (traceNorm_nonneg _) hn.le
  have hnc : n * c = traceNorm B := mul_div_cancel₀ _ hn.ne'
  have hp : H.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have ht : H.trace = ((n * c : ℝ) : ℂ) := by
    rw [hnc]
    exact trace_sqrt_conjTranspose_mul_self_eq_traceNorm B
  have hh : H * H = Bᴴ * B :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg
  have hj : Jᴴ = J := by
    simp only [J, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hp.isHermitian.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hsq : frobeniusNormSq J + n * c ^ 2 = frobeniusNormSq B := by
    rw [frobenius_gram, hj]
    simp only [J, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hh, trace_sub, trace_smul, trace_one, ht,
      gram_trace, smul_eq_mul]
    unfold n
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im]
    ring
  refine ⟨J, c, hj, hc, ?_, hsq, ?_⟩
  · rw [← hnc, ← hsq]
    unfold n
    ring
  rw [deviation, gram_trace B, ← hsq, hj]
  ext i j
  simp only [J, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hh, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, smul_eq_mul, n]
  push_cast
  ring


private theorem mixed_term {n c t v z m : ℝ} (hn : 0 ≤ n) (hv : 0 ≤ v)
    (hz : 0 ≤ z) (hm : 0 ≤ m) (hc : n * c ^ 2 ≤ z) (ht : t ^ 2 ≤ v * m) :
    2 * n * c * t ≤ 4 * n * v + z * m / 4 := by
  apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) (by positivity)
  calc
    _ = 4 * n * (n * c ^ 2) * t ^ 2 := by ring
    _ ≤ 4 * n * z * (v * m) := by gcongr
    _ ≤ _ := by nlinarith only [sq_nonneg (4 * n * v - z * m / 4)]

private theorem psd_test {P V : Matrix Y Y ℂ} (hp : P.PosSemidef) (hv : ‖V‖ ≤ 1) :
    ‖(P * V).trace‖ ≤ P.trace.re :=
  (hp.norm_trace_mul_le V).trans
    (mul_le_of_le_one_right (Complex.nonneg_iff.mp hp.trace_nonneg).1 hv)

/-- A test by a contraction controls the Gram defect linearly in the
deficit, with a quadratic cost for the test. -/
theorem diagonal_test [Nonempty Y] {e : ℝ} {B : Matrix R Y ℂ} (hb : Deficit B e)
    {V : Matrix Y Y ℂ} (hv : ‖V‖ ≤ 1) :
    ‖(deviation B B * V).trace‖ ≤
      (6 * e + frobeniusNormSq V / 4) * frobeniusNormSq B := by
  obtain ⟨J, c, hj, hc, hvj, hz, he⟩ := center B
  let n := (Fintype.card Y : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hnvc : n * frobeniusNormSq J ≤ e * frobeniusNormSq B := hvj.le.trans hb
  have hv₀ : ‖V.trace‖ ≤ n := by
    simpa only [Matrix.one_mul, trace_one, Complex.natCast_re] using psd_test .one hv
  have hv₁ : ‖(Jᴴ * J * V).trace‖ ≤ frobeniusNormSq J := by
    rw [frobenius_gram]
    exact psd_test (posSemidef_conjTranspose_mul_self J) hv
  have hv₂ : 2 * n * c * ‖(J * V).trace‖ ≤
      4 * n * frobeniusNormSq J + frobeniusNormSq B * frobeniusNormSq V / 4 := by
    refine mixed_term hn (frobeniusNormSq_nonneg _) (frobeniusNormSq_nonneg _)
      (frobeniusNormSq_nonneg _) ?_ ?_
    · exact (le_add_of_nonneg_left (frobeniusNormSq_nonneg _)).trans_eq hz
    simpa only [hj] using norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq J V
  rw [he, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_add, trace_smul, trace_smul, trace_smul]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [smul_eq_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (frobeniusNormSq_nonneg _), abs_of_nonneg hc,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Y)),
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  calc
    _ ≤ n * frobeniusNormSq J +
        (4 * n * frobeniusNormSq J + frobeniusNormSq B * frobeniusNormSq V / 4) +
        frobeniusNormSq J * n :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv₁ hn) hv₂)
        (mul_le_mul_of_nonneg_left hv₀ (frobeniusNormSq_nonneg _))
    _ ≤ (6 * e + frobeniusNormSq V / 4) * frobeniusNormSq B := by linarith only [hnvc]


omit [DecidableEq Y] in
private theorem parallel_mass (B C : Matrix R Y ℂ) :
    frobeniusNormSq (B + C) + frobeniusNormSq (B - C) =
      2 * (frobeniusNormSq B + frobeniusNormSq C) := by
  simp only [frobenius_gram, conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub, Complex.add_re, Complex.sub_re]
  ring

omit [DecidableEq Y] in
private theorem i_mass (B : Matrix R Y ℂ) :
    frobeniusNormSq (Complex.I • B) = frobeniusNormSq B := by
  rw [frobenius_gram, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    frobenius_gram]

private def test (V : Matrix Y Y ℂ) (B C : Matrix R Y ℂ) : ℂ :=
  (deviation B C * V).trace

private theorem symm_test (V : Matrix Y Y ℂ) (B C : Matrix R Y ℂ) :
    test V (B + C) (B + C) - test V (B - C) (B - C) =
      2 * (test V B C + test V C B) := by
  simp only [test, deviation, conjTranspose_add, conjTranspose_sub, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
    trace_add, trace_sub, trace_smul, smul_eq_mul]
  ring

private theorem polar_test (V : Matrix Y Y ℂ) (B C : Matrix R Y ℂ) :
    4 * test V B C =
      (test V (B + C) (B + C) - test V (B - C) (B - C)) -
      Complex.I * (test V (B + Complex.I • C) (B + Complex.I • C) -
        test V (B - Complex.I • C) (B - Complex.I • C)) := by
  have h₁ : test V B (Complex.I • C) = Complex.I * test V B C := by
    simp only [test, deviation, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
      trace_sub, trace_smul, smul_eq_mul]
    ring
  have h₂ : test V (Complex.I • C) B = -Complex.I * test V C B := by
    simp only [test, deviation, conjTranspose_smul, Complex.star_def, Complex.conj_I,
      Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul]
    ring
  rw [symm_test, symm_test, h₁, h₂]
  linear_combination 2 * (test V B C - test V C B) * Complex.I_sq

/-- Polarization of four tests. This bound does not require the two
matrices to be linearly independent. -/
theorem cross_test [Nonempty Y] {B C : Matrix R Y ℂ} {e : ℝ}
    (hb : frobeniusNormSq B = 1) (hc : frobeniusNormSq C = 1)
    (h₁ : Deficit (B + C) e) (h₂ : Deficit (B - C) e)
    (h₃ : Deficit (B + Complex.I • C) e) (h₄ : Deficit (B - Complex.I • C) e)
    {V : Matrix Y Y ℂ} (hv : ‖V‖ ≤ 1) :
    ‖(deviation B C * V).trace‖ ≤ 12 * e + frobeniusNormSq V / 2 := by
  let d := 6 * e + frobeniusNormSq V / 4
  have step (X Z : Matrix R Y ℂ) (hx : Deficit X e) (hz : Deficit Z e) :
      ‖test V X X - test V Z Z‖ ≤ d * (frobeniusNormSq X + frobeniusNormSq Z) := by
    rw [mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (diagonal_test hx hv) (diagonal_test hz hv))
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 4)
  calc
    _ = ‖4 * test V B C‖ := by rw [norm_mul]; norm_num [test]
    _ ≤ _ := by
      rw [polar_test]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (add_le_add (step _ _ h₁ h₂) (step _ _ h₃ h₄)).trans_eq ?_
      rw [parallel_mass, parallel_mass, hb, i_mass, hc]
      unfold d
      ring

end Gram


section Packing

private def block (P : Matrix (Y × I) (Y × I) ℂ) (i j : I) : Matrix Y Y ℂ :=
  Matrix.of fun y z ↦ P (y, i) (z, j)

variable [Fintype I] [Fintype Y]

private theorem block_mass (P : Matrix (Y × I) (Y × I) ℂ) :
    ∑ i, ∑ j, frobeniusNormSq (block P j i) = frobeniusNormSq P := by
  simp only [frobeniusNormSq_eq_sum_norm_sq, Fintype.sum_prod_type, block, of_apply]
  conv_lhs =>
    rw [sum_comm]
    arg 2
    ext j
    rw [sum_comm]
    arg 2
    ext y
    rw [sum_comm]
  rw [sum_comm]

private theorem block_trace (P Q : Matrix (Y × I) (Y × I) ℂ) :
    ∑ i, ∑ j, (block P i j * block Q j i).trace = (P * Q).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, block, of_apply]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
    arg 2
    ext y
    rw [sum_comm]
  rw [sum_comm]

variable [DecidableEq I] [DecidableEq Y]

private theorem block_norm {P : Matrix (Y × I) (Y × I) ℂ} (hp : ‖P‖ ≤ 1) (i j : I) :
    ‖block P i j‖ ≤ 1 := by
  let e : I → Y ↪ Y × I := fun a ↦ ⟨fun y ↦ (y, a), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have h (a : I) : ‖basisInclusion (e a)‖ ≤ 1 :=
    (basisInclusion_isIsometry (e a)).l2_opNorm_le_one
  have he : block P i j = (basisInclusion (e i))ᴴ * P * basisInclusion (e j) := by
    ext y z
    rw [mul_basisInclusion_apply, conjTranspose_basisInclusion_mul_apply]
    rfl
  rw [he]
  exact l2_opNorm_mul_le_one _ _ (l2_opNorm_mul_le_one _ _
    (by rw [l2_opNorm_conjTranspose]; exact h _) hp) (h _)

variable [Fintype R] {B : I → Matrix R Y ℂ}

/-- A Hilbert--Schmidt orthonormal family of right factors. -/
def Frame (B : I → Matrix R Y ℂ) : Prop :=
  ∀ i j, ((B i)ᴴ * B j).trace = if i = j then 1 else 0

omit [Fintype I] [DecidableEq Y] in
private theorem Frame.mass (hf : Frame B) (i : I) : frobeniusNormSq (B i) = 1 := by
  simp only [frobenius_gram, hf i i, ite_true, Complex.one_re]

omit [Fintype I] in
private theorem Frame.block_eq (hf : Frame B) (i j : I) :
    block ((Fintype.card Y : ℂ) • ((stack B)ᴴ * stack B) - 1) i j =
      deviation (B i) (B j) := by
  ext y z
  simp only [deviation, ProductIsometry.block, of_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, conjTranspose_apply, stack, hf i j, Matrix.one_apply, Prod.mk.injEq,
    smul_eq_mul]
  by_cases hij : i = j <;> simp [hij]

private def coordinate (i : I) : I → ℂ := fun j ↦ if i = j then 1 else 0

omit [Fintype Y] [DecidableEq Y] [Fintype R] in
private theorem combine_one (B : I → Matrix R Y ℂ) (i : I) :
    combine B (coordinate i) = B i := by
  simp only [combine, coordinate, ite_smul, zero_smul, one_smul, Fintype.sum_ite_eq]

omit [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq I] in
private theorem combine_add (B : I → Matrix R Y ℂ) (a b : I → ℂ) :
    combine B (a + b) = combine B a + combine B b := by
  simp only [combine, Pi.add_apply, add_smul, sum_add_distrib]

omit [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq I] in
private theorem combine_sub (B : I → Matrix R Y ℂ) (a b : I → ℂ) :
    combine B (a - b) = combine B a - combine B b := by
  simp only [combine, Pi.sub_apply, sub_smul, sum_sub_distrib]

omit [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq I] in
private theorem combine_smul (B : I → Matrix R Y ℂ) (a : I → ℂ) (c : ℂ) :
    combine B (c • a) = c • combine B a := by
  rw [combine, combine, Finset.smul_sum]
  exact sum_congr rfl fun i _ ↦ (smul_smul c (a i) (B i)).symm

variable [Nonempty Y]

private theorem Frame.test (hf : Frame B) {e : ℝ} (hd : ∀ a, Deficit (combine B a) e)
    (i j : I) {V : Matrix Y Y ℂ} (hv : ‖V‖ ≤ 1) :
    ‖(deviation (B i) (B j) * V).trace‖ ≤ 12 * e + frobeniusNormSq V / 2 := by
  refine cross_test (hf.mass i) (hf.mass j) ?_ ?_ ?_ ?_ hv
  · simpa only [combine_add, combine_one] using hd (coordinate i + coordinate j)
  · simpa only [combine_sub, combine_one] using hd (coordinate i - coordinate j)
  · simpa only [combine_add, combine_smul, combine_one] using
      hd (coordinate i + Complex.I • coordinate j)
  simpa only [combine_sub, combine_smul, combine_one] using
    hd (coordinate i - Complex.I • coordinate j)


/-- **Packing bound.** If all combinations in a Hilbert--Schmidt
orthonormal frame have trace-norm deficit at most `e`, the right
space can fall short of the direct-sum dimension by at most
`24 * |I|² * e` levels. -/
theorem Frame.packing (hf : Frame B) {e : ℝ} (hd : ∀ a, Deficit (combine B a) e) :
    (Fintype.card I : ℝ) * Fintype.card Y ≤
      Fintype.card R + 24 * (Fintype.card I : ℝ) ^ 2 * e := by
  classical
  obtain ⟨k, hk, W, hw, hsw⟩ := kernel (stack B)
  let P := W * Wᴴ
  let G := (Fintype.card Y : ℂ) • ((stack B)ᴴ * stack B) - 1
  have he : ‖P‖ ≤ 1 := by
    have hw' : ‖W‖ ≤ 1 := IsIsometry.l2_opNorm_le_one (show W.IsIsometry from hw)
    exact l2_opNorm_mul_le_one _ _ hw' (by rwa [l2_opNorm_conjTranspose])
  have ht : P.trace = (k : ℂ) := by
    rw [show P = W * Wᴴ from rfl, trace_mul_comm, hw, trace_one, Fintype.card_fin]
  have hm : frobeniusNormSq P = k := by
    have hh : Pᴴ * P = P := by
      simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ, hw, Matrix.one_mul]
    rw [frobenius_gram, hh, ht, Complex.natCast_re]
  have hgp : G * P = -P := by
    have hz : (stack B) * P = 0 := by
      rw [show P = W * Wᴴ from rfl, ← Matrix.mul_assoc, hsw, Matrix.zero_mul]
    simp only [G, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hz,
      Matrix.mul_zero, smul_zero, Matrix.one_mul, zero_sub]
  have hsum : (k : ℝ) ≤ (Fintype.card I : ℝ) ^ 2 * (12 * e) + k / 2 := by
    calc
      _ = ‖(G * P).trace‖ := by rw [hgp, trace_neg, ht, norm_neg, Complex.norm_natCast]
      _ ≤ ∑ i, ∑ j, ‖(block G i j * block P j i).trace‖ := by
        rw [← block_trace]
        exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, (12 * e + frobeniusNormSq (block P j i) / 2) := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        unfold G
        rw [hf.block_eq]
        exact hf.test hd i j (block_norm he _ _)
      _ = _ := by
        simp only [sum_add_distrib, ← sum_div, block_mass, hm, sum_const, card_univ, nsmul_eq_mul]
        ring
  have hh : (Fintype.card I : ℝ) * Fintype.card Y ≤ Fintype.card R + (k : ℝ) := by
    rw [mul_comm]
    rw [Fintype.card_prod] at hk
    exact_mod_cast hk
  linarith only [hh, hsum]

end Packing
end Matrix.ProductIsometry
