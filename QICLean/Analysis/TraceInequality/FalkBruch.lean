/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.FalkBruchFunction
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import QICLean.Algebra.PartialTrace
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Duhamel inner product and the Falk–Bruch inequality

For a Hermitian matrix `H` the Duhamel form is
`(A, B) = ∫₀¹ Tr e^{-(1-s)H} A† e^{-sH} B ds`; divided by `Tr e^{-H}` it is the Duhamel inner
product. The Falk–Bruch inequality bounds the thermal expectation of `A†A + AA†` by `(A, A)` and
the thermal expectation of the double commutator `[A†, [H, A]]`.

In an eigenbasis of `H` all three quantities are sums over pairs `i, j` of `|Aᵢⱼ|²` times a
function of the eigenvalues `λᵢ, λⱼ`. The pairs with `λᵢ = λⱼ` do not contribute to the double
commutator. They are missing from the printed proof, which divides by `λⱼ - λᵢ`, and are treated
here with the help of the monotonicity of `Φ(s) - s`.

## Main definitions

* `Matrix.duhamelForm`: the Duhamel inner product multiplied by `Tr e^{-H}`.

## Main results

* `Matrix.IsHermitian.falk_bruch`: the Falk–Bruch inequality.
* `Matrix.IsHermitian.falk_bruch_sqrt`: its corollary with the square root.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, equation `def Duh inner`, Lemma `lem FB`, Corollary `cor FB`.
* H. Falk and L. W. Bruch, Phys. Rev. 180 (1969) 442.
-/

@[expose] public section

open Matrix NormedSpace

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Duhamel form `(A, B) = ∫₀¹ Tr e^{-(1-s)H} A† e^{-sH} B ds`, equal to `Tr e^{-H}` times the
Duhamel inner product of arXiv:2204.12896, equation `def Duh inner`. -/
noncomputable def duhamelForm (H A B : Matrix n n ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, (exp (-(1 - s) • H) * Aᴴ * exp (-s • H) * B).trace

/-- The double commutator `[A†, [H, A]]`. -/
def doubleCommutator (H A : Matrix n n ℂ) : Matrix n n ℂ :=
  Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ

/-- The Duhamel form does not change under a relabelling of the indices. -/
theorem duhamelForm_submatrix_equiv {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ n)
    (H A B : Matrix n n ℂ) :
    duhamelForm (H.submatrix e e) (A.submatrix e e) (B.submatrix e e) = duhamelForm H A B := by
  let φ := reindexAlgEquiv ℂ ℂ e.symm
  have hexp : ∀ X : Matrix n n ℂ, NormedSpace.exp (φ X) = φ (NormedSpace.exp X) := fun X ↦ by
    open scoped Matrix.Norms.Operator in
    let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact (NormedSpace.map_exp φ φ.toLinearMap.continuous_of_finiteDimensional X).symm
  have hstar : ∀ X : Matrix n n ℂ, (φ X)ᴴ = φ Xᴴ := fun X ↦ rfl
  have hsmul : ∀ (t : ℝ) (X : Matrix n n ℂ), t • φ X = φ (t • X) := fun t X ↦ rfl
  have htr : ∀ X : Matrix n n ℂ, (φ X).trace = X.trace := fun X ↦ trace_submatrix_equiv e X
  change duhamelForm (φ H) (φ A) (φ B) = _
  simp only [duhamelForm, hstar, hsmul, hexp, ← map_mul, htr]

private theorem continuous_exp_smul (H : Matrix n n ℂ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • H) := by
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

theorem continuous_duhamelForm_integrand (H A B : Matrix n n ℂ) : Continuous fun s : ℝ ↦
    (NormedSpace.exp (-(1 - s) • H) * Aᴴ * NormedSpace.exp (-s • H) * B).trace := by
  have h1 := (continuous_exp_smul H).comp (g := fun s : ℝ ↦ NormedSpace.exp (s • H))
    (f := fun t : ℝ ↦ -(1 - t)) (by fun_prop)
  have h2 := (continuous_exp_smul H).comp (g := fun s : ℝ ↦ NormedSpace.exp (s • H))
    (f := fun t : ℝ ↦ -t) (by fun_prop)
  exact (((h1.matrix_mul continuous_const).matrix_mul h2).matrix_mul continuous_const).matrix_trace

/-- The Duhamel form of real linear combinations. -/
theorem duhamelForm_sum_smul {ι : Type*} (s : Finset ι) (H : Matrix n n ℂ) (v u : ι → ℝ)
    (A B : ι → Matrix n n ℂ) :
    duhamelForm H (∑ i ∈ s, (v i : ℂ) • A i) (∑ j ∈ s, (u j : ℂ) • B j) =
      ∑ i ∈ s, ∑ j ∈ s, ((v i * u j : ℝ) : ℂ) * duhamelForm H (A i) (B j) := by
  have h : ∀ t : ℝ, (NormedSpace.exp (-(1 - t) • H) * (∑ i ∈ s, (v i : ℂ) • A i)ᴴ *
      NormedSpace.exp (-t • H) * ∑ j ∈ s, (u j : ℂ) • B j).trace =
      ∑ i ∈ s, ∑ j ∈ s, ((v i * u j : ℝ) : ℂ) * (NormedSpace.exp (-(1 - t) • H) * (A i)ᴴ *
        NormedSpace.exp (-t • H) * B j).trace := fun t ↦ by
    simp only [conjTranspose_sum, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum, trace_smul,
      smul_eq_mul, Finset.mul_sum, Complex.ofReal_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hc : ∀ i j, Continuous fun t : ℝ ↦ ((v i * u j : ℝ) : ℂ) *
      (NormedSpace.exp (-(1 - t) • H) * (A i)ᴴ * NormedSpace.exp (-t • H) * B j).trace :=
    fun i j ↦ continuous_const.mul (continuous_duhamelForm_integrand H (A i) (B j))
  simp only [duhamelForm, h]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (continuous_finsetSum _ fun j _ ↦ hc i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hc i j).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _

namespace IsHermitian

variable {H : Matrix n n ℂ}

/-- The entries of `A` in an eigenbasis of `H`. -/
private noncomputable def coord (hH : H.IsHermitian) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A * (hH.eigenvectorUnitary : Matrix n n ℂ)

private theorem eigenvector_mul_star (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
  Unitary.coe_mul_star_self hH.eigenvectorUnitary

private theorem star_mul_eigenvector (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.coe_star_mul_self hH.eigenvectorUnitary

private theorem coord_mul (hH : H.IsHermitian) (A B : Matrix n n ℂ) :
    coord hH (A * B) = coord hH A * coord hH B := by
  simp only [coord]
  calc _ = (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A * 1 * B *
        (hH.eigenvectorUnitary : Matrix n n ℂ) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [← eigenvector_mul_star hH]; simp only [Matrix.mul_assoc]

private theorem trace_coord (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    (coord hH A).trace = A.trace := by
  rw [coord, trace_mul_comm, ← Matrix.mul_assoc, eigenvector_mul_star, Matrix.one_mul]

private theorem coord_conjTranspose (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    coord hH Aᴴ = (coord hH A)ᴴ := by
  simp only [coord, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem coord_self (hH : H.IsHermitian) :
    coord hH H = diagonal fun i ↦ (hH.eigenvalues i : ℂ) := by
  have h : H = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  rw [coord]
  nth_rewrite 2 [h]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, star_mul_eigenvector, Matrix.mul_one,
    ← Matrix.mul_assoc, star_mul_eigenvector, Matrix.one_mul]

private theorem coord_exp (hH : H.IsHermitian) (t : ℝ) :
    coord hH (NormedSpace.exp (t • H)) =
      diagonal fun i ↦ ((Real.exp (t * hH.eigenvalues i) : ℝ) : ℂ) := by
  have hU : IsUnit (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
    ⟨⟨_, _, star_mul_eigenvector hH, eigenvector_mul_star hH⟩, rfl⟩
  have hinv : ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ)⁻¹ = hH.eigenvectorUnitary :=
    inv_eq_right_inv (star_mul_eigenvector hH)
  have h := Matrix.exp_conj _ (t • H) hU
  rw [hinv] at h
  have hd : (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (t • H) * hH.eigenvectorUnitary =
      diagonal fun i ↦ ((t * hH.eigenvalues i : ℝ) : ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    change t • coord hH H = _
    rw [coord_self, ← diagonal_smul]
    congr 1; funext i; simp
  rw [coord, ← h, hd, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]

private theorem trace_diagonal_mul (d e : n → ℝ) (a : Matrix n n ℂ) :
    (diagonal (fun i ↦ (d i : ℂ)) * aᴴ * diagonal (fun i ↦ (e i : ℂ)) * a).trace =
      ((∑ i, ∑ j, ‖a i j‖ ^ 2 * (d j * e i) : ℝ) : ℂ) := by
  rw [Finset.sum_comm, trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_diagonal, diagonal_mul, conjTranspose_apply]
  have h : star (a i j) * a i j = ((‖a i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  push_cast at h ⊢
  linear_combination (d j * e i : ℂ) * h

/-- The trace of `X A† Y A` when `X, Y` are diagonal in the eigenbasis of `H`. -/
private theorem trace_mul_eq_sum (hH : H.IsHermitian) (A : Matrix n n ℂ) {X Y : Matrix n n ℂ}
    {d e : n → ℝ} (hX : coord hH X = diagonal fun i ↦ (d i : ℂ))
    (hY : coord hH Y = diagonal fun i ↦ (e i : ℂ)) :
    (X * Aᴴ * Y * A).trace = ((∑ i, ∑ j, ‖coord hH A i j‖ ^ 2 * (d j * e i) : ℝ) : ℂ) := by
  rw [← trace_coord hH, coord_mul, coord_mul, coord_mul, coord_conjTranspose, hX, hY,
    trace_diagonal_mul]

private theorem duhamelForm_eq_sum (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    duhamelForm H A A = ((∑ i, ∑ j, ‖coord hH A i j‖ ^ 2 * ∫ s in (0 : ℝ)..1,
      Real.exp (-(1 - s) * hH.eigenvalues j) * Real.exp (-s * hH.eigenvalues i) : ℝ) : ℂ) := by
  have h : ∀ s : ℝ, (NormedSpace.exp (-(1 - s) • H) * Aᴴ * NormedSpace.exp (-s • H) * A).trace =
      ((∑ i, ∑ j, ‖coord hH A i j‖ ^ 2 * (Real.exp (-(1 - s) * hH.eigenvalues j) *
        Real.exp (-s * hH.eigenvalues i)) : ℝ) : ℂ) := fun s ↦
    trace_mul_eq_sum hH A (coord_exp hH _) (coord_exp hH _)
  simp only [duhamelForm, h, intervalIntegral.integral_ofReal]
  have hc : ∀ i j, Continuous fun s : ℝ ↦ ‖coord hH A i j‖ ^ 2 *
      (Real.exp (-(1 - s) * hH.eigenvalues j) * Real.exp (-s * hH.eigenvalues i)) :=
    fun i j ↦ by fun_prop
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (continuous_finsetSum _ fun j _ ↦ hc i j).intervalIntegrable _ _]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hc i j).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _

private theorem coord_one (hH : H.IsHermitian) :
    coord hH 1 = diagonal fun _ ↦ ((1 : ℝ) : ℂ) := by
  rw [coord, Matrix.mul_one, star_mul_eigenvector, Complex.ofReal_one, diagonal_one]

private theorem coord_exp_neg (hH : H.IsHermitian) : coord hH (NormedSpace.exp (-H)) =
    diagonal fun i ↦ ((Real.exp (-hH.eigenvalues i) : ℝ) : ℂ) := by
  simpa using coord_exp hH (-1)

private theorem coord_mul_exp (hH : H.IsHermitian) : coord hH (H * NormedSpace.exp (-H)) =
    diagonal fun i ↦ ((hH.eigenvalues i * Real.exp (-hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [coord_mul, coord_self, coord_exp_neg, diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

private theorem coord_exp_mul (hH : H.IsHermitian) : coord hH (NormedSpace.exp (-H) * H) =
    diagonal fun i ↦ ((Real.exp (-hH.eigenvalues i) * hH.eigenvalues i : ℝ) : ℂ) := by
  rw [coord_mul, coord_self, coord_exp_neg, diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

private theorem re_trace_anticommutator (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    ((Aᴴ * A + A * Aᴴ) * NormedSpace.exp (-H)).trace.re = ∑ i, ∑ j, ‖coord hH A i j‖ ^ 2 *
      (Real.exp (-hH.eigenvalues j) + Real.exp (-hH.eigenvalues i)) := by
  have h : ((Aᴴ * A + A * Aᴴ) * NormedSpace.exp (-H)).trace =
      (NormedSpace.exp (-H) * Aᴴ * 1 * A).trace + (1 * Aᴴ * NormedSpace.exp (-H) * A).trace := by
    rw [Matrix.add_mul, trace_add, Matrix.mul_one, Matrix.one_mul,
      trace_mul_comm (Aᴴ * A), Matrix.mul_assoc A, trace_mul_comm A, Matrix.mul_assoc _ Aᴴ]
  rw [h, trace_mul_eq_sum hH A (coord_exp_neg hH) (coord_one hH),
    trace_mul_eq_sum hH A (coord_one hH) (coord_exp_neg hH), ← Complex.ofReal_add,
    Complex.ofReal_re, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem re_trace_doubleCommutator (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    (doubleCommutator H A * NormedSpace.exp (-H)).trace.re =
      ∑ i, ∑ j, ‖coord hH A i j‖ ^ 2 * ((hH.eigenvalues j - hH.eigenvalues i) *
        (Real.exp (-hH.eigenvalues i) - Real.exp (-hH.eigenvalues j))) := by
  set E := NormedSpace.exp (-H) with hE
  have h : (doubleCommutator H A * E).trace = (E * Aᴴ * H * A).trace -
      ((H * E) * Aᴴ * 1 * A).trace - (1 * Aᴴ * (E * H) * A).trace + (H * Aᴴ * E * A).trace := by
    have h1 : (Aᴴ * (H * A) * E).trace = (E * Aᴴ * H * A).trace := by
      rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    have h2 : (Aᴴ * (A * H) * E).trace = ((H * E) * Aᴴ * 1 * A).trace := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (Aᴴ * A), trace_mul_comm, Matrix.mul_one,
        ← Matrix.mul_assoc]
    have h3 : (H * A * Aᴴ * E).trace = (1 * Aᴴ * (E * H) * A).trace := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc H A, trace_mul_comm H, Matrix.mul_assoc A,
        trace_mul_comm A, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    have h4 : (A * H * Aᴴ * E).trace = (H * Aᴴ * E * A).trace := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc A H, trace_mul_comm A]
      simp only [Matrix.mul_assoc]
    rw [doubleCommutator, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul (H * A), Matrix.sub_mul,
      Matrix.sub_mul (H * A * Aᴴ), trace_sub, trace_sub, trace_sub, h1, h2, h3, h4]
    ring
  rw [h, trace_mul_eq_sum hH A (coord_exp_neg hH) (coord_self hH),
    trace_mul_eq_sum hH A (coord_mul_exp hH) (coord_one hH),
    trace_mul_eq_sum hH A (coord_one hH) (coord_exp_mul hH),
    trace_mul_eq_sum hH A (coord_self hH) (coord_exp_neg hH), ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_re, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### The logarithmic mean of two Boltzmann weights -/

/-- The integral `∫₀¹ e^{-(1-s)y} e^{-sx} ds`. -/
private noncomputable def logMean (x y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.exp (-(1 - s) * y) * Real.exp (-s * x)

private theorem logMean_mul (x y : ℝ) :
    logMean x y * (y - x) = Real.exp (-x) - Real.exp (-y) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 - s) * y + -s * x))
      (Real.exp (-(1 - s) * y) * Real.exp (-s * x) * (y - x)) s := fun s _ ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ -(1 - s) * y + -s * x) (y - x) s := by
      have h1 := (((hasDerivAt_id' s).const_sub 1).neg.mul_const y).add
        ((hasDerivAt_id' s).neg.mul_const x)
      refine h1.congr_deriv (by ring)
    refine h.exp.congr_deriv ?_
    rw [Real.exp_add]
  rw [logMean, ← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp

private theorem min_le_logMean (x y : ℝ) :
    min (Real.exp (-x)) (Real.exp (-y)) ≤ logMean x y := by
  have h : ∫ _ in (0 : ℝ)..1, min (Real.exp (-x)) (Real.exp (-y)) ≤ logMean x y := by
    refine intervalIntegral.integral_mono_on zero_le_one (by simp)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs ↦ ?_
    rw [← Real.exp_add, ← Real.exp_monotone.map_min]
    refine Real.exp_le_exp.mpr ?_
    have h1 := min_le_left (-x) (-y)
    have h2 := min_le_right (-x) (-y)
    nlinarith [mul_le_mul_of_nonneg_left h1 hs.1,
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hs.2)]
  simpa using h

private theorem logMean_nonneg (x y : ℝ) : 0 ≤ logMean x y :=
  (by positivity : 0 ≤ min (Real.exp (-x)) (Real.exp (-y))).trans (min_le_logMean x y)

/-- The Duhamel form is nonnegative on the diagonal. -/
theorem duhamelForm_self_nonneg (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    0 ≤ (duhamelForm H A A).re := by
  rw [duhamelForm_eq_sum hH, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (logMean_nonneg _ _)

/-- The thermal expectation of the double commutator `[A†, [H, A]]` is nonnegative
(arXiv:2204.12896, equation `double comm`). -/
theorem re_trace_doubleCommutator_nonneg (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    0 ≤ (doubleCommutator H A * NormedSpace.exp (-H)).trace.re := by
  rw [re_trace_doubleCommutator hH]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) ?_
  rw [← logMean_mul]
  nlinarith [mul_nonneg (logMean_nonneg (hH.eigenvalues i) (hH.eigenvalues j))
    (sq_nonneg (hH.eigenvalues j - hH.eigenvalues i))]

/-- **The Falk–Bruch inequality with the square root** (arXiv:2204.12896, Corollary `cor FB`):
`½ ⟨A†A + AA†⟩ ≤ ½ √((A,A) ⟨[A†,[H,A]]⟩) + (A,A)`, multiplied by `Tr e^{-H}`. -/
theorem falk_bruch_sqrt (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    ((Aᴴ * A + A * Aᴴ) * NormedSpace.exp (-H)).trace.re / 2 ≤
      √((duhamelForm H A A).re * (doubleCommutator H A * NormedSpace.exp (-H)).trace.re) / 2 +
        (duhamelForm H A A).re := by
  rw [re_trace_anticommutator hH, duhamelForm_eq_sum hH, re_trace_doubleCommutator hH,
    Complex.ofReal_re]
  simp only [← Fintype.sum_prod_type']
  set x := hH.eigenvalues
  set w : n × n → ℝ := fun p ↦ ‖coord hH A p.1 p.2‖ ^ 2
  set l : n × n → ℝ := fun p ↦ logMean (x p.1) (x p.2)
  set c : n × n → ℝ := fun p ↦ (x p.2 - x p.1) * (Real.exp (-x p.1) - Real.exp (-x p.2))
  have hw : ∀ p, 0 ≤ w p := fun p ↦ sq_nonneg _
  have hl : ∀ p, 0 ≤ l p := fun p ↦ logMean_nonneg _ _
  have hlc : ∀ p, l p * c p = (Real.exp (-x p.1) - Real.exp (-x p.2)) ^ 2 := fun p ↦ by
    simp only [l, c, ← logMean_mul]; ring
  have hc : ∀ p, 0 ≤ c p := fun p ↦ by
    have : c p = l p * (x p.2 - x p.1) ^ 2 := by simp only [l, c, ← logMean_mul]; ring
    rw [this]; exact mul_nonneg (hl p) (sq_nonneg _)
  change (∑ p, w p * (Real.exp (-x p.2) + Real.exp (-x p.1))) / 2 ≤
    √((∑ p, w p * l p) * ∑ p, w p * c p) / 2 + ∑ p, w p * l p
  have h1 : ∑ p, w p * |Real.exp (-x p.1) - Real.exp (-x p.2)| ≤
      √((∑ p, w p * l p) * ∑ p, w p * c p) := by
    rw [Real.sqrt_mul (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p) (hl p))]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_))
      (Real.sum_sqrt_mul_sqrt_le Finset.univ (fun p ↦ mul_nonneg (hw p) (hl p))
        fun p ↦ mul_nonneg (hw p) (hc p))
    rw [← Real.sqrt_mul (mul_nonneg (hw p) (hl p)), mul_mul_mul_comm, hlc, ← sq,
      ← mul_pow, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (hw p)]
  have h2 : ∑ p, w p * (Real.exp (-x p.2) + Real.exp (-x p.1)) ≤
      ∑ p, w p * |Real.exp (-x p.1) - Real.exp (-x p.2)| + 2 * ∑ p, w p * l p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have h := min_le_logMean (x p.1) (x p.2)
    have h' : Real.exp (-x p.2) + Real.exp (-x p.1) ≤
        |Real.exp (-x p.1) - Real.exp (-x p.2)| + 2 * l p := by
      rw [min_def] at h
      split_ifs at h with hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; simp only [l]; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp hle).le)]; simp only [l]; linarith
    calc _ ≤ w p * (|Real.exp (-x p.1) - Real.exp (-x p.2)| + 2 * l p) := by gcongr
      _ = _ := by ring
  linarith

private theorem logMean_mul_falkBruchFun {x y : ℝ} (h : x ≠ y) :
    logMean x y * (y - x) ^ 2 * Real.falkBruchFun (4 / (y - x) ^ 2) =
      2 * (Real.exp (-y) + Real.exp (-x)) := by
  have ht : y - x ≠ 0 := sub_ne_zero.mpr h.symm
  have hs : Real.sinh ((y - x) / 2) ≠ 0 := by
    rw [ne_eq, Real.sinh_eq_zero]; exact div_ne_zero ht two_ne_zero
  have hsqrt : √(4 / (y - x) ^ 2) = 2 / |y - x| := by
    rw [show 4 / (y - x) ^ 2 = (2 / |y - x|) ^ 2 by rw [div_pow, sq_abs]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hΦ : Real.falkBruchFun (4 / (y - x) ^ 2) =
      2 / (y - x) * (Real.cosh ((y - x) / 2) / Real.sinh ((y - x) / 2)) := by
    rw [Real.falkBruchFun, hsqrt, one_div_div]
    rcases abs_cases (y - x) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    rw [neg_div, Real.cosh_neg, Real.sinh_neg, div_neg, div_neg]; ring
  have e1 : Real.exp (-x) = Real.exp (-(x + y) / 2) * Real.exp ((y - x) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-y) = Real.exp (-(x + y) / 2) * Real.exp (-((y - x) / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : logMean x y * (y - x) ^ 2 * (2 / (y - x) *
      (Real.cosh ((y - x) / 2) / Real.sinh ((y - x) / 2))) = logMean x y * (y - x) *
        (2 * (Real.cosh ((y - x) / 2) / Real.sinh ((y - x) / 2))) := by field_simp
  rw [hΦ, h3, logMean_mul, e1, e2]
  have h1 : Real.exp ((y - x) / 2) - Real.exp (-((y - x) / 2)) = 2 * Real.sinh ((y - x) / 2) := by
    rw [Real.sinh_eq]; ring
  have h2 : Real.exp (-((y - x) / 2)) + Real.exp ((y - x) / 2) = 2 * Real.cosh ((y - x) / 2) := by
    rw [Real.cosh_eq]; ring
  rw [← mul_sub, ← mul_add, h1, h2]
  field_simp

/-- **The Falk–Bruch inequality** (arXiv:2204.12896, Lemma `lem FB`): for a Hermitian matrix `H`
and any matrix `A` with `⟨[A†,[H,A]]⟩ ≠ 0`,
`2⟨A†A + AA†⟩ / ⟨[A†,[H,A]]⟩ ≤ Φ(4(A,A) / ⟨[A†,[H,A]]⟩)` with `Φ(s) = √s coth(1/√s)`. The
common normalization `Tr e^{-H}` of the thermal expectations and of the Duhamel inner product
cancels in the quotients and is left out. -/
theorem falk_bruch (hH : H.IsHermitian) (A : Matrix n n ℂ)
    (h0 : (doubleCommutator H A * NormedSpace.exp (-H)).trace.re ≠ 0) :
    2 * ((Aᴴ * A + A * Aᴴ) * NormedSpace.exp (-H)).trace.re /
        (doubleCommutator H A * NormedSpace.exp (-H)).trace.re ≤
      Real.falkBruchFun (4 * (duhamelForm H A A).re /
        (doubleCommutator H A * NormedSpace.exp (-H)).trace.re) := by
  classical
  have hpos := (re_trace_doubleCommutator_nonneg hH A).lt_of_ne' h0
  revert hpos
  rw [re_trace_anticommutator hH, duhamelForm_eq_sum hH, re_trace_doubleCommutator hH,
    Complex.ofReal_re]
  simp only [← Fintype.sum_prod_type']
  set x := hH.eigenvalues
  set w : n × n → ℝ := fun p ↦ ‖coord hH A p.1 p.2‖ ^ 2
  set l : n × n → ℝ := fun p ↦ logMean (x p.1) (x p.2)
  set c : n × n → ℝ := fun p ↦ w p * (l p * (x p.2 - x p.1) ^ 2) with hcdef
  have hw : ∀ p, 0 ≤ w p := fun p ↦ sq_nonneg _
  have hl : ∀ p, 0 ≤ l p := fun p ↦ logMean_nonneg _ _
  have hc : ∀ p, 0 ≤ c p := fun p ↦ mul_nonneg (hw p) (mul_nonneg (hl p) (sq_nonneg _))
  have hC : ∑ p : n × n, w p * ((x p.2 - x p.1) * (Real.exp (-x p.1) - Real.exp (-x p.2))) =
      ∑ p, c p := Finset.sum_congr rfl fun p _ ↦ by
    simp only [c, l, ← logMean_mul]; ring
  change 0 < ∑ p : n × n, w p * ((x p.2 - x p.1) * (Real.exp (-x p.1) - Real.exp (-x p.2))) →
    2 * (∑ p, w p * (Real.exp (-x p.2) + Real.exp (-x p.1))) /
      (∑ p : n × n, w p * ((x p.2 - x p.1) * (Real.exp (-x p.1) - Real.exp (-x p.2)))) ≤
      Real.falkBruchFun (4 * (∑ p, w p * l p) /
        ∑ p : n × n, w p * ((x p.2 - x p.1) * (Real.exp (-x p.1) - Real.exp (-x p.2))))
  rw [hC]
  intro hpos
  set C := ∑ p, c p
  set s : n × n → ℝ := fun p ↦ 4 / (x p.2 - x p.1) ^ 2
  -- the pairs with equal eigenvalues
  set m : ℝ := ∑ p : n × n, if x p.1 = x p.2 then w p * l p else 0
  have hm : 0 ≤ m := Finset.sum_nonneg fun p _ ↦ by
    split_ifs
    · exact mul_nonneg (hw p) (hl p)
    · exact le_rfl
  have hs : ∀ p, 0 ≤ s p := fun p ↦ by positivity
  have hJ := Real.concaveOn_falkBruchFun.le_map_sum (t := Finset.univ) (w := fun p ↦ c p / C)
    (p := s) (fun p _ ↦ div_nonneg (hc p) hpos.le)
    (by rw [← Finset.sum_div, div_self hpos.ne']) (fun p _ ↦ hs p)
  simp only [smul_eq_mul] at hJ
  have hsum1 : ∑ p, c p / C * s p + 4 * m / C = 4 * (∑ p, w p * l p) / C := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
    congr 1
    simp only [m, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : x p.1 = x p.2
    · simp [c, hp]
    · have : x p.2 - x p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
      simp only [c, s, hp, ite_false]; field_simp; ring
  have hsum2 : ∑ p, c p / C * Real.falkBruchFun (s p) + 4 * m / C =
      2 * (∑ p, w p * (Real.exp (-x p.2) + Real.exp (-x p.1))) / C := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
    congr 1
    simp only [m, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : x p.1 = x p.2
    · have h1 : l p = Real.exp (-x p.2) := by
        have : ∀ s : ℝ, -(1 - s) * x p.2 + -s * x p.2 = -x p.2 := fun s ↦ by ring
        simp only [l, hp, logMean, ← Real.exp_add, this]
        simp
      simp only [c, hp, h1, ite_true]; ring
    · have h1 := logMean_mul_falkBruchFun hp
      simp only [c, l, s, hp, ite_false]
      linear_combination w p * h1
  rw [← hsum1, ← hsum2]
  exact (by gcongr : _ ≤ Real.falkBruchFun (∑ p, c p / C * s p) + 4 * m / C).trans
    (Real.falkBruchFun_add_le (Finset.sum_nonneg fun p _ ↦
      mul_nonneg (div_nonneg (hc p) hpos.le) (hs p)) (by positivity))

end IsHermitian

end Matrix
