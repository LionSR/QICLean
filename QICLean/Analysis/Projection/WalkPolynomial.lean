/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Polynomials from products of two reflections

Let `a` and `b` be projections with `a b a = y a`, and let `q = (1 - 2b)(1 - 2a)`. Then
`a q^n a = T_n(2y - 1) a` with the Chebyshev polynomial `T_n`. If `y` has the eigenvalue `cos² φ`,
the powers of `q` have the phases `e^{± 2 i n φ}`, so an average over `O(1/√g)` powers suppresses
all eigenvalues of `y` in `[0, 1 - g]`, whereas powers of `y` itself need the exponent `O(1/g)`.
This is the quadratic amplification of a spectral gap by a quantum walk.

The average is a product of factors `(1 + q^n)/2`, each of which needs one control qubit.

## Main definitions

* `walkPoly` — the polynomial `∑ c_n T_n(2X - 1)` for `∑ c_n X^n`.
* `averagePoly m r` — the polynomial `(2^{-m} ∑_{j < 2^m} X^j)^r` as a product of averages.

## Main results

* `mul_aeval_mul_eq` — polynomials of the product of two reflections.
* `abs_eval_walkPoly_averagePoly_le` — the bound on `[0, 1 - g]`.
* `norm_aeval_apply_sub_le` — polynomials of an operator with a gap.
-/

@[expose] public section

open Polynomial
open scoped InnerProductSpace

/-- The polynomial `∑ c_n T_n(2X - 1)` for `g = ∑ c_n X^n`. -/
noncomputable def walkPoly (g : ℝ[X]) : ℝ[X] :=
  ∑ n ∈ Finset.range (g.natDegree + 1), C (g.coeff n) * (Chebyshev.T ℝ n).comp (2 * X - 1)

theorem natDegree_walkPoly_le (g : ℝ[X]) : (walkPoly g).natDegree ≤ g.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  have h1 : (2 * X - 1 : ℝ[X]).natDegree ≤ 1 := by
    have : (2 * X - 1 : ℝ[X]) = C 2 * X + C (-1) := by
      rw [C_ofNat, C_neg, C_1, sub_eq_add_neg]
    rw [this]; exact natDegree_linear_le
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left n h1).trans (by have := Finset.mem_range.mp hn; omega)

/-- On `[0, 1]` the polynomial is the real part of `g` on the unit circle. -/
theorem eval_walkPoly_cos (g : ℝ[X]) (θ : ℝ) :
    (walkPoly g).eval ((1 + Real.cos θ) / 2) = (aeval (Complex.exp (θ * Complex.I)) g).re := by
  rw [walkPoly, eval_finsetSum, aeval_eq_sum_range, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h1 : (2 * X - 1 : ℝ[X]).eval ((1 + Real.cos θ) / 2) = Real.cos θ := by
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_one]; ring
  rw [eval_mul, eval_C, eval_comp, h1, Chebyshev.T_real_cos, Complex.smul_re, smul_eq_mul,
    ← Complex.exp_natCast_mul]
  congr 1
  have : (n : ℂ) * (θ * Complex.I) = ((n * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]; simp

section Algebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

private theorem mul_pow_mul_eq {a b y : R} (ha : a * a = a) (hb : b * b = b)
    (hab : a * b * a = y * a) (n : ℕ) :
    a * ((1 - 2 * b) * (1 - 2 * a)) ^ n * a = aeval (2 * y - 1) (Chebyshev.T ℝ n) * a := by
  set q := (1 - 2 * b) * (1 - 2 * a) with hq
  set q' := (1 - 2 * a) * (1 - 2 * b) with hq'
  have hr : ∀ x : R, x * x = x → (1 - 2 * x) * (1 - 2 * x) = 1 := fun x hx ↦ by
    have e : (1 - 2 * x) * (1 - 2 * x) = 1 - 4 * x + 4 * (x * x) := by noncomm_ring
    rw [e, hx, sub_add_cancel]
  have hra := hr a ha
  have hrb := hr b hb
  have hqq : q' * q = 1 := by
    rw [hq, hq', mul_assoc, ← mul_assoc (1 - 2 * b), hrb, one_mul, hra]
  have hsum : a * (q + q') = 2 * (2 * y - 1) * a := by
    have e : a * (q + q') =
        2 * a - 4 * (a * a) - 4 * (a * b) + 4 * (a * a * b) + 4 * (a * b * a) := by
      rw [hq, hq']; noncomm_ring
    rw [e, ha, hab]; noncomm_ring
  have hrec : ∀ n, a * q ^ (n + 2) * a =
      2 * (2 * y - 1) * (a * q ^ (n + 1) * a) - a * q ^ n * a := by
    intro n
    have e : q ^ (n + 2) = (q + q') * q ^ (n + 1) - q ^ n := by
      rw [add_mul, pow_succ' q n, ← mul_assoc q', hqq, one_mul, pow_succ' q (n + 1), pow_succ' q n]
      abel
    rw [e, mul_sub, ← mul_assoc, hsum]; noncomm_ring
  induction n using Nat.twoStepInduction with
  | zero => simp [ha]
  | one =>
    have e : a * q ^ 1 * a =
        a * a - 2 * (a * (a * a)) - 2 * (a * b * a) + 4 * (a * b * (a * a)) := by
      rw [hq]; noncomm_ring
    rw [e, ha, ha, hab]
    simp only [Nat.cast_one, Chebyshev.T_one, aeval_X]
    noncomm_ring
  | more n ih1 ih2 =>
    rw [hrec, ih1, ih2]
    push_cast
    rw [Chebyshev.T_add_two]
    simp only [map_sub, map_mul, map_ofNat, aeval_X]
    noncomm_ring

/-- **Polynomials of a product of two reflections.** For projections `a` and `b` with
`a b a = y a`, the compression of `g((1 - 2b)(1 - 2a))` to `a` is `walkPoly g` of `y`. -/
theorem mul_aeval_mul_eq {a b y : R} (ha : a * a = a) (hb : b * b = b)
    (hab : a * b * a = y * a) (g : ℝ[X]) :
    a * aeval ((1 - 2 * b) * (1 - 2 * a)) g * a = aeval y (walkPoly g) * a := by
  rw [walkPoly, map_sum, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, mul_pow_mul_eq ha hb hab, map_mul, aeval_C, aeval_comp,
    mul_assoc, ← Algebra.smul_def, map_sub, map_mul, aeval_X, map_one, map_ofNat]

end Algebra

/-! ### Averages of powers -/

/-- The exponents of the factors. -/
def averageExponents (m r : ℕ) : List ℕ := (List.replicate r ((List.range m).map (2 ^ ·))).flatten

theorem length_averageExponents (m r : ℕ) : (averageExponents m r).length = r * m := by
  simp [averageExponents, List.length_flatten]

private theorem sum_two_pow (m : ℕ) : ((List.range m).map (2 ^ ·)).sum + 1 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_succ]; omega

theorem sum_averageExponents_le (m r : ℕ) : (averageExponents m r).sum ≤ r * 2 ^ m := by
  induction r with
  | zero => simp [averageExponents]
  | succ r ih =>
    have := sum_two_pow m
    rw [averageExponents, List.replicate_succ, List.flatten_cons, List.sum_append, Nat.succ_mul]
    change _ + (averageExponents m r).sum ≤ _
    omega

theorem one_le_of_mem_averageExponents {m r n : ℕ} (h : n ∈ averageExponents m r) : 1 ≤ n := by
  obtain ⟨l, h1, h2⟩ := List.mem_flatten.mp h
  rw [List.eq_of_mem_replicate h1] at h2
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp h2
  exact Nat.one_le_two_pow

/-- The product of the averages `(1 + X^n)/2` over the exponents of a list. -/
noncomputable def averagePoly (l : List ℕ) : ℝ[X] := (l.map fun n ↦ C (1 / 2) * (1 + X ^ n)).prod

theorem natDegree_averagePoly_le (l : List ℕ) : (averagePoly l).natDegree ≤ l.sum := by
  induction l with
  | nil => simp [averagePoly]
  | cons n l ih =>
    rw [averagePoly, List.map_cons, List.prod_cons, List.sum_cons]
    refine natDegree_mul_le.trans (Nat.add_le_add ((natDegree_C_mul_le _ _).trans ?_) ih)
    refine (natDegree_add_le _ _).trans ?_
    simp

/-- A single average with the exponent `1` corresponds to the polynomial `X`. -/
theorem eval_walkPoly_averagePoly_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (walkPoly (averagePoly [1])).eval u = u := by
  have hθ : Real.cos (Real.arccos (2 * u - 1)) = 2 * u - 1 :=
    Real.cos_arccos (by linarith) (by linarith)
  have e : u = (1 + Real.cos (Real.arccos (2 * u - 1))) / 2 := by rw [hθ]; ring
  conv_lhs => rw [e]
  rw [eval_walkPoly_cos]
  have h2 : aeval (Complex.exp (Real.arccos (2 * u - 1) * Complex.I)) (averagePoly [1]) =
      1 / 2 * (1 + Complex.exp (Real.arccos (2 * u - 1) * Complex.I)) := by
    simp [averagePoly]
  rw [h2, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
    Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, hθ]
  ring

theorem aeval_averagePoly {R : Type*} [Ring R] [Algebra ℝ R] (q : R) (l : List ℕ) :
    aeval q (averagePoly l) = (l.map fun n ↦ (1 / 2 : ℝ) • (1 + q ^ n)).prod := by
  rw [averagePoly, map_list_prod, List.map_map]
  congr 2
  funext n
  simp [Algebra.smul_def]

theorem averagePoly_append (l l' : List ℕ) :
    averagePoly (l ++ l') = averagePoly l * averagePoly l' := by simp [averagePoly]

private theorem aeval_block (z : ℂ) (m : ℕ) :
    aeval z (averagePoly ((List.range m).map (2 ^ ·))) * (2 ^ m * (1 - z)) = 1 - z ^ 2 ^ m := by
  induction m with
  | zero => simp [averagePoly]
  | succ m ih =>
    rw [List.range_succ, List.map_append, averagePoly_append, map_mul]
    have e : aeval z (averagePoly ([m].map (2 ^ ·))) = 1 / 2 * (1 + z ^ 2 ^ m) := by
      simp [averagePoly]
    have e' : z ^ 2 ^ (m + 1) = (z ^ 2 ^ m) ^ 2 := by rw [pow_succ 2 m, pow_mul]
    rw [e, e', pow_succ (2 : ℂ)]
    linear_combination (1 + z ^ 2 ^ m) * ih

/-- **The bound of the average.** If `1 ≤ 2^m η √g`, the polynomial is at most `η^r` in absolute
value on `[0, 1 - g]`. -/
theorem abs_eval_walkPoly_averagePoly_le {m r : ℕ} {g η x : ℝ} (hg : 0 < g) (hη : 0 ≤ η)
    (hm : 1 ≤ 2 ^ m * (η * √g)) (hx0 : 0 ≤ x) (hx : x ≤ 1 - g) :
    |(walkPoly (averagePoly (averageExponents m r))).eval x| ≤ η ^ r := by
  set θ := Real.arccos (2 * x - 1)
  have hθ : Real.cos θ = 2 * x - 1 := Real.cos_arccos (by linarith) (by linarith)
  have e : x = (1 + Real.cos θ) / 2 := by rw [hθ]; ring
  rw [e, eval_walkPoly_cos]
  refine (Complex.abs_re_le_norm _).trans ?_
  set z := Complex.exp (θ * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have h1z : 2 * √g ≤ ‖1 - z‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    have h1 : ‖1 - z‖ ^ 2 = 2 - 2 * Real.cos θ := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [z, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, mul_pow, Real.sq_sqrt hg.le, hθ]; linarith
  have hsg : 0 < √g := Real.sqrt_pos.mpr hg
  have hb : ‖aeval z (averagePoly ((List.range m).map (2 ^ ·)))‖ ≤ η := by
    have h2 := congrArg norm (aeval_block z m)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat] at h2
    have h3 : ‖1 - z ^ 2 ^ m‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [norm_one, norm_pow, hz, one_pow]; norm_num)
    have h4 : (0 : ℝ) < 2 ^ m := by positivity
    set u := ‖aeval z (averagePoly ((List.range m).map (2 ^ ·)))‖
    have hu : 0 ≤ u := norm_nonneg _
    have h5 : u * (2 ^ m * (2 * √g)) ≤ 2 := by
      calc _ ≤ u * (2 ^ m * ‖1 - z‖) := by gcongr
        _ ≤ 2 := h2.trans_le h3
    have h6 : 0 < 2 ^ m * √g := by positivity
    have h7 : u * (2 ^ m * √g) ≤ η * (2 ^ m * √g) := by nlinarith
    exact le_of_mul_le_mul_right h7 h6
  induction r with
  | zero => simp [averageExponents, averagePoly]
  | succ r ih =>
    rw [averageExponents, List.replicate_succ, List.flatten_cons, averagePoly_append, map_mul,
      norm_mul, pow_succ']
    exact mul_le_mul hb ih (norm_nonneg _) hη

theorem eval_one_walkPoly_averagePoly (l : List ℕ) : (walkPoly (averagePoly l)).eval 1 = 1 := by
  have h := eval_walkPoly_cos (averagePoly l) 0
  rw [Real.cos_zero, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h
  rw [h, aeval_averagePoly]
  have : (l.map fun n ↦ (1 / 2 : ℝ) • (1 + Complex.exp ((0 : ℝ) * Complex.I) ^ n)) =
      l.map fun _ ↦ (1 : ℂ) := by
    refine List.map_congr_left fun n _ ↦ ?_
    simp [Complex.ext_iff]; norm_num
  rw [this]; simp

/-! ### Polynomials of an operator with a gap -/

section Gap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem aeval_apply_of_apply_eq_smul {Y : E →L[ℂ] E} {μ : ℝ} {x : E} (h : Y x = (μ : ℂ) • x)
    (p : ℝ[X]) : aeval Y p x = ((p.eval μ : ℝ) : ℂ) • x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, _root_.add_apply, hp, hq, eval_add, Complex.ofReal_add, add_smul]
  | monomial n c =>
    have hn : (Y ^ n) x = ((μ : ℂ) ^ n) • x := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
    rw [aeval_monomial, eval_monomial, ← Algebra.smul_def, _root_.smul_apply, hn]
    push_cast
    rw [mul_smul, Complex.coe_smul]

omit [FiniteDimensional ℂ E] in
/-- Polynomials respect an intertwining relation. -/
theorem aeval_apply_of_intertwines {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {Y : E →L[ℂ] E} {Y' : F →L[ℂ] F} {ι : E →ₗᵢ[ℂ] F} (h : ∀ x, Y' (ι x) = ι (Y x)) (p : ℝ[X])
    (x : E) : aeval Y' p (ι x) = ι (aeval Y p x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, _root_.add_apply, _root_.add_apply, hp, hq, map_add]
  | monomial n c =>
    have hn : (Y' ^ n) (ι x) = ι ((Y ^ n) x) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, h, mul_apply_eq_comp]
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      _root_.smul_apply, _root_.smul_apply, hn, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]

/-- **Polynomials of an operator with a gap.** Let the symmetric operator `Y` fix the unit vector
`v` and let `0 ≤ ⟨x, Y x⟩ ≤ (1 - g) ‖x‖²` on its complement. If `p(1) = 1` and `|p| ≤ η` on
`[0, 1 - g]`, then `p(Y)` is within `η` of the projection onto the line of `v`. -/
theorem norm_aeval_apply_sub_le {Y : E →L[ℂ] E} (hY : (Y : E →ₗ[ℂ] E).IsSymmetric) {v : E}
    (hv : ‖v‖ = 1) (hYv : Y v = v) {g η : ℝ} (hη : 0 ≤ η)
    (hgap : ∀ x : E, ⟪v, x⟫_ℂ = 0 → 0 ≤ (⟪x, Y x⟫_ℂ).re ∧ (⟪x, Y x⟫_ℂ).re ≤ (1 - g) * ‖x‖ ^ 2)
    (hg : 0 < g) {p : ℝ[X]} (hp1 : p.eval 1 = 1)
    (hp : ∀ t, 0 ≤ t → t ≤ 1 - g → |p.eval t| ≤ η) (x : E) :
    ‖aeval Y p x - ⟪v, x⟫_ℂ • v‖ ≤ η * ‖x‖ := by
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hpv : aeval Y p v = v := by
    have h := aeval_apply_of_apply_eq_smul (Y := Y) (μ := 1) (x := v) (by simpa using hYv) p
    simpa [hp1] using h
  set y := x - ⟪v, x⟫_ℂ • v with hy
  have hvy : ⟪v, y⟫_ℂ = 0 := by rw [hy, inner_sub_right, inner_smul_right, hvv]; ring
  have hyx : ‖y‖ ≤ ‖x‖ := by
    have h2 := norm_add_sq (𝕜 := ℂ) y (⟪v, x⟫_ℂ • v)
    have h3 : ⟪y, v⟫_ℂ = 0 := inner_eq_zero_symm.mp hvy
    rw [inner_smul_right, h3, mul_zero, map_zero, mul_zero, add_zero, hy, sub_add_cancel] at h2
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by nlinarith [sq_nonneg ‖⟪v, x⟫_ℂ • v‖])
  have e : aeval Y p x - ⟪v, x⟫_ℂ • v = aeval Y p y := by rw [hy, map_sub, map_smul, hpv]
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hyx hη)
  set b := hY.eigenvectorBasis rfl
  set μ := hY.eigenvalues rfl
  have hb : ∀ i, Y (b i) = ((μ i : ℝ) : ℂ) • b i := fun i ↦ hY.apply_eigenvectorBasis rfl i
  -- the coefficients of `y`
  have hc : ∀ i, ‖⟪b i, aeval Y p y⟫_ℂ‖ ≤ η * ‖⟪b i, y⟫_ℂ‖ := by
    intro i
    have h1 : ⟪b i, aeval Y p y⟫_ℂ = ((p.eval (μ i) : ℝ) : ℂ) * ⟪b i, y⟫_ℂ := by
      conv_lhs => rw [← b.sum_repr y]
      rw [map_sum, inner_sum, Finset.sum_eq_single i]
      · rw [map_smul, aeval_apply_of_apply_eq_smul (hb i), inner_smul_right, inner_smul_right,
          b.inner_eq_one, b.repr_apply_apply]; ring
      · intro j _ hji
        rw [map_smul, aeval_apply_of_apply_eq_smul (hb j), inner_smul_right, inner_smul_right,
          b.inner_eq_zero hji.symm, mul_zero, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hi : ⟪v, b i⟫_ℂ = 0
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h2 := hgap (b i) hi
      rw [hb, inner_smul_right, b.inner_eq_one, mul_one, Complex.ofReal_re, b.norm_eq_one] at h2
      exact hp _ h2.1 (by linarith [h2.2])
    · -- the eigenvalue is `1` and the eigenvector is a multiple of `v`
      have h3 : μ i = 1 := by
        have h4 : ⟪v, Y (b i)⟫_ℂ = ⟪v, b i⟫_ℂ := by
          have := hY v (b i)
          simp only [ContinuousLinearMap.coe_coe] at this
          rw [← this, hYv]
        rw [hb, inner_smul_right] at h4
        exact_mod_cast mul_right_cancel₀ hi (h4.trans (one_mul _).symm)
      set w := b i - ⟪v, b i⟫_ℂ • v with hw
      have hvw : ⟪v, w⟫_ℂ = 0 := by rw [hw, inner_sub_right, inner_smul_right, hvv]; ring
      have hYw : Y w = w := by rw [hw, map_sub, map_smul, hYv, hb, h3]; simp
      have h5 := (hgap w hvw).2
      rw [hYw, inner_self_eq_norm_sq_to_K] at h5
      have h6 : ((‖w‖ : ℂ) ^ 2).re = ‖w‖ ^ 2 := by norm_cast
      have h5' : ‖w‖ ^ 2 ≤ (1 - g) * ‖w‖ ^ 2 := by
        have h9 : (RCLike.re ((‖w‖ : ℂ) ^ 2) : ℝ) = ‖w‖ ^ 2 := h6
        exact h9 ▸ h5
      have hw0 : w = 0 := by
        have : ‖w‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖w‖]
        exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _)))
      have h7 : b i = ⟪v, b i⟫_ℂ • v := sub_eq_zero.mp hw0
      have h8 : ⟪b i, y⟫_ℂ = 0 := by rw [h7, inner_smul_left, hvy, mul_zero]
      rw [h8, norm_zero, mul_zero, mul_zero]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hc i) 2

end Gap
