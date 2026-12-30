/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ObservableError.Evolution
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Uniform sweep bounds at all time steps

Use the generator bound below a dimensionless cutoff `a` and compare each
evolution to the identity above it. With `x = 2 v b |δ|` the two estimates
meet at `a = 4/5` for a first-order sweep and at `a = √3 - 1` for a
symmetric sweep. The resulting geometric factor `exp(2 v b |t|) - 1` keeps
the small-time cancellation. There is no condition on the number of gates
or the number of steps.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody.LocalTerm

/-- Constant for arbitrary ordered first-order sweeps. -/
noncomputable def lieFactor : ℝ := 4 / (Real.exp (4 / 5) - 1)

/-- Constant for symmetric sweeps. -/
noncomputable def symmetricFactor : ℝ :=
  8 / ((Real.sqrt 3 - 1) * (Real.exp (Real.sqrt 3 - 1) - 1))

private theorem sqrt_bounds : (73205 / 100000 : ℝ) ≤ Real.sqrt 3 - 1 ∧ Real.sqrt 3 - 1 < 1 := by
  constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

theorem lieFactor_pos : 0 < lieFactor :=
  div_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))

theorem symmetricFactor_pos : 0 < symmetricFactor := by
  have ha : 0 < Real.sqrt 3 - 1 := lt_of_lt_of_le (by norm_num) sqrt_bounds.1
  exact div_pos (by norm_num) (mul_pos ha (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)))

/-- A rational numerical bound, verified using the exponential series. -/
theorem lieFactor_lt : lieFactor < 49 / 15 := by
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ (4 / 5 : ℝ) by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  exact (div_lt_iff₀ (by linarith : 0 < Real.exp (4 / 5) - 1)).mpr (by linarith)

/-- The symmetric constant is less than `10.125`. -/
theorem symmetricFactor_lt : symmetricFactor < 81 / 8 := by
  have hs := sqrt_bounds.1
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ (73205 / 100000 : ℝ) by norm_num) 9
  have he' := he.trans (Real.exp_le_exp.mpr hs)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he'
  have h : (64 / 81 : ℝ) < (Real.sqrt 3 - 1) * (Real.exp (Real.sqrt 3 - 1) - 1) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul hs (sub_le_sub he' (le_refl 1))
      (by norm_num) (by linarith))
    norm_num
  exact (div_lt_iff₀ (lt_trans (by norm_num) h)).mpr (by linarith)


variable {V n : Type*} [DecidableEq V] [Fintype n] [DecidableEq n]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsLocalNet 𝓡]

private theorem one_sub_mul_exp {y a : ℝ} (hy : 0 ≤ y) (h : y ≤ a) :
    (1 - a) * Real.exp a ≤ (1 - y) * Real.exp y := by
  have he : 1 + (y - a) ≤ Real.exp (y - a) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  by_cases ha : a ≤ 1
  · have h' := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (h.trans ha))
    have h'' : 1 - a ≤ (1 - y) * Real.exp (y - a) := by
      nlinarith only [h', mul_nonneg hy (sub_nonneg.mpr h)]
    simpa only [mul_assoc, ← Real.exp_add, sub_add_cancel] using
      mul_le_mul_of_nonneg_right h'' (Real.exp_pos a).le
  have h' := (Real.exp_le_exp.mpr h)
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp ha).le)
    (sub_nonneg.mpr h'), mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos y).le]

private theorem exp_chord {x a : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : x ≤ a) :
    x * Real.exp x * (Real.exp a - 1) ≤ a * Real.exp a * (Real.exp x - 1) := by
  have he := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-a))
    (sub_nonneg.mpr ((div_le_one ha).mpr h)) (div_nonneg hx ha.le)
    (show 1 - x / a + x / a = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg,
    div_mul_cancel₀ x ha.ne', Real.exp_neg] at he
  have hx' := Real.exp_pos x
  have ha' := Real.exp_pos a
  field_simp at he
  linarith only [he]

private theorem small_factor {x a c κ : ℝ} {q : ℕ}
    (ha : 0 < a) (ha' : a < 1) (hx : 0 ≤ x) (h : x ≤ a) (hκ : 0 ≤ κ)
    (hc : 2 * κ * a ≤ (q + 2 : ℝ) * c * (1 - a) * (Real.exp a - 1)) :
    2 * (κ / ((1 - a) * Real.exp a)) * x * Real.exp x ≤
      (q + 2 : ℝ) * c * (Real.exp x - 1) := by
  have h1 := sub_pos.mpr ha'
  have h2 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have h3 : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx)
  field_simp
  apply le_of_mul_le_mul_right _ h2
  have hconv := mul_le_mul_of_nonneg_left (exp_chord ha hx h)
    (show 0 ≤ 2 * κ by positivity)
  have h0 := mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.exp_pos a).le h3)
  linarith only [hconv, h0]

private theorem large_factor {x a c : ℝ} {q : ℕ}
    (ha : 0 < a) (h : a ≤ x) (hc : 0 ≤ c)
    (hc' : 4 ≤ c * a ^ q * (Real.exp a - 1)) (m : ℕ) :
    4 * m ≤ c * x ^ q * (Real.exp (m * x) - 1) := by
  have hx := ha.le.trans h
  have he : 0 ≤ Real.exp a - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha.le)
  have her : m * (Real.exp a - 1) ≤ Real.exp (m * x) - 1 := by
    have hb := one_add_mul_le_pow (show -2 ≤ Real.exp a - 1 by linarith) m
    rw [add_sub_cancel, ← Real.exp_natCast_mul] at hb
    exact le_sub_iff_add_le.mpr ((le_of_eq (add_comm _ _)).trans
      (hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))))
  calc
    _ ≤ c * a ^ q * (Real.exp a - 1) * m := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg _)
    _ = c * a ^ q * (m * (Real.exp a - 1)) := by ring
    _ ≤ _ := by gcongr

variable {l : List (LocalTerm 𝓡)} {v : ℕ} {b : ℝ}
  (hHerm : ∀ p ∈ l, p.op.IsHermitian) (hv : ∀ p ∈ l, p.support.card ≤ v)
  (hb : 0 ≤ b) (hl : ∀ S, cost l S ≤ b * S.card)
  {S : Finset V} {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S)

include hHerm hv hb hl hA in
/-- A bound of degree `q+1` on the source of the generator recurrence
implies a bound of the same order in inverse step count. A sufficiently
small step needs only the first of the two scalar comparisons. -/
theorem norm_pow_step_sub_le_of_cutoff (δ : ℝ) (m q : ℕ)
    {a c κ : ℝ} (ha : 0 < a) (ha' : a < 1) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hsmall : 2 * κ * a ≤ (q + 2 : ℝ) * c * (1 - a) * (Real.exp a - 1))
    (hlarge : 2 * (v * b) * |δ| ≤ a ∨ 4 ≤ c * a ^ q * (Real.exp a - 1))
    (hgen : ∀ s w : ℝ, 0 ≤ w →
      κ * b * (2 * (v * b) * |s|) ^ (q + 1) + 2 * (v * b) * |s| * w ≤ w →
        CommBound 𝓡 (generator l s - total l) (fun Z ↦ w * Z.card)) :
    ‖(unitaryStep l δ ^ m)ᴴ * A * unitaryStep l δ ^ m -
        heisenbergEvolution (total l) (m * δ) A‖ ≤
      ‖A‖ * S.card * (c * (b * |δ|) * (2 * (v * b) * |δ|) ^ q) *
        (Real.exp (2 * (v * b) * (m * |δ|)) - 1) := by
  let x := 2 * (v * b) * |δ|
  have hx : 0 ≤ x := by unfold x; positivity
  by_cases hs : x ≤ a
  · let K := κ / ((1 - a) * Real.exp a)
    have h1 := sub_pos.mpr ha'
    have hK : 0 ≤ K := by unfold K; positivity
    let d := K * b * (2 * (v * b)) ^ (q + 1)
    have hd : 0 ≤ d := by unfold d; positivity
    refine norm_pow_step_sub_le_of_commBound hHerm hv hl hA (q := q + 1) hd ?_ ?_ m
    · intro s hδ
      let y := 2 * (v * b) * |s|
      have hy : 0 ≤ y := by unfold y; positivity
      have hya : y ≤ a := le_trans (mul_le_mul_of_nonneg_left hδ (by positivity)) hs
      refine hgen s _ (by positivity) ?_
      have he : κ ≤ K * ((1 - y) * Real.exp y) := by
        calc
          κ = K * ((1 - a) * Real.exp a) := (div_mul_cancel₀ _
            (mul_pos h1 (Real.exp_pos a)).ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (one_sub_mul_exp hy hya) hK
      have h := mul_le_mul_of_nonneg_right he (show 0 ≤ b * y ^ (q + 1) by positivity)
      dsimp only [d]
      dsimp only [y] at h
      simp only [mul_pow] at h ⊢
      linarith only [h]
    · have hf := mul_le_mul_of_nonneg_right (small_factor ha ha' hx hs hκ hsmall)
        (show 0 ≤ b * |δ| * x ^ q by positivity)
      change 2 * K * x * _ * _ ≤ _ at hf
      dsimp only [d]
      dsimp only [x] at hf
      push_cast
      simp only [pow_succ, mul_pow] at hf ⊢
      linarith only [hf]
  · have hf := large_factor ha (not_le.mp hs).le hc (hlarge.resolve_left hs) m
    refine (norm_pow_step_sub_le_linear hHerm hl hA δ m).trans ?_
    rw [show 2 * (v * b) * (m * |δ|) = m * x by unfold x; ring]
    have h := mul_le_mul_of_nonneg_left hf (show 0 ≤ ‖A‖ * S.card * (b * |δ|) by positivity)
    dsimp only [x] at h ⊢
    linarith only [h]

include hHerm hv hb hl hA in
/-- **Arbitrary-order local sweep error.** The bound is uniform in the
length of the sweep, with no minimum step count. -/
theorem norm_pow_step_sub_le (δ : ℝ) (m : ℕ) :
    ‖(unitaryStep l δ ^ m)ᴴ * A * unitaryStep l δ ^ m -
        heisenbergEvolution (total l) (m * δ) A‖ ≤
      lieFactor * ‖A‖ * S.card * b * |δ| *
        (Real.exp (2 * (v * b) * (m * |δ|)) - 1) := by
  have he : 0 < Real.exp (4 / 5) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hfac : lieFactor * (Real.exp (4 / 5) - 1) = 4 := div_mul_cancel₀ _ he.ne'
  refine (norm_pow_step_sub_le_of_cutoff hHerm hv hb hl hA δ m 0 (κ := 1)
    (a := 4 / 5) (by norm_num) (by norm_num) lieFactor_pos.le zero_le_one
    ?_ (Or.inr ?_) ?_).trans_eq ?_
  · norm_num
    linarith only [hfac]
  · simpa only [pow_zero, mul_one] using hfac.ge
  · intro s w hw h
    apply commBound_generator hHerm hv hb hl s hw
    norm_num at h
    linarith only [h]
  · ring

include hHerm hv hb hl hA in
/-- **Local error of a symmetric sweep.** For a fixed total time, the
error decays quadratically in the inverse step count. -/
theorem norm_pow_step_sub_le_symmetric (hsymm : l.reverse = l) (δ : ℝ) (m : ℕ) :
    ‖(unitaryStep l δ ^ m)ᴴ * A * unitaryStep l δ ^ m -
        heisenbergEvolution (total l) (m * δ) A‖ ≤
      symmetricFactor * ‖A‖ * S.card * v * b ^ 2 * δ ^ 2 *
        (Real.exp (2 * (v * b) * (m * |δ|)) - 1) := by
  let a := Real.sqrt 3 - 1
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) sqrt_bounds.1
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hfac : symmetricFactor / 2 * (a * (Real.exp a - 1)) = 4 := by
    rw [div_mul_eq_mul_div, show symmetricFactor * (a * (Real.exp a - 1)) = 8 from
      div_mul_cancel₀ _ (mul_pos ha he).ne']
    norm_num
  have ha2 : a ^ 2 = 2 * (1 - a) := by
    dsimp only [a]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  refine (norm_pow_step_sub_le_of_cutoff hHerm hv hb hl hA δ m 1 (κ := 3)
    ha sqrt_bounds.2 (div_nonneg symmetricFactor_pos.le zero_le_two) (by norm_num)
    ?_ (Or.inr ?_) ?_).trans_eq ?_
  · push_cast
    apply le_of_mul_le_mul_left _ ha
    have h := congrArg (fun x : ℝ ↦ (1 - a) * x) hfac
    linarith only [h, ha2]
  · rw [pow_one, mul_assoc]
    exact hfac.ge
  · intro s w hw h
    apply commBound_generator_symmetric hHerm hv hb hl s hw hsymm
    norm_num at h
    linarith only [h]
  · rw [pow_one]
    rw [← sq_abs δ]
    ring

end ManyBody.LocalTerm
