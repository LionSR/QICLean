/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.Gram
public import QICLean.Spectral.Gap.SpinWave.Dynamics
import Mathlib.Tactic.Linarith

/-!
# Weighted sums of the errors on oriented edges

The two ends of an edge contribute the same current with opposite signs.
A bound on the current in the norm of a single vector would accumulate
linearly on a long ring. Here the sum of squared coefficients suffices,
because away from the edge the correlation is controlled by the probability
of simultaneous bond occupation.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open LinearMap Finset

namespace ProjectionGeometry.SpinWave

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h : ZMod N → E →ₗ[ℂ] E} {x : E} {μ ε ρ ν : ℝ} {F : ZMod N → ℝ}

variable {K : ℕ}

private def twoSteps (i : ZMod N) : Finset (ZMod N) := (neighbors i).biUnion neighbors

omit [NeZero N] in
private theorem twoSteps_symm {i j : ZMod N} : i ∈ twoSteps j ↔ j ∈ twoSteps i := by
  simp only [twoSteps, mem_biUnion]
  exact ⟨fun ⟨m, hm, hi⟩ ↦ ⟨m, neighbors_symm.mp hi, neighbors_symm.mp hm⟩,
    fun ⟨m, hm, hj⟩ ↦ ⟨m, neighbors_symm.mp hj, neighbors_symm.mp hm⟩⟩

omit [NeZero N] in
private theorem twoSteps_card (i : ZMod N) : (twoSteps i).card ≤ 9 :=
  (card_biUnion_le_card_mul (neighbors i) neighbors 3 (fun _ _ ↦ card_le_three)).trans
    (Nat.mul_le_mul_right 3 (show (neighbors i).card ≤ 3 from card_le_three))

omit [NeZero N] in
private theorem separated {i j v : ZMod N} (hij : j ∉ twoSteps i) (hv : v ∈ neighbors i) :
    j ∉ neighbors v :=
  fun hj ↦ hij (mem_biUnion.mpr ⟨v, hv, hj⟩)

/-- The error in the action of the first bond on the excitation at its neighbor. -/
def edgeError (h : ZMod N → E →ₗ[ℂ] E) (x : E) (i j : ZMod N) : E :=
  h i (h j x + ((1 / 2 : ℝ) : ℂ) • x)

variable [FiniteDimensional ℂ E]

private theorem Chain.distant_shift (p : Chain h) {i j v : ZMod N}
    (hij : j ∉ twoSteps i) (hv : v ∈ neighbors i) (x : E) :
    let y := h v x + ((1 / 2 : ℝ) : ℂ) • x
    (⟪(h i * h j) y, y⟫_ℂ).re ≤ 2 * distant h x v j + distant h x i j := by
  have hj := separated hij hv
  have hi := separated hij (show i ∈ neighbors i by simp [neighbors])
  have hc := p.distant_commute hj
  have hle : (⟪h j (h v x), h v x⟫_ℂ).re ≤ distant h x v j := by
    have hp := mul_nonneg_of_commute (p.nonneg j) (p.nonneg v) hc.symm
    have hd := mul_le_left_of_commute hp (p.le_one v)
      (hc.symm.mul_left (Commute.refl (h v)))
    have h0 := re_inner_apply_le_of_le hd x
    rw [distant, ite_eq_right hj, ← (nonneg_iff_isPositive.mp (p.nonneg j)).isSymmetric]
    rw [← (nonneg_iff_isPositive.mp (p.nonneg v)).isSymmetric, ← mul_apply_eq_comp,
      hc.eq]
    exact h0
  have hc' := p.distant_commute hi
  have hp' := mul_nonneg_of_commute (p.nonneg i) (p.nonneg j) hc'
  have hleft := re_inner_apply_le_of_le
    (mul_le_left_of_commute (p.nonneg j) (p.le_one i) hc'.symm) (h v x)
  rw [← hc'.eq] at hleft
  have he : (⟪(h i * h j) x, x⟫_ℂ).re = distant h x i j := by
    rw [distant, ite_eq_right hi, hc'.eq, mul_apply_eq_comp,
      (nonneg_iff_isPositive.mp (p.nonneg j)).isSymmetric]
  have hy := quadratic_young hp' (h v x) (((1 / 2 : ℝ) : ℂ) • x)
    (show (0 : ℝ) < 1 by norm_num)
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul] at hy
  exact hy.trans (by
    have hz := p.distant_nonneg x i j
    linarith only [hz, hleft, he, hle])

private theorem Chain.distant_pair (p : Chain h) {i j v u : ZMod N}
    (hij : j ∉ twoSteps i) (hv : v ∈ neighbors i) (hu : u ∈ neighbors j) (x : E)
    (a b : ℝ) :
    2 * (a * b * (⟪edgeError h x i v, edgeError h x j u⟫_ℂ).re) ≤
      a ^ 2 * (2 * distant h x v j + distant h x i j) +
      b ^ 2 * (2 * distant h x u i + distant h x j i) := by
  let y := h v x + ((1 / 2 : ℝ) : ℂ) • x
  let z := h u x + ((1 / 2 : ℝ) : ℂ) • x
  have hc := p.distant_commute (separated hij (show i ∈ neighbors i by simp [neighbors]))
  have hz := nonneg_iff_isPositive.mp (mul_nonneg_of_commute (p.nonneg i) (p.nonneg j) hc)
  have hu1 := p.distant_shift hij hv x
  have hu2 := p.distant_shift (mt twoSteps_symm.mp hij) hu x
  rw [← hc.eq] at hu2
  have hs : (⟪(h i * h j) y, z⟫_ℂ).re = (⟪(h i * h j) z, y⟫_ℂ).re := by
    rw [hz.isSymmetric]
    exact inner_re_symm (𝕜 := ℂ) _ _
  have hp := hz.re_inner_nonneg_left ((a : ℂ) • y - (b : ℂ) • z)
  simp only [RCLike.re_to_complex, map_sub, map_smul, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.sub_re] at hp
  change 2 * (a * b * (⟪h i y, h j z⟫_ℂ).re) ≤ _
  rw [(nonneg_iff_isPositive.mp (p.nonneg i)).isSymmetric,
    show (⟪y, h i (h j z)⟫_ℂ).re = (⟪(h i * h j) z, y⟫_ℂ).re from
      inner_re_symm (𝕜 := ℂ) _ _]
  rw [hs] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left hu1 (sq_nonneg a),
    mul_le_mul_of_nonneg_left hu2 (sq_nonneg b)]

omit [FiniteDimensional ℂ E] in
private theorem near_pair {u v : E} (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) (a b : ℝ) :
    2 * (a * b * (⟪u, v⟫_ℂ).re) ≤ a ^ 2 * ρ ^ 2 + b ^ 2 * ρ ^ 2 := by
  have hp := sq_nonneg ‖(a : ℂ) • u - (b : ℂ) • v‖
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.re_ofReal_mul, norm_smul,
    norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
      (sq_nonneg a), mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (sq_nonneg b)]

/-- A Bessel bound for the error on any choice of one oriented edge per site. -/
theorem ApproximateMode.current_bound (p : ApproximateMode h x K ρ)
    (v : ZMod N → ZMod N) (hv : ∀ i, v i = i - 1 ∨ v i = i + 1) (a : ZMod N → ℝ) :
    ‖wave a (fun i ↦ edgeError h x i (v i))‖ ^ 2 ≤ 12 * ρ ^ 2 * ∑ i, a i ^ 2 := by
  let q (i j : ZMod N) := if j ∈ twoSteps i then ρ ^ 2 else
    2 * distant h x (v i) j + distant h x i j
  have hq (i : ZMod N) : ∑ j, q i j ≤ 12 * ρ ^ 2 := by
    have hc : ((twoSteps i).card : ℝ) ≤ 9 := by exact_mod_cast twoSteps_card i
    calc
      _ ≤ ∑ j, ((if j ∈ twoSteps i then ρ ^ 2 else 0) +
          (2 * distant h x (v i) j + distant h x i j)) := by
        refine sum_le_sum fun j _ ↦ ?_
        unfold q
        split
        · exact le_add_of_nonneg_right (add_nonneg
            (mul_nonneg zero_le_two (p.distant_nonneg x _ _)) (p.distant_nonneg x _ _))
        rw [zero_add]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
          univ_inter, sum_const, nsmul_eq_mul, ← mul_sum]
        linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ρ), p.distant_sum_le (v i),
          p.distant_sum_le i]
  have he (i : ZMod N) : ‖edgeError h x i (v i)‖ ≤ ρ := by
    simpa only [edgeError, map_add, map_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using p.neighbor i (v i) (hv i)
  have hm (i : ZMod N) : v i ∈ neighbors i := by
    simp only [neighbors, mem_insert, mem_singleton]
    exact Or.inr (hv i)
  rw [wave_norm_sq]
  refine quadratic_sum_le_of_pair a _ q (fun i j ↦ ?_) hq
  by_cases hij : j ∈ twoSteps i
  · rw [show q i j = ρ ^ 2 from ite_eq_left hij, show q j i = ρ ^ 2 from
      ite_eq_left (twoSteps_symm.mp hij)]
    exact near_pair (he i) (he j) _ _
  rw [show q i j = _ from ite_eq_right hij,
    show q j i = _ from ite_eq_right (mt twoSteps_symm.mp hij)]
  exact p.distant_pair hij (hm i) (hm j) _ _ _

end ProjectionGeometry.SpinWave
