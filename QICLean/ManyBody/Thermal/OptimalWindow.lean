/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.TransitionWindow
public import QICLean.Analysis.Real.ExponentialWindow
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# The best comparison of Gibbs weights at a prescribed exterior mass

Under an upper bound on the mean energy transfer, information on the
fraction of forward weight outside a symmetric interval improves the
comparison of the two Gibbs weights. The optimal bound is nonlinear up
to a threshold and affine thereafter. A transition from a single level
to three levels attains it.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open Matrix NormedSpace ManyBody.GlobalMarkov

namespace ManyBody

variable {α δ ι : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
  {H : Matrix α α ℂ} {K : Matrix δ δ ℂ}

/-- For exterior mass at least the fraction `p`, the comparison factor is
the minimum negative exponential moment under that constraint. This form
also covers a vanishing forward correlation. -/
theorem expWindowBound_mul_trace_le_gibbsPartition_ratio
    [Nonempty α] [Nonempty δ] [Fintype ι] (β t : ℝ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a : ι → Matrix δ α ℂ)
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) {r p : ℝ} (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hC : β * (P * energyChange (gibbsState β H) H K a).trace.re ≤
      t * (P * forwardCorrelation (gibbsState β H) a).trace.re)
    (he : p * (P * forwardCorrelation (gibbsState β H) a).trace.re ≤
      (P * forwardCorrelation (gibbsState β H)
        (filterTransition β H K (outsideEnergyWindow (t - r) (t + r)) a)).trace.re) :
    Real.expWindowBound r p * (P * forwardCorrelation (gibbsState β H) a).trace.re ≤
      Real.exp t * (gibbsPartition β K / gibbsPartition β H) *
        (P * backwardCorrelation (gibbsState β K) a).trace.re := by
  let z := Real.expWindowShift r p
  obtain ⟨hz, hk, _, _⟩ := Real.expWindowShift_spec hr hp.1
  have hz' : z < r := hk.trans_lt (Real.expWindowBalance_mem hr).2
  have hl : t - r ≤ t + -z := by linarith
  have hu : t + -z ≤ t + r := by unfold z; linarith
  have h := trace_mul_outsideEnergyWindow_le β t (-z) hl hu hH hK a hP hC
  dsimp only at h
  rw [show t - r - (t + -z) = -r + z by ring, show t + r - (t + -z) = r + z by ring,
    min_eq_right (Real.expForwardCost_endpoint_le hr hk)] at h
  have h' := (add_le_add le_rfl (mul_le_mul_of_nonneg_left he
    (Real.expForwardCost_nonneg (r + z)))).trans h
  rw [Real.expWindowBound]
  dsimp only
  rw [mul_assoc, ← le_inv_mul_iff₀ (Real.exp_pos _), ← Real.exp_neg]
  simp only [← mul_assoc, ← show z = Real.expWindowShift r p from rfl, sub_eq_add_neg]
  linarith only [h']

/-- For a one-dimensional source of energy zero and a diagonal target,
the exterior filter retains precisely the components with the indicated
target energies. -/
theorem filterTransition_diagonal_outside (E : δ → ℝ) (l r : ℝ)
    (a : ι → Matrix δ (Fin 1) ℂ) (i : ι) (j : δ) :
    filterTransition 1 0 (diagonal (fun k ↦ (E k : ℂ))) (outsideEnergyWindow l r) a i j 0 =
      if E j ≤ l ∨ r ≤ E j then a i j 0 else 0 := by
  let g := fun k : Fin 1 × δ ↦ E k.2
  let f := fun y : ℝ ↦ if y ≤ l ∨ r ≤ y then (1 : ℝ) else 0
  have he : transitionGenerator (0 : Matrix (Fin 1) (Fin 1) ℂ)
      (diagonal fun k ↦ (E k : ℂ)) = diagonal (fun k ↦ (g k : ℂ)) := by
    ext ⟨i, j⟩ ⟨k, m⟩
    simp [transitionGenerator, kroneckerMap_apply, diagonal_apply, g, Subsingleton.elim i k]
  have hc : cfc (outsideEnergyWindow l r) (diagonal fun k ↦ (g k : ℂ)) =
      diagonal (fun k ↦ (f (g k) : ℂ)) := by
    have hh : (diagonal fun k ↦ (g k : ℂ)).IsHermitian :=
      isHermitian_diagonal_iff.mpr (by intro k; simp [IsSelfAdjoint])
    rw [← Matrix.cfc_diagonal g f ((Set.finite_range g).continuousOn f),
      cfc_real_eq_complex f hh.isSelfAdjoint]
    apply cfc_congr
    intro z _
    simp only [outsideEnergyWindow, f, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero]
  rw [filterTransition, of_apply, one_smul, he, hc, mulVec_diagonal]
  change ((if E j ≤ l ∨ r ≤ E j then (1 : ℝ) else 0 : ℝ) : ℂ) * a i j 0 = _
  split_ifs <;> simp

private theorem trace_weighted_column (w : δ → ℝ) (hw : ∀ i, 0 ≤ w i) (f : δ → ℝ) :
    let a : Matrix δ (Fin 1) ℂ := Matrix.of fun j _ ↦ (Real.sqrt (w j) : ℂ)
    (aᴴ * ((diagonal fun j ↦ (f j : ℂ)) * a)).trace = ↑(∑ j, w j * f j) := by
  dsimp only
  rw [trace_fin_one, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diagonal_mul, conjTranspose_apply, of_apply, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_mul, mul_left_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hw j), mul_comm]

private theorem exp_neg_diagonal (E : δ → ℝ) :
    exp (-(1 : ℝ) • (diagonal fun k ↦ (E k : ℂ))) =
      diagonal (fun k ↦ (Real.exp (-E k) : ℂ)) := by
  rw [← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext k
  simp [← Complex.exp_eq_exp_ℂ]


/-- Every finite distribution of energies and nonnegative weights
occurs as the energy transfer distribution of a single transition.
The source is one-dimensional with energy zero and the inverse temperature
is one. The weights may have arbitrary total mass. -/
theorem exists_gibbsTransition_of_weights [Nonempty δ] (E w : δ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let H : Matrix (Fin 1) (Fin 1) ℂ := 0
    ∃ (K : Matrix δ δ ℂ) (a : Fin 1 → Matrix δ (Fin 1) ℂ), K.IsHermitian ∧
      (forwardCorrelation (gibbsState 1 H) a).trace.re = ∑ j, w j ∧
      (energyChange (gibbsState 1 H) H K a).trace.re = ∑ j, w j * E j ∧
      (gibbsPartition 1 K / gibbsPartition 1 H) *
        (backwardCorrelation (gibbsState 1 K) a).trace.re = ∑ j, w j * Real.exp (-E j) ∧
      ∀ l r, (forwardCorrelation (gibbsState 1 H)
        (filterTransition 1 H K (outsideEnergyWindow l r) a)).trace.re =
          ∑ j, if E j ≤ l ∨ r ≤ E j then w j else 0 := by
  let H : Matrix (Fin 1) (Fin 1) ℂ := 0
  let K := diagonal fun j ↦ (E j : ℂ)
  let a : Fin 1 → Matrix δ (Fin 1) ℂ := fun _ ↦ Matrix.of fun j _ ↦ (Real.sqrt (w j) : ℂ)
  have hk : K.IsHermitian := isHermitian_diagonal_iff.mpr (by intro j; simp [IsSelfAdjoint])
  have hh : gibbsPartition 1 H = 1 := by
    simp [gibbsPartition, H]
  have hρ : gibbsState 1 H = 1 := by
    change (gibbsPartition 1 H)⁻¹ • exp (-(1 : ℝ) • H) = 1
    rw [hh, inv_one, one_smul]
    simp [H]
  have hσ : gibbsPartition 1 K • gibbsState 1 K = diagonal fun j ↦ (Real.exp (-E j) : ℂ) := by
    change gibbsPartition 1 K • ((gibbsPartition 1 K)⁻¹ • exp (-(1 : ℝ) • K)) = _
    rw [smul_smul, mul_inv_cancel₀ (gibbsPartition_pos 1 hk).ne', one_smul]
    exact exp_neg_diagonal E
  refine ⟨K, a, hk, ?_, ?_, ?_, ?_⟩
  · have h := trace_weighted_column w hw (fun _ ↦ 1)
    simp only [Complex.ofReal_one, diagonal_one, Matrix.one_mul, mul_one] at h
    rw [hρ, trace_fin_one, forwardCorrelation, of_apply, Matrix.one_mul, h, Complex.ofReal_re]
  · change (energyChange (gibbsState 1 H) 0 K a).trace.re = _
    rw [hρ, trace_fin_one, energyChange, of_apply, Matrix.one_mul, Matrix.mul_zero, sub_zero,
      trace_weighted_column w hw E, Complex.ofReal_re]
  · rw [hh, div_one, ← smul_eq_mul, ← Complex.smul_re, ← trace_smul,
      ← backwardCorrelation_smul, hσ, trace_fin_one, backwardCorrelation, of_apply,
      trace_mul_cycle', trace_weighted_column w hw (fun j ↦ Real.exp (-E j)), Complex.ofReal_re]
  · intro l r
    rw [hρ, trace_fin_one, forwardCorrelation, of_apply, Matrix.one_mul, trace_fin_one,
      Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_apply, filterTransition_diagonal_outside E l r a 0 j]
    split_ifs
    · simp only [a, of_apply, Complex.star_def, Complex.conj_ofReal, ← sq,
        ← Complex.ofReal_pow, Real.sq_sqrt (hw j), Complex.ofReal_re]
    · simp


/-- Sharpness of the window bound for every comparison energy and every
exterior fraction. One source level and three target levels suffice at
inverse temperature one. The forward weight is one and both hypotheses
in the bound hold with equality. -/
theorem exists_gibbsTransition_expWindowBound (t : ℝ) {r p : ℝ}
    (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let H : Matrix (Fin 1) (Fin 1) ℂ := 0
    ∃ (K : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 1 → Matrix (Fin 3) (Fin 1) ℂ), K.IsHermitian ∧
      (forwardCorrelation (gibbsState 1 H) a).trace.re = 1 ∧
      (energyChange (gibbsState 1 H) H K a).trace.re = t ∧
      (forwardCorrelation (gibbsState 1 H)
        (filterTransition 1 H K (outsideEnergyWindow (t - r) (t + r)) a)).trace.re = p ∧
      Real.exp t * (gibbsPartition 1 K / gibbsPartition 1 H) *
        (backwardCorrelation (gibbsState 1 K) a).trace.re = Real.expWindowBound r p := by
  let z := Real.expWindowShift r p
  obtain ⟨hz, hk, _, _⟩ := Real.expWindowShift_spec hr hp.1
  have hz' : z < r := hk.trans_lt (Real.expWindowBalance_mem hr).2
  obtain ⟨a, b, ha, hb, hs, hm, he⟩ := Real.exists_expWindowBound_weights hr hp
  let E : Fin 3 → ℝ := ![t - r, t - z, t + r]
  let w : Fin 3 → ℝ := ![a, 1 - p, b]
  have hw (i : Fin 3) : 0 ≤ w i := by
    fin_cases i
    · exact ha
    · exact sub_nonneg.mpr hp.2
    · exact hb
  obtain ⟨K, v, hK, hF, hC, hB, hW⟩ := exists_gibbsTransition_of_weights E w hw
  refine ⟨K, v, hK, ?_, ?_, ?_, ?_⟩
  · rw [hF, Fin.sum_univ_three]
    change a + (1 - p) + b = 1
    linarith
  · rw [hC, Fin.sum_univ_three]
    change a * (t - r) + (1 - p) * (t - z) + b * (t + r) = t
    change a * (-r) + (1 - p) * (-z) + b * r = 0 at hm
    linarith only [hm, congrArg (fun v ↦ v * t) hs]
  · have hh : ¬ (t - z ≤ t - r ∨ t + r ≤ t - z) := by
      have hh' : 0 ≤ z := hz
      push Not
      constructor <;> linarith
    rw [hW, Fin.sum_univ_three]
    have h1 : ¬ (E 1 ≤ t - r ∨ t + r ≤ E 1) := hh
    rw [ite_eq_left (Or.inl (show E 0 ≤ t - r from le_rfl)), ite_eq_right h1,
      ite_eq_left (Or.inr (show t + r ≤ E 2 from le_rfl)), add_zero]
    exact hs
  · rw [mul_assoc, hB, Fin.sum_univ_three]
    change Real.exp t * (a * Real.exp (-(t - r)) + (1 - p) * Real.exp (-(t - z)) +
      b * Real.exp (-(t + r))) = _
    rw [mul_add, mul_add, mul_left_comm (Real.exp t) a, mul_left_comm (Real.exp t) (1 - p),
      mul_left_comm (Real.exp t) b, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      show t + -(t - r) = r by ring, show t + -(t - z) = z by ring,
      show t + -(t + r) = -r by ring]
    exact he


/-- Feasibility at a given upper bound on the scaled backward correlation
is equivalent to a single scalar inequality. It already suffices to test
one transition from one level to three at inverse temperature one. -/
theorem expWindowBound_le_iff_exists (t u : ℝ) {r p : ℝ}
    (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let H : Matrix (Fin 1) (Fin 1) ℂ := 0
    Real.expWindowBound r p ≤ u ↔
      ∃ (K : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 1 → Matrix (Fin 3) (Fin 1) ℂ), K.IsHermitian ∧
        (forwardCorrelation (gibbsState 1 H) a).trace.re = 1 ∧
        (energyChange (gibbsState 1 H) H K a).trace.re ≤ t ∧
        p ≤ (forwardCorrelation (gibbsState 1 H)
          (filterTransition 1 H K (outsideEnergyWindow (t - r) (t + r)) a)).trace.re ∧
        Real.exp t * (gibbsPartition 1 K / gibbsPartition 1 H) *
          (backwardCorrelation (gibbsState 1 K) a).trace.re ≤ u := by
  constructor
  · intro h
    obtain ⟨K, a, hk, ha, hc, he, hb⟩ := exists_gibbsTransition_expWindowBound t hr hp
    exact ⟨K, a, hk, ha, hc.le, he.ge, hb.trans_le h⟩
  · rintro ⟨K, a, hk, ha, hc, he, hb⟩
    have h := expWindowBound_mul_trace_le_gibbsPartition_ratio 1 t isHermitian_zero hk a
      (P := 1) PosSemidef.one hr hp (by simpa only [Matrix.one_mul, one_mul, ha, mul_one] using hc)
      (by simpa only [Matrix.one_mul, ha, mul_one] using he)
    rw [Matrix.one_mul, Matrix.one_mul, ha, mul_one] at h
    exact h.trans hb


end ManyBody
