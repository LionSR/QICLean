/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Norm.MatrixOperatorSpace
import QICLean.Channel.Semigroup.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Perturbation theory for dynamical semigroups — Wolf Section 7.1

## Main results

* `duhamel_formula` — **Lemma 7.1** (Duhamel/perturbation integral formula)
* `perturbation_bound_of_duhamel` — **Corollary 7.1** for an arbitrary
  submultiplicative norm
* `perturbation_bound` — **Corollary 7.1** (perturbation of generators)
* `dysonTerm_continuous` — continuity of each Dyson iterate in the time parameter
* `norm_dysonRemainder_le` — factorial norm bound on the Dyson partial-sum remainder
* `dyson_series_eq` — **Equation 7.13** (Dyson–Phillips series = perturbed semigroup)
* `tsum_dysonTerm_eq` — tsum form of the Dyson series identity

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 7.1][Wolf2012Quantum]
-/

open scoped Matrix ComplexOrder BigOperators NNReal TNOperatorSpace
open Matrix Finset NormedSpace MeasureTheory

noncomputable section

variable {D : ℕ}

/-! ## Derivative of the semigroup product -/

/-- HasDerivAt for `s ↦ exp((t-s)•L) * exp(s•L')` with derivative
`exp((t-s)•L) * (L' - L) * exp(s•L')`. -/
private theorem hasDerivAt_semigroup_product
    (L L' : MatrixCLM (Fin D)) (t s : ℝ) :
    @HasDerivAt ℝ _ (MatrixCLM (Fin D))
      ContinuousLinearMap.addCommGroup
      ContinuousLinearMap.module
      ContinuousLinearMap.topologicalSpace
      (TNOperatorSpace.instContinuousSMulRealMatrixCLM (Fin D))
      (fun u => expSemigroupCLM L (t - u) * expSemigroupCLM L' u)
      (expSemigroupCLM L (t - s) * (L' - L) * expSemigroupCLM L' s) s := by
  refine (((hasDerivAt_expSemigroupCLM L (t - s)).comp_const_sub t s).mul
    (hasDerivAt_expSemigroupCLM L' s)).congr_deriv ?_
  rw [expSemigroupCLM_mul_generator_comm L' s, mul_sub, sub_mul, mul_assoc _ L']
  exact (congrArg (· + expSemigroupCLM L (t - s) * (L' * expSemigroupCLM L' s))
    (neg_mul _ _)).trans (neg_add_eq_sub _ _)

/-- **Lemma 7.1** (Duhamel formula for matrix semigroups). -/
theorem duhamel_formula
    (L L' : MatrixCLM (Fin D)) (t : ℝ) (ht : 0 ≤ t) :
    expSemigroupCLM L' t - expSemigroupCLM L t =
      ∫ s in Set.Icc 0 t,
        expSemigroupCLM L (t - s) * (L' - L) * expSemigroupCLM L' s := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  have hcont : Continuous fun s ↦ expSemigroupCLM L (t - s) * (L' - L) * expSemigroupCLM L' s :=
    (((expSemigroupCLM_continuous L).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (expSemigroupCLM_continuous L')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_semigroup_product L L' t s) (hcont.intervalIntegrable 0 t)]
  change expSemigroupCLM L' t - expSemigroupCLM L t =
      expSemigroupCLM L (t - t) * expSemigroupCLM L' t -
        expSemigroupCLM L (t - 0) * expSemigroupCLM L' 0
  rw [sub_self, sub_zero, expSemigroupCLM_zero, expSemigroupCLM_zero, one_mul, mul_one]

/-! ## Corollary 7.1 for an arbitrary submultiplicative norm -/

/-- One step of the Duhamel iteration: if `‖T u‖ ≤ M` and `‖f u‖ ≤ K (u ‖Δ‖ M) ^ n / n!` on
`[0, s]`, then `‖∫ u in [0, s], T (s - u) Δ f u‖ ≤ K (s ‖Δ‖ M) ^ (n + 1) / (n + 1)!`. -/
private theorem norm_setIntegral_mul_mul_le_of_factorial_bound
    {A : Type*} [NormedRing A] [NormedSpace ℝ A] (T f : ℝ → A) (Δ : A) {s M K : ℝ} (hs : 0 ≤ s)
    (n : ℕ) (hT : ∀ u ∈ Set.Icc 0 s, ‖T u‖ ≤ M)
    (hf : ∀ u ∈ Set.Icc 0 s, ‖f u‖ ≤ K * ((u * ‖Δ‖ * M) ^ n / n.factorial)) :
    ‖∫ u in Set.Icc 0 s, T (s - u) * Δ * f u‖ ≤
      K * ((s * ‖Δ‖ * M) ^ (n + 1) / (n + 1).factorial) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hT 0 (Set.left_mem_Icc.2 hs))
  set C : ℝ := M * ‖Δ‖ * K * (‖Δ‖ * M) ^ n / n.factorial with hC
  have hpointwise (u : ℝ) (hu : u ∈ Set.Icc 0 s) : ‖T (s - u) * Δ * f u‖ ≤ C * u ^ n := by
    calc ‖T (s - u) * Δ * f u‖ ≤ ‖T (s - u)‖ * ‖Δ‖ * ‖f u‖ := norm_mul₃_le
      _ ≤ M * ‖Δ‖ * (K * ((u * ‖Δ‖ * M) ^ n / n.factorial)) := by
          gcongr
          · exact hT _ ⟨sub_nonneg.2 hu.2, sub_le_self s hu.1⟩
          · exact hf u hu
      _ = C * u ^ n := by rw [hC]; ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  calc ‖∫ u in (0 : ℝ)..s, T (s - u) * Δ * f u‖ ≤ ∫ u in (0 : ℝ)..s, C * u ^ n :=
        intervalIntegral.norm_integral_le_of_norm_le hs
          (ae_of_all _ fun u hu ↦ hpointwise u (Set.Ioc_subset_Icc_self hu))
          ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 s)
    _ = K * ((s * ‖Δ‖ * M) ^ (n + 1) / (n + 1).factorial) := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow n.succ_ne_zero, sub_zero,
          hC, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        field_simp
        ring

/-- The norm estimate in Wolf Corollary 7.1 uses only the Duhamel identity,
the triangle inequality for the Bochner integral, and submultiplicativity.
Consequently it holds for every norm making the ambient algebra a normed
ring. In Wolf's setting this is the operator norm induced by any chosen norm
on the finite-dimensional state space (source lines 47--50 and 133--140).

Source: Wolf, *Quantum Channels & Operations: Guided Tour*, Corollary 7.1;
`Notes/WolfNoteTexSource/ch07_semigroup_structure.tex`, lines 133--140. -/
theorem perturbation_bound_of_duhamel
    {A : Type*} [NormedRing A] [NormedSpace ℝ A] [CompleteSpace A]
    (T T' : ℝ → A) (Δ : A) (t M M' : ℝ) (ht : 0 ≤ t)
    (hduhamel : T' t - T t =
      ∫ s in Set.Icc 0 t, T (t - s) * Δ * T' s)
    (hT : ∀ s ∈ Set.Icc 0 t, ‖T s‖ ≤ M)
    (hT' : ∀ s ∈ Set.Icc 0 t, ‖T' s‖ ≤ M') :
    ‖T' t - T t‖ ≤ t * ‖Δ‖ * M * M' := by
  rw [hduhamel]
  exact (norm_setIntegral_mul_mul_le_of_factorial_bound T T' Δ ht 0 hT
    (by simpa using hT')).trans_eq (by simp; ring)

/-! ## Auxiliary estimate for biSup bounds -/

private lemma norm_expSemigroup_le_biSup (L : MatrixCLM (Fin D)) {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ} (hx : x ∈ Set.Icc 0 t) :
    ‖expSemigroupCLM L x‖ ≤ ⨆ s ∈ Set.Icc 0 t, ‖expSemigroupCLM L s‖ := by
  have hbdd : BddAbove ((fun s => ‖expSemigroupCLM L s‖) '' Set.Icc 0 t) :=
    isCompact_Icc.bddAbove_image
      (continuous_norm.comp (expSemigroupCLM_continuous L)).continuousOn
  obtain ⟨C, hC⟩ := hbdd
  have hC_nonneg : 0 ≤ C :=
    le_trans (norm_nonneg _) (hC ⟨0, Set.left_mem_Icc.mpr ht, rfl⟩)
  -- BddAbove for the outer iSup
  have hbdd_outer : BddAbove (Set.range
      (fun s => ⨆ (_ : s ∈ Set.Icc 0 t), ‖expSemigroupCLM L s‖)) := by
    refine ⟨C, fun a ⟨s, hs⟩ => ?_⟩
    subst hs
    change (⨆ (_ : s ∈ Set.Icc 0 t), ‖expSemigroupCLM L s‖) ≤ C
    by_cases hsm : s ∈ Set.Icc 0 t
    · rw [ciSup_pos hsm]; exact hC ⟨s, hsm, rfl⟩
    · rw [ciSup_neg hsm, Real.sSup_empty]; exact hC_nonneg
  -- Main bound
  have h1 : ‖expSemigroupCLM L x‖ =
      ⨆ (_ : x ∈ Set.Icc 0 t), ‖expSemigroupCLM L x‖ :=
    (ciSup_pos (f := fun _ => ‖expSemigroupCLM L x‖) hx).symm
  rw [h1]
  exact le_ciSup hbdd_outer x

/-! ## Corollary 7.1: Perturbation bound -/

/-- **Corollary 7.1** (perturbation of generators). -/
theorem perturbation_bound
    (L L' : MatrixCLM (Fin D)) (t : ℝ) (ht : 0 ≤ t) :
    ‖expSemigroupCLM L' t - expSemigroupCLM L t‖ ≤
      t * ‖L' - L‖ *
        (⨆ s ∈ Set.Icc 0 t, ‖expSemigroupCLM L s‖) *
        (⨆ s ∈ Set.Icc 0 t, ‖expSemigroupCLM L' s‖) := by
  exact perturbation_bound_of_duhamel
    (T := expSemigroupCLM L) (T' := expSemigroupCLM L') (Δ := L' - L)
    (t := t)
    (M := ⨆ s ∈ Set.Icc 0 t, ‖expSemigroupCLM L s‖)
    (M' := ⨆ s ∈ Set.Icc 0 t, ‖expSemigroupCLM L' s‖)
    ht (duhamel_formula L L' t ht)
    (fun s hs => norm_expSemigroup_le_biSup L ht hs)
    (fun s hs => norm_expSemigroup_le_biSup L' ht hs)

/-- Simplified perturbation bound for quantum channels (where ‖T_s‖ ≤ 1):
`‖T'_t - T_t‖ ≤ t · ‖Δ‖`. -/
theorem perturbation_bound_unit_norm
    (L L' : MatrixCLM (Fin D)) (t : ℝ) (ht : 0 ≤ t)
    (hT : ∀ s ∈ Set.Icc 0 t, ‖expSemigroupCLM L s‖ ≤ 1)
    (hT' : ∀ s ∈ Set.Icc 0 t, ‖expSemigroupCLM L' s‖ ≤ 1) :
    ‖expSemigroupCLM L' t - expSemigroupCLM L t‖ ≤ t * ‖L' - L‖ := by
  exact (perturbation_bound_of_duhamel (expSemigroupCLM L) (expSemigroupCLM L') (L' - L)
    t 1 1 ht (duhamel_formula L L' t ht) hT hT').trans_eq (by rw [mul_one, mul_one])

/-! ## Dyson-Phillips iterates -/

/-- Recursive Dyson-Phillips terms built from the unperturbed semigroup `L`
and perturbation `L' - L`. -/
noncomputable def dysonTerm
    (L L' : MatrixCLM (Fin D)) (t : ℝ) : ℕ → MatrixCLM (Fin D)
  | 0 => expSemigroupCLM L t
  | n + 1 =>
      ∫ s in Set.Icc 0 t,
        expSemigroupCLM L (t - s) * (L' - L) * dysonTerm L L' s n

@[simp] lemma dysonTerm_zero (L L' : MatrixCLM (Fin D)) (t : ℝ) :
    dysonTerm L L' t 0 = expSemigroupCLM L t := rfl

@[simp] lemma dysonTerm_succ (L L' : MatrixCLM (Fin D)) (t : ℝ) (n : ℕ) :
    dysonTerm L L' t (n + 1) =
      ∫ s in Set.Icc 0 t,
        expSemigroupCLM L (t - s) * (L' - L) * dysonTerm L L' s n := rfl

/-- Summability criterion for Dyson terms from a factorial majorant.
This states the M-test step independently of the inductive norm proof. -/
lemma summable_dysonTerm_of_factorial_bound
    (L L' : MatrixCLM (Fin D)) {t M : ℝ}
    (hbound : ∀ n, ‖dysonTerm L L' t n‖ ≤ M * ((t * ‖L' - L‖ * M) ^ n / ↑(n.factorial))) :
    Summable (fun n => dysonTerm L L' t n) := by
  refine Summable.of_norm_bounded ?_ hbound
  simpa [mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using
    (Real.summable_pow_div_factorial (t * ‖L' - L‖ * M)).mul_left M

/-- Factorial norm bound for Dyson–Phillips iterates (Wolf Equation 7.13 estimate).
For `s ∈ [0, t]` and `M = sup_{u ∈ [0,t]} ‖exp(uL)‖`:
`‖T'ⁿ(s)‖ ≤ M · (s · ‖Δ‖ · M)ⁿ / n!`. -/
theorem norm_dysonTerm_le (L L' : MatrixCLM (Fin D)) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    ‖dysonTerm L L' s n‖ ≤
      (⨆ u ∈ Set.Icc 0 t, ‖expSemigroupCLM L u‖) *
      ((s * ‖L' - L‖ * (⨆ u ∈ Set.Icc 0 t, ‖expSemigroupCLM L u‖)) ^ n /
        ↑(n.factorial)) := by
  induction n generalizing s with
  | zero =>
    simp only [dysonTerm_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one]
    exact norm_expSemigroup_le_biSup L ht hs
  | succ n ih =>
    exact norm_setIntegral_mul_mul_le_of_factorial_bound (expSemigroupCLM L)
      (dysonTerm L L' · n) (L' - L) hs.1 n
      (fun u hu ↦ norm_expSemigroup_le_biSup L ht ⟨hu.1, hu.2.trans hs.2⟩)
      fun u hu ↦ ih ⟨hu.1, hu.2.trans hs.2⟩

/-- Factorial norm bound specialised to `s = t`. -/
theorem norm_dysonTerm_le_at (L L' : MatrixCLM (Fin D)) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ‖dysonTerm L L' t n‖ ≤
      (⨆ u ∈ Set.Icc 0 t, ‖expSemigroupCLM L u‖) *
      ((t * ‖L' - L‖ * (⨆ u ∈ Set.Icc 0 t, ‖expSemigroupCLM L u‖)) ^ n /
        ↑(n.factorial)) :=
  norm_dysonTerm_le L L' ht n (Set.right_mem_Icc.mpr ht)

/-- The Dyson–Phillips series `∑ₙ T'ⁿ(t)` converges in operator norm. -/
theorem summable_dysonTerm (L L' : MatrixCLM (Fin D)) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n => dysonTerm L L' t n) :=
  summable_dysonTerm_of_factorial_bound L L'
    (fun n => norm_dysonTerm_le_at L L' ht n)

/-! ## Continuity of Dyson iterates -/

/-- The `(n+1)`-th Dyson term vanishes for non-positive time. -/
private lemma dysonTerm_succ_nonpos (L L' : MatrixCLM (Fin D)) (n : ℕ) {t : ℝ}
    (ht : t ≤ 0) : dysonTerm L L' t (n + 1) = 0 := by
  rw [dysonTerm_succ]
  apply setIntegral_measure_zero
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
  linarith

/-- Each Dyson iterate `t ↦ T'ⁿ(t)` is continuous in the time parameter. -/
theorem dysonTerm_continuous (L L' : MatrixCLM (Fin D)) (n : ℕ) :
    Continuous (fun t => dysonTerm L L' t n) := by
  induction n with
  | zero => exact expSemigroupCLM_continuous L
  | succ n ih =>
    -- The interval integral version G(t) = ∫₀ᵗ T_{t-s} Δ T'ⁿ(s) ds is globally continuous.
    set g : ℝ → ℝ → MatrixCLM (Fin D) :=
      fun t s => expSemigroupCLM L (t - s) * (L' - L) * dysonTerm L L' s n
    have hg_cont : Continuous g.uncurry := by
      apply Continuous.mul
      · apply Continuous.mul
        · exact (expSemigroupCLM_continuous L).comp (continuous_fst.sub continuous_snd)
        · exact continuous_const
      · exact ih.comp continuous_snd
    have hG_cont : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, g t s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg_cont continuous_id
    -- On Ici 0: dysonTerm agrees with the interval integral (hence continuous there).
    have h_Ici : ContinuousOn (fun t => dysonTerm L L' t (n + 1)) (Set.Ici 0) := by
      apply ContinuousOn.congr hG_cont.continuousOn
      intro t ht
      dsimp only
      rw [dysonTerm_succ, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht]
    -- On Iic 0: dysonTerm is 0 (hence continuous there).
    have h_Iic : ContinuousOn (fun t => dysonTerm L L' t (n + 1)) (Set.Iic 0) :=
      continuousOn_const.congr fun _ ht => dysonTerm_succ_nonpos L L' n ht
    -- Paste: Ici 0 ∪ Iic 0 = univ, both are closed.
    rw [← continuousOn_univ, ← Set.Ici_union_Iic (a := (0 : ℝ))]
    exact h_Ici.union_of_isClosed h_Iic isClosed_Ici isClosed_Iic

/-! ## Integrability of Dyson integrands -/

/-- The integrand `s ↦ T_{t−s} Δ f(s)` is integrable on `[0, t]` for continuous `f`. -/
private lemma integrableOn_dyson_integrand (L Δ : MatrixCLM (Fin D)) {f : ℝ → MatrixCLM (Fin D)}
    (hf : Continuous f) (t : ℝ) :
    IntegrableOn (fun s ↦ expSemigroupCLM L (t - s) * Δ * f s) (Set.Icc 0 t) :=
  ((((expSemigroupCLM_continuous L).comp (continuous_const.sub continuous_id)).mul
    continuous_const).mul hf).continuousOn.integrableOn_Icc

/-! ## Dyson series identity (Wolf Equation 7.13) -/

/-- Integral representation of the Dyson series remainder:
`T'_t − ∑_{n<N+1} T'ⁿ(t) = ∫₀ᵗ T_{t−s} Δ (T'_s − ∑_{n<N} T'ⁿ(s)) ds`. -/
private theorem dysonRemainder_integral_eq (L L' : MatrixCLM (Fin D))
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    expSemigroupCLM L' t - ∑ n ∈ Finset.range (N + 1), dysonTerm L L' t n =
      ∫ s in Set.Icc 0 t, expSemigroupCLM L (t - s) * (L' - L) *
        (expSemigroupCLM L' s - ∑ n ∈ Finset.range N, dysonTerm L L' s n) := by
  rw [Finset.sum_range_succ', dysonTerm_zero, add_comm, ← sub_sub, duhamel_formula L L' t ht]
  have hint (n : ℕ) := integrableOn_dyson_integrand L (L' - L) (dysonTerm_continuous L L' n) t
  have hsub := integral_sub
    (integrableOn_dyson_integrand L (L' - L) (expSemigroupCLM_continuous L') t)
    (integrable_finsetSum (Finset.range N) fun n _ ↦ hint n)
  rw [integral_finsetSum _ fun n _ ↦ hint n] at hsub
  refine hsub.symm.trans (integral_congr_ae (ae_of_all _ fun s ↦ ?_))
  dsimp only
  rw [mul_sub (expSemigroupCLM L (t - s) * (L' - L)), Finset.mul_sum]
  rfl

/-- **Factorial norm bound on the Dyson series remainder.**
For `s ∈ [0,t]`, `M = sup_{u ∈ [0,t]} ‖T_u‖`, `M' = sup_{u ∈ [0,t]} ‖T'_u‖`:
`‖T'_s − ∑_{n<N} T'ⁿ(s)‖ ≤ M' · (s · ‖Δ‖ · M)^N / N!`. -/
theorem norm_dysonRemainder_le (L L' : MatrixCLM (Fin D)) {t : ℝ} (ht : 0 ≤ t) (N : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    ‖expSemigroupCLM L' s - ∑ n ∈ Finset.range N, dysonTerm L L' s n‖ ≤
      (⨆ u ∈ Set.Icc 0 t, ‖expSemigroupCLM L' u‖) *
      ((s * ‖L' - L‖ * (⨆ u ∈ Set.Icc 0 t, ‖expSemigroupCLM L u‖)) ^ N /
        ↑(N.factorial)) := by
  induction N generalizing s with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact norm_expSemigroup_le_biSup L' ht hs
  | succ N ihN =>
    rw [dysonRemainder_integral_eq L L' hs.1 N]
    exact norm_setIntegral_mul_mul_le_of_factorial_bound (expSemigroupCLM L)
      (fun u ↦ expSemigroupCLM L' u - ∑ n ∈ Finset.range N, dysonTerm L L' u n) (L' - L) hs.1 N
      (fun u hu ↦ norm_expSemigroup_le_biSup L ht ⟨hu.1, hu.2.trans hs.2⟩)
      fun u hu ↦ ihN ⟨hu.1, hu.2.trans hs.2⟩

/-- **Dyson series identity** (Wolf Equation 7.13):
the Dyson–Phillips series `∑ₙ T'⁽ⁿ⁾(t)` equals the perturbed semigroup `T'_t`.
This completes the Dyson–Phillips expansion for matrix semigroups. -/
theorem dyson_series_eq (L L' : MatrixCLM (Fin D)) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n => dysonTerm L L' t n) (expSemigroupCLM L' t) := by
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop
    (t * ‖L' - L‖ * (⨆ u ∈ Set.Icc 0 t, ‖expSemigroupCLM L u‖))).const_mul
      (⨆ u ∈ Set.Icc 0 t, ‖expSemigroupCLM L' u‖)
  rw [mul_zero] at hlim
  refine (summable_dysonTerm L L' ht).hasSum_iff_tendsto_nat.2
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim))
  rw [norm_sub_rev]
  exact norm_dysonRemainder_le L L' ht N (Set.right_mem_Icc.2 ht)

/-- The tsum of the Dyson–Phillips series equals the perturbed semigroup. -/
theorem tsum_dysonTerm_eq (L L' : MatrixCLM (Fin D)) {t : ℝ} (ht : 0 ≤ t) :
    ∑' n, dysonTerm L L' t n = expSemigroupCLM L' t :=
  (dyson_series_eq L L' ht).tsum_eq

end -- noncomputable section
