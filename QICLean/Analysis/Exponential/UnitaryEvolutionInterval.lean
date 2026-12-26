/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Unitary evolutions on a closed interval

The equation `U' = i G U` with a continuous Hermitian generator on the interval `[0, T]`, where
the derivative at an endpoint is one-sided. The solutions of `UnitaryEvolution.lean` are defined
for all times and their existence needs a continuously differentiable generator; here the
generator is only continuous, and only on the interval.

## Main results

* `MatrixEvolution.exists_solution_Icc`: the linear equation `U' = A U` has a solution on `[0, T]`
  for every continuous coefficient.
* `MatrixEvolution.eq_of_hasDerivWithinAt_Icc`: two solutions with the same initial value agree.
* `MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc`: the solution of `U' = i G U` with
  `U(0) = 1` is unitary.
* `MatrixEvolution.exists_unitary_solution_Icc`: its existence.
* `MatrixEvolution.commute_of_hasDerivWithinAt_Icc`: a matrix commuting with the generator at all
  times commutes with the solution.
* `MatrixEvolution.mem_of_hasDerivWithinAt_Icc`: the solution lies in every subalgebra that contains
  the generator at all times.
* `MatrixEvolution.norm_sub_le_of_hasDerivWithinAt_Icc`: Duhamel's bound for two generators.
* `MatrixEvolution.norm_le_of_hasDerivWithinAt_commutator_add`: along `C' = i [C, G] + r` the norm
  grows at most by the integral of a bound on `‖r‖`.
* `MatrixEvolution.norm_commutator_le_add_integral`: the commutator with an evolved matrix.
* `MatrixEvolution.hasDerivWithinAt_conjTranspose_mul`: the interaction picture.
* `MatrixEvolution.norm_sub_mul_mul_le`: a perturbation split into two commuting evolutions.
-/

@[expose] public section

open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two differentiable curves on adjacent intervals that agree at the common endpoint, and whose
derivatives agree there, form one differentiable curve. -/
theorem hasDerivWithinAt_ite_Icc {f g f' : ℝ → E} {a b c : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hg : ∀ t ∈ Icc b c, HasDerivWithinAt g (f' t) (Icc b c) t) (hfg : f b = g b)
    {t : ℝ} (ht : t ∈ Icc a c) :
    HasDerivWithinAt (fun s ↦ if s ≤ b then f s else g s) (f' t) (Icc a c) t := by
  have hl : ∀ s ∈ Icc a b, (if s ≤ b then f s else g s) = f s := fun s hs ↦ ite_eq_left hs.2
  have hr : ∀ s ∈ Icc b c, (if s ≤ b then f s else g s) = g s := fun s hs ↦ by
    by_cases h : s ≤ b
    · obtain rfl : s = b := le_antisymm h hs.1
      rw [ite_eq_left h, hfg]
    · rw [ite_eq_right h]
  have hL : t ≤ b → HasDerivWithinAt (fun s ↦ if s ≤ b then f s else g s) (f' t) (Icc a b) t :=
    fun h ↦ (hf t ⟨ht.1, h⟩).congr hl (hl t ⟨ht.1, h⟩)
  have hR : b ≤ t → HasDerivWithinAt (fun s ↦ if s ≤ b then f s else g s) (f' t) (Icc b c) t :=
    fun h ↦ (hg t ⟨h, ht.2⟩).congr hr (hr t ⟨h, ht.2⟩)
  rcases lt_trichotomy t b with h | h | h
  · refine (hL h.le).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs hsb
    exact ⟨hs.1, hsb.le⟩
  · refine ((hL h.le).union (hR h.ge)).mono fun s hs ↦ ?_
    rcases le_total s b with h' | h'
    · exact Or.inl ⟨hs.1, h'⟩
    · exact Or.inr ⟨h', hs.2⟩
  · refine (hR h.le).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs hsb
    exact ⟨hsb.le, hs.2⟩

/-- A curve on `[0, T]` whose derivative is bounded by a continuous function `φ` moves by at most
the integral of `φ`. -/
theorem norm_sub_le_integral_of_hasDerivWithinAt_Icc {f f' : ℝ → E} {φ : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t) (hφ : Continuous φ)
    (hbound : ∀ t ∈ Icc 0 T, ‖f' t‖ ≤ φ t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t - f 0‖ ≤ ∫ s in (0 : ℝ)..t, φ s := by
  have hB (s : ℝ) : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, φ u) (φ s) s :=
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 s)
      hφ.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
  have hc : ContinuousOn f (Icc 0 T) := fun s hs ↦ (hf s hs).continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt (fun r ↦ f r - f 0) (f' s) (Ici s) s :=
    ((hf s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))).sub_const (f 0)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (hc.sub continuousOn_const) hd
    (by simp) hB (fun s hs ↦ hbound s ⟨hs.1, hs.2.le⟩) ht

end Glue

namespace MatrixEvolution

variable {n : Type*} [Fintype n] [DecidableEq n] {T : ℝ} {G H U V : ℝ → Matrix n n ℂ}

/-- A solution on a short interval, whose length depends on the bound of the coefficient only. -/
private theorem exists_solution_short {A : ℝ → Matrix n n ℂ} {M : ℝ≥0} {s δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ContinuousOn A (Icc s (s + δ))) (hbound : ∀ t ∈ Icc s (s + δ), ‖A t‖ ≤ M)
    (hM : 2 * ((M : ℝ) + 1) * δ ≤ 1) (X0 : Matrix n n ℂ) :
    ∃ U : ℝ → Matrix n n ℂ, U s = X0 ∧
      ∀ t ∈ Icc s (s + δ), HasDerivWithinAt U (A t * U t) (Icc s (s + δ)) t := by
  let a : ℝ≥0 := ‖X0‖₊ + 1
  let L : ℝ≥0 := 2 * (M + 1) * a
  let t0 : Icc s (s + δ) := ⟨s, le_rfl, by linarith⟩
  have hPL : IsPicardLindelof (fun t X ↦ A t * X) t0 X0 a 0 L M := by
    constructor
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro X hX Y hY
      simp only [dist_eq_norm, ← mul_sub]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _))
    · exact fun X _ ↦ hA.mul continuousOn_const
    · intro t ht X hX
      have hdist : ‖X - X0‖ ≤ (a : ℝ) := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hX
      have hXnorm : ‖X‖ ≤ 2 * (a : ℝ) := by
        have htriangle := norm_le_norm_sub_add X X0
        have ha : (a : ℝ) = ‖X0‖ + 1 := by simp [a]
        linarith
      change ‖A t * X‖ ≤ 2 * ((M : ℝ) + 1) * (a : ℝ)
      calc
        ‖A t * X‖ ≤ ‖A t‖ * ‖X‖ := norm_mul_le _ _
        _ ≤ (M : ℝ) * (2 * (a : ℝ)) :=
          mul_le_mul (hbound t ht) hXnorm (norm_nonneg _) M.coe_nonneg
        _ ≤ 2 * ((M : ℝ) + 1) * (a : ℝ) := by linarith [a.coe_nonneg]
    · change (2 * ((M : ℝ) + 1) * (a : ℝ)) * max (s + δ - s) (s - s) ≤ (a : ℝ) - 0
      rw [add_sub_cancel_left, sub_self, max_eq_left hδ, sub_zero]
      calc
        (2 * ((M : ℝ) + 1) * (a : ℝ)) * δ = (2 * ((M : ℝ) + 1) * δ) * (a : ℝ) := by ring
        _ ≤ 1 * (a : ℝ) := mul_le_mul_of_nonneg_right hM a.coe_nonneg
        _ = (a : ℝ) := one_mul _
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [DecidableEq n] in
/-- **Existence for a continuous coefficient on a closed interval.** The equation `U' = A U` has a
solution on `[0, T]` with every initial value. No Hermiticity is used. -/
theorem exists_solution_Icc {A : ℝ → Matrix n n ℂ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
    (X0 : Matrix n n ℂ) :
    ∃ U : ℝ → Matrix n n ℂ, U 0 = X0 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt U (A t * U t) (Icc 0 T) t := by
  classical
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let M : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hM : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ M := fun t ht ↦ (hC t ht).trans (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ((M : ℝ) + 1) * T)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set δ : ℝ := T / N with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hNδ : (N : ℝ) * δ = T := by rw [hδdef]; field_simp
  have hMδ : 2 * ((M : ℝ) + 1) * δ ≤ 1 := by
    rw [hδdef, ← mul_div_assoc, div_le_one hN0]
    exact hN.le
  have key : ∀ k : ℕ, k ≤ N → ∃ U : ℝ → Matrix n n ℂ, U 0 = X0 ∧
      ∀ t ∈ Icc 0 (k * δ), HasDerivWithinAt U (A t * U t) (Icc 0 (k * δ)) t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ X0, rfl, fun t ht ↦ ?_⟩
      have hset : Icc (0 : ℝ) (((0 : ℕ) : ℝ) * δ) = {0} := by simp
      rw [hset] at ht ⊢
      obtain rfl : t = 0 := ht
      exact HasFDerivWithinAt.singleton
    | succ k ih =>
      intro hk
      obtain ⟨U, hU0, hU⟩ := ih (by omega)
      have hk' : (k : ℝ) * δ + δ ≤ T := by
        have h1 : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
        nlinarith
      have hkδ : 0 ≤ (k : ℝ) * δ := by positivity
      have hsub : Icc ((k : ℝ) * δ) (k * δ + δ) ⊆ Icc 0 T := Icc_subset_Icc hkδ hk'
      obtain ⟨W, hW0, hW⟩ := exists_solution_short hδ (hA.mono hsub)
        (fun t ht ↦ hM t (hsub ht)) hMδ (U (k * δ))
      have hglue : ∀ t ∈ Icc (k * δ) (k * δ + δ),
          A t * W t = A t * (if t ≤ k * δ then U t else W t) := fun t ht ↦ by
        by_cases h : t ≤ k * δ
        · rw [ite_eq_left h, le_antisymm h ht.1, hW0]
        · rw [ite_eq_right h]
      refine ⟨fun t ↦ if t ≤ k * δ then U t else W t, by simp [hkδ, hU0], fun t ht ↦ ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul] at ht ⊢
      exact hasDerivWithinAt_ite_Icc
        (f' := fun t ↦ A t * (if t ≤ k * δ then U t else W t))
        (fun t ht ↦ by simpa only [ite_eq_left ht.2] using hU t ht)
        (fun t ht ↦ by simpa only [← hglue t ht] using hW t ht) hW0.symm ht
  obtain ⟨U, hU0, hU⟩ := key N le_rfl
  exact ⟨U, hU0, by rwa [hNδ] at hU⟩

omit [DecidableEq n] in
/-- Uniqueness for a continuous coefficient on a closed interval. -/
theorem eq_of_hasDerivWithinAt_Icc {A : ℝ → Matrix n n ℂ} (hA : ContinuousOn A (Icc 0 T))
    (h0 : U 0 = V 0) (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (A t * U t) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (A t * V t) (Icc 0 T) t) {t : ℝ}
    (ht : t ∈ Icc 0 T) : U t = V t := by
  classical
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hr {W : ℝ → Matrix n n ℂ}
      (hW : ∀ t ∈ Icc 0 T, HasDerivWithinAt W (A t * W t) (Icc 0 T) t) (s : ℝ)
      (hs : s ∈ Ico 0 T) : HasDerivWithinAt W (A s * W s) (Ici s) s :=
    (hW s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
  refine ODE_solution_unique_of_mem_Icc_right (v := fun t X ↦ A t * X) (s := fun _ ↦ univ)
    (K := K) (fun s hs ↦ LipschitzOnWith.of_dist_le_mul fun X _ Y _ ↦ ?_)
    (fun s hs ↦ (hU s hs).continuousWithinAt) (hr hU) (fun _ _ ↦ mem_univ _)
    (fun s hs ↦ (hV s hs).continuousWithinAt) (hr hV) (fun _ _ ↦ mem_univ _) h0 ht
  simp only [dist_eq_norm, ← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((hC s ⟨hs.1, hs.2.le⟩).trans (le_max_left _ _)) (norm_nonneg _))

/-- Multiplication by a unitary on the right and the adjoint of a unitary on the left preserves
the operator norm. -/
theorem norm_conjTranspose_mul_mul_eq {U V : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (hV : V ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) : ‖Uᴴ * A * V‖ = ‖A‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ hV, ← Matrix.star_eq_conjTranspose,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)]

omit [DecidableEq n] in
/-- The derivative of `Uᴴ C V` along two solutions, where the first generator is Hermitian. -/
theorem hasDerivWithinAt_conjTranspose_mul_mul {s : Set ℝ} {t : ℝ} {C : ℝ → Matrix n n ℂ}
    {C' : Matrix n n ℂ} (hG : (G t).IsHermitian)
    (hU : HasDerivWithinAt U (Complex.I • (G t * U t)) s t) (hC : HasDerivWithinAt C C' s t)
    (hV : HasDerivWithinAt V (Complex.I • (H t * V t)) s t) :
    HasDerivWithinAt (fun r ↦ (U r)ᴴ * C r * V r)
      ((U t)ᴴ * (Complex.I • (C t * H t - G t * C t) + C') * V t) s t := by
  classical
  have hstar : HasDerivWithinAt (fun r ↦ (U r)ᴴ) (Complex.I • (G t * U t))ᴴ s t := by
    simpa only [Matrix.star_eq_conjTranspose] using hU.star
  have h := (hstar.mul hC).mul hV
  refine h.congr_deriv ?_
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hG.eq]
  simp only [Pi.mul_apply, Complex.star_def, Complex.conj_I, neg_smul,
    smul_mul_assoc, mul_smul_comm, neg_mul,
    mul_add, add_mul, smul_sub, mul_sub, sub_mul, mul_assoc]
  abel

/-- A continuous Hermitian generator on `[0, T]` preserves unitarity. -/
theorem mem_unitaryGroup_of_hasDerivWithinAt_Icc (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian)
    (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 T) t) {t : ℝ}
    (ht : t ∈ Icc 0 T) : U t ∈ Matrix.unitaryGroup n ℂ := by
  have h := norm_sub_le_integral_of_hasDerivWithinAt_Icc (φ := fun _ ↦ 0) (f' := fun _ ↦ 0)
    (f := fun r ↦ (U r)ᴴ * 1 * U r) (fun s hs ↦
      (hasDerivWithinAt_conjTranspose_mul_mul (hG s hs) (hU s hs)
        (hasDerivWithinAt_const s _ 1) (hU s hs)).congr_deriv (by simp))
    continuous_const (fun _ _ ↦ by simp) ht
  rw [intervalIntegral.integral_zero, norm_le_zero_iff, sub_eq_zero] at h
  exact Matrix.mem_unitaryGroup_iff'.mpr (by simpa [hU0, Matrix.star_eq_conjTranspose] using h)

/-- **The evolution of a continuous Hermitian generator on a closed interval.** -/
theorem exists_unitary_solution_Icc (hT : 0 ≤ T) (hGc : ContinuousOn G (Icc 0 T))
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian) :
    ∃ U : ℝ → Matrix n n ℂ, U 0 = 1 ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, U t ∈ Matrix.unitaryGroup n ℂ := by
  obtain ⟨U, hU0, hU⟩ := exists_solution_Icc (A := fun t ↦ Complex.I • G t) hT
    (hGc.const_smul Complex.I) 1
  have hU' : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 T) t :=
    fun t ht ↦ by simpa only [smul_mul_assoc] using hU t ht
  exact ⟨U, hU0, hU', fun t ht ↦ mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU0 hU' ht⟩

omit [DecidableEq n] in
/-- Uniqueness of the evolution of a continuous generator on a closed interval. -/
theorem eq_of_hasDerivWithinAt_smul_Icc (hGc : ContinuousOn G (Icc 0 T)) (h0 : U 0 = V 0)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (Complex.I • (G t * V t)) (Icc 0 T) t) {t : ℝ}
    (ht : t ∈ Icc 0 T) : U t = V t := by
  classical
  exact eq_of_hasDerivWithinAt_Icc (A := fun t ↦ Complex.I • G t) (hGc.const_smul Complex.I) h0
    (fun t ht ↦ by simpa only [smul_mul_assoc] using hU t ht)
    (fun t ht ↦ by simpa only [smul_mul_assoc] using hV t ht) ht

/-- A matrix that commutes with the generator at all times commutes with the evolution. -/
theorem commute_of_hasDerivWithinAt_Icc (hGc : ContinuousOn G (Icc 0 T)) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 T) t)
    {W : Matrix n n ℂ} (hW : ∀ t ∈ Icc 0 T, Commute W (G t)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Commute W (U t) :=
  eq_of_hasDerivWithinAt_smul_Icc (U := fun t ↦ W * U t) (V := fun t ↦ U t * W) hGc
    (by simp [hU0])
    (fun s hs ↦ ((hU s hs).const_mul W).congr_deriv (by
      rw [mul_smul_comm, ← mul_assoc, (hW s hs).eq, mul_assoc]))
    (fun s hs ↦ ((hU s hs).mul_const W).congr_deriv (by rw [smul_mul_assoc, mul_assoc])) ht

/-- **The evolution stays in the algebra of its generator.** If the generator lies in a
subalgebra at all times, so does the evolution. -/
theorem mem_of_hasDerivWithinAt_Icc (S : Subalgebra ℂ (Matrix n n ℂ))
    (hGc : ContinuousOn G (Icc 0 T)) (hGS : ∀ t ∈ Icc 0 T, G t ∈ S) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 T) t) {t : ℝ}
    (ht : t ∈ Icc 0 T) : U t ∈ S := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
  obtain ⟨P₀, hP₀⟩ := (Subalgebra.toSubmodule S).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  -- a projection of the matrices onto the subalgebra
  let P : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (LinearMap.toContinuousLinearMap
    ((Subalgebra.toSubmodule S).subtype ∘ₗ P₀)).restrictScalars ℝ
  have hPS (A : Matrix n n ℂ) : P A ∈ S := (P₀ A).property
  have hPid {A : Matrix n n ℂ} (hA : A ∈ S) : P A = A :=
    congrArg Subtype.val (LinearMap.congr_fun hP₀ ⟨A, hA⟩)
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) := (hU s hs).sub
    (P.hasFDerivAt.comp_hasDerivWithinAt s (hU s hs))
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun s ↦ U s - P (U s))
    (K := (1 + ‖P‖) * M) (fun s hs ↦ (hd s hs).continuousWithinAt)
    (fun s hs ↦ (hd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
    (by simp [hU0, hPid S.one_mem]) (fun s hs ↦ ?_) t ht
  · rw [sub_eq_zero.mp h]
    exact hPS _
  · have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    set D := Complex.I • (G s * (U s - P (U s))) with hD
    have hin : Complex.I • (G s * P (U s)) ∈ S := S.smul_mem (S.mul_mem (hGS s hs') (hPS _)) _
    have h1 : Complex.I • (G s * U s) - P (Complex.I • (G s * U s)) = D - P D := by
      have h2 : Complex.I • (G s * U s) = D + Complex.I • (G s * P (U s)) := by
        rw [hD, mul_sub, smul_sub, sub_add_cancel]
      rw [h2, map_add, hPid hin, add_sub_add_right_eq_sub]
    have hDn : ‖D‖ ≤ M * ‖U s - P (U s)‖ := by
      rw [hD, norm_smul, Complex.norm_I, one_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hM s hs') (norm_nonneg _))
    calc _ = ‖D - P D‖ := congrArg norm h1
      _ ≤ ‖D‖ + ‖P‖ * ‖D‖ := (norm_sub_le _ _).trans (add_le_add le_rfl (P.le_opNorm D))
      _ = (1 + ‖P‖) * ‖D‖ := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hDn (by positivity)

/-- **Duhamel's bound on a closed interval.** The evolutions of two Hermitian generators whose
difference is bounded by `ε` differ by at most `ε t`. -/
theorem norm_sub_le_of_hasDerivWithinAt_Icc (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (Complex.I • (H t * V t)) (Icc 0 T) t) {ε : ℝ}
    (hε : ∀ t ∈ Icc 0 T, ‖G t - H t‖ ≤ ε) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖U t - V t‖ ≤ ε * t := by
  have hUu {s : ℝ} (hs : s ∈ Icc 0 T) := mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU0 hU hs
  have hVu {s : ℝ} (hs : s ∈ Icc 0 T) := mem_unitaryGroup_of_hasDerivWithinAt_Icc hH hV0 hV hs
  have h := norm_sub_le_integral_of_hasDerivWithinAt_Icc (φ := fun _ ↦ ε)
    (f := fun r ↦ (U r)ᴴ * 1 * V r) (fun s hs ↦
      hasDerivWithinAt_conjTranspose_mul_mul (hG s hs) (hU s hs)
        (hasDerivWithinAt_const s _ 1) (hV s hs)) continuous_const (fun s hs ↦ by
      rw [norm_conjTranspose_mul_mul_eq (hUu hs) (hVu hs), add_zero, norm_smul,
        Complex.norm_I, one_mul, one_mul, mul_one, norm_sub_rev]
      exact hε s hs) ht
  have hrel : ‖U t - V t‖ = ‖(U t)ᴴ * 1 * V t - (U 0)ᴴ * 1 * V 0‖ := by
    rw [norm_sub_rev, ← CStarRing.norm_mem_unitary_mul (V t - U t) (Unitary.star_mem (hUu ht)),
      mul_sub, Unitary.star_mul_self_of_mem (hUu ht)]
    simp [hU0, hV0, Matrix.star_eq_conjTranspose]
  rw [hrel]
  simpa [mul_comm] using h

/-- **The norm along a commutator equation.** If `C' = i [C, G] + r` with a continuous Hermitian
`G` and `‖r‖ ≤ φ`, then `‖C(t)‖ ≤ ‖C(0)‖ + ∫₀ᵗ φ`: the commutator term is removed by a unitary
conjugation. This is the norm-preservation step of the proofs of propagation bounds,
Nachtergaele, Sims and Young, arXiv:1810.02428, Lemma `lem:normbd`. -/
theorem norm_le_of_hasDerivWithinAt_commutator_add (hGc : ContinuousOn G (Icc 0 T))
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian) {C r : ℝ → Matrix n n ℂ} {φ : ℝ → ℝ}
    (hC : ∀ t ∈ Icc 0 T, HasDerivWithinAt C
      (Complex.I • (C t * G t - G t * C t) + r t) (Icc 0 T) t)
    (hφ : Continuous φ) (hr : ∀ t ∈ Icc 0 T, ‖r t‖ ≤ φ t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖C t‖ ≤ ‖C 0‖ + ∫ s in (0 : ℝ)..t, φ s := by
  obtain ⟨W, hW0, hW, hWu⟩ := exists_unitary_solution_Icc (ht.1.trans ht.2) (G := fun t ↦ -G t)
    hGc.neg fun t ht ↦ (hG t ht).neg
  have h := norm_sub_le_integral_of_hasDerivWithinAt_Icc
    (f := fun s ↦ (W s)ᴴ * C s * W s) (fun s hs ↦
      hasDerivWithinAt_conjTranspose_mul_mul (H := fun t ↦ -G t) (G := fun t ↦ -G t)
        (hG s hs).neg (hW s hs) (hC s hs) (hW s hs)) hφ (fun s hs ↦ by
      rw [norm_conjTranspose_mul_mul_eq (hWu s hs) (hWu s hs)]
      refine le_of_eq_of_le (congrArg _ ?_) (hr s hs)
      rw [← add_assoc, ← smul_add]
      simp) ht
  have hnorm := norm_conjTranspose_mul_mul_eq (hWu t ht) (hWu t ht) (C t)
  have h2 := norm_le_norm_add_norm_sub' ((W t)ᴴ * C t * W t) (C 0)
  rw [hnorm] at h2
  simp only [hW0, Matrix.conjTranspose_one, one_mul, mul_one] at h
  linarith

/-- **The commutator with an evolved matrix.** Let `U' = i G U` with a Hermitian generator, and let
`K` be a continuous Hermitian family with the same commutator with `A` as `G`. If the commutators
of `B` with the evolved `K` are bounded by `φ`, then
`‖[U(t)ᴴ A U(t), B]‖ ≤ ‖[A, B]‖ + ∫₀ᵗ 2 ‖A‖ φ`. In a propagation bound `K` is the sum of the terms
of the Hamiltonian that meet the support of `A`. Nachtergaele, Sims and Young, arXiv:1810.02428,
Lemma `lem:normpresapp`. -/
theorem norm_commutator_le_add_integral {K : ℝ → Matrix n n ℂ} {A B : Matrix n n ℂ}
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian) (hKc : ContinuousOn K (Icc 0 T))
    (hK : ∀ t ∈ Icc 0 T, (K t).IsHermitian) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 T) t)
    (hcomm : ∀ t ∈ Icc 0 T, A * G t - G t * A = A * K t - K t * A) {φ : ℝ → ℝ}
    (hφ : Continuous φ)
    (hb : ∀ t ∈ Icc 0 T, ‖(U t)ᴴ * K t * U t * B - B * ((U t)ᴴ * K t * U t)‖ ≤ φ t) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ‖(U t)ᴴ * A * U t * B - B * ((U t)ᴴ * A * U t)‖ ≤
      ‖A * B - B * A‖ + ∫ s in (0 : ℝ)..t, 2 * ‖A‖ * φ s := by
  have hUu (s : ℝ) (hs : s ∈ Icc 0 T) := mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU0 hU hs
  have hUc : ContinuousOn U (Icc 0 T) := fun s hs ↦ (hU s hs).continuousWithinAt
  have hUU (s : ℝ) (hs : s ∈ Icc 0 T) (M : Matrix n n ℂ) : U s * ((U s)ᴴ * M) = M := by
    rw [← mul_assoc, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem (hUu s hs),
      one_mul]
  set a : ℝ → Matrix n n ℂ := fun s ↦ (U s)ᴴ * A * U s with ha
  set h : ℝ → Matrix n n ℂ := fun s ↦ (U s)ᴴ * K s * U s with hh
  have hder (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt a (Complex.I • (a s * h s - h s * a s)) (Icc 0 T) s := by
    refine (hasDerivWithinAt_conjTranspose_mul_mul (hG s hs) (hU s hs)
      (hasDerivWithinAt_const s (Icc 0 T) A) (hU s hs)).congr_deriv ?_
    rw [add_zero, hcomm s hs]
    simp only [ha, hh, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, hUU s hs]
  have hmain := norm_le_of_hasDerivWithinAt_commutator_add (G := h)
    (r := fun s ↦ Complex.I • (a s * (h s * B - B * h s) - (h s * B - B * h s) * a s))
    (C := fun s ↦ a s * B - B * a s) (φ := fun s ↦ 2 * ‖A‖ * φ s) ((hUc.star.mul hKc).mul hUc)
    (fun s hs ↦ Matrix.isHermitian_conjTranspose_mul_mul _ (hK s hs))
    (fun s hs ↦ (((hder s hs).mul_const B).sub ((hder s hs).const_mul B)).congr_deriv ?_)
    (continuous_const.mul hφ) (fun s hs ↦ ?_) ht
  · simpa [ha, hU0] using hmain
  · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_add]
    congr 1
    noncomm_ring
  · rw [norm_smul, Complex.norm_I, one_mul]
    have hnA : ‖a s‖ = ‖A‖ := norm_conjTranspose_mul_mul_eq (hUu s hs) (hUu s hs) A
    calc _ ≤ ‖a s‖ * ‖h s * B - B * h s‖ + ‖h s * B - B * h s‖ * ‖a s‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * ‖A‖ * ‖h s * B - B * h s‖ := by rw [hnA]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb s hs) (by positivity)

omit [DecidableEq n] in
/-- The product of two evolutions is generated by the sum of the generators when the first evolution
commutes with the second generator. -/
theorem hasDerivWithinAt_mul_of_commute {s : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U (Complex.I • (G t * U t)) s t)
    (hV : HasDerivWithinAt V (Complex.I • (H t * V t)) s t) (hUH : Commute (U t) (H t)) :
    HasDerivWithinAt (fun r ↦ U r * V r) (Complex.I • ((G t + H t) * (U t * V t))) s t := by
  classical
  refine (hU.mul hV).congr_deriv ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, add_mul, mul_assoc, ← mul_assoc (U t), hUH.eq,
    mul_assoc]

/-- **The interaction picture.** If `U' = i G U` and `V' = i (G + H) V`, then `K = Uᴴ V` solves
`K' = i (Uᴴ H U) K`. -/
theorem hasDerivWithinAt_conjTranspose_mul {s : Set ℝ} {t : ℝ} (hG : (G t).IsHermitian)
    (hUu : U t ∈ Matrix.unitaryGroup n ℂ)
    (hU : HasDerivWithinAt U (Complex.I • (G t * U t)) s t)
    (hV : HasDerivWithinAt V (Complex.I • ((G t + H t) * V t)) s t) :
    HasDerivWithinAt (fun r ↦ (U r)ᴴ * V r)
      (Complex.I • ((U t)ᴴ * H t * U t * ((U t)ᴴ * V t))) s t := by
  have h := hasDerivWithinAt_conjTranspose_mul_mul (H := fun t ↦ G t + H t) hG hU
    (hasDerivWithinAt_const t s 1) hV
  simp only [mul_one, one_mul, add_zero, add_sub_cancel_left] at h
  refine h.congr_deriv ?_
  have hUU : U t * ((U t)ᴴ * V t) = V t := by
    rw [← mul_assoc, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hUu, one_mul]
  rw [mul_assoc _ (U t), hUU, mul_smul_comm, smul_mul_assoc]

/-- **Splitting a perturbation into two commuting evolutions.** Let `U₀' = i G U₀`,
`U' = i (G + H) U` and `K_j' = i G_j K_j`, where `K₁` commutes with `G₂`. If the perturbation in the
interaction picture, `U₀ᴴ H U₀`, is within `ε` of `G₁ + G₂`, then `U` is within `ε t` of
`U₀ K₁ K₂`. -/
theorem norm_sub_mul_mul_le {U₀ K₁ K₂ G₁ G₂ : ℝ → Matrix n n ℂ}
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian) (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian)
    (hG₁ : ∀ t ∈ Icc 0 T, (G₁ t).IsHermitian) (hG₂ : ∀ t ∈ Icc 0 T, (G₂ t).IsHermitian)
    (hU₀0 : U₀ 0 = 1) (hU0 : U 0 = 1) (hK₁0 : K₁ 0 = 1) (hK₂0 : K₂ 0 = 1)
    (hU₀ : ∀ t ∈ Icc 0 T, HasDerivWithinAt U₀ (Complex.I • (G t * U₀ t)) (Icc 0 T) t)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (Complex.I • ((G t + H t) * U t)) (Icc 0 T) t)
    (hK₁ : ∀ t ∈ Icc 0 T, HasDerivWithinAt K₁ (Complex.I • (G₁ t * K₁ t)) (Icc 0 T) t)
    (hK₂ : ∀ t ∈ Icc 0 T, HasDerivWithinAt K₂ (Complex.I • (G₂ t * K₂ t)) (Icc 0 T) t)
    (hcomm : ∀ t ∈ Icc 0 T, Commute (K₁ t) (G₂ t)) {ε : ℝ}
    (hε : ∀ t ∈ Icc 0 T, ‖(U₀ t)ᴴ * H t * U₀ t - (G₁ t + G₂ t)‖ ≤ ε) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ‖U t - U₀ t * (K₁ t * K₂ t)‖ ≤ ε * t := by
  have hUu (s : ℝ) (hs : s ∈ Icc 0 T) := mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU₀0 hU₀ hs
  have h := norm_sub_le_of_hasDerivWithinAt_Icc (U := fun s ↦ (U₀ s)ᴴ * U s)
    (V := fun s ↦ K₁ s * K₂ s) (G := fun s ↦ (U₀ s)ᴴ * H s * U₀ s) (H := fun s ↦ G₁ s + G₂ s)
    (fun s hs ↦ Matrix.isHermitian_conjTranspose_mul_mul _ (hH s hs))
    (fun s hs ↦ (hG₁ s hs).add (hG₂ s hs)) (by simp [hU₀0, hU0]) (by simp [hK₁0, hK₂0])
    (fun s hs ↦ hasDerivWithinAt_conjTranspose_mul (hG s hs) (hUu s hs) (hU₀ s hs) (hU s hs))
    (fun s hs ↦ hasDerivWithinAt_mul_of_commute (hK₁ s hs) (hK₂ s hs) (hcomm s hs)) hε ht
  have hUU : U₀ t * ((U₀ t)ᴴ * U t) = U t := by
    rw [← mul_assoc, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem (hUu t ht),
      one_mul]
  rwa [← CStarRing.norm_mem_unitary_mul _ (hUu t ht), mul_sub, hUU] at h

end MatrixEvolution
