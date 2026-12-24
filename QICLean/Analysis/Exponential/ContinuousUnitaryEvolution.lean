/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import QICLean.Init.Irreducible

/-!
# Unitary evolutions on a compact interval with a continuous generator

On a closed interval `[a, b]`, the equation `U' = A(t) U` with a continuous matrix coefficient has
a solution for every initial matrix. When `A(t) = i G(t)` with `G(t)` Hermitian, the solution with
`U(a) = 1` is unitary and unique, and a path `C(t)` with `C' = i [G, C]` is transported by it:
`C(t) = U(t) C(a) U(t)ᴴ`. Derivatives are taken within the interval, one-sided at its endpoints.

`MatrixEvolution.exists_unique_unitary_solution` is the corresponding statement on the whole line
for a bounded continuously differentiable generator.

## Main results

* `MatrixEvolution.exists_solution_Icc` — existence for a continuous coefficient.
* `MatrixEvolution.exists_unitary_solution_Icc` — the unitary propagator of a continuous Hermitian
  generator, with its uniqueness.
* `MatrixEvolution.star_mul_mul_eq_of_hasDerivWithinAt` — conservation of `U(t)ᴴ C(t) V(t)`.
* `MatrixEvolution.eq_mul_mul_star_of_hasDerivWithinAt` — transport by the propagator.
* `MatrixEvolution.commute_of_hasDerivWithinAt` — a matrix commuting with every `G(t)` commutes with
  every `U(t)`.
-/

@[expose] public section

open Set Metric
open scoped Matrix.Norms.L2Operator NNReal

namespace MatrixEvolution

variable {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}

/-! ### Existence -/

/-- Existence on an interval that is short compared with the bound on the coefficient. -/
private theorem exists_solution_Icc_of_short {A : ℝ → Matrix n n ℂ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) {M : ℝ≥0} (hM : ∀ t ∈ Icc a b, ‖A t‖ ≤ M)
    (hshort : (b - a) * (2 * ((M : ℝ) + 1)) ≤ 1) (X₀ : Matrix n n ℂ) :
    ∃ U : ℝ → Matrix n n ℂ, U a = X₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt U (A t * U t) (Icc a b) t := by
  let r : ℝ≥0 := ‖X₀‖₊ + 1
  have hr : (r : ℝ) = ‖X₀‖ + 1 := by simp [r]
  have hPL : IsPicardLindelof (fun t X ↦ A t * X) (⟨a, left_mem_Icc.2 hab⟩ : Icc a b) X₀ r 0
      (2 * (M + 1) * r) M := by
    constructor
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun X _ Y _ ↦ ?_
      simp only [dist_eq_norm, ← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
    · intro X _
      exact hA.mul continuousOn_const
    · intro t ht X hX
      have hdist : ‖X - X₀‖ ≤ (r : ℝ) := by simpa only [mem_closedBall, dist_eq_norm] using hX
      have hXnorm : ‖X‖ ≤ 2 * (r : ℝ) := by linarith [norm_le_norm_sub_add X X₀]
      change ‖A t * X‖ ≤ 2 * ((M : ℝ) + 1) * (r : ℝ)
      calc ‖A t * X‖ ≤ ‖A t‖ * ‖X‖ := norm_mul_le _ _
        _ ≤ (M : ℝ) * (2 * (r : ℝ)) := mul_le_mul (hM t ht) hXnorm (norm_nonneg _) M.coe_nonneg
        _ ≤ 2 * ((M : ℝ) + 1) * (r : ℝ) := by linarith [r.coe_nonneg]
    · change (2 * ((M : ℝ) + 1) * (r : ℝ)) * max (b - a) (a - a) ≤ (r : ℝ) - 0
      rw [sub_self, max_eq_left (sub_nonneg.2 hab), sub_zero]
      nlinarith [r.coe_nonneg]
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [DecidableEq n] in
/-- **Existence for a continuous coefficient on a closed interval.** The solution is continued over
finitely many short intervals. -/
theorem exists_solution_Icc {A : ℝ → Matrix n n ℂ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (X₀ : Matrix n n ℂ) :
    ∃ U : ℝ → Matrix n n ℂ, U a = X₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt U (A t * U t) (Icc a b) t := by
  classical
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let M : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hM : ∀ t ∈ Icc a b, ‖A t‖ ≤ M := fun t ht ↦ (hC t ht).trans (le_max_left _ _)
  have hden : 0 < 2 * ((M : ℝ) + 1) := by positivity
  -- Induction on the number of short intervals, moving the right endpoint.
  have key (k : ℕ) : ∀ c, a ≤ c → c ≤ b → (c - a) * (2 * ((M : ℝ) + 1)) ≤ k →
      ∃ U : ℝ → Matrix n n ℂ, U a = X₀ ∧
        ∀ t ∈ Icc a c, HasDerivWithinAt U (A t * U t) (Icc a c) t := by
    induction k with
    | zero =>
      intro c hac hcb hk
      have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
      refine exists_solution_Icc_of_short hac (hA.mono hsub) (fun t ht ↦ hM t (hsub ht))
        (hk.trans (by simp)) X₀
    | succ k ih =>
      intro c hac hcb hk
      let d := max a (c - (2 * ((M : ℝ) + 1))⁻¹)
      have had : a ≤ d := le_max_left _ _
      have hdc : d ≤ c := max_le hac (sub_le_self _ (inv_nonneg.2 hden.le))
      have hd1 : (d - a) * (2 * ((M : ℝ) + 1)) ≤ k := by
        rcases max_cases a (c - (2 * ((M : ℝ) + 1))⁻¹) with ⟨h, -⟩ | ⟨h, -⟩
        · rw [show d = a from h, sub_self, zero_mul]
          exact k.cast_nonneg
        · rw [show d = c - (2 * ((M : ℝ) + 1))⁻¹ from h]
          have h1 : (2 * ((M : ℝ) + 1))⁻¹ * (2 * ((M : ℝ) + 1)) = 1 := inv_mul_cancel₀ hden.ne'
          push_cast at hk
          linarith
      have hd2 : (c - d) * (2 * ((M : ℝ) + 1)) ≤ 1 := by
        have h1 : (2 * ((M : ℝ) + 1))⁻¹ * (2 * ((M : ℝ) + 1)) = 1 := inv_mul_cancel₀ hden.ne'
        have h2 : c - (2 * ((M : ℝ) + 1))⁻¹ ≤ d := le_max_right _ _
        exact (mul_le_mul_of_nonneg_right (sub_le_comm.1 h2) hden.le).trans h1.le
      obtain ⟨U, hUa, hU⟩ := ih d had (hdc.trans hcb) hd1
      have hsub : Icc d c ⊆ Icc a b := Icc_subset_Icc had hcb
      obtain ⟨V, hVd, hV⟩ := exists_solution_Icc_of_short hdc (hA.mono hsub)
        (fun t ht ↦ hM t (hsub ht)) hd2 (U d)
      let W : ℝ → Matrix n n ℂ := fun t ↦ if t ≤ d then U t else V t
      have hWU : ∀ t ≤ d, W t = U t := fun t ht ↦ ite_eq_left ht
      have hWV : ∀ t, d ≤ t → W t = V t := by
        intro t ht
        rcases ht.eq_or_lt with rfl | h
        · rw [hWU _ le_rfl, hVd]
        · exact ite_eq_right h.not_ge
      have hW1 : ∀ t ∈ Icc a d, HasDerivWithinAt W (A t * W t) (Icc a d) t := by
        intro t ht
        rw [hWU t ht.2]
        exact (hU t ht).congr_of_mem (fun r hr ↦ hWU r hr.2) ht
      have hW2 : ∀ t ∈ Icc d c, HasDerivWithinAt W (A t * W t) (Icc d c) t := by
        intro t ht
        rw [hWV t ht.1]
        exact (hV t ht).congr_of_mem (fun r hr ↦ hWV r hr.1) ht
      refine ⟨W, (hWU a had).trans hUa, fun t ht ↦ ?_⟩
      rcases lt_trichotomy t d with h | rfl | h
      · refine (hW1 t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
          with r hr hr' using ⟨hr.1, le_of_lt hr'⟩
      · rw [← Icc_union_Icc_eq_Icc had hdc]
        exact (hW1 _ ⟨had, le_rfl⟩).union (hW2 _ ⟨le_rfl, hdc⟩)
      · refine (hW2 t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
          with r hr hr' using ⟨le_of_lt hr', hr.2⟩
  obtain ⟨k, hk⟩ := exists_nat_ge ((b - a) * (2 * ((M : ℝ) + 1)))
  exact key k b hab le_rfl hk

/-! ### Hermitian generators -/

variable {G C U V : ℝ → Matrix n n ℂ}

omit [DecidableEq n] in
/-- **Conservation law.** For two solutions `U`, `V` of `U' = i G U` with `G` Hermitian and a path
with `C' = i [G, C]`, the matrix `U(t)ᴴ C(t) V(t)` is constant on the interval. -/
theorem star_mul_mul_eq_of_hasDerivWithinAt (hG : ∀ t ∈ Icc a b, (G t).IsHermitian)
    (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc a b) t)
    (hV : ∀ t ∈ Icc a b, HasDerivWithinAt V (Complex.I • (G t * V t)) (Icc a b) t)
    (hC : ∀ t ∈ Icc a b,
      HasDerivWithinAt C (Complex.I • (G t * C t - C t * G t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    star (U t) * C t * V t = star (U a) * C a * V a := by
  classical
  have hzero : ∀ r ∈ Icc a b,
      HasDerivWithinAt (fun r ↦ star (U r) * C r * V r) 0 (Icc a b) r := by
    intro r hr
    refine (((hU r hr).star.mul (hC r hr)).mul (hV r hr)).congr_deriv ?_
    simp only [Pi.mul_apply, star_smul, Complex.star_def, Complex.conj_I, star_mul,
      (hG r hr).star_eq, neg_smul, neg_mul, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul,
      add_mul, smul_sub, mul_assoc]
    abel
  refine constant_of_has_deriv_right_zero (fun r hr ↦ (hzero r hr).continuousWithinAt)
    (fun r hr ↦ ?_) t ht
  exact (hzero r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)

omit [DecidableEq n] in
/-- A constant path solves `C' = i [G, C]` when it commutes with the generator. -/
private theorem hasDerivWithinAt_const_of_commute {D : Matrix n n ℂ} {s : Set ℝ} {t : ℝ}
    (h : Commute D (G t)) :
    HasDerivWithinAt (fun _ : ℝ ↦ D) (Complex.I • (G t * D - D * G t)) s t := by
  classical
  rw [h.eq, sub_self, smul_zero]
  exact hasDerivWithinAt_const t s D

/-- A solution of `U' = i G U` that starts at `1` is unitary. -/
theorem mem_unitaryGroup_of_hasDerivWithinAt (hG : ∀ t ∈ Icc a b, (G t).IsHermitian)
    (hU₀ : U a = 1) (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : U t ∈ Matrix.unitaryGroup n ℂ := by
  have h := star_mul_mul_eq_of_hasDerivWithinAt hG hU hU
    (fun r _ ↦ hasDerivWithinAt_const_of_commute (Commute.one_left (G r))) ht
  rw [Matrix.mem_unitaryGroup_iff']
  simpa [hU₀] using h

/-- Two solutions of `U' = i G U` that start at `1` agree on the interval. -/
theorem eqOn_of_hasDerivWithinAt (hG : ∀ t ∈ Icc a b, (G t).IsHermitian)
    (hU₀ : U a = 1) (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc a b) t)
    (hV₀ : V a = 1)
    (hV : ∀ t ∈ Icc a b, HasDerivWithinAt V (Complex.I • (G t * V t)) (Icc a b) t) :
    EqOn U V (Icc a b) := by
  intro t ht
  have h := star_mul_mul_eq_of_hasDerivWithinAt hG hU hV
    (fun r _ ↦ hasDerivWithinAt_const_of_commute (Commute.one_left (G r))) ht
  simp only [hU₀, hV₀, mul_one, star_one] at h
  have hu := Matrix.mem_unitaryGroup_iff.1 (mem_unitaryGroup_of_hasDerivWithinAt hG hU₀ hU ht)
  rw [← one_mul (V t), ← hu, mul_assoc, h, mul_one]

/-- **Transport.** A path with `C' = i [G, C]` is the conjugate of its initial value by the
propagator of `G`. -/
theorem eq_mul_mul_star_of_hasDerivWithinAt (hG : ∀ t ∈ Icc a b, (G t).IsHermitian)
    (hU₀ : U a = 1) (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc a b) t)
    (hC : ∀ t ∈ Icc a b,
      HasDerivWithinAt C (Complex.I • (G t * C t - C t * G t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : C t = U t * C a * star (U t) := by
  have h := star_mul_mul_eq_of_hasDerivWithinAt hG hU hU hC ht
  simp only [hU₀, mul_one, star_one, one_mul] at h
  have hu := Matrix.mem_unitaryGroup_iff.1 (mem_unitaryGroup_of_hasDerivWithinAt hG hU₀ hU ht)
  rw [← h]
  calc C t = (U t * star (U t)) * C t * (U t * star (U t)) := by rw [hu, one_mul, mul_one]
    _ = U t * (star (U t) * C t * U t) * star (U t) := by simp only [mul_assoc]

/-- A matrix that commutes with the generator at every time commutes with the propagator. -/
theorem commute_of_hasDerivWithinAt (hG : ∀ t ∈ Icc a b, (G t).IsHermitian)
    (hU₀ : U a = 1) (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc a b) t)
    {D : Matrix n n ℂ} (hD : ∀ t ∈ Icc a b, Commute D (G t)) {t : ℝ} (ht : t ∈ Icc a b) :
    Commute D (U t) := by
  have h := eq_mul_mul_star_of_hasDerivWithinAt hG hU₀ hU
    (fun r hr ↦ hasDerivWithinAt_const_of_commute (hD r hr)) ht
  have hu := Matrix.mem_unitaryGroup_iff'.1 (mem_unitaryGroup_of_hasDerivWithinAt hG hU₀ hU ht)
  change D * U t = U t * D
  calc D * U t = U t * D * star (U t) * U t := by rw [← h]
    _ = U t * D := by rw [mul_assoc, hu, mul_one]

/-- **The propagator of a continuous Hermitian generator on a closed interval.** The equation
`U' = i G(t) U`, `U(a) = 1`, has a solution; it is unitary, and unique on the interval. -/
theorem exists_unitary_solution_Icc (hab : a ≤ b) (hGc : ContinuousOn G (Icc a b))
    (hG : ∀ t ∈ Icc a b, (G t).IsHermitian) :
    ∃ U : ℝ → Matrix n n ℂ, U a = 1 ∧ (∀ t ∈ Icc a b, U t ∈ Matrix.unitaryGroup n ℂ) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc a b) t) ∧
      ∀ V : ℝ → Matrix n n ℂ, V a = 1 →
        (∀ t ∈ Icc a b, HasDerivWithinAt V (Complex.I • (G t * V t)) (Icc a b) t) →
        EqOn V U (Icc a b) := by
  obtain ⟨U, hU₀, hU⟩ := exists_solution_Icc (A := fun t ↦ Complex.I • G t) hab
    (hGc.const_smul Complex.I) 1
  have hU' : ∀ t ∈ Icc a b, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc a b) t :=
    fun t ht ↦ by simpa only [smul_mul_assoc] using hU t ht
  exact ⟨U, hU₀, fun t ht ↦ mem_unitaryGroup_of_hasDerivWithinAt hG hU₀ hU' ht, hU',
    fun V hV₀ hV ↦ eqOn_of_hasDerivWithinAt hG hV₀ hV hU₀ hU'⟩

end MatrixEvolution
