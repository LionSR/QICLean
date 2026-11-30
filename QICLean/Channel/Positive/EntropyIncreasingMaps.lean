/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.Convex.Jensen
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Analysis.Majorization.DensityMatrixMajorization
import QICLean.Channel.Basic

/-!
# Entropy increasing positive maps and doubly stochastic majorization

This module formalizes Wolf Theorem 8.8 (Majorization and doubly stochastic positive maps) and
Corollary 8.1 (Entropy increasing maps, Eq. (8.22)).

* `IsPositiveMap.trace_concave_le`: a positive unital trace-preserving endomorphism increases the
  trace of every globally concave function on positive semidefinite matrices.
* `IsPositiveMap.unital_iff_trace_strictConcave_increasing`: Wolf Corollary 8.1 (Eq. (8.22)),
  characterizing unitality of a positive trace-preserving endomorphism by increase of any globally
  strictly concave trace functional on density matrices.
* `IsPositiveMap.tracePreserving_and_unital_tfae`: Wolf Theorem 8.8, equivalence of trace
  preservation plus unitality, density-matrix majorization `ρ ≻ T(ρ)`, and convex trace decrease
  `tr f(T(ρ)) ≤ tr f(ρ)` on `M_d(ℂ)`.

**Corrected (equal dimensions):** Wolf Theorem 8.8 writes a rectangular positive map
`T : M_d(ℂ) → M_{d'}(ℂ)` while using same-dimensional majorization `ρ ≻ T(ρ)` and simultaneous
unitality plus trace preservation, which forces `d = d'`. We formalize the same-dimensional
statement on `M_d(ℂ) → M_d(ℂ)`. Documented in `docs/paper-gaps/wolf_ch8_thm88_equal_dimensions.tex`.
-/

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
private lemma single_diagonal_posSemidef (j : n) :
    (single j j (1 : ℂ) : Matrix n n ℂ).PosSemidef := by
  rw [← diagonal_single]
  exact PosSemidef.diagonal fun i ↦ by simp [Pi.single_apply]; split_ifs <;> simp

private lemma diagonal_spectral_sum (a : n → ℝ) :
    diagonal (fun j ↦ (a j : ℂ)) = ∑ j, (a j : ℂ) • single j j (1 : ℂ) := by
  simp only [smul_single, smul_eq_mul, mul_one, sum_single_eq_diagonal]

private lemma trace_unitary_conj (u : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    trace (Unitary.conjStarAlgAut ℂ _ u A) = trace A := by
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

private lemma positive_unitary_conj (u : unitary (Matrix n n ℂ)) :
    IsPositiveMap (Unitary.conjStarAlgAut ℂ _ u).toAlgEquiv.toLinearMap := by
  intro A hA
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
    hA.mul_mul_conjTranspose_same (B := (u : Matrix n n ℂ))

/-- Scalar Jensen for the actual spectral coefficients of a positive, unital,
trace-preserving map, expressed in diagonal coordinates. -/
private lemma sum_concave_le_of_diagonal_map
    {S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hS : IsPositiveMap S)
    (hS1 : S 1 = 1) (htr : IsTracePreservingMap S)
    {a b : n → ℝ} (hab : S (diagonal (fun j ↦ (a j : ℂ))) =
      diagonal (fun i ↦ (b i : ℂ)))
    {h : ℝ → ℝ} (hh : ConcaveOn ℝ Set.univ h) :
    ∑ j, h (a j) ≤ ∑ i, h (b i) := by
  let M : n → n → ℝ := fun i j ↦ (S (single j j 1) i i).re
  have hM : ∀ i j, 0 ≤ M i j := by
    intro i j
    exact (hS _ (single_diagonal_posSemidef j)).diag_nonneg (i := i) |>.1
  have hrow : ∀ i, ∑ j, M i j = 1 := by
    intro i
    have hs := congrArg (fun A : Matrix n n ℂ ↦ (A i i).re)
      ((map_sum S (fun j ↦ single j j (1 : ℂ)) Finset.univ).symm.trans
        ((congrArg S sum_single_one).trans hS1))
    simpa [M, Matrix.sum_apply, Complex.re_sum] using hs
  have hcol : ∀ j, ∑ i, M i j = 1 := by
    intro j
    have hs := congrArg Complex.re (htr (single j j 1))
    simpa [M, trace, Complex.re_sum] using hs
  have havg : ∀ i, ∑ j, M i j * a j = b i := by
    intro i
    rw [diagonal_spectral_sum, map_sum] at hab
    have hs := congrArg (fun A : Matrix n n ℂ ↦ (A i i).re) hab
    simpa only [Matrix.sum_apply, Complex.re_sum, map_smul, Matrix.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, diagonal_apply_eq, M, mul_comm] using hs
  calc
    ∑ j, h (a j) = ∑ j, (∑ i, M i j) * h (a j) := by simp [hcol]
    _ = ∑ i, ∑ j, M i j * h (a j) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ ∑ i, h (b i) := by
      apply Finset.sum_le_sum
      intro i _
      have hj := hh.le_map_sum (t := Finset.univ) (p := a) (fun j _ ↦ hM i j)
        (hrow i) (fun _ _ ↦ Set.mem_univ _)
      simpa only [smul_eq_mul, havg] using hj

end Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A positive unital trace-preserving map increases the trace of every globally concave
function on every positive semidefinite matrix. This is the forward implication of Wolf
Eq. (8.22), without trace normalization or strict concavity. -/
theorem IsPositiveMap.trace_concave_le
    {T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T)
    (hT1 : T 1 = 1) (htr : IsTracePreservingMap T)
    {h : ℝ → ℝ} (hh : ConcaveOn ℝ Set.univ h)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (trace (hA.isHermitian.cfc h)).re ≤
      (trace ((hT A hA).isHermitian.cfc h)).re := by
  let hB : (T A).IsHermitian := (hT A hA).isHermitian
  let U : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ :=
    Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ :=
    Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hB.eigenvectorUnitary
  let S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    V.symm.toAlgEquiv.toLinearMap.comp (T.comp U.toAlgEquiv.toLinearMap)
  have hS : IsPositiveMap S := by
    intro X hX
    change (V.symm (T (U X))).PosSemidef
    rw [Unitary.conjStarAlgAut_symm]
    exact Matrix.positive_unitary_conj (star hB.eigenvectorUnitary) _
      (hT _ (Matrix.positive_unitary_conj hA.isHermitian.eigenvectorUnitary X hX))
  have hS1 : S 1 = 1 := by
    change V.symm (T (U 1)) = 1
    rw [map_one, hT1, map_one]
  have hStr : IsTracePreservingMap S := by
    intro X
    change trace (V.symm (T (U X))) = trace X
    rw [Unitary.conjStarAlgAut_symm, Matrix.trace_unitary_conj, htr,
      Matrix.trace_unitary_conj]
  have hab : S (diagonal (fun j ↦ (hA.isHermitian.eigenvalues j : ℂ))) =
      diagonal (fun i ↦ (hB.eigenvalues i : ℂ)) := by
    change V.symm (T (U _)) = _
    have hAU : U (diagonal (fun j ↦ (hA.isHermitian.eigenvalues j : ℂ))) = A :=
      hA.isHermitian.spectral_theorem.symm
    rw [hAU]
    exact V.symm_apply_eq.mpr hB.spectral_theorem
  rw [← RCLike.re_eq_complex_re, hA.isHermitian.trace_cfc_eq_sum_re,
    hB.trace_cfc_eq_sum_re]
  exact Matrix.sum_concave_le_of_diagonal_map hS hS1 hStr hab hh

namespace Matrix.IsHermitian

private lemma sum_eigenvalues_trace_one {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (htr : trace A = 1) : ∑ i, hA.eigenvalues i = 1 := by
  have hs := congrArg Complex.re (hA.trace_eq_sum_eigenvalues.symm.trans htr)
  simpa using hs

/-- Uniform Jensen bounds the concave trace of a Hermitian trace-one matrix by the
value at the maximally mixed state, as used in Wolf Eq. (8.22). -/
theorem trace_concave_le_uniform [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (htr : trace A = 1)
    {h : ℝ → ℝ} (hh : ConcaveOn ℝ Set.univ h) :
    (trace (hA.cfc h)).re ≤
      (Fintype.card n : ℝ) * h ((Fintype.card n : ℝ)⁻¹) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∑ _ : n, (Fintype.card n : ℝ)⁻¹ = 1 := by simp [ne_of_gt hN]
  have hj := hh.le_map_sum (t := Finset.univ) (p := hA.eigenvalues)
    (fun _ _ ↦ (inv_pos.mpr hN).le) hw (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum, hA.sum_eigenvalues_trace_one htr,
    mul_one] at hj
  rw [← RCLike.re_eq_complex_re, hA.trace_cfc_eq_sum_re]
  exact (inv_mul_le_iff₀ hN).mp hj

/-- Strict Jensen rigidity at the maximally mixed state, as used in Wolf Eq. (8.22).
A Hermitian trace-one matrix whose concave trace is at least the uniform value is
the maximally mixed matrix. -/
theorem eq_smul_one_of_trace_strictConcave_ge [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (htr : trace A = 1)
    {h : ℝ → ℝ} (hh : StrictConcaveOn ℝ Set.univ h)
    (hge : (Fintype.card n : ℝ) * h ((Fintype.card n : ℝ)⁻¹) ≤
      (trace (hA.cfc h)).re) :
    A = (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hs := hA.sum_eigenvalues_trace_one htr
  have hw : ∑ _ : n, (Fintype.card n : ℝ)⁻¹ = 1 := by
    simp [ne_of_gt hN]
  have havg : ∑ i, (Fintype.card n : ℝ)⁻¹ • hA.eigenvalues i =
      (Fintype.card n : ℝ)⁻¹ := by
    simp [smul_eq_mul, ← Finset.mul_sum, hs]
  have hreverse : h (∑ i, (Fintype.card n : ℝ)⁻¹ • hA.eigenvalues i) ≤
      ∑ i, (Fintype.card n : ℝ)⁻¹ • h (hA.eigenvalues i) := by
    rw [havg]
    simp only [smul_eq_mul]
    rw [← Finset.mul_sum]
    rw [← RCLike.re_eq_complex_re, hA.trace_cfc_eq_sum_re] at hge
    exact (le_inv_mul_iff₀ hN).mpr hge
  have heq := hh.eq_of_map_sum_eq (t := Finset.univ)
    (fun _ _ ↦ inv_pos.mpr hN) hw (fun _ _ ↦ Set.mem_univ _) hreverse
  have heigen : ∀ i, hA.eigenvalues i = (Fintype.card n : ℝ)⁻¹ := by
    intro i
    have hc : ∑ j, hA.eigenvalues j = (Fintype.card n : ℝ) * hA.eigenvalues i := by
      simp [fun j ↦ heq (Finset.mem_univ j) (Finset.mem_univ i)]
    rw [hc] at hs
    apply (mul_left_cancel₀ (ne_of_gt hN))
    rw [hs, mul_inv_cancel₀ (ne_of_gt hN)]
  rw [hA.spectral_theorem]
  have hd : diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
      (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Function.comp_def, heigen]
  rw [hd, Unitary.conjStarAlgAut_apply, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.prop]

end Matrix.IsHermitian

/-- **Entropy increasing maps**, Wolf Eq. (8.22), source lines 348–361.
For any globally strictly concave real function, a positive trace-preserving complex
linear matrix endomorphism is unital exactly when it increases its functional-calculus
trace on every density matrix. Singular inputs and the zero-dimensional case are included. -/
theorem IsPositiveMap.unital_iff_trace_strictConcave_increasing
    {T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T)
    (htr : IsTracePreservingMap T)
    {h : ℝ → ℝ} (hh : StrictConcaveOn ℝ Set.univ h) :
    T 1 = 1 ↔ ∀ (A : Matrix n n ℂ) (hA : A.PosSemidef), trace A = 1 →
      (trace (hA.isHermitian.cfc h)).re ≤
        (trace ((hT A hA).isHermitian.cfc h)).re := by
  constructor
  · intro hT1 A hA _
    exact hT.trace_concave_le hT1 htr hh.concaveOn hA
  · intro hincr
    cases isEmpty_or_nonempty n with
    | inl he => exact Subsingleton.elim _ _
    | inr hn =>
      have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
      let A : Matrix n n ℂ := (Fintype.card n : ℝ)⁻¹ • 1
      have hA : A.PosSemidef := PosSemidef.one.smul (le_of_lt (inv_pos.mpr hN))
      have hA1 : trace A = 1 := by
        simp [A, trace_smul, trace_one]
      have hscalar : hA.isHermitian.cfc h = h ((Fintype.card n : ℝ)⁻¹) •
          (1 : Matrix n n ℂ) := by
        rw [← hA.isHermitian.cfc_eq]
        change cfc h ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) = _
        rw [← Algebra.algebraMap_eq_smul_one, cfc_algebraMap,
          Algebra.algebraMap_eq_smul_one]
      have hb := hincr A hA hA1
      rw [hscalar] at hb
      have hmax : T A = A := (hT A hA).isHermitian.eq_smul_one_of_trace_strictConcave_ge
        ((htr A).trans hA1) hh (by simpa [trace_smul, trace_one, mul_comm] using hb)
      have hscale := congrArg (fun X : Matrix n n ℂ ↦ (Fintype.card n : ℝ) • X) hmax
      simpa [A, LinearMap.map_smul_of_tower, smul_smul, ne_of_gt hN] using hscale

private lemma isTracePreserving_of_density_trace_eq {d : ℕ}
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hden : ∀ (ρ : Matrix (Fin d) (Fin d) ℂ), ρ.PosSemidef → ρ.trace = 1 → (T ρ).trace = 1) :
    IsTracePreservingMap T := by
  have hpsd : ∀ P : Matrix (Fin d) (Fin d) ℂ, P.PosSemidef → (T P).trace = P.trace := by
    intro P hP
    by_cases hP0 : P = 0
    · simp [hP0]
    · have htr_pos : 0 < P.trace.re := by
        have htr_re : P.trace.re = ∑ i, hP.isHermitian.eigenvalues i := by
          have h1 := congrArg Complex.re hP.isHermitian.trace_eq_sum_eigenvalues
          simpa using h1
        have hnn : 0 ≤ P.trace.re := by
          rw [htr_re]; exact Finset.sum_nonneg fun i _ ↦ hP.eigenvalues_nonneg i
        refine lt_of_le_of_ne hnn fun heq ↦ hP0 ?_
        have hall : ∀ i, hP.isHermitian.eigenvalues i = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hP.eigenvalues_nonneg j).mp
            (htr_re ▸ heq.symm) i (Finset.mem_univ i)
        have hspec := hP.isHermitian.spectral_form
        have hd0 : diagonal (fun i ↦ (hP.isHermitian.eigenvalues i : ℂ)) = 0 := by
          ext i j; by_cases hij : i = j <;> simp [hij, hall]
        simpa [hd0] using hspec
      have htr_eq : P.trace = (P.trace.re : ℂ) := by
        have h1 := hP.isHermitian.trace_eq_sum_eigenvalues
        have h2 := congrArg Complex.re h1
        simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at h2
        rw [h2, Complex.ofReal_sum]
        simpa [RCLike.ofReal_eq_complex_ofReal] using h1
      let c : ℝ := P.trace.re
      let ρ : Matrix (Fin d) (Fin d) ℂ := c⁻¹ • P
      have hρ : ρ.PosSemidef := hP.smul (inv_nonneg.mpr htr_pos.le)
      have hρ1 : ρ.trace = 1 := by
        rw [Matrix.trace_smul, Complex.real_smul, htr_eq, ← Complex.ofReal_mul,
          inv_mul_cancel₀ htr_pos.ne', Complex.ofReal_one]
      have hTρ := hden ρ hρ hρ1
      have hsc : T P = (c : ℂ) • T ρ := by
        have hPeq : P = (c : ℂ) • ρ := by
          simp only [ρ]
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, RCLike.ofReal_eq_complex_ofReal,
            ← Complex.ofReal_mul, mul_inv_cancel₀ htr_pos.ne', Complex.ofReal_one, one_smul]
        conv_lhs => rw [hPeq]
        exact map_smul T (c : ℂ) ρ
      rw [hsc, Matrix.trace_smul, hTρ, smul_eq_mul, mul_one, htr_eq]
  have hherm : ∀ H : Matrix (Fin d) (Fin d) ℂ, H.IsHermitian → (T H).trace = H.trace := by
    intro H hH
    let Hp : Matrix (Fin d) (Fin d) ℂ := cfc (fun x : ℝ ↦ max x 0) H
    let Hm : Matrix (Fin d) (Fin d) ℂ := cfc (fun x : ℝ ↦ max (-x) 0) H
    have hHp : Hp.PosSemidef := nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right x 0)
    have hHm : Hm.PosSemidef := nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right (-x) 0)
    have hHsplit : H = Hp - Hm := by
      have h1 : Hp - Hm = cfc (fun x : ℝ ↦ max x 0 - max (-x) 0) H :=
        (cfc_sub (fun x : ℝ ↦ max x 0) (fun x : ℝ ↦ max (-x) 0) H
          (H.finite_real_spectrum.continuousOn _) (H.finite_real_spectrum.continuousOn _)).symm
      have h2 : cfc (fun x : ℝ ↦ max x 0 - max (-x) 0) H = cfc (fun x : ℝ ↦ x) H := by
        refine cfc_congr fun x _ ↦ ?_
        by_cases hx : 0 ≤ x
        · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_sub, neg_neg]
      rw [h1, h2, show (fun x : ℝ ↦ x) = id from rfl, _root_.cfc_id ℝ H hH.isSelfAdjoint]
    rw [hHsplit, map_sub, Matrix.trace_sub, Matrix.trace_sub, hpsd Hp hHp, hpsd Hm hHm]
  intro X
  let H₁ : Matrix (Fin d) (Fin d) ℂ := ((1 / 2 : ℂ)) • (X + Xᴴ)
  let H₂ : Matrix (Fin d) (Fin d) ℂ := (-(Complex.I / 2)) • (X - Xᴴ)
  have hH₁ : H₁.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
    simp only [H₁, RCLike.star_def, map_div₀, map_one, map_ofNat, add_comm]
  have hH₂ : H₂.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    ext i j
    simp only [H₂, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, RCLike.star_def, map_neg,
      map_div₀, Complex.conj_I, map_ofNat]
    ring
  have hX : X = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination (X i j - Xᴴ i j) / 2 * Complex.I_sq
  calc (T X).trace = (T (H₁ + Complex.I • H₂)).trace := by rw [← hX]
    _ = (T H₁).trace + Complex.I • (T H₂).trace := by
        rw [map_add, Matrix.trace_add, map_smul T Complex.I H₂, Matrix.trace_smul]
    _ = H₁.trace + Complex.I • H₂.trace := by rw [hherm H₁ hH₁, hherm H₂ hH₂]
    _ = (H₁ + Complex.I • H₂).trace := by rw [Matrix.trace_add, Matrix.trace_smul Complex.I H₂]
    _ = X.trace := by rw [← hX]

/-- **Wolf Theorem 8.8 (Majorization and doubly stochastic positive maps):** for a positive linear
endomorphism `T : M_d(ℂ) → M_d(ℂ)`, the following are equivalent:
1. `T` is trace preserving and unital;
2. `ρ ≻ T(ρ)` for every density operator `ρ ∈ M_d(ℂ)`;
3. `Re tr(f(T(ρ))) ≤ Re tr(f(ρ))` for every density operator `ρ ∈ M_d(ℂ)` and globally convex
   `f : ℝ → ℝ`.

**Corrected (equal dimensions):** Wolf Theorem 8.8 states `T : M_d(ℂ) → M_{d'}(ℂ)` while using
same-dimensional majorization and simultaneous trace preservation plus unitality, which forces
`d = d'`. Documented in `docs/paper-gaps/wolf_ch8_thm88_equal_dimensions.tex`. -/
theorem IsPositiveMap.tracePreserving_and_unital_tfae {d : ℕ}
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ} (hT : IsPositiveMap T) :
    List.TFAE
      [IsTracePreservingMap T ∧ T 1 = 1,
       ∀ (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef), ρ.trace = 1 →
         hρ.isHermitian.Majorizes (hT ρ hρ).isHermitian,
       ∀ (ρ : Matrix (Fin d) (Fin d) ℂ), ρ.PosSemidef → ρ.trace = 1 →
         ∀ (f : ℝ → ℝ), ConvexOn ℝ Set.univ f →
           (cfc f (T ρ)).trace.re ≤ (cfc f ρ).trace.re] := by
  tfae_have 1 → 3 := by
    rintro ⟨htr, hT1⟩ ρ hρ _ f hf
    have hconc := hT.trace_concave_le hT1 htr hf.neg hρ
    rw [← hρ.isHermitian.cfc_eq, ← (hT ρ hρ).isHermitian.cfc_eq] at hconc
    have hneg (M : Matrix (Fin d) (Fin d) ℂ) : (cfc (-f) M).trace.re = -(cfc f M).trace.re := by
      change (cfc (fun x ↦ -f x) M).trace.re = _
      rw [cfc_neg f M, Matrix.trace_neg, Complex.neg_re]
    rw [hneg ρ, hneg (T ρ)] at hconc
    linarith
  tfae_have 3 → 2 := fun h ρ hρ hρ1 ↦
    (hρ.isHermitian.majorizes_iff_trace_convex (hT ρ hρ).isHermitian).mpr (h ρ hρ hρ1)
  tfae_have 2 → 3 := fun h ρ hρ hρ1 ↦
    (hρ.isHermitian.majorizes_iff_trace_convex (hT ρ hρ).isHermitian).mp (h ρ hρ hρ1)
  tfae_have 2 → 1 := by
    intro hmaj
    have htr : IsTracePreservingMap T := by
      refine isTracePreserving_of_density_trace_eq fun ρ hρ hρ1 ↦ ?_
      have hsum := (hmaj ρ hρ hρ1).2
      have h1 := (hT ρ hρ).isHermitian.trace_eq_sum_eigenvalues
      have h2 := hρ.isHermitian.trace_eq_sum_eigenvalues
      rw [h1, ← hρ1, h2]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sum, hsum]
    have hsc : StrictConcaveOn ℝ Set.univ (fun x : ℝ ↦ -(x ^ 2)) := by
      refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hsq : 0 < a * b * (x - y) ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
      have hid : -((a * x + b * y) ^ 2) - (a * -(x ^ 2) + b * -(y ^ 2)) =
          a * b * (x - y) ^ 2 := by
        have hb' : b = 1 - a := by linarith
        subst hb'; ring
      linarith
    have hT1 : T 1 = 1 := by
      refine (hT.unital_iff_trace_strictConcave_increasing htr hsc).mpr fun ρ hρ hρ1 ↦ ?_
      have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
        have h := hsc.concaveOn.neg
        simpa [Pi.neg_def] using h
      have hle := (hρ.isHermitian.majorizes_iff_trace_convex (hT ρ hρ).isHermitian).mp
        (hmaj ρ hρ hρ1) (fun x ↦ x ^ 2) hconv
      rw [← hρ.isHermitian.cfc_eq, ← (hT ρ hρ).isHermitian.cfc_eq]
      have hneg (M : Matrix (Fin d) (Fin d) ℂ) :
          (cfc (fun x : ℝ ↦ -(x ^ 2)) M).trace.re = -(cfc (fun x : ℝ ↦ x ^ 2) M).trace.re := by
        rw [cfc_neg (fun x : ℝ ↦ x ^ 2) M, Matrix.trace_neg, Complex.neg_re]
      rw [hneg ρ, hneg (T ρ)]
      linarith
    exact ⟨htr, hT1⟩
  tfae_finish
