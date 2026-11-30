/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Convexity.LoewnerTheorem
import QICLean.Channel.Convexity.OperatorPerspective

/-!
# Integral representation of operator-convex functions on `[0, ∞)` (Wolf, Theorem 5.8)

This file establishes the exact integral characterization of operator-convex functions on
`[0, ∞)` and resolves the finite-measure obstruction in Wolf, *Quantum Channels & Operations*,
Chapter 5, Theorem 5.8, Equation (5.18)
(`docs/paper-gaps/wolf_ch5_finite_measure_representation.tex`):

1. **Hansen--Pedersen division lemma
   (`Matrix.IsOperatorConvexOn.isOperatorMonotoneOn_div_of_Ici`):**
   for any operator-convex function `f` on `[0, ∞)` (without smoothness or continuity hypotheses),
   `x ↦ (f x - f 0) / x` is operator monotone on `(0, ∞)`. Proved directly from operator Jensen
   for subunital positive maps (`Matrix.IsOperatorConvexOn.jensen_subunital`, Wolf Theorem 5.11).
2. **Exact unrestricted characterization
   (`Matrix.isOperatorConvexOn_Ici_iff_integral_representation`):** `f : ℝ → ℝ` is operator convex
   on `[0, ∞)` if and only if there exist `a, b, c ∈ ℝ` with `0 ≤ c` and a finite Borel measure `ν`
   supported on `[0, ∞)` such that for all `x ≥ 0`,
   `f x = a + b * x + c * x ^ 2 + ∫ s in Set.Ici 0, opConvexKernel x s ∂ν`,
   where `opConvexKernel x s := if x = 0 then 0 else x * (s * x - 1) / (s + x)`.
3. **Endpoint continuity criterion (`Matrix.isOperatorConvexOn_Ici_continuousWithinAt_zero_iff`):**
   in this representation, `f` is right-continuous at `0` (`ContinuousWithinAt f (Set.Ici 0) 0`)
   if and only if `ν {0} = 0`.
4. **Sufficiency of Wolf's printed Eq. (5.18) (`Matrix.isOperatorConvexOn_of_wolf_eq518`):**
   every function of the form `a + b * x + c * x ^ 2 + ∫ y in Set.Ioi 0, y * x ^ 2 / (y + x) ∂μ`
   with `c ≥ 0` and finite `μ` is operator convex on `[0, ∞)`.
5. **Formalized refutation of Wolf's printed finite-measure necessity
   (`Matrix.not_wolf_thm58_finite_measure_rpow_three_halves`):** `x ↦ x ^ (3 / 2 : ℝ)` is operator
   convex on `[0, ∞)` yet admits no representation of the printed finite-measure form in Wolf
   Theorem 5.8, Eq. (5.18).

**Local fix (Wolf Theorem 5.8 finite-measure obstruction):** The necessity direction of Wolf,
Theorem 5.8, Equation (5.18) with a finite positive measure is false (`x ↦ x ^ (3 / 2)` is a
counterexample). Documented in `docs/paper-gaps/wolf_ch5_finite_measure_representation.tex`.
The exact replacement characterization is
`Matrix.isOperatorConvexOn_Ici_iff_integral_representation` together with
`Matrix.isOperatorConvexOn_Ici_continuousWithinAt_zero_iff`.

## Main results

* `Matrix.opConvexKernel`: normalized operator-convex kernel on `[0, ∞) × [0, ∞)`.
* `Matrix.IsOperatorConvexOn.isOperatorMonotoneOn_div_of_Ici`: `x ↦ (f x - f 0) / x` is operator
  monotone on `(0, ∞)` whenever `f` is operator convex on `[0, ∞)`.
* `Matrix.isOperatorConvexOn_Ici_iff_integral_representation`: exact integral characterization of
  all operator-convex functions on `[0, ∞)`.
* `Matrix.isOperatorConvexOn_Ici_continuousWithinAt_zero_iff`: right-continuity at `0` iff
  `ν {0} = 0`.
* `Matrix.isOperatorConvexOn_of_wolf_eq518`: sufficiency of Wolf Eq. (5.18) with a finite measure.
* `Matrix.not_wolf_thm58_finite_measure_rpow_three_halves`: formalized counterexample to the
  printed finite-measure necessity in Wolf Theorem 5.8.

## References

* M. M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5, Theorem 5.8, Eq. (5.18).
* F. Hansen and G. K. Pedersen, *Jensen's inequality for operators and Löwner's theorem*,
  Math. Ann. 258 (1982), 229–241.
-/

open Filter MeasureTheory Metric Real Set Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal NNReal

namespace Matrix

/-! ### Normalized operator-convex kernel on `[0, ∞)` -/

/-- The normalized operator-convex kernel on `[0, ∞)` parameterized by `s ∈ [0, ∞)`:
`opConvexKernel x s = x * (s * x - 1) / (s + x)` for `x ≠ 0`, and `0` at `x = 0`. -/
noncomputable def opConvexKernel (x s : ℝ) : ℝ :=
  if x = 0 then 0 else x * (s * x - 1) / (s + x)

theorem opConvexKernel_zero (s : ℝ) : opConvexKernel 0 s = 0 := by
  simp [opConvexKernel]

private theorem abs_opConvexKernel_le {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    |opConvexKernel x s| ≤ x ^ 2 + 1 := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [opConvexKernel]
  · simp only [opConvexKernel, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hxpos.ne')]
    have hden_pos : 0 < s + x := by linarith
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, abs_mul, abs_of_pos hxpos]
    have habs : |s * x - 1| ≤ s * x + 1 := by
      calc |s * x - 1| ≤ |s * x| + |1| := abs_sub _ _
        _ = s * x + 1 := by rw [abs_of_nonneg (mul_nonneg hs hxpos.le), abs_one]
    have hmul : x * |s * x - 1| ≤ x * (s * x + 1) :=
      mul_le_mul_of_nonneg_left habs hxpos.le
    nlinarith [sq_nonneg x]

private theorem isOperatorConvexOn_const_mul {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : IsOperatorConvexOn I f) (hc : 0 ≤ c) :
    IsOperatorConvexOn I (fun x ↦ c * f x) := by
  intro d A B hA hB hspA hspB t ht
  have hAB : (t • A + (1 - t) • B).IsHermitian := by
    have h1 : (t • A).IsHermitian := by
      have : t • A = (t : ℂ) • A := by ext i j; simp [Complex.real_smul]
      rw [this, IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]
    have h2 : ((1 - t) • B).IsHermitian := by
      have : (1 - t) • B = ((1 - t : ℝ) : ℂ) • B := by ext i j; simp [Complex.real_smul]
      rw [this, IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hB.eq]
    exact h1.add h2
  have hcfc : ∀ M : Matrix (Fin d) (Fin d) ℂ, M.IsHermitian →
      cfc (fun x ↦ c * f x) M = c • cfc f M := fun M hM ↦ by
    rw [hM.cfc_eq, hM.cfc_form, hM.cfc_eq, hM.cfc_form]
    have hdiag : diagonal (fun i : Fin d ↦ ((c * f (hM.eigenvalues i) : ℝ) : ℂ)) =
        c • diagonal (fun i : Fin d ↦ ((f (hM.eigenvalues i) : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
  rw [hcfc _ hAB, hcfc _ hA, hcfc _ hB, smul_comm t c, smul_comm (1 - t) c, ← smul_add]
  have h0 := hf d A B hA hB hspA hspB t ht
  rw [Matrix.le_iff] at h0 ⊢
  simpa [smul_sub] using h0.smul hc

private theorem isOperatorConvexOn_add {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) (hg : IsOperatorConvexOn I g) :
    IsOperatorConvexOn I (fun x ↦ f x + g x) := by
  intro d A B hA hB hspA hspB t ht
  have hAB : (t • A + (1 - t) • B).IsHermitian := by
    have h1 : (t • A).IsHermitian := by
      have : t • A = (t : ℂ) • A := by ext i j; simp [Complex.real_smul]
      rw [this, IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]
    have h2 : ((1 - t) • B).IsHermitian := by
      have : (1 - t) • B = ((1 - t : ℝ) : ℂ) • B := by ext i j; simp [Complex.real_smul]
      rw [this, IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hB.eq]
    exact h1.add h2
  have hcfc : ∀ M : Matrix (Fin d) (Fin d) ℂ, M.IsHermitian →
      cfc (fun x ↦ f x + g x) M = cfc f M + cfc g M := fun M hM ↦ by
    rw [hM.cfc_eq, hM.cfc_form, hM.cfc_eq, hM.cfc_form, hM.cfc_eq, hM.cfc_form]
    have hdiag :
        diagonal (fun i : Fin d ↦ ((f (hM.eigenvalues i) + g (hM.eigenvalues i) : ℝ) : ℂ)) =
        diagonal (fun i : Fin d ↦ ((f (hM.eigenvalues i) : ℝ) : ℂ)) +
          diagonal (fun i : Fin d ↦ ((g (hM.eigenvalues i) : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul]
  rw [hcfc _ hAB, hcfc _ hA, hcfc _ hB]
  have h1 := hf d A B hA hB hspA hspB t ht
  have h2 := hg d A B hA hB hspA hspB t ht
  rw [Matrix.le_iff] at h1 h2 ⊢
  have hrew : t • (cfc f A + cfc g A) + (1 - t) • (cfc f B + cfc g B) -
      (cfc f (t • A + (1 - t) • B) + cfc g (t • A + (1 - t) • B)) =
      (t • cfc f A + (1 - t) • cfc f B - cfc f (t • A + (1 - t) • B)) +
      (t • cfc g A + (1 - t) • cfc g B - cfc g (t • A + (1 - t) • B)) := by
    simp only [smul_add]; abel
  rw [hrew]
  exact h1.add h2

private theorem isOperatorConvexOn_affine (I : Set ℝ) (a b : ℝ) :
    IsOperatorConvexOn I (fun x ↦ a + b * x) := by
  intro d A B hA hB _ _ t _
  have hAB : (t • A + (1 - t) • B).IsHermitian := by
    have h1 : (t • A).IsHermitian := by
      have : t • A = (t : ℂ) • A := by ext i j; simp [Complex.real_smul]
      rw [this, IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]
    have h2 : ((1 - t) • B).IsHermitian := by
      have : (1 - t) • B = ((1 - t : ℝ) : ℂ) • B := by ext i j; simp [Complex.real_smul]
      rw [this, IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hB.eq]
    exact h1.add h2
  have hcfc : ∀ M : Matrix (Fin d) (Fin d) ℂ, M.IsHermitian →
      cfc (fun x ↦ a + b * x) M = (a : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + b • M := by
    intro M hM
    rw [hM.cfc_eq, hM.cfc_form]
    have hU : (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
    have h1 : (a : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * diagonal (fun _ ↦ (a : ℂ)) *
          star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
      have hda : diagonal (fun _ : Fin d ↦ (a : ℂ)) = (a : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hda, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
    have h2 : b • M = (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        diagonal (fun i : Fin d ↦ ((b * hM.eigenvalues i : ℝ) : ℂ)) *
          star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
      conv_lhs => rw [hM.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
      rw [← Matrix.mul_smul, ← Matrix.smul_mul]
      congr 2
      ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
    rw [h1, h2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_add, ← Matrix.add_mul]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hcfc _ hAB, hcfc _ hA, hcfc _ hB]
  have heq : (a : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + b • (t • A + (1 - t) • B) =
      t • ((a : ℂ) • 1 + b • A) + (1 - t) • ((a : ℂ) • 1 + b • B) := by
    ext i j; simp [Complex.real_smul]; ring
  rw [heq]

private theorem isOperatorConvexOn_sq (I : Set ℝ) :
    IsOperatorConvexOn I (fun x : ℝ ↦ x ^ 2) := by
  intro d A B hA hB _ _ t ht
  have hAB : (t • A + (1 - t) • B).IsHermitian := by
    have h1 : (t • A).IsHermitian := by
      have : t • A = (t : ℂ) • A := by ext i j; simp [Complex.real_smul]
      rw [this, IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]
    have h2 : ((1 - t) • B).IsHermitian := by
      have : (1 - t) • B = ((1 - t : ℝ) : ℂ) • B := by ext i j; simp [Complex.real_smul]
      rw [this, IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hB.eq]
    exact h1.add h2
  have hcfc : ∀ M : Matrix (Fin d) (Fin d) ℂ, M.IsHermitian →
      cfc (fun x : ℝ ↦ x ^ 2) M = M * M := fun M hM ↦ by
    rw [hM.cfc_eq, hM.cfc_form]
    conv_rhs => rw [hM.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
    have hU' : star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have hmid : diagonal (RCLike.ofReal ∘ hM.eigenvalues) *
        (star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
          ((hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            (diagonal (RCLike.ofReal ∘ hM.eigenvalues) *
              star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)))) =
        diagonal (fun i : Fin d ↦ ((hM.eigenvalues i ^ 2 : ℝ) : ℂ)) *
          star (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
      rw [← Matrix.mul_assoc (star _), hU', Matrix.one_mul, ← Matrix.mul_assoc,
        diagonal_mul_diagonal]
      congr 1; ext i j; by_cases hij : i = j <;> simp [hij, sq]
    rw [hmid]
  rw [hcfc _ hAB, hcfc _ hA, hcfc _ hB, Matrix.le_iff]
  have hdiff : t • (A * A) + (1 - t) • (B * B) -
      (t • A + (1 - t) • B) * (t • A + (1 - t) • B) =
      (t * (1 - t)) • ((A - B)ᴴ * (A - B)) := by
    have hAB_sub : (A - B)ᴴ = A - B := by
      rw [conjTranspose_sub, hA.eq, hB.eq]
    rw [hAB_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Complex.real_smul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  rw [hdiff]
  exact (Matrix.posSemidef_conjTranspose_mul_self (A - B)).smul
    (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))

private theorem isOperatorConvexOn_Ici_congr {f g : ℝ → ℝ}
    (hf : IsOperatorConvexOn (Set.Ici (0 : ℝ)) f) (hfg : Set.EqOn f g (Set.Ici (0 : ℝ))) :
    IsOperatorConvexOn (Set.Ici (0 : ℝ)) g := by
  intro d A B hA hB hspA hspB t ht
  have hApsd : A.PosSemidef := hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    hspA (hA.eigenvalues_mem_spectrum_real i)
  have hBpsd : B.PosSemidef := hB.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    hspB (hB.eigenvalues_mem_spectrum_real i)
  have hCpsd : (t • A + (1 - t) • B).PosSemidef :=
    (hApsd.smul ht.1).add (hBpsd.smul (sub_nonneg.mpr ht.2))
  have hspC : spectrum ℝ (t • A + (1 - t) • B) ⊆ Set.Ici (0 : ℝ) := fun x hx ↦
    spectrum_nonneg_of_nonneg hCpsd.nonneg hx
  have hcfc_eq : ∀ M : Matrix (Fin d) (Fin d) ℂ, spectrum ℝ M ⊆ Set.Ici (0 : ℝ) →
      cfc f M = cfc g M := fun M hspM ↦ cfc_congr fun x hx ↦ hfg (hspM hx)
  rw [← hcfc_eq _ hspC, ← hcfc_eq _ hspA, ← hcfc_eq _ hspB]
  exact hf d A B hA hB hspA hspB t ht

private theorem isOperatorConvexOn_opConvexKernel {s : ℝ} (hs : 0 ≤ s) :
    IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x ↦ opConvexKernel x s) := by
  rcases eq_or_lt_of_le hs with rfl | hspos
  · have hneg : IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x ↦ -loewnerElem 1 x) :=
      (isOperatorMonotoneOn_loewnerElem ⟨zero_le_one, le_rfl⟩).isOperatorConvexOn_neg
    refine isOperatorConvexOn_Ici_congr hneg fun x hx ↦ ?_
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
    · simp [loewnerElem, opConvexKernel]
    · simp [loewnerElem, opConvexKernel, not_le.mpr hxpos, hxpos.ne']
  · have hinv : IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x ↦ (x + s)⁻¹) := by
      have hmon := (isOperatorMonotoneOn_neg_inv_add (I := Set.Ici (0 : ℝ)) (c := s)
        fun x hx ↦ by have : 0 ≤ x := hx; linarith).isOperatorConvexOn_neg
      exact isOperatorConvexOn_Ici_congr hmon fun x _ ↦ by ring
    have hcomb : IsOperatorConvexOn (Set.Ici (0 : ℝ))
        (fun x ↦ (-(1 + s ^ 2) + s * x) + (s * (1 + s ^ 2)) * (x + s)⁻¹) :=
      isOperatorConvexOn_add (isOperatorConvexOn_affine (Set.Ici (0 : ℝ)) (-(1 + s ^ 2)) s)
        (isOperatorConvexOn_const_mul hinv (by positivity))
    refine isOperatorConvexOn_Ici_congr hcomb fun x hx ↦ ?_
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
    · simp only [opConvexKernel, ↓reduceIte, mul_zero, add_zero, zero_add]
      field_simp [hspos.ne']; ring
    · simp only [opConvexKernel, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hxpos.ne')]
      have hden : x + s ≠ 0 := by linarith
      have hden' : s + x ≠ 0 := by linarith
      rw [show s + x = x + s by ring]
      field_simp [hden]; ring

/-! ### Hansen--Pedersen division lemma on `[0, ∞)` -/

private theorem contraction_mul_conjTranspose_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : Xᴴ * X ≤ 1) : X * Xᴴ ≤ 1 := by
  change X * star X ≤ 1
  have h' : star X * X ≤ 1 := by simpa [Matrix.star_eq_conjTranspose] using hX
  have h_norm_sq : ‖X‖₊ * ‖X‖₊ ≤ 1 := by
    simpa only [mul_self_le_one_iff, CStarRing.nnnorm_star_mul_self] using
      (CStarAlgebra.nnnorm_le_one_iff_of_nonneg _ (star_mul_self_nonneg X)).2 h'
  have h_norm_mul_star : ‖X * star X‖₊ ≤ 1 := by
    rw [show X * star X = star (star X) * star X from by rw [star_star],
      CStarRing.nnnorm_star_mul_self]
    simpa only [nnnorm_star, mul_self_le_one_iff] using h_norm_sq
  exact (CStarAlgebra.nnnorm_le_one_iff_of_nonneg _ (mul_star_self_nonneg X)).1 h_norm_mul_star

private theorem posDef_rpow_neg_half_conj_cfc {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosDef) (g : ℝ → ℝ) :
    M ^ (-(1 / 2 : ℝ)) * cfc g M * M ^ (-(1 / 2 : ℝ)) = cfc (fun x ↦ g x / x) M := by
  rw [CFC.rpow_eq_cfc_real hM.posSemidef.nonneg, hM.isHermitian.cfc_eq, hM.isHermitian.cfc_form,
    hM.isHermitian.cfc_eq, hM.isHermitian.cfc_form, hM.isHermitian.cfc_eq, hM.isHermitian.cfc_form]
  have hU' : star (hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc (star _), hU', Matrix.one_mul, ← Matrix.mul_assoc,
    diagonal_mul_diagonal, ← Matrix.mul_assoc (star _), hU', Matrix.one_mul,
    ← Matrix.mul_assoc, diagonal_mul_diagonal]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq]
    have hpos : 0 < hM.isHermitian.eigenvalues i := hM.eigenvalues_pos i
    have hrpow : hM.isHermitian.eigenvalues i ^ (-(1 / 2 : ℝ)) *
        hM.isHermitian.eigenvalues i ^ (-(1 / 2 : ℝ)) = (hM.isHermitian.eigenvalues i)⁻¹ := by
      rw [← Real.rpow_add hpos]
      norm_num
      exact Real.rpow_neg_one _
    have hreal : hM.isHermitian.eigenvalues i ^ (-(1 / 2 : ℝ)) *
        g (hM.isHermitian.eigenvalues i) * hM.isHermitian.eigenvalues i ^ (-(1 / 2 : ℝ)) =
        g (hM.isHermitian.eigenvalues i) / hM.isHermitian.eigenvalues i := by
      rw [mul_comm (hM.isHermitian.eigenvalues i ^ (-(1 / 2 : ℝ))) (g _), mul_assoc, hrpow,
        div_eq_mul_inv]
    exact_mod_cast hreal
  · simp [diagonal_apply_ne _ hij]

/-- **Hansen--Pedersen division lemma:** If `f` is operator convex on `[0, ∞)` (without any
smoothness or continuity assumption), then `x ↦ (f x - f 0) / x` is operator monotone on
`(0, ∞)`. -/
theorem IsOperatorConvexOn.isOperatorMonotoneOn_div_of_Ici {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn (Set.Ici (0 : ℝ)) f) :
    IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) (fun x ↦ (f x - f 0) / x) := by
  let f₀ : ℝ → ℝ := fun x ↦ f x - f 0
  have hf₀ : IsOperatorConvexOn (Set.Ici (0 : ℝ)) f₀ :=
    isOperatorConvexOn_Ici_congr
      (isOperatorConvexOn_add hf (isOperatorConvexOn_affine (Set.Ici (0 : ℝ)) (-f 0) 0))
      fun x _ ↦ by dsimp [f₀]; ring
  intro d A B hA hB hspA hspB hAB
  have hA_pd : A.PosDef := hA.posDef_iff_eigenvalues_pos.mpr fun i ↦
    hspA (hA.eigenvalues_mem_spectrum_real i)
  have hB_pd : B.PosDef := hB.posDef_iff_eigenvalues_pos.mpr fun i ↦
    hspB (hB.eigenvalues_mem_spectrum_real i)
  let K : Matrix (Fin d) (Fin d) ℂ := A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))
  have hK_conj : Kᴴ = B ^ (-(1 / 2 : ℝ)) * A ^ (1 / 2 : ℝ) := by
    dsimp [K]
    rw [conjTranspose_mul, (hA_pd.rpow_isHermitian _).eq, (hB_pd.rpow_isHermitian _).eq]
  have hB_inv : B ^ (-(1 / 2 : ℝ)) * B * B ^ (-(1 / 2 : ℝ)) = 1 := by
    have h1 : B ^ (-(1 / 2 : ℝ)) * B = B ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 2; rw [← hB_pd.rpow_one]
      rw [hB_pd.rpow_mul_rpow]; norm_num
    rw [h1, hB_pd.rpow_mul_rpow]; norm_num; exact hB_pd.rpow_zero
  have hA_sq : A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) = A := by
    rw [hA_pd.rpow_mul_rpow]; norm_num; exact hA_pd.rpow_one
  have hA_inv : A ^ (-(1 / 2 : ℝ)) * A ^ (1 / 2 : ℝ) = 1 := by
    rw [hA_pd.rpow_mul_rpow]; norm_num; exact hA_pd.rpow_zero
  have hA_inv' : A ^ (1 / 2 : ℝ) * A ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [hA_pd.rpow_mul_rpow]; norm_num; exact hA_pd.rpow_zero
  have hKK_le : Kᴴ * K ≤ 1 := by
    rw [hK_conj]
    have hprod : (B ^ (-(1 / 2 : ℝ)) * A ^ (1 / 2 : ℝ)) * (A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
        B ^ (-(1 / 2 : ℝ)) * A * B ^ (-(1 / 2 : ℝ)) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (A ^ (1 / 2 : ℝ)), hA_sq]
    rw [hprod, ← hB_inv, Matrix.le_iff]
    have hsub : B ^ (-(1 / 2 : ℝ)) * B * B ^ (-(1 / 2 : ℝ)) -
        B ^ (-(1 / 2 : ℝ)) * A * B ^ (-(1 / 2 : ℝ)) =
        (B ^ (-(1 / 2 : ℝ)))ᴴ * (B - A) * B ^ (-(1 / 2 : ℝ)) := by
      rw [(hB_pd.rpow_isHermitian _).eq, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    exact (Matrix.le_iff.mp hAB).conjTranspose_mul_mul_same _
  have hKK_sub : K * Kᴴ ≤ 1 := contraction_mul_conjTranspose_le_one K hKK_le
  let T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun X ↦ K * X * Kᴴ
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp }
  have hT_pos : IsPositiveMap T := fun X hX ↦ hX.mul_mul_conjTranspose_same K
  have hT_sub : T 1 ≤ 1 := by simpa [T] using hKK_sub
  have hTB : T B = A := by
    change K * B * Kᴴ = A
    rw [hK_conj]; dsimp [K]
    calc A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)) * B * (B ^ (-(1 / 2 : ℝ)) * A ^ (1 / 2 : ℝ))
        = A ^ (1 / 2 : ℝ) * (B ^ (-(1 / 2 : ℝ)) * B * B ^ (-(1 / 2 : ℝ))) * A ^ (1 / 2 : ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = A ^ (1 / 2 : ℝ) * 1 * A ^ (1 / 2 : ℝ) := by rw [hB_inv]
      _ = A := by rw [Matrix.mul_one, hA_sq]
  have hjensen := hf₀.jensen_subunital (Set.mem_Ici.mpr le_rfl) (by simp [f₀]) hT_pos hT_sub hB
    (hspB.trans Set.Ioi_subset_Ici_self)
  rw [hTB] at hjensen
  have hconj : A ^ (-(1 / 2 : ℝ)) * cfc f₀ A * A ^ (-(1 / 2 : ℝ)) ≤
      A ^ (-(1 / 2 : ℝ)) * T (cfc f₀ B) * A ^ (-(1 / 2 : ℝ)) := by
    rw [Matrix.le_iff] at hjensen ⊢
    have hrew : A ^ (-(1 / 2 : ℝ)) * T (cfc f₀ B) * A ^ (-(1 / 2 : ℝ)) -
        A ^ (-(1 / 2 : ℝ)) * cfc f₀ A * A ^ (-(1 / 2 : ℝ)) =
        (A ^ (-(1 / 2 : ℝ)))ᴴ * (T (cfc f₀ B) - cfc f₀ A) * A ^ (-(1 / 2 : ℝ)) := by
      rw [(hA_pd.rpow_isHermitian _).eq, Matrix.mul_sub, Matrix.sub_mul]
    rw [hrew]
    exact hjensen.conjTranspose_mul_mul_same _
  have hrhs : A ^ (-(1 / 2 : ℝ)) * T (cfc f₀ B) * A ^ (-(1 / 2 : ℝ)) =
      B ^ (-(1 / 2 : ℝ)) * cfc f₀ B * B ^ (-(1 / 2 : ℝ)) := by
    change A ^ (-(1 / 2 : ℝ)) * (K * cfc f₀ B * Kᴴ) * A ^ (-(1 / 2 : ℝ)) = _
    rw [hK_conj]; dsimp [K]
    calc A ^ (-(1 / 2 : ℝ)) * (A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)) * cfc f₀ B *
            (B ^ (-(1 / 2 : ℝ)) * A ^ (1 / 2 : ℝ))) * A ^ (-(1 / 2 : ℝ))
        = (A ^ (-(1 / 2 : ℝ)) * A ^ (1 / 2 : ℝ)) * (B ^ (-(1 / 2 : ℝ)) * cfc f₀ B *
            B ^ (-(1 / 2 : ℝ))) * (A ^ (1 / 2 : ℝ) * A ^ (-(1 / 2 : ℝ))) := by
          simp only [Matrix.mul_assoc]
      _ = B ^ (-(1 / 2 : ℝ)) * cfc f₀ B * B ^ (-(1 / 2 : ℝ)) := by
          rw [hA_inv, hA_inv', Matrix.one_mul, Matrix.mul_one]
  rw [hrhs, posDef_rpow_neg_half_conj_cfc hA_pd f₀, posDef_rpow_neg_half_conj_cfc hB_pd f₀] at hconj
  exact hconj

/-! ### Exact integral characterization of operator convexity on `[0, ∞)` -/

private theorem integrable_cfc_of_bounded {d : ℕ} {μ : Measure ℝ}
    {S : Set ℝ} {K : ℝ → ℝ → ℝ}
    (hK_int : ∀ x ∈ Set.Ici (0 : ℝ), IntegrableOn (fun s ↦ K s x) S μ)
    (hK_meas : ∀ x ∈ Set.Ici (0 : ℝ), AEStronglyMeasurable (fun s ↦ K s x) (μ.restrict S))
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) (hspM : spectrum ℝ M ⊆ Set.Ici (0 : ℝ)) :
    Integrable (fun s ↦ cfc (K s) M) (μ.restrict S) := by
  let U : Matrix (Fin d) (Fin d) ℂ := (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let P : Fin d → Matrix (Fin d) (Fin d) ℂ := fun i ↦
    U * diagonal (fun j ↦ if j = i then (1 : ℂ) else 0) * star U
  have hdecomp : ∀ s : ℝ, cfc (K s) M = ∑ i : Fin d, (K s (hM.eigenvalues i)) • P i := by
    intro s
    rw [hM.cfc_eq, hM.cfc_form]
    have hdiag : diagonal (fun i : Fin d ↦ (K s (hM.eigenvalues i) : ℂ)) =
        ∑ i : Fin d, (K s (hM.eigenvalues i)) •
          diagonal (fun j : Fin d ↦ if j = i then (1 : ℂ) else 0) := by
      ext r t
      simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
      by_cases hrt : r = t
      · subst hrt; simp [diagonal_apply_eq]
      · simp [diagonal_apply_ne _ hrt]
    rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [P, U]; rw [Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hdecomp]
  have hterm : ∀ i : Fin d,
      Integrable (fun s ↦ (K s (hM.eigenvalues i)) • P i) (μ.restrict S) := fun i ↦ by
    have hki := hK_int _ (hspM (hM.eigenvalues_mem_spectrum_real i))
    have hcont_smul : Continuous (fun r : ℝ ↦ r • P i) := continuous_id.smul continuous_const
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦ (K s (hM.eigenvalues i)) • P i) (μ.restrict S) :=
      hcont_smul.comp_aestronglyMeasurable
        (hK_meas _ (hspM (hM.eigenvalues_mem_spectrum_real i)))
    refine ⟨hsm, (hki.norm.mul_const ‖P i‖).hasFiniteIntegral.mono' ?_⟩
    exact Eventually.of_forall fun s ↦ by rw [norm_smul]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hterm i).add ih

/-- **Exact integral characterization of operator-convex functions on `[0, ∞)`** (unrestricted
replacement for Wolf, Theorem 5.8, Eq. (5.18)): a function `f : ℝ → ℝ` is operator convex on
`[0, ∞)` if and only if there exist `a, b, c ∈ ℝ` with `0 ≤ c` and a finite Borel measure `ν`
supported on `[0, ∞)` such that
`f x = a + b * x + c * x ^ 2 + ∫ s in Set.Ici 0, opConvexKernel x s ∂ν` for all `x ≥ 0`. -/
theorem isOperatorConvexOn_Ici_iff_integral_representation (f : ℝ → ℝ) :
    IsOperatorConvexOn (Set.Ici (0 : ℝ)) f ↔
    ∃ (a b c : ℝ) (ν : Measure ℝ),
      0 ≤ c ∧ IsFiniteMeasure ν ∧ ν (Set.Ici (0 : ℝ))ᶜ = 0 ∧
      ∀ x ≥ 0, f x = a + b * x + c * x ^ 2 + ∫ s in Set.Ici (0 : ℝ), opConvexKernel x s ∂ν := by
  constructor
  · intro hf
    have hdiv_mon := hf.isOperatorMonotoneOn_div_of_Ici
    obtain ⟨b, c, μ, hc, hμ_fin, hμ_supp, hrep⟩ := hdiv_mon.exists_loewner_integral_representation
    let ν : Measure ℝ := Measure.map Neg.neg μ
    have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ Neg.neg
    have hν_supp : ν (Set.Ici (0 : ℝ))ᶜ = 0 := by
      rw [Measure.map_apply measurable_neg measurableSet_Ici.compl]
      have hpre : Neg.neg ⁻¹' (Set.Ici (0 : ℝ))ᶜ = (Set.Iic (0 : ℝ))ᶜ := by
        ext y; simp
      rw [hpre]; exact hμ_supp
    refine ⟨f 0, b, c, ν, hc, hν_fin, hν_supp, fun x hx ↦ ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp [opConvexKernel]
    · have hrest_ν : ν.restrict (Set.Ici (0 : ℝ)) = ν :=
        Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hν_supp)
      have hrest_μ : μ.restrict (Set.Iic (0 : ℝ)) = μ :=
        Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ_supp)
      have hmeas_k : Measurable (fun s : ℝ ↦ opConvexKernel x s) := by
        simp only [opConvexKernel, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hxpos.ne')]
        exact (measurable_const.mul ((measurable_id.mul measurable_const).sub measurable_const)).div
          (measurable_id.add measurable_const)
      have hint_eq : ∫ s in Set.Ici (0 : ℝ), opConvexKernel x s ∂ν =
          x * ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ := by
        rw [hrest_ν, integral_map measurable_neg.aemeasurable hmeas_k.aestronglyMeasurable,
          hrest_μ, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [opConvexKernel, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hxpos.ne')]
        by_cases hyx : y - x = 0
        · have : -y + x = 0 := by linarith
          simp [hyx, this]
        · have hne : -y + x ≠ 0 := by intro h; exact hyx (by linarith)
          rw [mul_div_assoc]
          congr 1
          rw [div_eq_div_iff hne hyx]
          ring
      rw [hint_eq]
      have hx_rep := hrep x hxpos
      have hmul := congrArg (x * ·) hx_rep
      rw [mul_div_cancel₀ _ hxpos.ne'] at hmul
      linarith
  · rintro ⟨a, b, c, ν, hc, hν_fin, -, hrep⟩
    have hInt_conv : IsOperatorConvexOn (Set.Ici (0 : ℝ))
        (fun x ↦ ∫ s in Set.Ici (0 : ℝ), opConvexKernel x s ∂ν) := by
      let K : ℝ → ℝ → ℝ := fun s x ↦ opConvexKernel x s
      have hK_meas : ∀ x ∈ Set.Ici (0 : ℝ),
          AEStronglyMeasurable (fun s ↦ K s x) (ν.restrict (Set.Ici (0 : ℝ))) := fun x _ ↦ by
        by_cases hx0 : x = 0
        · subst hx0; simp only [K, opConvexKernel, ↓reduceIte]; exact aestronglyMeasurable_const
        · simp only [K, opConvexKernel, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]
          exact ((measurable_const.mul
            ((measurable_id.mul measurable_const).sub measurable_const)).div
              (measurable_id.add measurable_const)).aestronglyMeasurable
      have hK_int : ∀ x ∈ Set.Ici (0 : ℝ), IntegrableOn (fun s ↦ K s x) (Set.Ici (0 : ℝ)) ν :=
        fun x hx ↦ Integrable.of_bound (hK_meas x hx) (x ^ 2 + 1)
          ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun s hs ↦ by
            rw [Real.norm_eq_abs]; exact abs_opConvexKernel_le hx hs))
      intro d A B hA hB hspA hspB t ht
      have hApsd : A.PosSemidef := hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
        hspA (hA.eigenvalues_mem_spectrum_real i)
      have hBpsd : B.PosSemidef := hB.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
        hspB (hB.eigenvalues_mem_spectrum_real i)
      have hCpsd : (t • A + (1 - t) • B).PosSemidef :=
        (hApsd.smul ht.1).add (hBpsd.smul (sub_nonneg.mpr ht.2))
      have hC : (t • A + (1 - t) • B).IsHermitian := hCpsd.isHermitian
      have hspC : spectrum ℝ (t • A + (1 - t) • B) ⊆ Set.Ici (0 : ℝ) := fun x hx ↦
        spectrum_nonneg_of_nonneg hCpsd.nonneg hx
      have hA_int := integrable_cfc_of_bounded hK_int hK_meas hA hspA
      have hB_int := integrable_cfc_of_bounded hK_int hK_meas hB hspB
      have hC_int := integrable_cfc_of_bounded hK_int hK_meas hC hspC
      rw [hC.cfc_integral_of_eigenvalues K
          (fun i ↦ hK_int _ (hspC (hC.eigenvalues_mem_spectrum_real i))),
        hA.cfc_integral_of_eigenvalues K
          (fun i ↦ hK_int _ (hspA (hA.eigenvalues_mem_spectrum_real i))),
        hB.cfc_integral_of_eigenvalues K
          (fun i ↦ hK_int _ (hspB (hB.eigenvalues_mem_spectrum_real i)))]
      have hAt : Integrable (fun s ↦ t • cfc (K s) A) (ν.restrict (Set.Ici (0 : ℝ))) :=
        hA_int.smul t
      have hBt : Integrable (fun s ↦ (1 - t) • cfc (K s) B) (ν.restrict (Set.Ici (0 : ℝ))) :=
        hB_int.smul (1 - t)
      have hrhs_eq : t • (∫ s in Set.Ici (0 : ℝ), cfc (K s) A ∂ν) +
          (1 - t) • (∫ s in Set.Ici (0 : ℝ), cfc (K s) B ∂ν) =
          ∫ s in Set.Ici (0 : ℝ), (t • cfc (K s) A + (1 - t) • cfc (K s) B) ∂ν := by
        rw [← integral_smul, ← integral_smul, ← integral_add hAt hBt]
      rw [hrhs_eq]
      exact Matrix.integral_le_map_integral LinearMap.id (hAt.add hBt) hC_int
        ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun s hs ↦
          isOperatorConvexOn_opConvexKernel hs d A B hA hB hspA hspB t ht))
    have hpoly : IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x ↦ a + b * x + c * x ^ 2) :=
      isOperatorConvexOn_add (isOperatorConvexOn_affine (Set.Ici (0 : ℝ)) a b)
        (isOperatorConvexOn_const_mul (isOperatorConvexOn_sq (Set.Ici (0 : ℝ))) hc)
    exact isOperatorConvexOn_Ici_congr (isOperatorConvexOn_add hpoly hInt_conv)
      fun x hx ↦ (hrep x hx).symm

/-- **Endpoint continuity criterion:** In the integral representation of an operator-convex
function `f` on `[0, ∞)`, `f` is right-continuous at `0` if and only if the representing measure
has no atom at `0` (`ν {0} = 0`). -/
theorem isOperatorConvexOn_Ici_continuousWithinAt_zero_iff {f : ℝ → ℝ}
    {a b c : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hrep : ∀ x ≥ 0, f x = a + b * x + c * x ^ 2 + ∫ s in Set.Ici (0 : ℝ), opConvexKernel x s ∂ν) :
    ContinuousWithinAt f (Set.Ici (0 : ℝ)) 0 ↔ ν {0} = 0 := by
  have hlim_int : Tendsto (fun x : ℝ ↦ ∫ s in Set.Ici (0 : ℝ), opConvexKernel x s ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(ν {0}).toReal)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (μ := ν.restrict (Set.Ici (0 : ℝ))) (l := 𝓝[>] (0 : ℝ))
      (F := fun x s ↦ opConvexKernel x s)
      (f := fun s : ℝ ↦ if s = 0 then (-1 : ℝ) else 0)
      (Eventually.of_forall fun x ↦ by
        by_cases hx0 : x = 0
        · subst hx0; simp only [opConvexKernel, ↓reduceIte]; exact aestronglyMeasurable_const
        · simp only [opConvexKernel, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]
          exact ((measurable_const.mul
            ((measurable_id.mul measurable_const).sub measurable_const)).div
              (measurable_id.add measurable_const)).aestronglyMeasurable)
      ?_ (integrable_const 2) ?_
    · have htarget : ∫ s in Set.Ici (0 : ℝ), (if s = 0 then (-1 : ℝ) else 0) ∂ν =
          -(ν {0}).toReal := by
        have hind : (fun s : ℝ ↦ if s = 0 then (-1 : ℝ) else 0) =
            Set.indicator {(0 : ℝ)} (fun _ ↦ (-1 : ℝ)) := by
          ext s; simp [Set.indicator]
        rw [hind, integral_indicator (measurableSet_singleton 0), Measure.restrict_restrict
          (measurableSet_singleton 0), Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr
            (Set.mem_Ici.mpr le_rfl)), setIntegral_const, smul_eq_mul, measureReal_def]
        ring
      rwa [htarget] at hdom
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun s hs ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |opConvexKernel x s| ≤ x ^ 2 + 1 := abs_opConvexKernel_le hx.1.le hs
        _ ≤ 2 := by nlinarith [hx.1, hx.2]
    · refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun s hs ↦ ?_)
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with rfl | hspos
      · simp only [↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hxpos : 0 < x := hx
        simp [opConvexKernel, hxpos.ne']
      · simp only [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hspos.ne')]
        have hcont : ContinuousAt (fun x : ℝ ↦ x * (s * x - 1) / (s + x)) 0 := by
          refine ((continuousAt_id.mul ((continuousAt_const.mul continuousAt_id).sub
            continuousAt_const)).div (continuousAt_const.add continuousAt_id) (by linarith))
        have h0 : Tendsto (fun x : ℝ ↦ x * (s * x - 1) / (s + x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hxpos : 0 < x := hx
        simp [opConvexKernel, hxpos.ne']
  have hlim_f : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (a - (ν {0}).toReal)) := by
    have hpoly : Tendsto (fun x : ℝ ↦ a + b * x + c * x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      have hc : Continuous (fun x : ℝ ↦ a + b * x + c * x ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsum := hpoly.add hlim_int
    rw [← sub_eq_add_neg] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hrep x (le_of_lt hx)).symm
  have hf0 : f 0 = a := by simpa [opConvexKernel] using hrep 0 le_rfl
  constructor
  · intro hcont
    have hlim0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      rw [← hf0]; exact hcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have heq := tendsto_nhds_unique hlim_f hlim0
    have htoReal0 : (ν {0}).toReal = 0 := by linarith
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (measure_ne_top ν _)
  · intro hzero
    have hlim0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
      simpa [hf0, hzero] using hlim_f
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 ε hε
    refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
    · simpa using hε
    · exact hball hxpos hxd

/-! ### Wolf's printed Eq. (5.18): sufficiency and `x ^ (3 / 2)` counterexample -/

/-- **Sufficiency of Wolf, Theorem 5.8, Equation (5.18):** Every function of the form
`f x = a + b * x + c * x ^ 2 + ∫ y in Set.Ioi 0, y * x ^ 2 / (y + x) ∂μ` with `0 ≤ c` and a finite
Borel measure `μ` is operator convex on `[0, ∞)`. -/
theorem isOperatorConvexOn_of_wolf_eq518 {f : ℝ → ℝ} {a b c : ℝ} {μ : Measure ℝ}
    (hc : 0 ≤ c) [IsFiniteMeasure μ]
    (hrep : ∀ x ≥ 0, f x = a + b * x + c * x ^ 2 +
      ∫ y in Set.Ioi (0 : ℝ), y * x ^ 2 / (y + x) ∂μ) :
    IsOperatorConvexOn (Set.Ici (0 : ℝ)) f := by
  let K : ℝ → ℝ → ℝ := fun y x ↦ y * x ^ 2 / (y + x)
  have hK_conv : ∀ y > 0, IsOperatorConvexOn (Set.Ici (0 : ℝ)) (K y) := fun y hy ↦ by
    have hinv : IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x ↦ (x + y)⁻¹) := by
      have hmon := (isOperatorMonotoneOn_neg_inv_add (I := Set.Ici (0 : ℝ)) (c := y)
        fun x hx ↦ by have : 0 ≤ x := hx; linarith).isOperatorConvexOn_neg
      exact isOperatorConvexOn_Ici_congr hmon fun x _ ↦ by ring
    have hcomb := isOperatorConvexOn_add
      (isOperatorConvexOn_affine (Set.Ici (0 : ℝ)) (-(y ^ 2)) y)
      (isOperatorConvexOn_const_mul hinv (by positivity : (0 : ℝ) ≤ y ^ 3))
    refine isOperatorConvexOn_Ici_congr hcomb fun x hx ↦ ?_
    have hden : x + y ≠ 0 := by have : 0 ≤ x := hx; linarith
    dsimp [K]
    rw [show y + x = x + y by ring]
    field_simp [hden]; ring
  have hK_meas : ∀ x ∈ Set.Ici (0 : ℝ),
      AEStronglyMeasurable (fun y ↦ K y x) (μ.restrict (Set.Ioi (0 : ℝ))) := fun x _ ↦
    ((measurable_id.mul measurable_const).div
      (measurable_id.add measurable_const)).aestronglyMeasurable
  have hK_int : ∀ x ∈ Set.Ici (0 : ℝ), IntegrableOn (fun y ↦ K y x) (Set.Ioi (0 : ℝ)) μ :=
    fun x hx ↦ Integrable.of_bound (hK_meas x hx) (x ^ 2)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦ by
        have hx' : 0 ≤ x := hx
        have hy' : 0 < y := hy
        have hden : 0 < y + x := by linarith
        dsimp [K]
        rw [abs_of_nonneg (by positivity), div_le_iff₀ hden]
        nlinarith [sq_nonneg x]))
  have hInt_conv : IsOperatorConvexOn (Set.Ici (0 : ℝ))
      (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), K y x ∂μ) := by
    intro d A B hA hB hspA hspB t ht
    have hApsd : A.PosSemidef := hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
      hspA (hA.eigenvalues_mem_spectrum_real i)
    have hBpsd : B.PosSemidef := hB.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
      hspB (hB.eigenvalues_mem_spectrum_real i)
    have hCpsd : (t • A + (1 - t) • B).PosSemidef :=
      (hApsd.smul ht.1).add (hBpsd.smul (sub_nonneg.mpr ht.2))
    have hC : (t • A + (1 - t) • B).IsHermitian := hCpsd.isHermitian
    have hspC : spectrum ℝ (t • A + (1 - t) • B) ⊆ Set.Ici (0 : ℝ) := fun x hx ↦
      spectrum_nonneg_of_nonneg hCpsd.nonneg hx
    have hA_int := integrable_cfc_of_bounded hK_int hK_meas hA hspA
    have hB_int := integrable_cfc_of_bounded hK_int hK_meas hB hspB
    have hC_int := integrable_cfc_of_bounded hK_int hK_meas hC hspC
    rw [hC.cfc_integral_of_eigenvalues K
        (fun i ↦ hK_int _ (hspC (hC.eigenvalues_mem_spectrum_real i))),
      hA.cfc_integral_of_eigenvalues K
        (fun i ↦ hK_int _ (hspA (hA.eigenvalues_mem_spectrum_real i))),
      hB.cfc_integral_of_eigenvalues K
        (fun i ↦ hK_int _ (hspB (hB.eigenvalues_mem_spectrum_real i)))]
    have hAt : Integrable (fun s ↦ t • cfc (K s) A) (μ.restrict (Set.Ioi (0 : ℝ))) :=
      hA_int.smul t
    have hBt : Integrable (fun s ↦ (1 - t) • cfc (K s) B) (μ.restrict (Set.Ioi (0 : ℝ))) :=
      hB_int.smul (1 - t)
    have hrhs_eq : t • (∫ y in Set.Ioi (0 : ℝ), cfc (K y) A ∂μ) +
        (1 - t) • (∫ y in Set.Ioi (0 : ℝ), cfc (K y) B ∂μ) =
        ∫ y in Set.Ioi (0 : ℝ), (t • cfc (K y) A + (1 - t) • cfc (K y) B) ∂μ := by
      rw [← integral_smul, ← integral_smul, ← integral_add hAt hBt]
    rw [hrhs_eq]
    exact Matrix.integral_le_map_integral LinearMap.id (hAt.add hBt) hC_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦
        hK_conv y hy d A B hA hB hspA hspB t ht))
  have hpoly : IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x ↦ a + b * x + c * x ^ 2) :=
    isOperatorConvexOn_add (isOperatorConvexOn_affine (Set.Ici (0 : ℝ)) a b)
      (isOperatorConvexOn_const_mul (isOperatorConvexOn_sq (Set.Ici (0 : ℝ))) hc)
  exact isOperatorConvexOn_Ici_congr (isOperatorConvexOn_add hpoly hInt_conv)
    fun x hx ↦ (hrep x hx).symm

/-- **Counterexample refuting the printed finite-measure necessity in Wolf, Theorem 5.8,
Equation (5.18):** `x ↦ x ^ (3 / 2 : ℝ)` is operator convex on `[0, ∞)`, yet cannot be written as
`a + b * x + c * x ^ 2 + ∫ y in Set.Ioi 0, y * x ^ 2 / (y + x) ∂μ` with `0 ≤ c` and a finite
Borel measure `μ`. See `docs/paper-gaps/wolf_ch5_finite_measure_representation.tex`. -/
theorem not_wolf_thm58_finite_measure_rpow_three_halves :
    IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) ∧
    ¬∃ (a b c : ℝ) (μ : Measure ℝ), 0 ≤ c ∧ IsFiniteMeasure μ ∧
      ∀ x ≥ 0, x ^ (3 / 2 : ℝ) = a + b * x + c * x ^ 2 +
        ∫ y in Set.Ioi (0 : ℝ), y * x ^ 2 / (y + x) ∂μ := by
  refine ⟨isOperatorConvexOn_rpow (by constructor <;> norm_num), ?_⟩
  rintro ⟨a, b, c, μ, hc, hμ_fin, hrep⟩
  have ha : a = 0 := by
    have h0 := hrep 0 le_rfl
    simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] at h0
    linarith
  let M : ℝ := (μ (Set.Ioi (0 : ℝ))).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hbounds : ∀ x > 0, b * x ≤ x ^ (3 / 2 : ℝ) ∧ x ^ (3 / 2 : ℝ) ≤ b * x + (c + M) * x ^ 2 := by
    intro x hx
    have hint_nn : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), y * x ^ 2 / (y + x) ∂μ :=
      setIntegral_nonneg measurableSet_Ioi fun y hy ↦ by
        have : 0 < y := hy; positivity
    have hint_le : ∫ y in Set.Ioi (0 : ℝ), y * x ^ 2 / (y + x) ∂μ ≤ M * x ^ 2 := by
      have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ y * x ^ 2 / (y + x))
          (μ.restrict (Set.Ioi (0 : ℝ))) :=
        ((measurable_id.mul measurable_const).div
          (measurable_id.add measurable_const)).aestronglyMeasurable
      have hint : IntegrableOn (fun y : ℝ ↦ y * x ^ 2 / (y + x)) (Set.Ioi (0 : ℝ)) μ :=
        Integrable.of_bound hmeas (x ^ 2)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦ by
            have hy' : 0 < y := hy
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
            nlinarith [sq_nonneg x]))
      have hmono := setIntegral_mono_on hint
        (integrableOn_const (C := x ^ 2) (hs := measure_ne_top μ _))
        measurableSet_Ioi fun y hy ↦ by
          have hy' : 0 < y := hy
          rw [div_le_iff₀ (by linarith)]
          nlinarith [sq_nonneg x]
      simpa [setIntegral_const, smul_eq_mul, measureReal_def, M] using hmono
    have hfx := hrep x hx.le
    rw [ha, zero_add] at hfx
    exact ⟨by nlinarith [sq_nonneg x], by nlinarith⟩
  have hdiv_bounds : ∀ x > 0, b ≤ x ^ (1 / 2 : ℝ) ∧ x ^ (1 / 2 : ℝ) ≤ b + (c + M) * x := by
    intro x hx
    have hpow : x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
      conv_rhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx]; norm_num
    have ⟨h1, h2⟩ := hbounds x hx
    rw [hpow] at h1 h2
    exact ⟨by nlinarith, by nlinarith⟩
  have hb0 : b = 0 := by
    have hlim_half : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
        Real.continuous_rpow_const (by norm_num)
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_lin : Tendsto (fun x : ℝ ↦ b + (c + M) * x) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
      have hc' : Continuous (fun x : ℝ ↦ b + (c + M) * x) := by fun_prop
      simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
    have hb_le : b ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_half
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx ↦ (hdiv_bounds x hx).1))
    have hb_ge : 0 ≤ b := le_of_tendsto_of_tendsto hlim_half hlim_lin
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx ↦ (hdiv_bounds x hx).2))
    linarith
  let K : ℝ := c + M + 1
  have hK_pos : 0 < K := by dsimp [K]; linarith
  let x₀ : ℝ := (K ^ 2)⁻¹
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; positivity
  have hhalf : x₀ ^ (1 / 2 : ℝ) = K⁻¹ := by
    dsimp [x₀]
    rw [Real.inv_rpow (sq_nonneg K), ← Real.rpow_natCast K 2, ← Real.rpow_mul hK_pos.le]
    norm_num
  have hle := (hdiv_bounds x₀ hx₀_pos).2
  rw [hb0, zero_add, hhalf] at hle
  have hmul : 1 ≤ (c + M) * K⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hle hK_pos.le
    rw [mul_inv_cancel₀ hK_pos.ne'] at h1
    have h2 : K * ((c + M) * x₀) = (c + M) * K⁻¹ := by
      dsimp [x₀]; field_simp [hK_pos.ne']
    linarith
  have hlt1 : (c + M) * K⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hK_pos]
    dsimp [K]; linarith
  linarith

end Matrix
