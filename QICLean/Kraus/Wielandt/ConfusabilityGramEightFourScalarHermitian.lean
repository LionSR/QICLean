/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourReduction
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourScalarPauli
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.ConfusabilityGramDiagonalRigidity

/-!
# Hermitian middle-block reduction in the scalar \((8, 4)\) branch

Reduces any traceless Pauli-normalized \((8, 4)\) subspace (with arbitrary complex Pauli
coefficients) to one whose middle block \(M'\) is Hermitian, preserving constant rank \(4\) and
the exact Gram span \(T\):

1. **Real \(3 \times 3\) determinant-pencil root:** every pair \(A, B \in M_3(\mathbb{R})\)
   admits \((\alpha, \beta) \in \mathbb{R}^2 \setminus \{0\}\) with
   \(\det(\alpha A + \beta B) = 0\).
2. **Block-Pauli left unitary \(Q_8 = (D_2 U D_2) \otimes I_4 \in U(8)\):** lifts any
   \(2 \times 2\) unitary \(U\) to an \(8 \times 8\) unitary acting linearly on stacked
   \(4 \times 4\) blocks.
3. **Hermitian middle-block reduction:** decomposing \(X_1 = \frac{1}{2}(L - N)\),
   \(X_2 = \frac{i}{2}(L + N)\), \(X_3 = M\) in a real basis of the \(3\)-dimensional traceless
   Hermitian slice \(T_{H,0}\) produces a nonzero complex phase \(\zeta\) and unit vector
   \(u \in \mathbb{R}^3\) for which \(M' = \zeta (u_1 X_1 + u_2 X_2 + u_3 X_3)\) is Hermitian,
   realized by left multiplication with \(Q_8 \in U(8)\).

**Scope restriction (general dimension \(D \ge 6\)):** supplies the Hermitian middle-block
reduction for the scalar \((8, 4)\) Gram-span closure; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_real_det_pencil_zero_of_three`
* `Kraus.exists_pauliBlockUnitary`
* `Kraus.exists_hermitian_middle_of_pauli_normalized`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat8" => Matrix (Fin 8) (Fin 8) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### Real \(3 \times 3\) determinant pencil and block-Pauli unitaries -/

private theorem exists_zero_of_real_cubic {f : ℝ → ℝ} {a c₂ c₁ c₀ : ℝ}
    (ha : a ≠ 0) (hf_cont : Continuous f)
    (hpoly : ∀ t : ℝ, f t = a * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) :
    ∃ t : ℝ, f t = 0 := by
  let R : ℝ := 1 + (|c₂| + |c₁| + |c₀| + 1) / |a|
  have hR1 : 1 ≤ R := by
    have hnn : 0 ≤ (|c₂| + |c₁| + |c₀| + 1) / |a| := by positivity
    linarith
  have hR2pos : 0 < R ^ 2 := sq_pos_of_pos (by linarith)
  have hRle2 : R ≤ R ^ 2 := by nlinarith
  have h1le2 : (1 : ℝ) ≤ R ^ 2 := by linarith
  have hrem : ∀ s : ℝ, |s| = R → |c₂ * s ^ 2 + c₁ * s + c₀| < |a| * R ^ 3 := by
    intro s hs
    have had : 0 < |a| := abs_pos.mpr ha
    have hstrict : |c₂| + |c₁| + |c₀| < |a| * R := by
      have hmul : |a| * R = |a| + (|c₂| + |c₁| + |c₀| + 1) := by
        simp only [R]; field_simp [had.ne']
      linarith
    have hsq : |s ^ 2| = R ^ 2 := by rw [abs_pow, hs]
    calc |c₂ * s ^ 2 + c₁ * s + c₀|
        ≤ |c₂ * s ^ 2| + |c₁ * s| + |c₀| :=
          (abs_add_le _ _).trans (by linarith [abs_add_le (c₂ * s ^ 2) (c₁ * s)])
      _ = |c₂| * R ^ 2 + |c₁| * R + |c₀| := by rw [abs_mul, abs_mul, hsq, hs]
      _ ≤ (|c₂| + |c₁| + |c₀|) * R ^ 2 := by
          nlinarith only [hR1, hRle2, abs_nonneg c₁, abs_nonneg c₀]
      _ < |a| * R ^ 3 := by have := mul_lt_mul_of_pos_right hstrict hR2pos; linarith
  have hR_pos := hrem R (abs_of_pos (by linarith))
  have hR_neg := hrem (-R) (by rw [abs_neg, abs_of_pos (by linarith)])
  have hR3 : (-R) ^ 3 = -(R ^ 3) := by ring
  have hex0 : ∃ t ∈ Set.Icc (-R) R, f t = 0 := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have h1 := (abs_lt.mp hR_pos).2; have h2 := (abs_lt.mp hR_neg).1
      rw [abs_of_neg hneg] at h1 h2
      exact intermediate_value_Icc' (by linarith) hf_cont.continuousOn
        ⟨by rw [hpoly R]; linarith, by rw [hpoly (-R), hR3]; linarith⟩
    · have h1 := (abs_lt.mp hR_pos).1; have h2 := (abs_lt.mp hR_neg).2
      rw [abs_of_pos hpos] at h1 h2
      exact intermediate_value_Icc (by linarith) hf_cont.continuousOn
        ⟨by rw [hpoly (-R), hR3]; linarith, by rw [hpoly R]; linarith⟩
  obtain ⟨t, _, ht⟩ := hex0
  exact ⟨t, ht⟩

/-- **Real \(3 \times 3\) determinant-pencil root.** Every pair of real \(3 \times 3\) matrices
\(A, B\) admits \((\alpha, \beta) \in \mathbb{R}^2 \setminus \{(0, 0)\}\) such that
\(\det(\alpha A + \beta B) = 0\). -/
theorem exists_real_det_pencil_zero_of_three (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ (α • A + β • B).det = 0 := by
  by_cases hA : A.det = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simpa using hA⟩
  · let f : ℝ → ℝ := fun t ↦ (t • A + B).det
    let c₀ : ℝ := f 0
    let c₂ : ℝ := (f 1 + f (-1) - 2 * f 0) / 2
    let c₁ : ℝ := (f 1 - f (-1)) / 2 - A.det
    have hpoly : ∀ t : ℝ, f t = A.det * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀ := fun t ↦ by
      simp only [c₀, c₁, c₂, f, det_fin_three, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    have hf_cont : Continuous f := by
      have hfn : f = fun t ↦ A.det * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀ := funext hpoly
      rw [hfn]; fun_prop
    obtain ⟨t, ht⟩ := exists_zero_of_real_cubic hA hf_cont hpoly
    exact ⟨t, 1, Or.inr one_ne_zero, by simpa [f] using ht⟩

private lemma exists_su2_diag_pauli (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    ∃ a b c d : ℂ,
      star a * a + star c * c = 1 ∧ star b * b + star d * d = 1 ∧
      star a * b + star c * d = 0 ∧
      a * star a + b * star b = 1 ∧ c * star c + d * star d = 1 ∧
      a * star c + b * star d = 0 ∧
      a * star b + b * star a = (u 0 : ℂ) ∧
      Complex.I * (b * star a - a * star b) = (u 1 : ℂ) ∧
      a * star a - b * star b = (u 2 : ℂ) := by
  by_cases hz : u 2 = -1
  · have hxy : u 0 = 0 ∧ u 1 = 0 :=
      ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]),
       sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])⟩
    exact ⟨0, 1, -1, 0, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp [hxy.1], by simp [hxy.2], by simp [hz]⟩
  · have hz1 : 0 < 1 + u 2 := lt_of_le_of_ne (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
      (fun h ↦ hz (by linarith))
    let r : ℝ := Real.sqrt (2 * (1 + u 2))
    have hrsq : (r : ℂ) ^ 2 = 2 * (1 + (u 2 : ℂ)) := by
      exact_mod_cast Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * (1 + u 2))
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
    have hnormC : (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hu
    let a : ℂ := (1 + (u 2 : ℂ)) / (r : ℂ)
    let b : ℂ := ((u 0 : ℂ) - Complex.I * (u 1 : ℂ)) / (r : ℂ)
    let c : ℂ := -((u 0 : ℂ) + Complex.I * (u 1 : ℂ)) / (r : ℂ)
    let d : ℂ := (1 + (u 2 : ℂ)) / (r : ℂ)
    have hst : star a = a ∧ star b = ((u 0 : ℂ) + Complex.I * (u 1 : ℂ)) / (r : ℂ) ∧
        star c = -((u 0 : ℂ) - Complex.I * (u 1 : ℂ)) / (r : ℂ) ∧ star d = d := by
      refine ⟨by simp [a], ?_, ?_, by simp [d]⟩
      · simp only [b, Complex.star_def, map_div₀, map_sub, map_mul, Complex.conj_ofReal,
          Complex.conj_I, neg_mul, sub_neg_eq_add]
      · simp only [c, Complex.star_def, map_div₀, map_neg, map_add, map_mul, Complex.conj_ofReal,
          Complex.conj_I, neg_mul, ← sub_eq_add_neg]
    refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst.1, hst.2.2.1]; simp only [a, c]
      field_simp [hrc]; linear_combination -hrsq + hnormC - (u 1 : ℂ) ^ 2 * Complex.I_sq
    · rw [hst.2.1, hst.2.2.2]; simp only [b, d]
      field_simp [hrc]; linear_combination -hrsq + hnormC - (u 1 : ℂ) ^ 2 * Complex.I_sq
    · rw [hst.1, hst.2.2.1]; simp only [a, b, d]; field_simp [hrc]; ring
    · rw [hst.1, hst.2.1]; simp only [a, b]
      field_simp [hrc]; linear_combination -hrsq + hnormC - (u 1 : ℂ) ^ 2 * Complex.I_sq
    · rw [hst.2.2.1, hst.2.2.2]; simp only [c, d]
      field_simp [hrc]; linear_combination -hrsq + hnormC - (u 1 : ℂ) ^ 2 * Complex.I_sq
    · rw [hst.2.2.1, hst.2.2.2]; simp only [a, b, d]; field_simp [hrc]; ring
    · rw [hst.1, hst.2.1]; simp only [a, b]
      field_simp [hrc]; linear_combination -(u 0 : ℂ) * hrsq
    · rw [hst.1, hst.2.1]; simp only [a, b]; field_simp [hrc]
      linear_combination -(u 1 : ℂ) * hrsq - 2 * (1 + (u 2 : ℂ)) * (u 1 : ℂ) * Complex.I_sq
    · rw [hst.1, hst.2.1]; simp only [a, b]; field_simp [hrc]
      linear_combination -(u 2 : ℂ) * hrsq - hnormC + (u 1 : ℂ) ^ 2 * Complex.I_sq

/-- **Block-Pauli left unitary.** Any \(2 \times 2\) unitary matrix with entries \(a, b, c, d\)
lifts to an \(8 \times 8\) unitary \(Q_8 = (D_2 U D_2) \otimes I_4 \in U(8)\) satisfying
\(Q_8 [U; V] = [a U - b V;\; -c U + d V]\). -/
theorem exists_pauliBlockUnitary (a b c d : ℂ)
    (hU11 : star a * a + star c * c = 1) (hU22 : star b * b + star d * d = 1)
    (hU12 : star a * b + star c * d = 0) :
    ∃ Q8 : Mat8, Q8ᴴ * Q8 = 1 ∧
      ∀ U V : Mat4, Q8 * stackMat4 U V = stackMat4 (a • U - b • V) (-c • U + d • V) := by
  have hU21 : star b * a + star d * c = 0 := by
    simpa [star_add, star_mul, mul_comm] using congrArg star hU12
  let Q8 : Mat8 := Matrix.of fun i j ↦
    if i.val < 4 then
      if j.val < 4 then if i.val = j.val then a else 0 else if i.val = j.val - 4 then -b else 0
    else
      if j.val < 4 then if i.val - 4 = j.val then -c else 0
      else if i.val - 4 = j.val - 4 then d else 0
  have hsplit8 : ∀ f : Fin 8 → ℂ, ∑ k : Fin 8, f k =
      (∑ x : Fin 4, f ⟨x.val, by omega⟩) + (∑ x : Fin 4, f ⟨x.val + 4, by omega⟩) := by
    intro f
    have hsp : (Finset.univ : Finset (Fin 8)) =
        (Finset.univ.image fun k : Fin 4 ↦ (⟨k.val, by omega⟩ : Fin 8)) ∪
        (Finset.univ.image fun k : Fin 4 ↦ (⟨k.val + 4, by omega⟩ : Fin 8)) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      by_cases hk : k.val < 4
      · exact Or.inl ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨k.val - 4, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hdisj : Disjoint
        (Finset.univ.image fun k : Fin 4 ↦ (⟨k.val, by omega⟩ : Fin 8))
        (Finset.univ.image fun k : Fin 4 ↦ (⟨k.val + 4, by omega⟩ : Fin 8)) := by
      rw [Finset.disjoint_left]; rintro _ h1 h2
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨k₂, _, hEq⟩ := Finset.mem_image.mp h2
      have := congrArg Fin.val hEq; dsimp at this; omega
    rw [hsp, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.sum_image (fun _ _ _ _ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
  have hQtop : ∀ (x : Fin 4) (j : Fin 8), Q8 ⟨x.val, by omega⟩ j =
      if j.val < 4 then if x.val = j.val then a else 0 else if x.val = j.val - 4 then -b else 0 :=
    fun x j ↦ by simp [Q8, x.isLt]
  have hQbot : ∀ (x : Fin 4) (j : Fin 8), Q8 ⟨x.val + 4, by omega⟩ j =
      if j.val < 4 then if x.val = j.val then -c else 0 else if x.val = j.val - 4 then d else 0 :=
    fun x j ↦ by
      have hnot : ¬ (x.val + 4 < 4) := by omega
      have hsub : x.val + 4 - 4 = x.val := by omega
      simp [Q8, hnot, hsub]
  have hsum4 : ∀ (k : Fin 4) (f : Fin 4 → ℂ),
      (∀ x : Fin 4, x ≠ k → f x = 0) → ∑ x : Fin 4, f x = f k := fun k f hf ↦
    Finset.sum_eq_single k (fun x _ hne ↦ hf x hne) (fun h ↦ absurd (Finset.mem_univ k) h)
  refine ⟨Q8, ?_, fun U V ↦ ?_⟩
  · ext i j; rw [Matrix.mul_apply, hsplit8]; simp only [conjTranspose_apply, hQtop, hQbot]
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · rw [hsum4 ⟨i.val, hi⟩ _ (fun x hne ↦ by
            simp [hi, show x.val ≠ i.val from fun h ↦ hne (Fin.ext h)]),
          hsum4 ⟨i.val, hi⟩ _ (fun x hne ↦ by
            simp [hi, show x.val ≠ i.val from fun h ↦ hne (Fin.ext h)])]
      by_cases hij : i = j
      · subst hij
        simp only [hi, ↓reduceIte, one_apply_eq, star_neg, neg_mul, mul_neg, neg_neg]
        exact hU11
      · simp [hi, hj, show i.val ≠ j.val from fun h ↦ hij (Fin.ext h), one_apply_ne hij]
    · rw [hsum4 ⟨i.val, hi⟩ _ (fun x hne ↦ by
            simp [hi, show x.val ≠ i.val from fun h ↦ hne (Fin.ext h)]),
          hsum4 ⟨i.val, hi⟩ _ (fun x hne ↦ by
            simp [hi, show x.val ≠ i.val from fun h ↦ hne (Fin.ext h)])]
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      by_cases hEq : i.val = j.val - 4
      · simp only [hi, hj, ↓reduceIte, one_apply_ne hij]
        simp only [hEq, ↓reduceIte, star_neg, mul_neg, neg_mul]
        linear_combination -hU12
      · simp [hi, hj, hEq, one_apply_ne hij]
    · rw [hsum4 ⟨i.val - 4, by omega⟩ _ (fun x hne ↦ by
            simp [hi, show x.val ≠ i.val - 4 from fun h ↦ hne (Fin.ext h)]),
          hsum4 ⟨i.val - 4, by omega⟩ _ (fun x hne ↦ by
            simp [hi, show x.val ≠ i.val - 4 from fun h ↦ hne (Fin.ext h)])]
      have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      by_cases hEq : i.val - 4 = j.val
      · simp only [hi, hj, ↓reduceIte, one_apply_ne hij]
        simp only [hEq, ↓reduceIte, star_neg, mul_neg, neg_mul]
        linear_combination -hU21
      · simp [hi, hj, hEq, one_apply_ne hij]
    · rw [hsum4 ⟨i.val - 4, by omega⟩ _ (fun x hne ↦ by
            simp [hi, show x.val ≠ i.val - 4 from fun h ↦ hne (Fin.ext h)]),
          hsum4 ⟨i.val - 4, by omega⟩ _ (fun x hne ↦ by
            simp [hi, show x.val ≠ i.val - 4 from fun h ↦ hne (Fin.ext h)])]
      by_cases hij : i = j
      · subst hij
        simp only [hi, ↓reduceIte, one_apply_eq, star_neg, neg_mul, mul_neg, neg_neg]
        exact hU22
      · simp [hi, hj, show i.val - 4 ≠ j.val - 4 from fun h ↦ hij (Fin.ext (by omega)),
          one_apply_ne hij]
  · ext i j; rw [Matrix.mul_apply, hsplit8]
    have hQcol : ∀ (r : Fin 8) (x : Fin 4),
        Q8 r ⟨x.val, by omega⟩ = (if r.val < 4 then if r.val = x.val then a else 0
          else if r.val - 4 = x.val then -c else 0) ∧
        Q8 r ⟨x.val + 4, by omega⟩ = (if r.val < 4 then if r.val = x.val then -b else 0
          else if r.val - 4 = x.val then d else 0) := fun r x ↦ by
      have hnot : ¬ (x.val + 4 < 4) := by omega
      have hsub : x.val + 4 - 4 = x.val := by omega
      exact ⟨by simp [Q8, x.isLt], by simp [Q8, hnot, hsub]⟩
    have hstTop : ∀ x : Fin 4, stackMat4 U V ⟨x.val, by omega⟩ j = U x j :=
      fun x ↦ by simp [stackMat4, x.isLt]
    have hstBot : ∀ x : Fin 4, stackMat4 U V ⟨x.val + 4, by omega⟩ j = V x j := fun x ↦ by
      have hnot : ¬ (x.val + 4 < 4) := by omega
      simp [stackMat4, hnot]
    simp only [hQcol, hstTop, hstBot]
    by_cases hi : i.val < 4
    · rw [hsum4 ⟨i.val, hi⟩ _ (fun x hne ↦ by
            simp [hi, show i.val ≠ x.val from fun h ↦ hne (Fin.ext h.symm)]),
          hsum4 ⟨i.val, hi⟩ _ (fun x hne ↦ by
            simp [hi, show i.val ≠ x.val from fun h ↦ hne (Fin.ext h.symm)])]
      simp [stackMat4, hi, sub_eq_add_neg]
    · rw [hsum4 ⟨i.val - 4, by omega⟩ _ (fun x hne ↦ by
            simp [hi, show i.val - 4 ≠ x.val from fun h ↦ hne (Fin.ext h.symm)]),
          hsum4 ⟨i.val - 4, by omega⟩ _ (fun x hne ↦ by
            simp [hi, show i.val - 4 ≠ x.val from fun h ↦ hne (Fin.ext h.symm)])]
      simp [stackMat4, hi]

/-! ### Hermitian middle-block reduction -/

private lemma exists_hermitian_comb_of_pauli {T : Submodule ℂ Mat4} {L M N : Mat4}
    (hT4 : Module.finrank ℂ T ≤ 4) (hI_T : (1 : Mat4) ∈ T)
    (hL_T : L ∈ T) (hM_T : M ∈ T) (hN_T : N ∈ T)
    (hTadj : ∀ X ∈ T, Xᴴ ∈ T)
    (hLtr : L.trace = 0) (hMtr : M.trace = 0) (hNtr : N.trace = 0)
    (hli_LMN : LinearIndependent ℂ ![L, M, N]) :
    let X₁ : Mat4 := (2⁻¹ : ℂ) • (L - N)
    let X₂ : Mat4 := (2⁻¹ * Complex.I) • (L + N)
    let X₃ : Mat4 := M
    ∃ ζ : ℂ, ∃ u : Fin 3 → ℝ, ζ ≠ 0 ∧ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧
      (ζ • ((u 0 : ℂ) • X₁ + (u 1 : ℂ) • X₂ + (u 2 : ℂ) • X₃))ᴴ =
        ζ • ((u 0 : ℂ) • X₁ + (u 1 : ℂ) • X₂ + (u 2 : ℂ) • X₃) := by
  intro X₁ X₂ X₃
  let TH : Submodule ℝ Mat4 := hermitianSlice T
  let TH0 : Submodule ℝ Mat4 :=
    { carrier := {X | X ∈ TH ∧ X.trace = 0}
      zero_mem' := ⟨TH.zero_mem, by simp⟩
      add_mem' := fun h1 h2 ↦ ⟨TH.add_mem h1.1 h2.1, by rw [trace_add, h1.2, h2.2, add_zero]⟩
      smul_mem' := fun r X h ↦ ⟨TH.smul_mem r h.1, by
        change ((r : ℂ) • X).trace = 0; rw [trace_smul, h.2, smul_zero]⟩ }
  have hTH0_eq3 : Module.finrank ℝ TH0 = 3 := by
    have hli4 : LinearIndependent ℂ ![(1 : Mat4), L, M, N] := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      have h0 : c 0 • (1 : Mat4) + c 1 • L + c 2 • M + c 3 • N = 0 := by
        simpa [Fin.sum_univ_four, add_assoc] using hc
      have htr := congrArg Matrix.trace h0
      simp only [trace_add, trace_smul, trace_one, Fintype.card_fin, hLtr, hMtr, hNtr, smul_eq_mul,
        mul_zero, add_zero, trace_zero] at htr
      have hc0 : c 0 = 0 := by linear_combination htr / 4
      rw [hc0, zero_smul, zero_add] at h0
      have h123 := Fintype.linearIndependent_iff.mp hli_LMN ![c 1, c 2, c 3]
        (by simpa [Fin.sum_univ_three, add_assoc] using h0)
      fin_cases j; exacts [hc0, h123 0, h123 1, h123 2]
    have hT_ge4 : 4 ≤ Module.finrank ℂ T := by
      have hle : Submodule.span ℂ (Set.range ![(1 : Mat4), L, M, N]) ≤ T := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k; exacts [hI_T, hL_T, hM_T, hN_T]
      have h4 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![(1 : Mat4), L, M, N])) = 4 := by
        rw [finrank_span_eq_card hli4, Fintype.card_fin]
      exact h4.symm.trans_le (Submodule.finrank_mono hle)
    have hTH_eq4 : Module.finrank ℝ TH = 4 := by rw [finrank_hermitianSlice T hTadj]; omega
    let trMap : TH →ₗ[ℝ] ℝ :=
      { toFun := fun X ↦ X.val.trace.re
        map_add' := fun _ _ ↦ by simp [trace_add]
        map_smul' := fun r X ↦ by change ((r : ℂ) • X.val).trace.re = _; simp [trace_smul] }
    have hker : (LinearMap.ker trMap).map TH.subtype = TH0 := by
      ext X; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, trMap,
        LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨X, hXTH⟩, hre, rfl⟩
        refine ⟨hXTH, Complex.ext hre ?_⟩
        have him := congrArg Complex.im (show star X.trace = X.trace by
          rw [← trace_conjTranspose, hXTH.2])
        simp only [Complex.star_def, Complex.conj_im] at him
        simp only [Complex.zero_im]; linarith
      · rintro ⟨hXTH, htr⟩; exact ⟨⟨X, hXTH⟩, by rw [htr, Complex.zero_re], rfl⟩
    have hran_eq : LinearMap.range trMap = ⊤ := eq_top_iff.mpr fun r _ ↦
      ⟨⟨((r / 4 : ℝ) : ℂ) • (1 : Mat4),
          TH.smul_mem (r / 4) ⟨hI_T, conjTranspose_one⟩⟩, by
        simp [trMap, trace_smul, trace_one]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker trMap
    rw [hran_eq, finrank_top, Module.finrank_self, ← Submodule.finrank_map_subtype_eq TH, hker,
      hTH_eq4] at hrn; omega
  let bH := (Module.finBasis ℝ TH0).reindex (finCongr hTH0_eq3)
  let Xvec : Fin 3 → Mat4 := ![X₁, X₂, X₃]
  have hX_T₀ : ∀ a : Fin 3, Xvec a ∈ T ∧ (Xvec a).trace = 0 := fun a ↦ by
    fin_cases a
    · exact ⟨T.smul_mem _ (T.sub_mem hL_T hN_T),
        by simp [Xvec, X₁, trace_smul, trace_sub, hLtr, hNtr]⟩
    · exact ⟨T.smul_mem _ (T.add_mem hL_T hN_T),
        by simp [Xvec, X₂, trace_smul, trace_add, hLtr, hNtr]⟩
    · exact ⟨hM_T, hMtr⟩
  have hdecomp : ∀ a : Fin 3,
      (2⁻¹ : ℂ) • (Xvec a + (Xvec a)ᴴ) ∈ TH0 ∧
      (-(2⁻¹ * Complex.I)) • (Xvec a - (Xvec a)ᴴ) ∈ TH0 := fun a ↦ by
    have htrH : (Xvec a)ᴴ.trace = 0 := by rw [trace_conjTranspose, (hX_T₀ a).2, star_zero]
    exact ⟨⟨(hermitianSlice_decomp hTadj (Xvec a) (hX_T₀ a).1).1, by
        rw [trace_smul, trace_add, (hX_T₀ a).2, htrH, add_zero, smul_zero]⟩,
      ⟨(hermitianSlice_decomp hTadj (Xvec a) (hX_T₀ a).1).2.1, by
        rw [trace_smul, trace_sub, (hX_T₀ a).2, htrH, sub_self, smul_zero]⟩⟩
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a p ↦ bH.repr ⟨_, (hdecomp a).1⟩ p
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a p ↦ bH.repr ⟨_, (hdecomp a).2⟩ p
  have hX_repr : ∀ a : Fin 3,
      Xvec a = ∑ p : Fin 3, ((A a p : ℂ) + Complex.I * (B a p : ℂ)) • (bH p).val := by
    intro a
    have hreal : ∀ (r : ℝ) (Y : Mat4), r • Y = (r : ℂ) • Y := fun _ _ ↦ rfl
    have hR :
        (2⁻¹ : ℂ) • (Xvec a + (Xvec a)ᴴ) = ∑ p : Fin 3, (A a p : ℂ) • (bH p).val := by
      have h := congrArg Subtype.val (bH.sum_repr ⟨_, (hdecomp a).1⟩).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hreal, A, of_apply] using h
    have hI : (-(2⁻¹ * Complex.I)) • (Xvec a - (Xvec a)ᴴ) =
        ∑ p : Fin 3, (B a p : ℂ) • (bH p).val := by
      have h := congrArg Subtype.val (bH.sum_repr ⟨_, (hdecomp a).2⟩).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hreal, B, of_apply] using h
    rw [(hermitianSlice_decomp hTadj (Xvec a) (hX_T₀ a).1).2.2, hR, hI, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul, add_smul]
  obtain ⟨α, β, hab, hdet0⟩ := exists_real_det_pencil_zero_of_three A B
  have hdetT : (α • A + β • B)ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨u₀, hu₀ne, hu₀ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hu₀_pos : 0 < u₀ 0 ^ 2 + u₀ 1 ^ 2 + u₀ 2 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 := sq_nonneg (u₀ 0); have h1 := sq_nonneg (u₀ 1); have h2 := sq_nonneg (u₀ 2)
    exact hu₀ne (funext fun k ↦ by
      fin_cases k
      · change u₀ 0 = 0; exact sq_eq_zero_iff.mp (by linarith)
      · change u₀ 1 = 0; exact sq_eq_zero_iff.mp (by linarith)
      · change u₀ 2 = 0; exact sq_eq_zero_iff.mp (by linarith))
  let nu : ℝ := Real.sqrt (u₀ 0 ^ 2 + u₀ 1 ^ 2 + u₀ 2 ^ 2)
  have hnu : 0 < nu := Real.sqrt_pos.mpr hu₀_pos
  let u : Fin 3 → ℝ := fun k ↦ u₀ k / nu
  have hu_norm : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have hsq : nu ^ 2 = u₀ 0 ^ 2 + u₀ 1 ^ 2 + u₀ 2 ^ 2 := Real.sq_sqrt hu₀_pos.le
    simp only [u]; field_simp [hnu.ne']; linarith
  have hu_orth : ∀ p : Fin 3, ∑ a : Fin 3, u a * (α * A a p + β * B a p) = 0 := fun p ↦ by
    have hp := congrFun hu₀ker p
    simp only [mulVec, dotProduct, transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hp
    have h1 : ∑ a : Fin 3, u a * (α * A a p + β * B a p) =
        (∑ a : Fin 3, (α * A a p + β * B a p) * u₀ a) / nu := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ ↦ by simp only [u]; ring
    rw [h1, hp, zero_div]
  let ζ : ℂ := (β : ℂ) + Complex.I * (α : ℂ)
  have hζ : ζ ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
    simp only [ζ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre him
    rcases hab with h | h; exacts [h him, h hre]
  refine ⟨ζ, u, hζ, hu_norm, ?_⟩
  have hEq : ζ • ((u 0 : ℂ) • X₁ + (u 1 : ℂ) • X₂ + (u 2 : ℂ) • X₃) =
      ∑ p : Fin 3,
        ((∑ a : Fin 3, u a * (β * A a p - α * B a p) : ℝ) : ℂ) • (bH p).val := by
    have hsum : (u 0 : ℂ) • X₁ + (u 1 : ℂ) • X₂ + (u 2 : ℂ) • X₃ =
        ∑ a : Fin 3, (u a : ℂ) • Xvec a := by simp [Fin.sum_univ_three, Xvec, add_assoc]
    rw [hsum]; simp_rw [hX_repr, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [smul_smul]; rw [← Finset.sum_smul]; congr 1
    have him0 : ∑ a : Fin 3,
        (u a : ℂ) * ((α : ℂ) * (A a p : ℂ) + (β : ℂ) * (B a p : ℂ)) = 0 := by
      exact_mod_cast hu_orth p
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, ζ]
    have hterm : ∀ a : Fin 3,
        ((β : ℂ) + Complex.I * (α : ℂ)) *
          ((u a : ℂ) * ((A a p : ℂ) + Complex.I * (B a p : ℂ))) =
        (u a : ℂ) * ((β : ℂ) * (A a p : ℂ) - (α : ℂ) * (B a p : ℂ)) +
        Complex.I *
          ((u a : ℂ) * ((α : ℂ) * (A a p : ℂ) + (β : ℂ) * (B a p : ℂ))) := fun a ↦ by
      linear_combination (u a : ℂ) * (α : ℂ) * (B a p : ℂ) * Complex.I_sq
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, him0, mul_zero, add_zero]
  rw [hEq, conjTranspose_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (bH p).property.1.2]

/-- **Hermitian middle-block reduction in the scalar \((8, 4)\) branch.** Given a
constant-rank-\(4\) subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) containing linearly
independent \([I_4; 0], [0; I_4], [M; N], [L; M]\) with traceless linearly independent
\(L, M, N\) inside a Gram span \(T\) of dimension at most \(4\), there exists a left-unitary
transform \(K' = Q_8 K\) with the same Gram span \(T\) and constant rank \(4\) containing
linearly independent \([I_4; 0], [0; I_4], [M'; N'], [L'; M']\) with traceless linearly
independent \(L', M', N' \in T\) and **Hermitian** middle block \((M')^\dagger = M'\). -/
theorem exists_hermitian_middle_of_pauli_normalized {Ksub : Submodule ℂ Mat84} {L M N : Mat4}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 1 ∈ Ksub)
    (hA₂ : stackMat4 M N ∈ Ksub) (hA₃ : stackMat4 L M ∈ Ksub)
    (hli : LinearIndependent ℂ ![stackMat4 1 0, stackMat4 0 1, stackMat4 M N, stackMat4 L M])
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤ 4)
    (hLtr : L.trace = 0) (hMtr : M.trace = 0) (hNtr : N.trace = 0)
    (hli_LMN : LinearIndependent ℂ ![L, M, N]) :
    let T : Submodule ℂ Mat4 :=
      Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
    ∃ K' : Submodule ℂ Mat84, ∃ L' M' N' : Mat4,
      (∀ A ∈ K', A ≠ 0 → A.rank = 4) ∧
      Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B} = T ∧
      stackMat4 1 0 ∈ K' ∧ stackMat4 0 1 ∈ K' ∧
      stackMat4 M' N' ∈ K' ∧ stackMat4 L' M' ∈ K' ∧
      LinearIndependent ℂ ![stackMat4 1 0, stackMat4 0 1, stackMat4 M' N', stackMat4 L' M'] ∧
      L' ∈ T ∧ M' ∈ T ∧ N' ∈ T ∧
      L'.trace = 0 ∧ M'.trace = 0 ∧ N'.trace = 0 ∧
      LinearIndependent ℂ ![L', M', N'] ∧
      M'ᴴ = M' := by
  intro T
  have hgram : ∀ U₁ V₁ U₂ V₂ : Mat4, stackMat4 U₁ V₁ ∈ Ksub →
      stackMat4 U₂ V₂ ∈ Ksub → U₁ᴴ * U₂ + V₁ᴴ * V₂ ∈ T := by
    intro U₁ V₁ U₂ V₂ h1 h2
    exact Submodule.subset_span ⟨stackMat4 U₁ V₁, h1, stackMat4 U₂ V₂, h2,
      (stackMat4_conjTranspose_mul U₁ V₁ U₂ V₂).symm⟩
  have hI_T : (1 : Mat4) ∈ T := by simpa using hgram 1 0 1 0 hA₀ hA₀
  have hM_T : M ∈ T := by simpa using hgram 1 0 M N hA₀ hA₂
  have hN_T : N ∈ T := by simpa using hgram 0 1 M N hA₁ hA₂
  have hL_T : L ∈ T := by simpa using hgram 1 0 L M hA₀ hA₃
  have hTadj : ∀ X ∈ T, Xᴴ ∈ T := fun X hX ↦ by
    induction hX using Submodule.span_induction with
    | mem _ hx => obtain ⟨A, hA, B, hB, rfl⟩ := hx
                  exact Submodule.subset_span ⟨B, hB, A, hA, by simp [conjTranspose_mul]⟩
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [conjTranspose_add]; exact T.add_mem h1 h2
    | smul _ _ _ h1 => rw [conjTranspose_smul]; exact T.smul_mem _ h1
  obtain ⟨ζ, u, hζ, hu_norm, hM'_herm⟩ :=
    exists_hermitian_comb_of_pauli hT4 hI_T hL_T hM_T hN_T hTadj hLtr hMtr hNtr hli_LMN
  obtain ⟨a, b, c, d, hU11, hU22, hU12, hU11', hU22', hU12', hp1, hp2, hp3⟩ :=
    exists_su2_diag_pauli u hu_norm
  have hU21' : c * star a + d * star b = 0 := by
    simpa [star_add, star_mul, mul_comm] using congrArg star hU12'
  obtain ⟨Q8, hQ8hQ8, hQ8_mul_stack⟩ := exists_pauliBlockUnitary a b c d hU11 hU22 hU12
  let mulQ8 : Mat84 →ₗ[ℂ] Mat84 :=
    { toFun := fun X ↦ Q8 * X
      map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
      map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ }
  let K' : Submodule ℂ Mat84 := Ksub.map mulQ8
  have hK'_rank : ∀ X ∈ K', X ≠ 0 → X.rank = 4 := by
    rintro _ ⟨X, hXK, rfl⟩ hne
    have hXne : X ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hrk : (Q8 * X).rank = X.rank := le_antisymm (rank_mul_le_right Q8 X)
      (by conv_lhs =>
            rw [show X = Q8ᴴ * (Q8 * X) by rw [← Matrix.mul_assoc, hQ8hQ8, Matrix.one_mul]]
          exact rank_mul_le_right Q8ᴴ (Q8 * X))
    change (Q8 * X).rank = 4; rw [hrk]; exact hrank X hXK hXne
  have hK'_gram : Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B} = T := by
    congr 1; ext X; constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨A, hA, B, hB, by
        change (Q8 * A)ᴴ * (Q8 * B) = Aᴴ * B
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q8ᴴ Q8, hQ8hQ8, Matrix.one_mul]⟩
    · rintro ⟨A, hA, B, hB, rfl⟩
      exact ⟨Q8 * A, ⟨A, hA, rfl⟩, Q8 * B, ⟨B, hB, rfl⟩, by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q8ᴴ Q8, hQ8hQ8, Matrix.one_mul]⟩
  let X₁ : Mat4 := (2⁻¹ : ℂ) • (L - N); let X₂ : Mat4 := (2⁻¹ * Complex.I) • (L + N)
  let M' : Mat4 := ζ • ((u 0 : ℂ) • X₁ + (u 1 : ℂ) • X₂ + (u 2 : ℂ) • M)
  let N' : Mat4 :=
    ζ • ((-c * star a + d * star b) • M + (-c * star b) • L + (d * star a) • N)
  let L' : Mat4 :=
    ζ • ((a * star c - b * star d) • M + (a * star d) • L + (-b * star c) • N)
  have hM'_eq1 :
      M' = ζ • ((a * star a - b * star b) • M + (a * star b) • L - (b * star a) • N) := by
    ext i j
    simp only [M', X₁, X₂, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    rw [← hp1, ← hp2, ← hp3]
    linear_combination (ζ * (L i j + N i j) / 2) * (b * star a - a * star b) * Complex.I_sq
  have hM'_eq2 : M' =
      ζ • ((-c * star c + d * star d) • M + (-c * star d) • L + (d * star c) • N) := by
    have h1 : -c * star c + d * star d = a * star a - b * star b := by
      linear_combination hU22 - hU11
    have h2 : -c * star d = a * star b := by
      have hst12 : a * star b + c * star d = 0 := by
        simpa [star_add, star_mul, mul_comm] using congrArg star hU12
      linear_combination -hst12
    have h3 : d * star c = -(b * star a) := by linear_combination hU12
    rw [hM'_eq1, h1, h2, h3]; ext i j; simp [sub_eq_add_neg]
  have hq0 : Q8 * (star a • stackMat4 1 0 + (-star b) • stackMat4 0 1) = stackMat4 1 0 := by
    rw [stackMat4_smul_add, hQ8_mul_stack]; congr 1 <;> ext i j
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smul_zero,
        add_zero, zero_add]; linear_combination ((1 : Mat4) i j) * hU11'
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul, smul_zero, add_zero, zero_add]; linear_combination -((1 : Mat4) i j) * hU21'
  have hq1 : Q8 * ((-star c) • stackMat4 1 0 + star d • stackMat4 0 1) = stackMat4 0 1 := by
    rw [stackMat4_smul_add, hQ8_mul_stack]; congr 1 <;> ext i j
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul, smul_zero, add_zero, zero_add]; linear_combination -((1 : Mat4) i j) * hU12'
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_zero,
        add_zero, zero_add]; linear_combination ((1 : Mat4) i j) * hU22'
  have hq2 : Q8 * ((ζ * star a) • stackMat4 M N + (ζ * star b) • stackMat4 L M) =
      stackMat4 M' N' := by
    rw [stackMat4_smul_add, hQ8_mul_stack]; congr 1
    · rw [hM'_eq1]; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · ext i j
      simp only [N', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hq3 : Q8 * ((ζ * star c) • stackMat4 M N + (ζ * star d) • stackMat4 L M) =
      stackMat4 L' M' := by
    rw [stackMat4_smul_add, hQ8_mul_stack]; congr 1
    · ext i j; simp only [L', Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    · rw [hM'_eq2]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hA₀' : stackMat4 1 0 ∈ K' :=
    ⟨_, Ksub.add_mem (Ksub.smul_mem _ hA₀) (Ksub.smul_mem _ hA₁), hq0⟩
  have hA₁' : stackMat4 0 1 ∈ K' :=
    ⟨_, Ksub.add_mem (Ksub.smul_mem _ hA₀) (Ksub.smul_mem _ hA₁), hq1⟩
  have hA₂' : stackMat4 M' N' ∈ K' :=
    ⟨_, Ksub.add_mem (Ksub.smul_mem _ hA₂) (Ksub.smul_mem _ hA₃), hq2⟩
  have hA₃' : stackMat4 L' M' ∈ K' :=
    ⟨_, Ksub.add_mem (Ksub.smul_mem _ hA₂) (Ksub.smul_mem _ hA₃), hq3⟩
  have hli' : LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 1, stackMat4 M' N', stackMat4 L' M'] := by
    rw [Fintype.linearIndependent_iff]; intro coef hcoef j
    have h0 : coef 0 • stackMat4 1 0 + coef 1 • stackMat4 0 1 +
        coef 2 • stackMat4 M' N' + coef 3 • stackMat4 L' M' = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hcoef
    have hlinComb : (coef 0 * star a - coef 1 * star c) • stackMat4 1 0 +
        (-coef 0 * star b + coef 1 * star d) • stackMat4 0 1 +
        (coef 2 * (ζ * star a) + coef 3 * (ζ * star c)) • stackMat4 M N +
        (coef 2 * (ζ * star b) + coef 3 * (ζ * star d)) • stackMat4 L M =
        coef 0 • (star a • stackMat4 1 0 + (-star b) • stackMat4 0 1) +
        coef 1 • ((-star c) • stackMat4 1 0 + star d • stackMat4 0 1) +
        coef 2 • ((ζ * star a) • stackMat4 M N + (ζ * star b) • stackMat4 L M) +
        coef 3 • ((ζ * star c) • stackMat4 M N + (ζ * star d) • stackMat4 L M) := by
      ext r s; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hsum : Q8 * ((coef 0 * star a - coef 1 * star c) • stackMat4 1 0 +
        (-coef 0 * star b + coef 1 * star d) • stackMat4 0 1 +
        (coef 2 * (ζ * star a) + coef 3 * (ζ * star c)) • stackMat4 M N +
        (coef 2 * (ζ * star b) + coef 3 * (ζ * star d)) • stackMat4 L M) = 0 := by
      rw [hlinComb]; simp only [Matrix.mul_add, Matrix.mul_smul, hq0, hq1, hq2, hq3]; exact h0
    have hpre0 := congrArg (Q8ᴴ * ·) hsum
    rw [← Matrix.mul_assoc, hQ8hQ8, Matrix.one_mul, Matrix.mul_zero] at hpre0
    have hlin := Fintype.linearIndependent_iff.mp hli
      ![coef 0 * star a - coef 1 * star c, -coef 0 * star b + coef 1 * star d,
        coef 2 * (ζ * star a) + coef 3 * (ζ * star c),
        coef 2 * (ζ * star b) + coef 3 * (ζ * star d)]
      (by simpa [Fin.sum_univ_four, add_assoc] using hpre0)
    have hl0 : coef 0 * star a - coef 1 * star c = 0 := hlin 0
    have hl1 : -coef 0 * star b + coef 1 * star d = 0 := hlin 1
    have hl2 : coef 2 * (ζ * star a) + coef 3 * (ζ * star c) = 0 := hlin 2
    have hl3 : coef 2 * (ζ * star b) + coef 3 * (ζ * star d) = 0 := hlin 3
    have hc0 : coef 0 = 0 := by
      linear_combination a * hl0 - b * hl1 - coef 0 * hU11' + coef 1 * hU12'
    have hc1 : coef 1 = 0 := by
      linear_combination -c * hl0 + d * hl1 + coef 0 * hU21' - coef 1 * hU22'
    have hc2 : coef 2 = 0 := (mul_eq_zero.mp (by
      linear_combination a * hl2 + b * hl3 - coef 2 * ζ * hU11' - coef 3 * ζ * hU12' :
        coef 2 * ζ = 0)).resolve_right hζ
    have hc3 : coef 3 = 0 := (mul_eq_zero.mp (by
      linear_combination c * hl2 + d * hl3 - coef 2 * ζ * hU21' - coef 3 * ζ * hU22' :
        coef 3 * ζ = 0)).resolve_right hζ
    fin_cases j; exacts [hc0, hc1, hc2, hc3]
  have hL'T : L' ∈ T := T.smul_mem _
    (T.add_mem (T.add_mem (T.smul_mem _ hM_T) (T.smul_mem _ hL_T)) (T.smul_mem _ hN_T))
  have hM'T : M' ∈ T := T.smul_mem _ (T.add_mem (T.add_mem
    (T.smul_mem _ (T.smul_mem _ (T.sub_mem hL_T hN_T)))
    (T.smul_mem _ (T.smul_mem _ (T.add_mem hL_T hN_T)))) (T.smul_mem _ hM_T))
  have hN'T : N' ∈ T := T.smul_mem _
    (T.add_mem (T.add_mem (T.smul_mem _ hM_T) (T.smul_mem _ hL_T)) (T.smul_mem _ hN_T))
  have hL'tr : L'.trace = 0 := by simp [L', trace_smul, trace_add, hLtr, hMtr, hNtr]
  have hM'tr : M'.trace = 0 := by
    simp [M', X₁, X₂, trace_smul, trace_add, trace_sub, hLtr, hMtr, hNtr]
  have hN'tr : N'.trace = 0 := by simp [N', trace_smul, trace_add, hLtr, hMtr, hNtr]
  have hli_LMN' :=
    linearIndependent_pauliBlocks_of_scalar_li hK'_rank hA₀' hA₁' hA₂' hA₃' hli'
  exact ⟨K', L', M', N', hK'_rank, hK'_gram, hA₀', hA₁', hA₂', hA₃', hli',
    hL'T, hM'T, hN'T, hL'tr, hM'tr, hN'tr, hli_LMN', hM'_herm⟩

end Kraus

end
