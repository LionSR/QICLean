/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.ProjectiveTraceContraction
import QICLean.Channel.Positive.DepolarizingProjective
import QICLean.Channel.Positive.StateMinorization

/-!
# Projective diameter for nonuniform depolarization

Bounds from Reeb, Kastoryano and Wolf (arXiv:1102.5170, Appendix B).
For state action \(T(\rho)=S+t\rho\) with \(t\ge0\), the bound
\(S\succeq mI\), \(m>0\), gives \(\Delta(T)\le2\log(1+t/m)\).
Distinct coordinates with \(s_i=\operatorname{Re}(S_{ii})>0\) and
\(s_j=\operatorname{Re}(S_{jj})>0\) give the lower bound
\(\log[(1+t/s_i)(1+t/s_j)]\le\Delta(T)\). The bounds agree if \(s_i=s_j=m\).
If \(S\succeq0\), \(t>0\), the dimension is at least two, and one diagonal
entry of \(S\) is zero, then \(\Delta(T)=\infty\).
-/

@[expose] public section

open scoped ComplexOrder ENNReal MatrixOrder

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- A fixed term with scalar lower bound supplies a common order scale
for all outputs of an affine depolarizing map. -/
theorem affine_reference_output_comparison {S A B : Mat} (hA : A ∈ densityMatrices d)
    (hB : B ∈ densityMatrices d) {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    (hS : m • (1 : Mat) ≤ S) :
    (m / (m + t)) • (S + t • B) ≤ S + t • A := by
  let c : ℝ := m / (m + t)
  change c • (S + t • B) ≤ S + t • A
  have hmt : 0 < m + t := by linarith
  have hc : 0 ≤ c := div_nonneg hm.le hmt.le
  have hc₁ : c ≤ 1 := (div_le_one hmt).2 (by linarith)
  have he : c * t = (1 - c) * m := by
    dsimp [c]
    field_simp
    ring
  have hA₀ : (0 : Mat) ≤ t • A := by
    rw [← smul_zero t]
    exact smul_le_smul_of_nonneg_left (nonneg_iff_posSemidef.mpr hA.1) ht
  have hB₁ : t • B ≤ t • (1 : Mat) :=
    smul_le_smul_of_nonneg_left (densityMatrix_le_one hB) ht
  have hcB : c • (t • B) ≤ (c * t) • (1 : Mat) := by
    rw [← smul_smul]
    exact smul_le_smul_of_nonneg_left hB₁ hc
  have hS₁ : ((1 - c) * m) • (1 : Mat) ≤ (1 - c) • S := by
    rw [← smul_smul]
    exact smul_le_smul_of_nonneg_left hS (sub_nonneg.mpr hc₁)
  have hcomp : c • (t • B) ≤ (1 - c) • S := hcB.trans (he ▸ hS₁)
  calc
    c • (S + t • B) = c • S + c • (t • B) := smul_add _ _ _
    _ ≤ c • S + (1 - c) • S := add_le_add_right hcomp _
    _ = S := by rw [← add_smul, add_sub_cancel, one_smul]
    _ ≤ S + t • A := le_add_of_nonneg_right hA₀

private theorem one_add_div_eq_inv_fraction {x : ℝ} (t : ℝ) (hx : x ≠ 0) :
    1 + t / x = (x / (x + t))⁻¹ := by
  rw [inv_div, add_div, div_self hx]

/-- The projective upper bound of Appendix B, Equation (B3), with the
lower spectral scale already absorbed into the fixed term. -/
theorem positiveMapProjectiveDiameter_le_of_affine_reference_outputs [NeZero d]
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (htr : IsTracePreservingMap T) {S : Mat} {m t : ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) (hS : m • (1 : Mat) ≤ S)
    (hshape : ∀ X ∈ densityMatrices d, T X = S + t • X) :
    positiveMapProjectiveDiameter T hT ≤ ENNReal.ofReal (2 * Real.log (1 + t / m)) := by
  let c : ℝ := m / (m + t)
  have hmt : 0 < m + t := by linarith
  have hc := div_pos hm hmt
  have hup := positiveMapProjectiveDiameter_le_of_uniform_output_order hT htr hc
    (fun A hA B hB => by
      apply Matrix.le_iff.mp
      rw [hshape A hA, hshape B hB]
      exact affine_reference_output_comparison hA hB hm ht hS)
  have he : 1 + t / m = c⁻¹ := one_add_div_eq_inv_fraction t hm.ne'
  have hlog : -Real.log (c * c) = 2 * Real.log (1 + t / m) := by
    rw [he, Real.log_inv, Real.log_mul hc.ne' hc.ne']
    ring
  exact hlog ▸ hup

/-- The two-coordinate lower bound in Appendix B, Equation (B2). The
statement works for arbitrary coordinates; the source's eigenvalue form
uses an eigenbasis for the fixed term. -/
theorem positiveMapProjectiveDiameter_ge_of_affine_reference_diagonals [NeZero d]
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (htr : IsTracePreservingMap T) {S : Mat} {t : ℝ} (ht : 0 ≤ t)
    (hshape : ∀ X ∈ densityMatrices d, T X = S + t • X)
    {i j : Fin d} (hij : i ≠ j) (hi : 0 < (S i i).re) (hj : 0 < (S j j).re) :
    ENNReal.ofReal (Real.log ((1 + t / (S i i).re) * (1 + t / (S j j).re))) ≤
      positiveMapProjectiveDiameter T hT := by
  by_cases hfin : positiveMapProjectiveDiameter T hT = ⊤
  · rw [hfin]
    exact le_top
  let a := (S i i).re
  let b := (S j j).re
  let c := a / (a + t)
  let e := b / (b + t)
  have ha : 0 < a + t := by dsimp [a]; linarith
  have hb : 0 < b + t := by dsimp [b]; linarith
  have hc : 0 < c := div_pos hi ha
  have he : 0 < e := div_pos hj hb
  have hci : c * (a + t) = a := div_mul_cancel₀ _ ha.ne'
  have hej : e * (b + t) = b := div_mul_cancel₀ _ hb.ne'
  have hd (k l : Fin d) :
      (T (Matrix.single k k 1 : Mat) l l).re = (S l l).re + if k = l then t else 0 := by
    rw [hshape _ (single_mem_densityMatrices k), affine_reference_coordinate_diag]
  have h := one_le_exp_diameter_mul_of_output_diagonals hT htr hfin
    (single_mem_densityMatrices j) (single_mem_densityMatrices i)
    (i := i) (j := j) hc.le
    (by rw [hd i i, ite_eq_left rfl]; exact ha)
    (by rw [hd j j, ite_eq_left rfl]; exact hb)
    (by rw [hd j i, hd i i, ite_eq_right hij.symm, ite_eq_left rfl, add_zero]; exact hci.ge)
    (by rw [hd i j, hd j j, ite_eq_right hij, ite_eq_left rfl, add_zero]; exact hej.ge)
  have hscale : 0 < c * e := mul_pos hc he
  have hprod : (1 + t / a) * (1 + t / b) = (c * e)⁻¹ := by
    rw [mul_inv]
    congr 1
    · exact one_add_div_eq_inv_fraction t hi.ne'
    · exact one_add_div_eq_inv_fraction t hj.ne'
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  change Real.log ((1 + t / a) * (1 + t / b)) ≤ _
  rw [hprod, ← Real.exp_le_exp, Real.exp_log (inv_pos.mpr hscale)]
  exact (inv_le_iff_one_le_mul₀' hscale).2 (by simpa only [mul_comm] using h)

/-- A zero diagonal of the positive fixed term obstructs finite diameter
when the undepolarized term has positive weight. -/
theorem positiveMapProjectiveDiameter_eq_top_of_affine_reference_zero_diag (hd : 2 ≤ d)
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (htr : IsTracePreservingMap T) {S : Mat} (hS : S.PosSemidef) {t : ℝ} (ht : 0 < t)
    (hshape : ∀ X ∈ densityMatrices d, T X = S + t • X)
    {i : Fin d} (hi : (S i i).re = 0) : positiveMapProjectiveDiameter T hT = ⊤ := by
  let : NeZero d := ⟨by omega⟩
  let j : Fin d := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro he
    have hv := congrArg Fin.val he
    by_cases hz : i.val = 0
    · simp [j, hz] at hv
    · simp [j, hz] at hv
  have hdg (k l : Fin d) :
      (T (Matrix.single k k 1 : Mat) l l).re = (S l l).re + if k = l then t else 0 := by
    rw [hshape _ (single_mem_densityMatrices k), affine_reference_coordinate_diag]
  have hj : 0 ≤ (S j j).re := (Complex.nonneg_iff.mp (hS.diag_nonneg (i := j))).1
  by_contra hfin
  have h := one_le_exp_diameter_mul_of_output_diagonals hT htr hfin
    (single_mem_densityMatrices j) (single_mem_densityMatrices i)
    (i := i) (j := j) (c₁ := 0) (c₂ := 1) le_rfl
    (by rw [hdg i i, ite_eq_left rfl, hi, zero_add]; exact ht)
    (by rw [hdg j j, ite_eq_left rfl]; exact add_pos_of_nonneg_of_pos hj ht)
    (by rw [hdg j i, ite_eq_right hij.symm, hi, zero_add, zero_mul])
    (by rw [hdg i j, hdg j j, ite_eq_right hij, ite_eq_left rfl, add_zero, one_mul]
        exact le_add_of_nonneg_right ht.le)
  norm_num at h

/-- The bounds coincide when a positive scalar floor is attained at two
distinct coordinates, even if the remaining diagonal entries are larger. -/
theorem positiveMapProjectiveDiameter_eq_of_affine_reference_repeated_floor [NeZero d]
    {T : Mat →ₗ[ℂ] Mat} (hT : IsPositiveMap T)
    (htr : IsTracePreservingMap T) {S : Mat} {m t : ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) (hS : m • (1 : Mat) ≤ S)
    (hshape : ∀ X ∈ densityMatrices d, T X = S + t • X)
    {i j : Fin d} (hij : i ≠ j) (hi : (S i i).re = m) (hj : (S j j).re = m) :
    positiveMapProjectiveDiameter T hT = ENNReal.ofReal (2 * Real.log (1 + t / m)) := by
  refine le_antisymm (positiveMapProjectiveDiameter_le_of_affine_reference_outputs
    hT htr hm ht hS hshape) ?_
  have h := positiveMapProjectiveDiameter_ge_of_affine_reference_diagonals
    hT htr ht hshape hij (hi ▸ hm) (hj ▸ hm)
  rw [hi, hj, ← pow_two, Real.log_pow] at h
  exact_mod_cast h

end Matrix
