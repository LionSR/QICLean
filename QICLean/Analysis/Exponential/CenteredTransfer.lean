/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.TransportFluctuations
public import QICLean.Analysis.Exponential.TransportPhase
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Exponential.UnitaryEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer with a centered observable

For the first-order variation of a matrix coefficient we need
only the norms of the matrix on the two reference vectors.
The operator norm multiplies the product of the vector errors.
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

open SpectralFilter (hermitianUnitaryPath_mem_unitary hermitianUnitaryPath_neg_mul
  hermitianUnitaryPath_mul_neg)

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "T" => toEuclideanCLM (n := n) (𝕜 := ℂ)
local notation "e" => hermitianUnitaryPath

variable {Ω : EuclideanSpace ℂ n}

private theorem apply_mul (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    T (A * B) x = T A (T B x) := by rw [map_mul, mul_apply_eq_comp]

private theorem commute_path {A B : Matrix n n ℂ} (h : Commute A B) (s t : ℝ) :
    Commute (e A s) (e B t) :=
  (((h.smul_left Complex.I).smul_left s).smul_right Complex.I |>.smul_right t).exp

/-- The vector `e^{-itA} Ω` when `Ω` is an approximate eigenvector of `A + Q_m + B`. -/
private theorem norm_path_sub_le {A Qm B : Matrix n n ℂ} (hm : Qm.IsHermitian)
    (hB : B.IsHermitian) (hAm : Commute A Qm) (hAB : Commute A B)
    (hmB : Commute Qm B) {c : ℂ} {t a : ℝ} (h : ‖T (e (A + Qm + B) (-t)) Ω - c • Ω‖ ≤ a) :
    ‖T (e A (-t)) Ω - c • T (e Qm t) (T (e B t) Ω)‖ ≤ a := by
  have h1 : e A (-t) = e Qm t * e B t * e (A + Qm + B) (-t) := by
    rw [add_assoc, hermitianUnitaryPath_add_of_commute _ _ (hAm.add_right hAB),
      (commute_path (hAm.add_right hAB) _ _).eq, ← hermitianUnitaryPath_add_of_commute _ _ hmB,
      ← mul_assoc, hermitianUnitaryPath_mul_neg, one_mul]
  have h2 : T (e A (-t)) Ω - c • T (e Qm t) (T (e B t) Ω) =
      T (e Qm t * e B t) (T (e (A + Qm + B) (-t)) Ω - c • Ω) := by
    rw [h1, apply_mul (_ * _), map_sub, map_smul, ← apply_mul (e Qm t) (e B t) Ω]
  rwa [h2, norm_apply_of_mem_unitaryGroup (mul_mem (hermitianUnitaryPath_mem_unitary hm t)
    (hermitianUnitaryPath_mem_unitary hB t))]

private theorem coefficient_error {D : Matrix n n ℂ} (hD : D.IsHermitian)
    {x x₀ y y₀ : EuclideanSpace ℂ n} {a b : ℝ}
    (h : ‖x - x₀‖ ≤ a) (h' : ‖y - y₀‖ ≤ b)
    (hx : ‖x‖ ≤ 1) (hy : ‖y₀‖ ≤ 1)
    (hv : ‖T D x₀‖ = ‖T D Ω‖) (hw : ‖T D y₀‖ = ‖T D Ω‖) :
    ‖⟪y, T D x⟫_ℂ - ⟪y₀, T D x₀⟫_ℂ‖ ≤
      min (‖D‖ * (a + b)) (‖T D Ω‖ * (a + b) + ‖D‖ * a * b) := by
  have ha := (norm_nonneg _).trans h
  have hb := (norm_nonneg _).trans h'
  have he : ⟪y, T D x⟫_ℂ - ⟪y₀, T D x₀⟫_ℂ = ⟪T D y₀, x - x₀⟫_ℂ + ⟪y - y₀, T D x⟫_ℂ := by
    rw [inner_toEuclideanCLM_left, hD.eq, map_sub, inner_sub_right, inner_sub_left]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_)
  have h1 := (norm_toEuclideanCLM_apply_le D x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  have h2 := (norm_toEuclideanCLM_apply_le D y₀).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  have h3 : ‖T D x‖ ≤ ‖T D Ω‖ + ‖D‖ * a := by
    rw [← hv]
    refine (norm_le_norm_add_norm_sub (T D x₀) _).trans ?_
    rw [norm_sub_rev (T D x₀), ← map_sub]
    exact add_le_add le_rfl ((norm_toEuclideanCLM_apply_le _ _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
  refine le_min ?_ ?_
  · rw [mul_add, mul_comm ‖D‖ b]
    exact add_le_add (mul_le_mul h2 h (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul h' h1 (norm_nonneg _) hb)
  rw [hw]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    (mul_le_mul h' h3 (norm_nonneg _) hb)) (le_of_eq (by ring))

/-- A transfer estimate with the fluctuation scale in the linear term.
Apply it to `D - ω(D)` to replace the norm on `Ω` by the standard
deviation, while keeping the original operator estimate as an option. -/
theorem norm_transfer_le_of_commute (hΩ : ‖Ω‖ = 1) {A Qm B A' B' D : Matrix n n ℂ}
    (hA : A.IsHermitian) (hm : Qm.IsHermitian) (hB : B.IsHermitian) (hA' : A'.IsHermitian)
    (hB' : B'.IsHermitian) (hAm : Commute A Qm) (hAB : Commute A B) (hmB : Commute Qm B)
    (hAm' : Commute A' Qm) (hAB' : Commute A' B') (hmB' : Commute Qm B') (hD : Commute D Qm)
    (hDB : Commute D B) (hDB' : Commute D B') (hDH : D.IsHermitian)
    {c : ℂ} (hc : ‖c‖ = 1) {t a a' : ℝ} (h : ‖T (e (A + Qm + B) (-t)) Ω - c • Ω‖ ≤ a)
    (h' : ‖T (e (A' + Qm + B') (-t)) Ω - c • Ω‖ ≤ a') :
    ‖⟪Ω, T (e A' t * D * e A (-t)) Ω⟫_ℂ - ⟪Ω, T (e B' (-t) * D * e B t) Ω⟫_ℂ‖ ≤
      min (‖D‖ * (a + a')) (‖T D Ω‖ * (a + a') + ‖D‖ * a * a') := by
  have hu {W : Matrix n n ℂ} (hW : W.IsHermitian) (s : ℝ) (x : EuclideanSpace ℂ n) :
      ‖T (e W s) x‖ = ‖x‖ :=
    norm_apply_of_mem_unitaryGroup (hermitianUnitaryPath_mem_unitary hW s) x
  have hv {W : Matrix n n ℂ} (hW : W.IsHermitian) (hDW : Commute D W) :
      ‖T D (c • T (e Qm t) (T (e W t) Ω))‖ = ‖T D Ω‖ := by
    have comm {H : Matrix n n ℂ} (hH : Commute D H) :
        Commute D (e H t) := ((hH.smul_right Complex.I).smul_right t).exp_right
    rw [map_smul, norm_smul, hc, one_mul, ← apply_mul, (comm hD).eq, apply_mul,
      hu hm, ← apply_mul, (comm hDW).eq, apply_mul, hu hW]
  have h1 := coefficient_error hDH (norm_path_sub_le hm hB hAm hAB hmB h)
    (norm_path_sub_le hm hB' hAm' hAB' hmB' h') (hu hA _ Ω |>.trans hΩ).le
    (by rw [norm_smul, hu hm, hu hB', hΩ, hc, mul_one]) (hv hB hDB) (hv hB' hDB')
  refine (congrArg norm ?_).trans_le h1
  congr 1
  · rw [apply_mul, apply_mul, inner_toEuclideanCLM_left,
      SpectralFilter.hermitianUnitaryPath_conjTranspose hA', neg_neg]
  · have hcc : (starRingEnd ℂ) c * c = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]; simp
    have hDm : e Qm (-t) * D * e Qm t = D := by
      have : Commute D (e Qm t) := ((hD.smul_right Complex.I).smul_right t).exp_right
      rw [mul_assoc, this.eq, ← mul_assoc, hermitianUnitaryPath_neg_mul, one_mul]
    rw [inner_smul_left, map_smul, inner_smul_right, ← mul_assoc, hcc, one_mul,
      inner_toEuclideanCLM_left, SpectralFilter.hermitianUnitaryPath_conjTranspose hm,
      inner_toEuclideanCLM_left,
      SpectralFilter.hermitianUnitaryPath_conjTranspose hB', ← apply_mul D, ← apply_mul (e Qm (-t)),
      ← mul_assoc, hDm, ← apply_mul, ← apply_mul]

end Matrix
