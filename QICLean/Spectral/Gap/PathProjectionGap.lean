/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.EigenvalueGap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import QICLean.Analysis.Projection.Geometry

/-!
# Dirichlet comparison for a path of projections

For a sum of projections along an open chain, suppose distant terms commute and the
negative cross term of neighboring projections costs at most `a` times the product of the
norms. Then every nonzero eigenvalue is at least `1 - 2 a cos (π/(m+1))`.

Choose the largest projected amplitude relative to the positive Dirichlet sine. At that
site the eigenvalue equation has just two potentially negative cross terms. Bounding them
by the sine recurrence gives the result without diagonalizing the Hamiltonian.
-/

@[expose] public section

open Real LinearMap
open scoped InnerProductSpace ComplexOrder

namespace ProjectionGeometry

variable {m : ℕ}

/-- The Dirichlet sine recurrence on a path of length `m`. -/
theorem pathSine_step (m k : ℕ) :
    let t := π / (m + 1)
    sin (k * t) + sin ((k + 2 : ℝ) * t) =
      2 * cos t * sin ((k + 1 : ℝ) * t) := by
  intro t
  rw [add_comm, sin_add_sin, show ((k + 2 : ℝ) * t + k * t) / 2 = (k + 1 : ℝ) * t by ring,
    show ((k + 2 : ℝ) * t - k * t) / 2 = t by ring]
  ring

theorem pathSine_pos (j : Fin m) : 0 < sin ((j.val + 1 : ℝ) * (π / (m + 1))) := by
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have hj : (j.val : ℝ) < m := by exact_mod_cast j.isLt
  linarith only [mul_lt_mul_of_pos_right hj pi_pos]

private theorem indicator_sum_le (m r : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (∑ j : Fin m, if j.val = r then w else 0) ≤ w := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j = r then w else 0), Finset.sum_ite_eq']
  split <;> simp_all

private theorem path_row_bound {a : ℝ} (ha : 0 ≤ a) (F G : Fin m → ℝ)
    (hF : ∀ j, 0 ≤ F j) (k : Fin m)
    (hmax : ∀ j, F j / sin ((j.val + 1 : ℝ) * (π / (m + 1))) ≤
      F k / sin ((k.val + 1 : ℝ) * (π / (m + 1))))
    (hdiag : G k = F k ^ 2)
    (hnear : ∀ j, j.val + 1 = k.val ∨ k.val + 1 = j.val → -(a * F k * F j) ≤ G j)
    (hfar : ∀ j, j.val + 2 ≤ k.val ∨ k.val + 2 ≤ j.val → 0 ≤ G j) :
    (1 - 2 * a * cos (π / (m + 1))) * F k ^ 2 ≤ ∑ j, G j := by
  let t := π / (m + 1)
  let D := F k / sin ((k.val + 1 : ℝ) * t)
  have hD : 0 ≤ D := div_nonneg (hF k) (pathSine_pos k).le
  have hratio (j : Fin m) : F j ≤ D * sin ((j.val + 1 : ℝ) * t) :=
    (div_le_iff₀ (pathSine_pos j)).mp (hmax j)
  let L := a * F k * (D * sin (k.val * t))
  let R := a * F k * (D * sin ((k.val + 2 : ℝ) * t))
  have ht : 0 ≤ t := by unfold t; positivity
  have upper : (k.val + 2 : ℝ) * t ≤ π := by
    unfold t
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hk : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    linarith only [mul_le_mul_of_nonneg_right hk pi_pos.le]
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg ha (hF _)) (mul_nonneg hD
    (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith only [upper, ht])))
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg ha (hF _)) (mul_nonneg hD
    (sin_nonneg_of_nonneg_of_le_pi (by positivity) upper))
  have hrow (j : Fin m) :
      (if j = k then F k ^ 2 else 0) - (if j.val = k.val - 1 then L else 0) -
        (if j.val = k.val + 1 then R else 0) ≤ G j := by
    have hL' : 0 ≤ if j.val = k.val - 1 then L else 0 := by split; exacts [hL, le_rfl]
    have hR' : 0 ≤ if j.val = k.val + 1 then R else 0 := by split; exacts [hR, le_rfl]
    by_cases heq : j = k
    · rw [ite_eq_left heq, show G j = _ from (congrArg G heq).trans hdiag]
      linarith only [hL', hR']
    rw [ite_eq_right heq]
    have he := mul_le_mul_of_nonneg_left (hratio j) (mul_nonneg ha (hF k))
    by_cases hl : j.val + 1 = k.val
    · rw [ite_eq_left (by omega : j.val = k.val - 1), ite_eq_right (by omega : j.val ≠ k.val + 1)]
      rw [← Nat.cast_add_one, hl] at he
      linarith only [he, hnear j (.inl hl)]
    by_cases hr : k.val + 1 = j.val
    · rw [ite_eq_right (by omega : j.val ≠ k.val - 1), ite_eq_left hr.symm]
      rw [← hr, Nat.cast_add, Nat.cast_one, add_assoc (k.val : ℝ) 1 1, one_add_one_eq_two] at he
      linarith only [he, hnear j (.inr hr)]
    linarith only [hL', hR', hfar j (by omega)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hrow j)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left
    (Finset.mem_univ k)] at hsum
  have hLR : L + R = 2 * a * cos t * F k ^ 2 := by
    have hd : D * sin ((k.val + 1 : ℝ) * t) = F k :=
      div_mul_cancel₀ _ (pathSine_pos k).ne'
    unfold L R
    rw [← mul_add, ← mul_add, pathSine_step m k]
    change a * F k * (D * (2 * cos t * sin ((k.val + 1 : ℝ) * t))) = _
    linarith only [congrArg (fun x ↦ 2 * a * cos t * F k * x) hd]
  linarith only [hsum, hLR, indicator_sum_le m (k.val - 1) hL, indicator_sum_le m (k.val + 1) hR]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Path comparison for local projections.** Only the negative part of the mixed
inner products needs a bound. The factor `cos (π/(m+1))` comes from the two open ends. -/
theorem path_gap_of_projected_overlap (P : Fin m → E →ₗ[ℂ] E)
    (hp : ∀ i, (P i).IsSymmetricProjection) {a : ℝ} (ha : 0 ≤ a)
    (hnear : ∀ i j : Fin m, i.val + 1 = j.val → ∀ v,
      -(a * ‖P i v‖ * ‖P j v‖) ≤ (⟪P i v, P j v⟫_ℂ).re)
    (hfar : ∀ i j : Fin m, i.val + 2 ≤ j.val → Commute (P i) (P j)) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, P i) μ →
      μ = 0 ∨ ((1 - 2 * a * cos (π / (m + 1)) : ℝ) : ℂ) ≤ μ := by
  have hpos : (∑ i, P i).IsPositive := isPositive_sum _ fun i _ ↦ (hp i).isPositive
  intro μ hμ
  rcases eq_or_ne μ 0 with he | he
  · exact Or.inl he
  right
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨r, hr⟩ : ∃ r, P r v ≠ 0 := by
    by_contra! h
    have ht := hv.apply_eq_smul
    simp only [LinearMap.sum_apply, h, Finset.sum_const_zero] at ht
    exact (smul_ne_zero he hv.2) ht.symm
  let F (i : Fin m) := ‖P i v‖
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image
    (fun i : Fin m ↦ F i / sin ((i.val + 1 : ℝ) * (π / (m + 1)))) ⟨r, Finset.mem_univ _⟩
  have hFk : 0 < F k := by
    have hf := (div_pos (norm_pos_iff.mpr hr) (pathSine_pos r)).trans_le (hk r (Finset.mem_univ r))
    exact (div_pos_iff_of_pos_right (pathSine_pos k)).mp hf
  let G (j : Fin m) := (⟪P k v, P j v⟫_ℂ).re
  have hs : ∑ j, G j = μ.re * F k ^ 2 := by
    have hpk : ⟪P k v, v⟫_ℂ = ⟪P k v, P k v⟫_ℂ := by
      rw [← (hp k).isSymmetric (P k v),
        show P k (P k v) = P k v from LinearMap.congr_fun (hp k).isIdempotentElem v]
    unfold G F
    rw [← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, hv.apply_eq_smul,
      inner_smul_right, hpk, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hdiag : G k = F k ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hrow : (1 - 2 * a * cos (π / (m + 1))) * F k ^ 2 ≤ ∑ j, G j := by
    refine path_row_bound ha F G (fun _ ↦ norm_nonneg _) k (fun i ↦ hk i (Finset.mem_univ _))
      hdiag ?_ ?_
    · intro j hj
      rcases hj with hj | hj
      · have hh := hnear j k hj v
        rw [mul_right_comm, ← RCLike.re_to_complex, inner_re_symm] at hh
        exact hh
      · exact hnear k j hj v
    · intro j hj
      apply (hp k).re_inner_apply_apply_nonneg_of_commute (hp j)
      rcases hj with hj | hj
      · exact LinearMap.congr_fun (hfar j k hj).symm.eq
      · exact LinearMap.congr_fun (hfar k j hj).eq
  rw [Complex.le_def]
  exact ⟨le_of_mul_le_mul_right (hrow.trans_eq hs) (pow_pos hFk 2),
    (Complex.conj_eq_iff_im.mp (hpos.isSymmetric.conj_eigenvalue_eq_self hμ)).symm⟩

end ProjectionGeometry
