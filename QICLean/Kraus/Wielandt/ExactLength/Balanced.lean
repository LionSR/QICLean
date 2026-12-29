/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.ProjectivePowers
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Trace powers of letters with bounded condition numbers

An invertible operator whose powers have bounded condition numbers has all
eigenvalues on one circle. In dimension `n`, the ratio `tr(A^j)^n / det(A)^j`
then has modulus at most `n^n`. This bound is independent of the operator
and of the bound on its condition numbers.
-/

@[expose] public section

namespace Wielandt

open Module LinearMap Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {S : Submodule ℂ (End ℂ V)} {A : (End ℂ V)ˣ} {N k : ℕ} {x : V}

private theorem eigenvalue_norm_le_of_cond {μ ν : ℂ} {p : ℕ}
    (hμ : (A.val ^ p).HasEigenvalue μ) (hν : (A.val ^ p).HasEigenvalue ν)
    {M : ℝ} (hM : ∀ t : ℕ, ‖toContinuousLinearMap (A.val ^ t)‖ *
      ‖toContinuousLinearMap ((A⁻¹).val ^ t)‖ ≤ M) : ‖μ‖ ≤ ‖ν‖ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨w, hw⟩ := hν.exists_hasEigenvector
  have hpos : 0 < ‖ν‖ := norm_pos_iff.mpr fun he ↦ hw.2
    ((map_eq_zero_iff _ ((End.isUnit_iff _).mp (A.isUnit.pow p)).1).mp
      (by rw [hw.apply_eq_smul, he, zero_smul]))
  by_contra! hlt
  obtain ⟨i, hi⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div hpos).mpr hlt) |>.eventually (eventually_gt_atTop M)).exists
  let X := toContinuousLinearMap (A.val ^ (p * i))
  let Y := toContinuousLinearMap ((A⁻¹).val ^ (p * i))
  have hx : ‖μ‖ ^ i ≤ ‖X‖ := by
    apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv.2)).mp
    have he := X.le_opNorm v
    rw [show X v = μ ^ i • v by change (A.val ^ (p * i)) v = _; rw [pow_mul, hv.pow_apply],
      norm_smul, norm_pow] at he
    exact he
  have hy : 1 ≤ ‖Y‖ * ‖ν‖ ^ i := by
    apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hw.2)).mp
    have he := Y.le_opNorm (ν ^ i • w)
    have hid : Y (ν ^ i • w) = w := by
      rw [← hw.pow_apply, ← pow_mul]
      change ((A⁻¹).val ^ (p * i)) ((A.val ^ (p * i)) w) = w
      rw [← mul_apply_eq_comp, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        inv_pow, Units.inv_mul, one_apply_eq_self]
    rw [hid, norm_smul, norm_pow, ← mul_assoc] at he
    rwa [one_mul]
  apply (not_lt_of_ge (hM (p * i))) (hi.trans_le ?_)
  rw [div_pow, div_le_iff₀ (pow_pos hpos _), mul_assoc]
  exact hx.trans (le_mul_of_one_le_right (norm_nonneg _) hy)

/-- A missing output at the target length forces the normalized traces of all
positive powers to obey a uniform bound on the invertible letters. -/
theorem trace_pow_bound_of_missing (hA : A.val ∈ S)
    (hN : 0 < N) (hfull : S ^ N = ⊤) (hx : x ≠ 0)
    (hk : finrank ℂ V ^ 2 - finrank ℂ V + 1 ≤ k)
    (hbad : ¬ ∀ y : V, ∃ T ∈ S ^ k, T x = y) (p : ℕ) :
    ‖trace ℂ V (A.val ^ p)‖ ^ finrank ℂ V ≤
      (finrank ℂ V : ℝ) ^ finrank ℂ V * ‖LinearMap.det A.val‖ ^ p := by
  let : Nontrivial V := ⟨x, 0, hx⟩
  obtain ⟨M, hM⟩ := exists_cond_bound_of_missing hA hN hfull hx hk hbad
  let B := A.val ^ p
  obtain ⟨ν, hν⟩ := End.exists_eigenvalue B
  have hs := IsAlgClosed.splits B.charpoly
  have hr : B.charpoly.roots.map (fun z ↦ ‖z‖) =
      Multiset.replicate (finrank ℂ V) ‖ν‖ := by
    rw [← B.charpoly_natDegree, hs.natDegree_eq_card_roots, ← Multiset.map_const]
    refine Multiset.map_congr rfl fun μ hμ ↦ ?_
    have he := (End.hasEigenvalue_iff_isRoot_charpoly B μ).mpr
      ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hμ)
    exact le_antisymm (eigenvalue_norm_le_of_cond he hν hM)
      (eigenvalue_norm_le_of_cond hν he hM)
  have ht : ‖trace ℂ V B‖ ≤ (finrank ℂ V : ℝ) * ‖ν‖ := by
    rw [End.trace_eq_sum_roots_charpoly_of_splits hs]
    refine (norm_multiset_sum_le _).trans ?_
    rw [hr, Multiset.sum_replicate, nsmul_eq_mul]
  have hd : ‖LinearMap.det A.val‖ ^ p = ‖ν‖ ^ finrank ℂ V := by
    rw [← norm_pow, ← map_pow, End.det_eq_prod_roots_charpoly_of_splits hs]
    change (normHom : ℂ →*₀ ℝ) B.charpoly.roots.prod = _
    rw [map_multiset_prod]
    change (B.charpoly.roots.map (fun z ↦ ‖z‖)).prod = _
    rw [hr, Multiset.prod_replicate]
  rw [hd, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ht _

end Wielandt
