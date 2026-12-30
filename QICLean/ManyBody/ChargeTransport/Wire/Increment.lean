/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.StripFlow
public import QICLean.ManyBody.Sites.Relabel
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Exact transport by spin permutations

The norm of the change in a weighted number observable is half
the total variation of the weights along permutation cycles.
There is no dependence on spectator spins.
-/

@[expose] public section

open Matrix Equiv
open scoped Matrix.Norms.L2Operator

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

/-- The local qubit number projection. -/
def occupation (x : V) : Op := diagonal (fun σ ↦ if σ x then 1 else 0)

theorem onSite : IsOnSiteCharge (occupation (V := V)) where
  mem x := diagonal_mem_supportedOperators fun σ τ h ↦ by rw [h x (by simp)]
  isHermitian x := isHermitian_diagonal_of_self_adjoint _ (funext fun σ ↦ by
    simp [Pi.star_apply, apply_ite])
  spectrum_subset x := by
    rw [occupation, spectrum_diagonal]
    rintro _ ⟨σ, rfl⟩
    exact ⟨if σ x then 1 else 0, by split <;> simp_all⟩

theorem norm_occupation (x : V) : ‖occupation x‖ = 1 := by
  rw [occupation, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ ↦ ?_) ?_
  · split <;> simp
  · simpa using norm_le_pi_norm (fun σ : Ω ↦ if σ x then (1 : ℂ) else 0) (fun _ ↦ true)

/-- A real chemical potential applied to the number projections. -/
noncomputable def field (f : V → ℝ) : Op := ∑ x, f x • occupation x

theorem field_indicator (D : Finset V) :
    field (fun x ↦ if x ∈ D then 1 else 0) = regionCharge occupation D := by
  simp [field, regionCharge, ite_smul]

theorem norm_field_of_sum_zero {f : V → ℝ} (hf : ∑ x, f x = 0) :
    ‖field f‖ = (∑ x, |f x|) / 2 := by
  let w (σ : Ω) : ℝ := ∑ x, if σ x then f x else 0
  have hw : field f = diagonal (fun σ ↦ (w σ : ℂ)) := by
    ext σ τ
    by_cases h : σ = τ
    · subst τ
      simp [w, field, occupation, Matrix.sum_apply, Complex.real_smul, apply_ite]
    · simp [field, occupation, Matrix.sum_apply, diagonal_apply_ne _ h]
  have hdouble (σ : Ω) : 2 * w σ = ∑ x, if σ x then f x else -f x := by
    conv_lhs => rw [← sub_zero (2 * w σ), ← hf]
    rw [show w σ = ∑ x, if σ x then f x else 0 from rfl,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by split <;> ring
  rw [hw, l2_opNorm_diagonal]
  have hn : 0 ≤ (∑ x, |f x|) / 2 := by positivity
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hn).mpr fun σ ↦ ?_) ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      mul_comm, ← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, hdouble]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    split <;> simp
  · let σ : Ω := fun x ↦ decide (0 ≤ f x)
    refine le_trans ?_ (norm_le_pi_norm (fun τ ↦ (w τ : ℂ)) σ)
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, hdouble]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rcases le_or_gt 0 (f x) with h | h
    · simp [σ, h, abs_of_nonneg h]
    · simp [σ, h.not_ge, abs_of_neg h]

theorem conjugate_occupation (π : Perm V) (x : V) :
    sitePermOp π * occupation x * (sitePermOp π)ᴴ = occupation (π x) := by
  rw [sitePermOp_mul_mul_conjTranspose, occupation, occupation]
  ext σ τ
  simp [reindex_apply, diagonal_apply, siteConfigurationEquiv_symm_apply]

theorem conjugate_field (π : Perm V) (f : V → ℝ) :
    (sitePermOp π)ᴴ * field f * sitePermOp π = field (f ∘ π) := by
  conv_lhs =>
    rhs
    rw [← conjTranspose_conjTranspose (sitePermOp π)]
  rw [conjTranspose_sitePermOp]
  simp only [field, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    conjugate_occupation]
  exact Fintype.sum_equiv π⁻¹ _ _ (fun x ↦ by simp)

/-- **Exact charge variation.** The maximizing configuration occupies
precisely the sites at which the potential increases. -/
theorem norm_permutation_transport (π : Perm V) (f : V → ℝ) :
    ‖(sitePermOp π)ᴴ * field f * sitePermOp π - field f‖ =
      (∑ x, |f (π x) - f x|) / 2 := by
  rw [conjugate_field, show field (f ∘ π) - field f = field (fun x ↦ f (π x) - f x)
    from by simp only [field, sub_smul, Finset.sum_sub_distrib, Function.comp_apply]]
  exact norm_field_of_sum_zero (by rw [Finset.sum_sub_distrib, Equiv.sum_comp π f, sub_self])

theorem commute_total (π : Perm V) :
    Commute (sitePermOp π) (regionCharge occupation Finset.univ) := by
  rw [← field_indicator]
  have h := conjugate_field π (fun _ ↦ 1)
  have h' := congrArg (fun B ↦ sitePermOp (α := Bool) π * B) h
  simp only [← mul_assoc, conjTranspose_sitePermOp, sitePermOp_mul, mul_inv_cancel,
    sitePermOp_one, one_mul, Function.comp_def] at h'
  simp only [Commute, SemiconjBy, Finset.mem_univ, ite_true]
  exact h'.symm

theorem norm_increment_swap {x y : V} {D : Finset V} (hx : x ∈ D) (hy : y ∉ D) :
    ‖chargeIncrement occupation D (sitePermOp (swap x y))‖ = 1 := by
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  rw [chargeIncrement, ← field_indicator, norm_permutation_transport,
    ← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset V)) (by
      intro z _ hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [swap_apply_of_ne_of_ne hz.1 hz.2])]
  norm_num [hxy, hx, hy]

end ManyBody.Wire
