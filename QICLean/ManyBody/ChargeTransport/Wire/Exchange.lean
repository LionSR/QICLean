/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Wire.Increment
public import QICLean.ManyBody.Sites.LeastSupport
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import QICLean.Analysis.Exponential.Quadratic
import QICLean.ManyBody.ChargeTransport.Fluctuations

/-!
# A positive exchange Hamiltonian with spectator rotations

The antisymmetric projection generates a swap. Adding integer turns
on other spins preserves the endpoint. The positive terms act on
all of their stated sites.
-/

@[expose] public section

open Matrix Equiv NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder Real

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

variable {x y : V} {D T : Finset V}

/-- Antisymmetric projection on the exchanging pair. -/
noncomputable def singlet (x y : V) : Op :=
  (2 : ℝ)⁻¹ • (1 - sitePermOp (swap x y))

theorem singlet_sq (x y : V) : singlet x y * singlet x y = singlet x y := by
  let S : Op := sitePermOp (swap x y)
  have h : S * S = 1 := by rw [show S = sitePermOp (swap x y) from rfl,
    sitePermOp_mul, swap_mul_self, sitePermOp_one]
  have hsq : (1 - S) * (1 - S) = (2 : ℝ) • (1 - S) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, h, two_smul]
    abel
  rw [singlet, smul_mul_assoc, mul_smul_comm, hsq, inv_smul_smul₀ (two_ne_zero' ℝ)]

theorem singlet_pos (x y : V) : (singlet x y).PosSemidef := by
  have h : (singlet x y)ᴴ = singlet x y := by
    simp [singlet, conjTranspose_sitePermOp, swap_inv]
  simpa only [h, singlet_sq] using posSemidef_conjTranspose_mul_self (singlet x y)

theorem norm_singlet_le (x y : V) : ‖singlet x y‖ ≤ 1 := by
  rw [singlet, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (norm_one (α := Op)).le
      (CStarRing.norm_le_one_of_mem_unitary (sitePermOp_mem_unitary _))))
    (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans ?_
  norm_num

theorem singlet_mem (x y : V) : singlet x y ∈ supportedOperators Spins {x, y} := by
  rw [singlet, ← Complex.coe_smul]
  refine SMulMemClass.smul_mem _ (sub_mem (one_mem _) (sitePermOp_mem_supportedOperators ?_))
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  exact swap_apply_of_ne_of_ne hv.1 hv.2

theorem exp_singlet (x y : V) :
    exp (Complex.I • (π • singlet x y)) = sitePermOp (swap x y) := by
  rw [← Complex.coe_smul, smul_smul, mul_comm Complex.I,
    exp_smul_of_idempotent (singlet_sq x y), ← Complex.exp_eq_exp_ℂ, Complex.exp_pi_mul_I,
    show (-1 : ℂ) - 1 = ↑(-2 : ℝ) by push_cast; ring, Complex.coe_smul, singlet, smul_smul]
  norm_num

/-- Positive exchange with two full rotations on each tagged spin. -/
noncomputable def tagged (x y : V) (D : Finset V) : Op :=
  π • singlet x y + (4 * π) • regionCharge occupation D

theorem tagged_pos (x y : V) (D : Finset V) : (tagged x y D).PosSemidef := by
  have h : (regionCharge occupation D).PosSemidef := by
    refine posSemidef_sum D fun a _ ↦ PosSemidef.diagonal ?_
    intro σ
    simp only [Pi.zero_apply]
    split <;> simp
  exact ((singlet_pos x y).smul Real.pi_pos.le).add (h.smul (by positivity))

theorem tagged_mem (x y : V) (D : Finset V) :
    tagged x y D ∈ supportedOperators Spins ({x, y} ∪ D) := by
  rw [tagged, ← Complex.coe_smul, ← Complex.coe_smul (4 * π)]
  exact add_mem (SMulMemClass.smul_mem _
    (supportedOperators_mono Finset.subset_union_left (singlet_mem x y)))
    (SMulMemClass.smul_mem _
      (supportedOperators_mono Finset.subset_union_right (onSite.regionCharge_mem D)))

theorem tagged_conserves (x y : V) (D : Finset V) :
    Commute (tagged x y D) (regionCharge occupation Finset.univ) :=
  ((((Commute.one_left _).sub_left (commute_total (swap x y))).smul_left
    ((2 : ℝ)⁻¹)).smul_left π).add_left
      ((onSite.commute_regionCharge D Finset.univ).smul_left (4 * π))

theorem norm_tagged_le (x y : V) (D : Finset V) :
    ‖tagged x y D‖ ≤ π * (4 * D.card + 1) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 4 * π)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (norm_singlet_le x y) Real.pi_pos.le)
    (mul_le_mul_of_nonneg_left (norm_regionCharge_le (fun v ↦ (norm_occupation v).le) D)
      (by positivity : 0 ≤ 4 * π))).trans_eq ?_
  ring

/-- A full turn of a commuting charge can be removed from an exponential. -/
theorem exp_add_turn {H : Op} (h : Commute H (regionCharge occupation D)) :
    exp (Complex.I • (H + (2 * π) • regionCharge occupation D)) = exp (Complex.I • H) := by
  let : NormedAlgebra ℚ Op := .restrictScalars ℚ ℂ _
  have ht := onSite.hermitianUnitaryPath_two_pi D
  rw [hermitianUnitaryPath, smul_comm (2 * π)] at ht
  rw [smul_add, exp_add_of_commute ((h.smul_left Complex.I).smul_right (2 * π)
    |>.smul_right Complex.I), ht, mul_one]

/-- Two tags covering all spectator positions and their common part
give just a swap after averaging the two generators. -/
theorem exp_pair (h : Disjoint ({x, y} : Finset V) (D ∪ T)) :
    exp (Complex.I • ((2 : ℝ)⁻¹ • (tagged x y D + tagged x y T))) = sitePermOp (swap x y) := by
  have he : (2 : ℝ)⁻¹ • (tagged x y D + tagged x y T) =
      π • singlet x y + (2 * π) • regionCharge occupation D +
      (2 * π) • regionCharge occupation T := by
    rw [tagged, tagged, add_add_add_comm, ← two_smul ℝ, smul_add,
      inv_smul_smul₀ (two_ne_zero' ℝ), smul_add, smul_smul, smul_smul,
      show (2 : ℝ)⁻¹ * (4 * π) = 2 * π by ring, add_assoc]
  rw [he, exp_add_turn, exp_add_turn, exp_singlet]
  · exact (commute_of_mem_supportedOperators_of_disjoint (singlet_mem x y)
      (onSite.regionCharge_mem D) (h.mono_right Finset.subset_union_left)).smul_left _
  · exact ((commute_of_mem_supportedOperators_of_disjoint (singlet_mem x y)
      (onSite.regionCharge_mem T) (h.mono_right Finset.subset_union_right)).smul_left _).add_left
      ((onSite.commute_regionCharge D T).smul_left _)

private theorem tagged_vacuum (x y : V) (D : Finset V) :
    tagged x y D (fun _ ↦ false) (fun _ ↦ false) = 0 := by
  simp [tagged, singlet, sitePermOp_apply, Function.comp_def, regionCharge, Matrix.sum_apply,
    occupation]

private theorem tagged_one_particle {x y z : V} (hne : x ≠ y)
    (hz : z ∈ ({x, y} : Finset V) ∪ D) :
    let σ : Ω := fun v ↦ decide (v = z)
    tagged x y D σ σ ≠ 0 := by
  let σ : Ω := fun v ↦ decide (v = z)
  have hc : regionCharge occupation D σ σ = if z ∈ D then 1 else 0 := by
    simp [regionCharge, occupation, Matrix.sum_apply, σ]
  by_cases hs : σ = σ ∘ swap x y
  · have hD : z ∈ D := by
      rcases Finset.mem_union.mp hz with h | h
      · have h' := congrFun hs x
        rcases Finset.mem_insert.mp h with h | h
        · subst z
          simp [σ, hne.symm] at h'
        · have := Finset.mem_singleton.mp h
          subst z
          simp [σ, hne] at h'
      · exact h
    change tagged x y D σ σ ≠ 0
    simp [tagged, singlet, sitePermOp_apply, hc, ite_eq_left hs, hD,
      Real.pi_ne_zero, Complex.real_smul]
  · change tagged x y D σ σ ≠ 0
    apply ne_of_apply_ne Complex.re
    simp only [tagged, Matrix.add_apply, Matrix.smul_apply, singlet, Matrix.sub_apply,
      Matrix.one_apply_eq, sitePermOp_apply, ite_eq_right hs, sub_zero, hc,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.one_re, Complex.zero_re]
    split
    · simp only [mul_one, Complex.one_re, ne_eq]
      positivity
    · simp

/-- **Exact least support.** Single-particle configurations distinguish
each site from the vacuum, including every tagged spin. -/
theorem opSupport_tagged {a : ℝ} (ha : a ≠ 0) (hne : x ≠ y) (D : Finset V) :
    (a • tagged x y D).opSupport = {x, y} ∪ D := by
  apply Finset.Subset.antisymm
  · apply opSupport_subset_iff.mpr
    rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ (tagged_mem x y D)
  · intro z hz
    by_contra h
    let σ : Ω := fun v ↦ decide (v = z)
    have hv : ∀ v ∈ (a • tagged x y D).opSupport, σ v = false := by
      intro v hv
      have hvz : v ≠ z := fun e ↦ h (e ▸ hv)
      simp [σ, hvz]
    have he := (isSupportedOn_opSupport (a • tagged x y D)).2 σ σ
      (fun _ ↦ false) (fun _ ↦ false) hv hv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [Matrix.smul_apply, Matrix.smul_apply, tagged_vacuum, smul_zero] at he
    exact tagged_one_particle hne hz ((smul_eq_zero.mp he).resolve_left ha)

end ManyBody.Wire
