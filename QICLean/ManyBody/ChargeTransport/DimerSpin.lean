/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Wire.Exchange

/-!
# Spin observables and singlets

A spin insertion on a singlet creates a unit triplet with opposite signs
at the two ends of the dimer. We also compute the trace of the singlet
projection directly on the full configuration space.
-/

@[expose] public section

open Matrix Equiv Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody.Dimer

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ

open Wire

variable {x y : V}

/-- Pauli Z with eigenvalues `±1`. -/
def spin (x : V) : Op := diagonal (fun σ ↦ if σ x then -1 else 1)

theorem charge : IsOnSiteCharge (spin (V := V)) where
  mem x := diagonal_mem_supportedOperators fun σ τ h ↦ by rw [h x (by simp)]
  isHermitian x := isHermitian_diagonal_of_self_adjoint _ (funext fun σ ↦ by
    rw [Pi.star_apply]; split <;> simp)
  spectrum_subset x := by
    rw [spin, spectrum_diagonal]
    rintro _ ⟨σ, rfl⟩
    exact ⟨if σ x then -1 else 1, by split <;> simp_all⟩

theorem spin_sq (x : V) : spin x * spin x = 1 := by
  rw [spin, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext σ
  split <;> simp

theorem norm_spin (x : V) : ‖spin x‖ = 1 :=
  CStarRing.norm_of_mem_unitary (by
    have h : star (spin x) = spin x := (charge.isHermitian x).eq
    exact ⟨by rw [h, spin_sq], by rw [h, spin_sq]⟩)

theorem perm_spin (π : Perm V) (x : V) :
    sitePermOp π * spin x = spin (π x) * sitePermOp π := by
  ext σ τ
  rw [spin, spin, mul_diagonal, diagonal_mul, sitePermOp_apply]
  split
  · subst τ; simp
  · simp

theorem singlet_conserves (x y : V) :
    Commute (singlet x y) (regionCharge spin univ) := by
  have h : Commute (sitePermOp (swap x y)) (regionCharge spin univ) := by
    rw [Commute, SemiconjBy, regionCharge, Finset.mul_sum, Finset.sum_mul]
    exact Fintype.sum_equiv (swap x y) _ _ (perm_spin _)
  exact ((Commute.one_left _).sub_left h).smul_left _

theorem isStarProjection_singlet (x y : V) : IsStarProjection (singlet x y) :=
  ⟨singlet_sq x y, (singlet_pos x y).isHermitian⟩

theorem norm_centered_triplet (x y : V) :
    ‖1 - singlet x y - (2 : ℂ)⁻¹ • 1‖ = (2 : ℝ)⁻¹ := by
  have he : 1 - singlet x y - (2 : ℂ)⁻¹ • 1 =
      (2 : ℝ)⁻¹ • (sitePermOp (swap x y) : Op) := by
    rw [singlet, smul_sub, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
    have h : (2 : ℂ)⁻¹ • (1 : Op) + (2 : ℂ)⁻¹ • (1 : Op) = 1 := by
      rw [← add_smul]; norm_num
    rw [sub_sub_eq_add_sub, sub_sub, h, add_sub_cancel_left]
  rw [he, norm_smul,
    CStarRing.norm_of_mem_unitary (sitePermOp_mem_unitary (α := Bool) (swap x y))]
  norm_num

omit [Fintype V] in
private theorem swap_fixed (σ : V → Bool) : σ = σ ∘ swap x y ↔ σ x = σ y := by
  refine ⟨fun h ↦ by simpa using congrFun h x, fun h ↦ ?_⟩
  ext a
  by_cases hx : a = x
  · simp [hx, h]
  by_cases hy : a = y
  · simp [hy, h]
  simp [swap_apply_of_ne_of_ne hx hy]

/-- The singlet occupies one fourth of the Hilbert space. -/
theorem trace_singlet (h : x ≠ y) :
    (singlet x y).trace = (1 : Op).trace / 4 := by
  let flip (σ : V → Bool) (a : V) := if a = x then !(σ a) else σ a
  have hf : Function.Involutive flip := by
    intro σ
    ext a
    by_cases ha : a = x <;> simp [flip, ha]
  let S := singlet x y
  have he (σ : Config Spins) : S σ σ = if σ x = σ y then 0 else (2 : ℂ)⁻¹ := by
    simp only [S, singlet, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      sitePermOp_apply, swap_fixed, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
    split <;> simp
  have ha (σ : Config Spins) : S σ σ + S (flip σ) (flip σ) = (2 : ℂ)⁻¹ * (1 : Op) σ σ := by
    rw [he, he]
    cases hx : σ x <;> cases hy : σ y <;> simp [flip, h.symm, hx, hy]
  have ht := Fintype.sum_equiv hf.toPerm (fun σ ↦ S (flip σ) (flip σ)) (fun σ ↦ S σ σ)
    (fun _ ↦ rfl)
  have hsum := sum_congr (s₁ := univ) rfl fun σ _ ↦ ha σ
  rw [sum_add_distrib, ht, ← Finset.mul_sum] at hsum
  change S.trace + S.trace = (2 : ℂ)⁻¹ * (1 : Op).trace at hsum
  change S.trace = _
  linear_combination hsum / 2

theorem spin_singlet (x y : V) : spin y * singlet x y = -(spin x * singlet x y) := by
  ext σ τ
  rw [spin, spin, Matrix.neg_apply, diagonal_mul, diagonal_mul]
  by_cases he : σ x = σ y
  · have hz : singlet x y σ τ = 0 := by
      rw [singlet, Matrix.smul_apply, Matrix.sub_apply, sitePermOp_apply, ← (swap_fixed σ).mpr he,
        Matrix.one_apply]
      simp [eq_comm]
    simp [hz]
  cases hx : σ x <;> cases hy : σ y <;> simp_all

/-- A single spin flips the antisymmetric pair to a symmetric pair. -/
theorem singlet_spin_singlet (x y : V) :
    singlet x y * (spin x * singlet x y) = 0 := by
  let U : Op := sitePermOp (swap x y)
  have hU : U * U = 1 := by
    unfold U; rw [sitePermOp_mul, swap_mul_self, sitePermOp_one]
  have he : U * singlet x y = -singlet x y := by
    rw [singlet, mul_smul_comm, mul_sub, mul_one, hU, ← neg_sub, smul_neg]
  have hh : U * (spin x * singlet x y) = spin x * singlet x y := by
    rw [← mul_assoc, show U * spin x = spin y * U by
      unfold U; rw [perm_spin, swap_apply_left], mul_assoc, he, mul_neg, spin_singlet, neg_neg]
  change ((2 : ℝ)⁻¹ • (1 - U)) * _ = _
  rw [smul_mul_assoc, sub_mul, one_mul, hh, sub_self, smul_zero]

end ManyBody.Dimer
