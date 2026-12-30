/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.KernelIncidence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import QICLean.ManyBody.Dynamics.PropagatorDifference

/-!
# Integrated cost of an inhomogeneous perturbation

Only the reference dynamics needs a spatial moment. A perturbation
may be arbitrarily concentrated in space or time.
-/

public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {β : ι → ℝ → ℝ} {S D : Finset V} {p : ℝ → V → ℝ} {w : V → ℝ} {b : ℝ}
  {G : SimpleGraph V} {W : ℕ → ℝ} {r s t : ℝ}

open Real Finset

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ Ψ : ℝ → Interaction X T} {U Y : ℝ → Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ
variable {κ : Type*} {Z : κ → Finset V} {J : Finset κ} {C m η : ℝ}
  {A : κ → Matrix (Config X) (Config X) ℂ}

omit [Fintype ι] in
private theorem norm_commutator_sum_le {ι : Type*} [Fintype ι] (P : Op) (B : ι → Op) :
    ‖P * (∑ i, B i) - (∑ i, B i) * P‖ ≤ ∑ i, ‖P * B i - B i * P‖ := by
  rw [mul_sum, sum_mul, ← sum_sub_distrib]
  exact norm_sum_le _ _

/-- Duhamel estimate using the effective volume of each
perturbation support. -/
theorem norm_sum_propagator_sub_le_integral_of_regionMass
    (hG : G.Connected) (hW : IsRadialWeight W) (hb : 0 ≤ b)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ u).multiWeight W b)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ((Ψ u).hamiltonian).IsHermitian)
    (hY₀ : Y 0 = 1)
    (hY : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Y (Complex.I • ((Ψ u).hamiltonian * Y u)) (Icc 0 1) u)
    (hA : ∀ j ∈ J, A j ∈ supportedOperators X (Z j))
    (hm : 0 ≤ m) (ha : ∀ x, ∑ j ∈ J with x ∈ Z j, ‖A j‖ ≤ m)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t))
    (hd : ∀ s ∈ Icc (0 : ℝ) t, ∑ i, ‖(Ψ s).term i - (Φ s).term i‖ *
      regionMass G W b t (T i) ≤ f s)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(Y t)ᴴ * (∑ j ∈ J, A j) * Y t - (U t)ᴴ * (∑ j ∈ J, A j) * U t‖ ≤
      2 * m * ∫ s in (0 : ℝ)..t, f s := by
  let g (s : ℝ) := f (projIcc 0 t ht.1 s)
  have hg : Continuous g := hf.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    (fun s ↦ (projIcc 0 t ht.1 s).property)
  have he : (∫ s in (0 : ℝ)..t, f s) = ∫ s in (0 : ℝ)..t, g s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [g, projIcc_of_mem ht.1 hs]
  rw [he, ← intervalIntegral.integral_const_mul]
  refine norm_conj_propagator_sub_le_integral_Icc (G := fun s ↦ (Ψ s).hamiltonian)
    (H := fun s ↦ (Φ s).hamiltonian) hK
    (fun s hs ↦ Interaction.isHermitian_hamiltonian (hH s hs))
    hY₀ hU₀ hY hU (∑ j ∈ J, A j) ((continuous_const (y := 2 * m)).mul hg) ht ?_
  intro s hs
  have hs' := Icc_subset_Icc_right ht.2 hs
  rw [LocalInteraction.hamiltonian, LocalInteraction.hamiltonian, ← sum_sub_distrib]
  refine (norm_commutator_sum_le _ (fun i ↦ (Ψ s).term i - (Φ s).term i)).trans ?_
  simp only [g, projIcc_of_mem ht.1 hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd s hs) (by positivity : 0 ≤ 2 * m))
  conv_rhs => rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  exact norm_commutator_sum_propagator_mul_le_of_regionMass (Φ := Φ) (Z := Z)
    (B := (Ψ s).term i - (Φ s).term i) (D := T i) (r := s) (s := t) (t := t)
    hG hW hb hH hc h hU₀ hU
    hA hm ha (sub_mem (H := supportedOperators X (T i)) ((Ψ s).mem i) ((Φ s).mem i))
    hs' hs.2 ht.2 (sub_le_self _ hs.1)

/-- Duhamel estimate using a row bound and a continuous majorant
of the support-weighted perturbation strength. -/
theorem norm_sum_propagator_sub_le_integral_of_pairKernel
    (hG : G.Connected) (hW : IsRadialWeight W) (hb : 0 ≤ b)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ u).multiWeight W b)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ((Ψ u).hamiltonian).IsHermitian)
    (hY₀ : Y 0 = 1)
    (hY : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Y (Complex.I • ((Ψ u).hamiltonian * Y u)) (Icc 0 1) u)
    (hC : ∀ x, ∑ y, pairKernel G W b t x y ≤ C)
    (hA : ∀ j ∈ J, A j ∈ supportedOperators X (Z j))
    (hm : 0 ≤ m) (ha : ∀ x, ∑ j ∈ J with x ∈ Z j, ‖A j‖ ≤ m)
    (hC₀ : 0 ≤ C) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t))
    (hd : ∀ s ∈ Icc (0 : ℝ) t, ∑ i, ‖(Ψ s).term i - (Φ s).term i‖ * (T i).card ≤ f s)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(Y t)ᴴ * (∑ j ∈ J, A j) * Y t - (U t)ᴴ * (∑ j ∈ J, A j) * U t‖ ≤
      2 * m * C * ∫ s in (0 : ℝ)..t, f s := by
  rw [mul_assoc (2 * m) C, ← intervalIntegral.integral_const_mul]
  refine norm_sum_propagator_sub_le_integral_of_regionMass (Ψ := Ψ)
    hG hW hb hH hc h hU₀ hU hK hY₀ hY hA hm ha (continuousOn_const.mul hf) ?_ ht
  intro s hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd s hs) hC₀)
  conv_rhs => rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (regionMass_le_of_pairKernel hW hb hC _) (norm_nonneg _)

/-- Constant-budget form. In particular a perturbation of density
`ε` in volume `N` costs at most `2mCtεN`, for any size of source. -/
theorem norm_sum_propagator_sub_le_of_pairKernel
    (hG : G.Connected) (hW : IsRadialWeight W) (hb : 0 ≤ b)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ u).multiWeight W b)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ((Ψ u).hamiltonian).IsHermitian)
    (hY₀ : Y 0 = 1)
    (hY : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Y (Complex.I • ((Ψ u).hamiltonian * Y u)) (Icc 0 1) u)
    (hC : ∀ x, ∑ y, pairKernel G W b t x y ≤ C)
    (hA : ∀ j ∈ J, A j ∈ supportedOperators X (Z j))
    (hm : 0 ≤ m) (ha : ∀ x, ∑ j ∈ J with x ∈ Z j, ‖A j‖ ≤ m)
    (hC₀ : 0 ≤ C) (hd : ∀ s ∈ Icc (0 : ℝ) t, ∑ i, ‖(Ψ s).term i - (Φ s).term i‖ * (T i).card ≤ η)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(Y t)ᴴ * (∑ j ∈ J, A j) * Y t - (U t)ᴴ * (∑ j ∈ J, A j) * U t‖ ≤
      2 * m * C * (t * η) := by
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
    norm_sum_propagator_sub_le_integral_of_pairKernel hG hW hb hH hc h hU₀ hU hK hY₀ hY
      hC hA hm ha hC₀ continuousOn_const hd ht

end ManyBody
