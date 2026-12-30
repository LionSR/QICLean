/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Kernel
import Mathlib.Tactic.Ring

/-!
# Propagating an extensive source

Control an observable given as a sum of terms by its strength per
site. The price of a perturbation is its norm times the effective
volume of its support, bounded by the support size times one row
of the propagation kernel.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {β : ι → ℝ → ℝ} {S D : Finset V} {p : ℝ → V → ℝ} {w : V → ℝ} {b : ℝ}
  {G : SimpleGraph V} {W : ℕ → ℝ} {r s t : ℝ}

open Real Finset

variable [Fintype V] {κ : Type*} {Z : κ → Finset V} {J : Finset κ} {C m : ℝ}

/-- Incidence, tested against an arbitrary nonnegative weight. -/
theorem sum_mul_sum_le_of_incidence {a : κ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (ha : ∀ x, ∑ j ∈ J with x ∈ Z j, a j ≤ m) :
    ∑ j ∈ J, a j * ∑ x ∈ Z j, w x ≤ m * ∑ x, w x := by
  calc
    _ = ∑ x, (∑ j ∈ J with x ∈ Z j, a j) * w x := by
      simp only [sum_filter, sum_mul, ite_mul, zero_mul]
      rw [sum_comm (γ := V)]
      simp only [sum_ite_mem, Finset.univ_inter, mul_sum]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (ha x) (hw x)

omit [DecidableEq V] in
theorem sum_pairKernel_le (hW : IsRadialWeight W) (hb : 0 ≤ b)
    (hC : ∀ x, ∑ y, pairKernel G W b t x y ≤ C) (hrs : r ≤ t) (D : Finset V) :
    ∑ x, ∑ y ∈ D, pairKernel G W b r x y ≤ C * D.card := by
  rw [sum_comm]
  refine (sum_le_sum fun y (_ : y ∈ D) ↦ le_trans ?_ (hC y)).trans_eq ?_
  · refine sum_le_sum fun x _ ↦ ?_
    rw [pairKernel_comm]
    exact pairKernel_mono hW hb hrs y x
  simp [mul_comm]

section
omit [DecidableEq V]

/-- Effective number of sites reached from a support by time `t`. -/
noncomputable def regionMass (G : SimpleGraph V) (W : ℕ → ℝ)
    (b t : ℝ) (D : Finset V) : ℝ := ∑ x, regionKernel G W b t D x

theorem regionMass_nonneg (hW : IsRadialWeight W) (D : Finset V) :
    0 ≤ regionMass G W b t D :=
  sum_nonneg fun x _ ↦ regionKernel_nonneg hW D x

theorem regionMass_mono (hW : IsRadialWeight W) (hb : 0 ≤ b) (hrs : r ≤ s)
    (D : Finset V) : regionMass G W b r D ≤ regionMass G W b s D :=
  sum_le_sum fun x _ ↦ regionKernel_mono hW hb hrs D x

theorem card_le_regionMass (hW : IsRadialWeight W) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (D : Finset V) : (D.card : ℝ) ≤ regionMass G W b t D := by
  calc
    _ = ∑ _x ∈ D, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ D, regionKernel G W b t D x := by
      refine sum_le_sum fun x hx ↦ ?_
      rw [regionKernel, regionWeight_of_mem hW hx, mul_one]
      exact le_min le_rfl (one_le_exp (by positivity))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ regionKernel_nonneg hW D x

theorem regionMass_le_card (G : SimpleGraph V) (W : ℕ → ℝ) (b t : ℝ) (D : Finset V) :
    regionMass G W b t D ≤ Fintype.card V :=
  (sum_le_sum fun _ _ ↦ min_le_left _ _).trans_eq (by simp)

theorem regionMass_le_of_pairKernel (hW : IsRadialWeight W) (hb : 0 ≤ b)
    (hC : ∀ x, ∑ y, pairKernel G W b t x y ≤ C) (D : Finset V) :
    regionMass G W b t D ≤ C * D.card :=
  (sum_le_sum fun x _ ↦ regionKernel_le_sum hW D x).trans (sum_pairKernel_le hW hb hC le_rfl D)

end

variable {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {B : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ
variable {A : κ → Matrix (Config X) (Config X) ℂ}

/-- A whole support costs its effective volume, even when
its sites have overlapping neighbourhoods. -/
theorem norm_commutator_sum_propagator_mul_le_of_regionMass
    (hG : G.Connected) (hW : IsRadialWeight W) (hb : 0 ≤ b)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ u).multiWeight W b)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hA : ∀ j ∈ J, A j ∈ supportedOperators X (Z j))
    (hm : 0 ≤ m) (ha : ∀ x, ∑ j ∈ J with x ∈ Z j, ‖A j‖ ≤ m)
    (hB : B ∈ supportedOperators X D)
    (hr : r ∈ Icc (0 : ℝ) 1) (hrs : r ≤ s) (hs : s ≤ 1) (ht : s - r ≤ t) :
    ‖(U s * (U r)ᴴ)ᴴ * (∑ j ∈ J, A j) * (U s * (U r)ᴴ) * B -
      B * ((U s * (U r)ᴴ)ᴴ * (∑ j ∈ J, A j) * (U s * (U r)ᴴ))‖ ≤
      2 * m * (‖B‖ * regionMass G W b t D) := by
  rw [mul_sum, sum_mul, sum_mul, mul_sum, ← sum_sub_distrib]
  let w (x : V) := regionKernel G W b (s - r) D x
  have hw (x : V) : 0 ≤ w x := regionKernel_nonneg hW D x
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ 2 * ‖B‖ * ∑ j ∈ J, ‖A j‖ * ∑ x ∈ Z j, w x := by
      rw [mul_sum]
      refine sum_le_sum fun j hj ↦ ?_
      exact (norm_commutator_propagator_mul_le_of_regionKernel hG hW hb hH hc h hU₀ hU
        (hA j hj) hB hr hrs hs).trans_eq (by unfold w; ring)
    _ ≤ 2 * ‖B‖ * (m * regionMass G W b t D) := by
      exact mul_le_mul_of_nonneg_left ((sum_mul_sum_le_of_incidence hw ha).trans
        (mul_le_mul_of_nonneg_left (regionMass_mono hW hb ht D) hm)) (by positivity)
    _ = _ := by ring

/-- An arbitrary perturbation tested against the evolution of
a sum of local observables. Time need only be bounded by `t`. -/
theorem norm_commutator_sum_propagator_mul_le
    (hG : G.Connected) (hW : IsRadialWeight W) (hb : 0 ≤ b)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ u).multiWeight W b)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hC : ∀ x, ∑ y, pairKernel G W b t x y ≤ C)
    (hA : ∀ j ∈ J, A j ∈ supportedOperators X (Z j))
    (hm : 0 ≤ m) (ha : ∀ x, ∑ j ∈ J with x ∈ Z j, ‖A j‖ ≤ m)
    (hB : B ∈ supportedOperators X D)
    (hr : r ∈ Icc (0 : ℝ) 1) (hrs : r ≤ s) (hs : s ≤ 1) (ht : s - r ≤ t) :
    ‖(U s * (U r)ᴴ)ᴴ * (∑ j ∈ J, A j) * (U s * (U r)ᴴ) * B -
      B * ((U s * (U r)ᴴ)ᴴ * (∑ j ∈ J, A j) * (U s * (U r)ᴴ))‖ ≤
      2 * m * C * (‖B‖ * D.card) := by
  refine (norm_commutator_sum_propagator_mul_le_of_regionMass hG hW hb hH hc h hU₀ hU
    hA hm ha hB hr hrs hs ht).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (regionMass_le_of_pairKernel hW hb hC D) (norm_nonneg B))
    (by positivity : 0 ≤ 2 * m)).trans_eq (by ring)

end ManyBody
