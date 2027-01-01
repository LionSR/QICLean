/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.HeightHopping
public import QICLean.Probability.HeightCorrelation

/-!
# The vacuum of the integer height Hamiltonian

For a nonnegative even submodular potential with finite sublevel sets
and positive hopping at every site, the heat evolution at the least
energy fixes a unique nonnegative unit vector. The proof first projects
one configuration onto the bottom eigenspace. Positivity of the kernel
gives nonnegative coordinates and then simplicity of the least energy.

This constructs the vacuum used in
[the compact QED problem, Theorem 2](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md).
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {ι J E : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A diagonalization of the height Hamiltonian, with the energy shift
indexed by `o`, the shifted heat evolution and a stationary nonnegative
unit vector. No simplicity or gap condition is imposed. -/
structure IsHeightSpectrum (b : HilbertBasis (ι → ℤ) ℝ E) (r : ι → ℝ)
    (V : (ι → ℤ) → ℝ) (v : HilbertBasis J ℝ E) (e : J → ℝ) (o : J)
    (S : ℝ → E →L[ℝ] E) (w : E) : Prop where
  spectrum : b.IsConfiningSpectrum V (heightHopping b r) v e
  heat : v.IsHeatSemigroup (fun j ↦ e j - e o) S
  flow : IsHeightEvolution b r V (e o + ∑ j : ι × Bool, r j.1) S w

variable {b : HilbertBasis (ι → ℤ) ℝ E} {r : ι → ℝ} {V : (ι → ℤ) → ℝ}
  {v : HilbertBasis J ℝ E} {e : J → ℝ} {o : J} {S : ℝ → E →L[ℝ] E} {w : E}

/-- Project a basis vector onto the least energy. At least one of the
projections is nonzero and all have nonnegative coordinates. -/
theorem exists_height_vacuum
    (hr : ∀ i, 0 < r i) (hV : ∀ x, 0 ≤ V x) (he : ∀ x, V (-x) = V x)
    (hsub : ∀ x y, V (x ⊓ y) + V (x ⊔ y) ≤ V x + V y)
    (h : b.IsConfiningSpectrum V (heightHopping b r) v e)
    (hS : v.IsHeatSemigroup (fun j ↦ e j - e o) S) :
    ∃ w, IsHeightSpectrum b r V v e o S w := by
  obtain ⟨x, hx⟩ : ∃ x, v.repr (b x) o ≠ 0 := by
    by_contra! hzero
    apply v.orthonormal.ne_zero o
    refine b.repr.injective (lp.ext (funext fun i ↦ ?_))
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_zero_right, real_inner_comm]
    simpa only [v.repr_apply_apply] using hzero i
  obtain ⟨z, hlim, hfix, hz⟩ := hS.exists_limit (b x)
  have hn : z ≠ 0 := by
    intro hz'
    have hh := hz o
    rw [sub_self, ite_eq_left rfl, hz', v.repr_apply_apply, inner_zero_right] at hh
    exact hx hh.symm
  have K := isHeightKernel_of_spectrum h hS
  have hp (i : ι → ℤ) : 0 ≤ ⟪b i, z⟫_ℝ := by
    have hc : Tendsto (fun _ : ℝ ↦ b i) atTop (𝓝 (b i)) := tendsto_const_nhds
    refine ge_of_tendsto (hc.inner (𝕜 := ℝ) hlim) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (pos_of_mul_pos_right (K.pos (fun j ↦ hr j.1) hV hsub ht i x) (Real.exp_pos _).le).le
  refine ⟨‖z‖⁻¹ • z, h, hS, hr, hV, he, hsub, hS.zero, hS.add, hS.symmetric, K, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · intro t ht
    rw [map_smul, hfix t ht]
  · intro i
    rw [b.repr_apply_apply, real_inner_smul_right]
    exact mul_nonneg (by positivity) (hp i)

/-- A finite collection of heights with positive rates and an even
nonnegative submodular potential having finite sublevels admits a
spectral resolution and a vacuum on the entire integer lattice. -/
theorem exists_height_spectrum (b : HilbertBasis (ι → ℤ) ℝ E)
    (hr : ∀ i, 0 < r i) (hV : ∀ x, 0 ≤ V x) (he : ∀ x, V (-x) = V x)
    (hsub : ∀ x y, V (x ⊓ y) + V (x ⊔ y) ≤ V x + V y)
    (hfin : ∀ a : ℝ, {x | V x ≤ a}.Finite) :
    ∃ (J : Type) (v : HilbertBasis J ℝ E) (e : J → ℝ) (o : J) (S : ℝ → E →L[ℝ] E)
      (w : E), IsHeightSpectrum b r V v e o S w := by
  obtain ⟨J, v, e, h⟩ := b.exists_confining_spectrum hV hfin (heightHopping_symmetric b r)
  obtain ⟨o, ho⟩ := h.exists_least
  obtain ⟨S, hS⟩ := v.exists_heatSemigroup (d := fun j ↦ e j - e o)
    (fun j ↦ sub_nonneg.mpr (ho j))
  exact ⟨J, v, e, o, S, exists_height_vacuum hr hV he hsub h hS⟩

namespace IsHeightSpectrum

/-- Every stationary vector is a multiple of the vacuum. -/
theorem eq_smul (h : IsHeightSpectrum b r V v e o S w)
    {x : E} (hx : S 1 x = x) : ∃ a : ℝ, x = a • w :=
  (b.norm_le_and_eq_of_positive (h.flow.symmetric _ zero_le_one) (h.flow.pos one_pos)
    h.flow.invariant.1 (h.flow.stationary _ zero_le_one) x).2 (congrArg norm hx)

/-- The nonnegative unit vector fixed at time one is unique. -/
theorem unique (h : IsHeightSpectrum b r V v e o S w)
    {x : E} (hx : S 1 x = x) (hu : ‖x‖ = 1) (hp : ∀ i, 0 ≤ b.repr x i) : x = w := by
  obtain ⟨a, rfl⟩ := h.eq_smul hx
  have ha := hp 0
  rw [b.repr_apply_apply, real_inner_smul_right, ← b.repr_apply_apply] at ha
  have hn := nonneg_of_mul_nonneg_left ha (h.flow.invariant.1 0)
  rw [norm_smul, h.flow.unit, mul_one, Real.norm_of_nonneg hn] at hu
  rw [hu, one_smul]

/-- Any basis vector of least energy spans the vacuum line. -/
theorem ground (h : IsHeightSpectrum b r V v e o S w) {j : J} (hj : e j = e o) :
    ∃ a : ℝ, a ≠ 0 ∧ v j = a • w := by
  obtain ⟨a, ha⟩ := h.eq_smul (x := v j) (by
    rw [h.heat.basis _ zero_le_one, hj, sub_self, neg_zero, zero_mul, Real.exp_zero, one_smul])
  refine ⟨a, ?_, ha⟩
  rintro rfl
  exact v.orthonormal.ne_zero j (ha.trans (zero_smul _ _))

/-- The least energy occurs only once. -/
theorem strict (h : IsHeightSpectrum b r V v e o S w) (j : J) (hj : j ≠ o) : e o < e j := by
  refine lt_of_le_of_ne (sub_nonneg.mp (h.heat.nonneg j)) fun he ↦ ?_
  obtain ⟨a, ha, ha'⟩ := h.ground he.symm
  obtain ⟨c, hc, hc'⟩ := h.ground (j := o) rfl
  have H : ⟪v j, v o⟫_ℝ = 0 := v.orthonormal.2 hj
  rw [ha', hc', real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h.flow.unit, one_pow, mul_one] at H
  exact mul_ne_zero ha hc H

/-- The vacuum satisfies the ground state equation in every height
configuration. This also controls multiplication by the potential. -/
theorem eigenvector (h : IsHeightSpectrum b r V v e o S w) (x : ι → ℤ) :
    e o * b.repr w x + b.repr (heightHopping b r w) x = V x * b.repr w x := by
  obtain ⟨a, ha, ha'⟩ := h.ground (j := o) rfl
  have H := h.spectrum.eigenvector o x
  rw [ha', map_smul (heightHopping b r)] at H
  simp only [b.repr_apply_apply, real_inner_smul_right] at H ⊢
  apply mul_left_cancel₀ ha
  rw [mul_add, mul_left_comm a, mul_left_comm a (V x)]
  exact H

end IsHeightSpectrum

end ProbabilityTheory
