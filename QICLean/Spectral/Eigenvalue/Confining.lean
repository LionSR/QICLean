/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Resolvent.Confining
import QICLean.Spectral.Eigenvalue.CompactHilbertBasis
import Mathlib.Order.Northcott
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete spectrum of a confining diagonal with hopping

In a real Hilbert basis `b` consider multiplication by `V` minus a
bounded symmetric operator `B`. We diagonalize its full graph. The
energy list counts multiplicities and has finite sublevel sets. Every
coordinate vector belongs to the domain, a fact useful for the
coordinate heat equation even at time zero.

This is the discrete spectrum argument for the potential in
[the compact QED problem, Theorem 2](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md).
-/

@[expose] public section

open scoped InnerProductSpace

namespace HilbertBasis

variable {α ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A second Hilbert basis diagonalizes the operator given in the
first basis by a diagonal minus a bounded operator, with finite
multiplicity below each finite energy. -/
structure IsConfiningSpectrum (b : HilbertBasis α ℝ E) (V : α → ℝ) (B : E →L[ℝ] E)
    (v : HilbertBasis ι ℝ E) (e : ι → ℝ) : Prop where
  finite_le : ∀ a : ℝ, {j | e j ≤ a}.Finite
  graph : ∀ x y, (∀ i, b.repr y i + b.repr (B x) i = V i * b.repr x i) ↔
    ∀ j, v.repr y j = e j * v.repr x j

variable {b : HilbertBasis α ℝ E} {V : α → ℝ} {B : E →L[ℝ] E}
  {v : HilbertBasis ι ℝ E} {e : ι → ℝ}

private theorem finite_inverted {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hf : ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖d i‖}.Finite) (s a : ℝ) :
    {i | (d i)⁻¹ - s ≤ a}.Finite := by
  have hp : 0 < max (a + s) 1 := one_pos.trans_le (le_max_right ..)
  apply (hf _ (inv_pos.mpr hp)).subset
  intro i hi
  change _ ≤ ‖d i‖
  rw [Real.norm_of_nonneg (hd i).le, inv_le_comm₀ hp (hd i)]
  exact le_max_of_le_left (sub_le_iff_le_add.mp hi)

private theorem spectrum_of_inverse {R : E →L[ℝ] E} {s : ℝ} {d : ι → ℝ}
    (hs : R.toLinearMap.IsSymmetric)
    (hR : ∀ x y, R x = y ↔ ∀ i, b.repr x i + b.repr (B y) i = (V i + s) * b.repr y i)
    (hv : ∀ i, R (v i) = d i • v i) (hd : ∀ i, 0 < d i)
    (hf : ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖d i‖}.Finite) :
    b.IsConfiningSpectrum V B v (fun j ↦ (d j)⁻¹ - s) := by
  refine ⟨finite_inverted hd hf s, fun x y ↦ ?_⟩
  have H (i : α) : b.repr (y + s • x) i + b.repr (B x) i = (V i + s) * b.repr x i ↔
      b.repr y i + b.repr (B x) i = V i * b.repr x i := by
    simp only [b.repr_apply_apply, inner_add_right, real_inner_smul_right]
    constructor <;> intro h <;> linarith
  have G (j : ι) : v.repr (R (y + s • x)) j = v.repr x j ↔
      v.repr y j = ((d j)⁻¹ - s) * v.repr x j := by
    rw [v.repr_apply_apply, ← hs.apply_clm, hv, real_inner_smul_left, inner_add_right,
      real_inner_smul_right, ← v.repr_apply_apply, ← v.repr_apply_apply]
    rw [← mul_right_inj' (inv_ne_zero (hd j).ne'), inv_mul_cancel_left₀ (hd j).ne']
    constructor <;> intro h <;> linarith
  rw [← forall_congr' H, ← hR, ← forall_congr' G]
  exact ⟨fun h j ↦ by rw [h], fun h ↦ v.repr.injective (lp.ext (funext h))⟩

/-- Existence of a complete eigenbasis, with the full graph identity,
for a nonnegative confining diagonal minus bounded symmetric hopping. -/
theorem exists_confining_spectrum [CompleteSpace E] (b : HilbertBasis α ℝ E)
    (hV : ∀ i, 0 ≤ V i) (hfin : ∀ a : ℝ, {i | V i ≤ a}.Finite)
    (hB : B.toLinearMap.IsSymmetric) :
    ∃ (ι : Type) (v : HilbertBasis ι ℝ E) (e : ι → ℝ), b.IsConfiningSpectrum V B v e := by
  obtain ⟨s, hs⟩ := exists_gt ‖B‖
  obtain ⟨R, hc, hsym, hinj, hp, hR⟩ := b.exists_confining_resolvent hV hfin hB hs
  obtain ⟨ι, v, d, hv, hn, hf⟩ := hc.exists_injective_eigenbasis hsym hinj
  have hd (j : ι) : 0 < d j := by
    have H := (mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg _)).trans (hp (v j))
    rw [hv, real_inner_smul_left, real_inner_self_eq_norm_sq, v.orthonormal.1,
      one_pow, mul_one] at H
    exact H.lt_of_ne (hn j).symm
  exact ⟨ι, v, _, spectrum_of_inverse hsym hR hv hd hf⟩

namespace IsConfiningSpectrum

/-- Each basis vector of the original coordinates belongs to the
domain, with the indicated value under the Hamiltonian. -/
theorem coordinate (h : b.IsConfiningSpectrum V B v e) (i : α) (j : ι) :
    v.repr (V i • b i - B (b i)) j = e j * v.repr (b i) j := by
  classical
  refine (h.graph _ _).mp ?_ j
  intro k
  simp only [b.repr_apply_apply, inner_sub_right, real_inner_smul_right, sub_add_cancel]
  by_cases hk : k = i
  · rw [hk]
  · rw [b.orthonormal.2 hk, mul_zero, mul_zero]

/-- The eigenvectors solve the unbounded equation in each original
coordinate. -/
theorem eigenvector (h : b.IsConfiningSpectrum V B v e) (j : ι) (i : α) :
    e j * b.repr (v j) i + b.repr (B (v j)) i = V i * b.repr (v j) i := by
  have H : ∀ k, v.repr (e j • v j) k = e k * v.repr (v j) k := by
    intro k
    simp only [v.repr_apply_apply, real_inner_smul_right]
    by_cases hk : k = j
    · rw [hk]
    · rw [v.orthonormal.2 hk, mul_zero, mul_zero]
  simpa only [b.repr_apply_apply, real_inner_smul_right] using (h.graph _ _).mpr H i

/-- In a nonzero space there is a least energy. -/
theorem exists_least [Nonempty α] (h : b.IsConfiningSpectrum V B v e) :
    ∃ j, ∀ k, e j ≤ e k := by
  have hn : Nonempty ι := by
    by_contra! hι
    obtain ⟨i⟩ := ‹Nonempty α›
    apply b.orthonormal.ne_zero i
    rw [← (v.hasSum_repr (b i)).tsum_eq]
    simp
  let : Northcott e := ⟨h.finite_le⟩
  obtain ⟨j, _, hj⟩ := Northcott.exists_min_image e Set.univ Set.univ_nonempty
  exact ⟨j, fun k ↦ hj k (Set.mem_univ _)⟩

end IsConfiningSpectrum

end HilbertBasis
