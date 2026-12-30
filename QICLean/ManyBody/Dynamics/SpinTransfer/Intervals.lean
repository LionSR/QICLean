/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Wave
public import QICLean.ManyBody.Dynamics.SpinTransfer.Strings
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Locality of even products of strings

A pair of strings ending in an interval acts only inside that interval.
The same is true for products of two truncated evolutions.
-/

@[expose] public section

open Matrix Finset SpinRotation
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.SpinTransfer

open Ising

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Spins" => (fun _ : Site ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

variable {D : Finset (Fin (n + 1))} {x y : Fin (n + 1)}

private theorem parity_split (h : x ≤ y) :
    parity (Iio y) = parity (Ico x y) * parity (Iio x) := by
  have hu : Iio y = Ico x y ∪ Iio x := by
    ext i
    simp only [mem_Iio, mem_union, mem_Ico]
    exact ⟨fun hi ↦ (le_or_gt x i).imp_left (fun hx ↦ ⟨hx, hi⟩),
      fun hi ↦ hi.elim And.right (fun hx ↦ hx.trans_le h)⟩
  have hd : Disjoint (Ico x y) (Iio x) :=
    disjoint_left.mpr fun _ hi hj ↦ (mem_Iio.mp hj).not_ge (mem_Ico.mp hi).1
  rw [hu, parity, parity, parity, diagonal_mul_diagonal]
  simp only [prod_union hd, Complex.ofReal_mul]

/-- The product can be written using just the two flips and the parity
between them. -/
theorem stringOp_mul_of_le (h : x ≤ y) :
    stringOp y * stringOp x = parity (Ico x y) * spinFlip y * spinFlip x := by
  have he := spinFlip_parity_of_notMem (show y ∉ Iio x by simpa using h)
  rw [stringOp, stringOp, parity_split h, ← mul_assoc, mul_assoc _ _ (parity _), he.eq,
    ← mul_assoc (parity _ * _), mul_assoc (parity _) (parity _) (parity _),
    parity_mul_self, mul_one]

private theorem stringOp_mul_mem_of_le (hD : Set.OrdConnected (D : Set Site))
    (hx : x ∈ D) (hy : y ∈ D) (h : x ≤ y) :
    stringOp y * stringOp x ∈ supportedOperators Spins D := by
  have hsub : Ico x y ⊆ D := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hj
    exact hD.out hx hy (show j ∈ Set.Icc x y from ⟨h₁, h₂.le⟩)
  rw [stringOp_mul_of_le h]
  exact mul_mem (mul_mem (parity_mem hsub)
    (supportedOperators_mono (singleton_subset_iff.mpr hy) (spinFlip_mem y)))
    (supportedOperators_mono (singleton_subset_iff.mpr hx) (spinFlip_mem x))

theorem stringOp_mul_mem (hD : Set.OrdConnected (D : Set Site))
    (hx : x ∈ D) (hy : y ∈ D) :
    stringOp x * stringOp y ∈ supportedOperators Spins D := by
  rcases le_or_gt y x with h | h
  · exact stringOp_mul_mem_of_le hD hy hx h
  rw [(clifford n).anti h.ne]
  exact neg_mem (stringOp_mul_mem_of_le hD hx hy h.le)

/-- Both factors can have long strings outside `D`. Their product
belongs to the spin algebra on `D` itself. -/
theorem restrictSum_mul_mem (hD : Set.OrdConnected (D : Set Site)) (w : Fin n → ℝ)
    (i j : Site) (t : ℝ) :
    restrictSum stringOp w i t D * restrictSum stringOp w j t D ∈ supportedOperators Spins D := by
  rw [restrictSum, restrictSum, sum_mul]
  apply Subalgebra.sum_mem
  intro x hx
  rw [mul_sum]
  apply Subalgebra.sum_mem
  intro y hy
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.coe_smul]
  exact Subalgebra.smul_mem _ (stringOp_mul_mem hD hx hy) _

end ManyBody.SpinTransfer
