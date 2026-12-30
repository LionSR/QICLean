/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.SpinParity
public import QICLean.Analysis.Spin.Clifford
public import QICLean.ManyBody.Sites.Lattice.Chain

/-!
# Jordan–Wigner strings on a finite chain

The strings `Cⱼ = Z₀ ⋯ Z_{j-1} Xⱼ` form a Clifford family. A product
of consecutive strings has support on just the two endpoints. Parity
on a test region anticommutes precisely with strings ending there.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.SpinTransfer

open Ising

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Spins" => (fun _ : Site ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

/-- The Jordan–Wigner string with one transverse spin at its right end. -/
noncomputable def stringOp (x : Site) : Op := parity (Iio x) * spinFlip x

@[simp] theorem stringOp_zero : stringOp (0 : Site) = spinFlip 0 := by
  have h : Iio (0 : Site) = ∅ := by ext; simp
  simp [stringOp, h]

variable {x y : Fin (n + 1)} {S : Finset (Fin (n + 1))}

theorem stringOp_mem (h : Iic x ⊆ S) : stringOp x ∈ supportedOperators Spins S :=
  mul_mem (parity_mem (Iio_subset_Iic_self.trans h))
    (supportedOperators_mono (singleton_subset_iff.mpr (h (mem_Iic.mpr le_rfl))) (spinFlip_mem x))

private theorem stringOp_anti (h : x < y) :
    stringOp x * stringOp y = -(stringOp y * stringOp x) := by
  have hxy := spinFlip_parity_of_mem (mem_Iio.mpr h)
  have hyx := spinFlip_parity_of_notMem (show y ∉ Iio x by simpa using h.le)
  rw [stringOp, stringOp, ← mul_assoc, mul_assoc (parity (Iio x)) (spinFlip x),
    hxy, mul_neg, neg_mul, ← mul_assoc, (parity_commute _ _).eq,
    mul_assoc (parity (Iio y) * _), (spinFlip_commute h.ne).eq,
    mul_assoc, mul_assoc, hyx.left_comm]

/-- Representation of the real Clifford generators by physical qubits. -/
theorem clifford (n : ℕ) : IsCliffordFamily (stringOp (n := n)) := by
  have hc (i : Fin (n + 1)) := spinFlip_parity_of_notMem (show i ∉ Iio i by simp)
  constructor
  · intro i
    rw [stringOp, IsHermitian, conjTranspose_mul, (spinFlip_isHermitian _).eq,
      (parity_isHermitian _).eq, (hc i).eq]
  · intro i
    rw [stringOp, ← sq, (hc i).symm.mul_pow, sq, sq, parity_mul_self, spinFlip_mul_self, one_mul]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact stringOp_anti h
  rw [stringOp_anti h, neg_neg]

theorem commute_parity (h : x ∉ S) : Commute (stringOp x) (parity S) :=
  (parity_commute _ _).mul_left (spinFlip_parity_of_notMem h)

theorem anti_parity (h : x ∈ S) : stringOp x * parity S = -(parity S * stringOp x) := by
  rw [stringOp, mul_assoc, spinFlip_parity_of_mem h, mul_neg, (parity_commute _ _).left_comm]

private theorem Iio_succ (i : Fin n) : Iio i.succ = insert i.castSucc (Iio i.castSucc) := by
  ext j
  simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  omega

/-- The common prefix cancels, leaving a two-qubit product. -/
theorem adjacent (i : Fin n) :
    stringOp i.succ * stringOp i.castSucc =
      parity {i.castSucc} * spinFlip i.succ * spinFlip i.castSucc := by
  have h : i.succ ∉ Iio i.castSucc := by simp [Fin.lt_def]
  rw [stringOp, stringOp, Iio_succ, parity_insert (by simp), ← mul_assoc, mul_assoc _ _ (parity _),
    (spinFlip_parity_of_notMem h).eq, ← mul_assoc (parity _ * _), mul_assoc (parity _)
      (parity _) (parity _), parity_mul_self, mul_one]

/-- Adjacent Clifford rotations are nearest-neighbor spin interactions. -/
theorem plane_mem (i : Fin n) :
    cliffordPlane stringOp i.castSucc i.succ ∈ supportedOperators Spins (chainBond n i) := by
  rw [cliffordPlane, adjacent]
  apply Subalgebra.smul_mem
  refine mul_mem (mul_mem (parity_mem ?_) (supportedOperators_mono ?_ (spinFlip_mem _)))
    (supportedOperators_mono ?_ (spinFlip_mem _)) <;> simp [chainBond]

end ManyBody.SpinTransfer
