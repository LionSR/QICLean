/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.DecayCost
public import QICLean.ManyBody.Dynamics.LinearCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessary velocity of uniform linear cones

Any uniform cone must accommodate the normalized spin chain. The only
conversion factor from the unit incident budget is the price of the
nearest-neighbor pair in the radial envelope.
-/

@[expose] public section

open Matrix Finset SpinRotation
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.SpinTransfer

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Spins" => (fun _ : Site ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

open Real LinearCone SimpleGraph

variable {a α v C b c : ℝ}

/-- Restrict the commutator estimate to string and single-site tests. -/
theorem stringBound_of_cone (hC : 0 ≤ C) (h : ∀ t : ℝ, HasLinearCone (pathGraph (n + 1)) Spins
      (heisenbergEvolution (hamiltonian n) t) a α v C (|t| * b)) :
    StringBound n a α (v * b) (max 1 C) 0 := by
  intro t ht j k hj
  have hd : Disjoint (Iic j) {k} := disjoint_singleton_right.mpr (by simpa)
  have hd' (x) (hx : x ∈ Iic j) (y) (hy : y ∈ ({k} : Finset Site)) :
      ((k.val - j.val : ℕ) : ℕ∞) ≤ (pathGraph (n + 1)).edist x y := by
    rw [mem_singleton] at hy
    rw [hy, pathGraph_edist, Nat.cast_le, Nat.dist]
    have h' := Fin.le_def.mp (mem_Iic.mp hx)
    have h'' := Fin.lt_def.mp hj
    omega
  have h₁ := (h t).commutator hd _ (stringOp_mem (Subset.refl (Iic j))) _
    (detector_mem k) (k.val - j.val) hd'
  rw [(clifford n).norm, norm_detector, card_singleton, min_eq_right
    (card_pos.mpr ⟨j, mem_Iic.mpr le_rfl⟩), Nat.cast_one, mul_one, mul_one, mul_one,
    Nat.cast_sub (Fin.le_def.mp hj.le), abs_of_pos ht, show v * (t * b) = v * b * t by ring] at h₁
  dsimp only
  rw [pow_zero, mul_one]
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (profile_pos _ _ _ _).le)
  exact (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)

/-- The velocity obstruction in units of integrated strength for the
stretched-exponential kernel. It already applies to static qubits. -/
theorem speed_le_of_pair_cone (ha : 0 < a) (hα : 0 < α) (hα' : α ≤ 1) (hv : 0 ≤ v)
    (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (Φ : Interaction (fun _ : Fin (n + 1) ↦ Bool) (chainBond n))
      {b : ℝ}, (∀ i, (Φ.term i).IsHermitian) → 0 ≤ b →
      HasDecayBound (pathGraph (n + 1)) (chainBond n) Φ.multiWeight
        (stretchedDecayFunction c α 0) b → ∀ t : ℝ,
      HasLinearCone (pathGraph (n + 1)) (fun _ ↦ Bool) (heisenbergEvolution Φ.hamiltonian t)
        a α v C (|t| * b)) :
    speed (limitTilt a α) ≤ v * pairFactor c := by
  have hb := (pairFactor_pos c).le
  refine speed_le_of_stringBound ha hα hα' (mul_nonneg hv hb) (le_max_left _ C)
    (p := 0) fun n ↦ stringBound_of_cone hC ?_
  exact h n (chain (weights n)) (isHermitian_chain _) hb
    (Interaction.hasDecayBound_multiWeight (hasDecayBound_weights n c hα))

end ManyBody.SpinTransfer
