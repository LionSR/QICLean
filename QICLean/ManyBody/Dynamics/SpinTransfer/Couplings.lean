/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Strings
public import QICLean.ManyBody.Dynamics.SpinTransfer.Rotation
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import Mathlib.Tactic.Linarith

/-!
# A uniformly local spin chain with prescribed angular speeds

A single term weighs half its angular speed. The site budget is thus
at most the maximum absolute speed. For an off-diagonal pair only one
term can contribute.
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

open SimpleGraph

/-- Nearest-neighbor rotation Hamiltonian on a chain of `n+1` qubits. -/
noncomputable def chain (w : Fin n → ℝ) : Interaction Spins (chainBond n) where
  term i := w i • cliffordPlane stringOp i.castSucc i.succ
  mem i := by
    rw [← Complex.coe_smul]
    exact Subalgebra.smul_mem _ (plane_mem i) _

theorem hamiltonian_chain (w : Fin n → ℝ) :
    (chain w).hamiltonian = generator stringOp w := rfl

theorem isHermitian_chain (w : Fin n → ℝ) (i : Fin n) : ((chain w).term i).IsHermitian :=
  ((clifford n).isHermitian_plane (show i.castSucc ≠ i.succ by simp [Fin.ext_iff])).smul
    (k := w i) (by simp [IsSelfAdjoint])

theorem norm_chain_term (w : Fin n → ℝ) (i : Fin n) : ‖(chain w).term i‖ = |w i| / 2 := by
  rw [chain, norm_smul, (clifford n).norm_plane, Real.norm_eq_abs, mul_one_div]

private theorem edist_chain {i : Fin n} {x y : Site} (hx : x ∈ chainBond n i)
    (hy : y ∈ chainBond n i) (h : x ≠ y) :
    (pathGraph (n + 1)).edist x y = 1 := by
  simp only [chainBond, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ] at hx hy
  rw [pathGraph_edist, show Nat.dist x.val y.val = 1 by
    rw [Nat.dist]; rw [Ne, Fin.ext_iff] at h; omega, Nat.cast_one]

private theorem card_incident (x : Site) : (univ.filter fun i ↦ x ∈ chainBond n i).card ≤ 2 := by
  have he : (univ.filter fun i ↦ x ∈ chainBond n i) =
      (univ.filter fun i : Fin n ↦ x = i.castSucc) ∪ (univ.filter fun i : Fin n ↦ x = i.succ) := by
    ext i
    simp [chainBond]
  rw [he]
  refine (card_union_le _ _).trans (show _ ≤ 1 + 1 from Nat.add_le_add
    (card_le_one.mpr ?_) (card_le_one.mpr ?_))
  · exact fun i hi j hj ↦ Fin.castSucc_injective _ ((mem_filter.mp hi).2.symm.trans
      (mem_filter.mp hj).2)
  exact fun i hi j hj ↦ Fin.succ_injective _ ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

variable {w : Fin n → ℝ} {J b c α : ℝ}

theorem uniformlyLocal (hJ : 0 ≤ J) (hw : ∀ i, |w i| ≤ J) :
    IsUniformlyLocal (pathGraph (n + 1)) (chain w) 1 2 J 2 0 where
  nonempty i := ⟨i.castSucc, by simp [chainBond]⟩
  edist_le i x hx y hy := by
    by_cases h : x = y
    · simp [h]
    simp [edist_chain hx hy h]
  card_le i := by simp [chainBond, Finset.card_insert_of_notMem, Fin.ext_iff]
  sum_norm_le x := by
    refine (sum_le_card_nsmul _ _ (J / 2) fun i _ ↦ ?_).trans ?_
    · rw [norm_chain_term]
      gcongr
      exact hw _
    rw [nsmul_eq_mul]
    have hc : ((univ.filter fun i ↦ x ∈ chainBond n i).card : ℝ) ≤ 2 := by
      exact_mod_cast card_incident x
    exact (mul_le_mul_of_nonneg_right hc (div_nonneg hJ zero_le_two)).trans (by linarith)
  card_sphere_le x d := by
    rw [pow_zero, mul_one]
    exact_mod_cast pathGraph_card_sphere_le_two _ x d

/-- Cost of bounding a nearest-neighbor chain by a pure stretched
exponential. For `c ≤ log 2` the pair condition costs nothing extra. -/
noncomputable def pairFactor (c : ℝ) : ℝ := max 1 (Real.exp c / 2)

theorem one_le_pairFactor (c : ℝ) : 1 ≤ pairFactor c := le_max_left _ _

theorem pairFactor_pos (c : ℝ) : 0 < pairFactor c := zero_lt_one.trans_le (one_le_pairFactor c)

theorem hasDecayBound_chain (hJ : 0 ≤ J) (hw : ∀ i, |w i| ≤ J) (c : ℝ) (hα : 0 < α) :
    HasDecayBound (pathGraph (n + 1)) (chainBond n) (fun i ↦ ‖(chain w).term i‖)
      (stretchedDecayFunction c α 0) (J * pairFactor c) := by
  intro x y
  by_cases he : x = y
  · subst y
    simp only [and_self, edist_self]
    have h₀ := stretchedDecayFunction_natCast c α 0 0
    simp only [Nat.cast_zero, Real.zero_rpow hα.ne', mul_zero, neg_zero, Real.exp_zero,
      zero_add, Real.rpow_zero, div_one] at h₀
    rw [h₀, mul_one]
    exact ((uniformlyLocal hJ hw).sum_norm_le x).trans
      (le_mul_of_one_le_right hJ (one_le_pairFactor c))
  let s := univ.filter fun i ↦ x ∈ chainBond n i ∧ y ∈ chainBond n i
  rcases s.eq_empty_or_nonempty with hs | ⟨i, hi⟩
  · change ∑ j ∈ s, _ ≤ _
    rw [hs, sum_empty]
    exact mul_nonneg (mul_nonneg hJ (pairFactor_pos c).le) (stretchedDecayFunction_nonneg _ _ _ _)
  have hm := (mem_filter.mp hi).2
  have h₁ : s = {i} := by
    ext j
    refine ⟨fun hj ↦ mem_singleton.mpr ?_, fun hj ↦ (mem_singleton.mp hj).symm ▸ hi⟩
    simp only [s, mem_filter, chainBond, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ] at hi hj
    rw [Fin.ext_iff] at he
    apply Fin.ext
    omega
  have hf := stretchedDecayFunction_natCast c α 0 1
  simp only [Nat.cast_one, Real.one_rpow, mul_one, Real.rpow_zero, div_one] at hf
  change ∑ j ∈ s, _ ≤ _
  rw [h₁, sum_singleton, norm_chain_term, edist_chain hm.1 hm.2 he, hf, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ J / 2 * Real.exp c := by gcongr; exact hw _
    _ = J * (Real.exp c / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hJ

/-- Normalized binomial chain with fixed incident budget one. -/
noncomputable def weights (n : ℕ) (i : Fin n) : ℝ :=
  (((n : ℝ) + 1) / 2)⁻¹ * spinWeight n i

theorem abs_weights_le (i : Fin n) : |weights n i| ≤ 1 := by
  have h : 0 < ((n : ℝ) + 1) / 2 := by positivity
  rw [weights, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr h.le) (spinWeight_nonneg _ _)),
    inv_mul_le_iff₀ h, mul_one]
  exact spinWeight_le i

theorem uniformlyLocal_weights (n : ℕ) :
    IsUniformlyLocal (pathGraph (n + 1)) (chain (weights n)) 1 2 1 2 0 :=
  uniformlyLocal zero_le_one abs_weights_le

theorem hasDecayBound_weights (n : ℕ) (c : ℝ) (hα : 0 < α) :
    HasDecayBound (pathGraph (n + 1)) (chainBond n) (fun i ↦ ‖(chain (weights n)).term i‖)
      (stretchedDecayFunction c α 0) (pairFactor c) := by
  simpa using hasDecayBound_chain (n := n) zero_le_one abs_weights_le c hα

end ManyBody.SpinTransfer
