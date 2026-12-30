/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Confinement
import QICLean.ManyBody.Dynamics.GraphGrowth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Open boundary approximation at a prescribed exponential rate

For arbitrary signed nearest-neighbor angular speeds, let `J` bound
the incident Hamiltonian norm. At exponential rate `s` the speed is
`2 J sinh(s)/s`. The geometric prefactor is the total norm across the
cut divided by `J`. An interval has at most two boundary edges.
-/

@[expose] public section

open Matrix Finset SpinRotation
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.SpinTransfer

open Real

variable {n : ℕ}
local notation "Site" => Fin (n + 1)
local notation "Spins" => (fun _ : Site ↦ Bool)
local notation "Ω" => Config Spins
local notation "Op" => Matrix Ω Ω ℂ

variable {w : Fin n → ℝ} {S D : Finset (Fin (n + 1))}
  {q : Fin (n + 1) → ℝ} {K r J s : ℝ}
  {A B : Matrix (Config (fun _ : Fin (n + 1) ↦ Bool)) (Config (fun _ : Fin (n + 1) ↦ Bool)) ℂ}

open SimpleGraph

/-- Incident budget measured in Hamiltonian units, half the angular speeds. -/
def HasBudget (w : Fin n → ℝ) (J : ℝ) : Prop :=
  ∀ j, SpinRotation.row (fun i ↦ |w i|) j ≤ 2 * J

theorem hasBudget_iff : HasBudget w J ↔
    ∀ x, ∑ i with x ∈ chainBond n i, ‖(chain w).term i‖ ≤ J := by
  simp only [HasBudget, SpinRotation.row, chainBond, mem_insert, mem_singleton, norm_chain_term,
    ← sum_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm J]

theorem hasBudget_weights (n : ℕ) : HasBudget (weights n) 1 :=
  hasBudget_iff.mpr (uniformlyLocal_weights n).sum_norm_le

/-- Propagation factor before capping at the trivial norm bound. -/
noncomputable def amplification (s L l : ℝ) : ℝ :=
  (1 + exp s) * exp (-(s * l)) * (exp (2 * sinh s * L) - 1) / sinh s

theorem amplification_nonneg (hs : 0 < s) {L : ℝ} (hL : 0 ≤ L) (l : ℝ) :
    0 ≤ amplification s L l := by
  have h := sub_nonneg.mpr (Real.one_le_exp (by positivity : 0 ≤ 2 * sinh s * L))
  unfold amplification
  positivity

/-- Denominator-free boundary cost in Hamiltonian units. -/
noncomputable def cutNorm (w : Fin n → ℝ) (D : Finset Site) : ℝ :=
  ∑ i ∈ crossingTerms (chainBond n) D, ‖(chain w).term i‖

theorem HasBudget.cutNorm_compl_le (hw : HasBudget w J) (D : Finset Site) :
    cutNorm w Dᶜ ≤ D.card * J := by
  refine sum_weight_meeting_le_card_mul_budget _ _ (fun _ ↦ norm_nonneg _) _
    (hasBudget_iff.mp hw) _ _ fun i hi ↦ ?_
  obtain ⟨x, hx, hx'⟩ := (mem_crossingTerms.mp hi).2
  exact not_disjoint_iff.mpr ⟨x, hx, not_not.mp (fun h ↦ hx' (mem_compl.mpr h))⟩

theorem HasBudget.flux_linear (hw : HasBudget w J) (hs : 0 ≤ s) :
    HasFluxBound w (fun i ↦ s * i.val) (2 * J * sinh s) := by
  refine hasFluxBound_of_row hs (fun i ↦ ?_) hw
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rw [show s * (i.val + 1 : ℝ) - s * i.val = s by ring, abs_of_nonneg hs]

private theorem cost_linear (w : Fin n → ℝ) (D : Finset Site) (hs : 0 < s) (l : ℝ) :
    ∑ i ∈ crossingTerms (chainBond n) D,
      bondCost w (fun j ↦ s * j.val) (s * l) i =
      2 * cutNorm w D * (1 + exp s) * exp (-(s * l)) := by
  rw [cutNorm, Finset.mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [bondCost, norm_chain_term, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
    show s * (i.val + 1 : ℝ) - s * i.val = s by ring, abs_of_pos hs]
  ring

private theorem dist_le_of_edist {x y : Site} {l : ℕ}
    (hd : (l : ℕ∞) ≤ (pathGraph (n + 1)).edist x y) (hs : 0 < s) :
    s * l ≤ |s * x.val - s * y.val| := by
  rw [pathGraph_edist, Nat.cast_le] at hd
  rw [← mul_sub, abs_mul, abs_of_pos hs]
  apply mul_le_mul_of_nonneg_left _ hs.le
  rcases le_total x.val y.val with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub, ← Nat.cast_sub h]
    exact Nat.cast_le.mpr (by rw [Nat.dist] at hd; omega)
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)), ← Nat.cast_sub h]
  exact Nat.cast_le.mpr (by rw [Nat.dist] at hd; omega)

/-- A strict boundary estimate for the true dynamics on a subchain,
valid for every initial observable supported in that subchain. -/
theorem HasBudget.norm_sub_inside_le (hw : HasBudget w J) (hJ : 0 < J) (hs : 0 < s)
    (hSD : S ⊆ D) (hA : A ∈ supportedOperators Spins S) (l : ℕ)
    (hd : ∀ x ∈ S, ∀ y ∈ Dᶜ, (l : ℕ∞) ≤ (pathGraph (n + 1)).edist x y) (t : ℝ) :
    ‖heisenbergEvolution (chain w).hamiltonian t A -
      heisenbergEvolution ((chain w).partialHamiltonian (insideTerms (chainBond n) D)) t A‖ ≤
      ‖A‖ * (cutNorm w D / J) * amplification s (J * |t|) l := by
  have hq : Monotone (fun i : Site ↦ s * i.val) :=
    fun _ _ h ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hs.le
  refine (norm_sub_inside_le_of_flux (hw.flux_linear hs.le) (by positivity) hq hSD hA
    (fun _ ↦ s * l) (fun _ _ y _ hy x hx ↦
      dist_le_of_edist (hd x hx y (mem_compl.mpr hy)) hs) t).trans_eq ?_
  rw [cost_linear w D hs, amplification,
    show 2 * J * sinh s * |t| = 2 * sinh s * (J * |t|) by ring]
  field_simp

end ManyBody.SpinTransfer
