/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.SpinTransfer.Bond
public import QICLean.ManyBody.Dynamics.SpinTransfer.Removal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Localization by a cut in an inhomogeneous spin chain

Give sites a nondecreasing real coordinate `q`. Each removed bond pays
its own coupling, length and separation from the initial observable.
The bulk rate uses only the largest incident sum of `|w sinh(Δq)|`.
The approximating evolution uses the original internal couplings.
-/

@[expose] public section

open Matrix Finset SpinRotation Real
open scoped Matrix Matrix.Norms.L2Operator

namespace SpinRotation

variable {n : ℕ} {w : Fin n → ℝ} {q : Fin (n + 1) → ℝ} {K : ℝ}

/-- Distance to a chosen point can only decrease absolute increments. -/
theorem HasFluxBound.distance (h : HasFluxBound w q K) (z : ℝ) :
    HasFluxBound w (fun j ↦ |q j - z|) K := by
  intro j
  refine le_trans ?_ (h j)
  refine sum_le_sum fun i _ ↦ ?_
  rw [abs_mul, abs_mul, abs_sinh, abs_sinh]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply sinh_le_sinh.mpr
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le (q i.succ - z) (q i.castSucc - z)

end SpinRotation

namespace ManyBody.SpinTransfer

variable {n : ℕ} {w : Fin n → ℝ} {S D : Finset (Fin (n + 1))}
  {q : Fin (n + 1) → ℝ} {K r J s : ℝ}
  {A B : Matrix (Config (fun _ : Fin (n + 1) ↦ Bool)) (Config (fun _ : Fin (n + 1) ↦ Bool)) ℂ}
local notation "Site" => Fin (n + 1)
local notation "Spins" => (fun _ : Site ↦ Bool)

/-- Weight of one crossing bond at its own separation `r`. -/
noncomputable def bondCost (w : Fin n → ℝ) (q : Site → ℝ) (r : ℝ) (i : Fin n) : ℝ :=
  |w i| * (1 + exp |q i.succ - q i.castSucc|) * exp (-r)

/-- The commutator of an evolved observable and any bond separated
from it by distance `r` from one endpoint. -/
theorem norm_commutator_term_le_of_endpoint (h : HasFluxBound w q K) (hq : Monotone q)
    {i : Fin n} {y : Site} (hy : y ∈ chainBond n i) (hr : ∀ j ∈ S, r ≤ |q j - q y|)
    (hA : A ∈ supportedOperators Spins S) (t : ℝ) :
    let B := heisenbergEvolution (chain w).hamiltonian t A
    ‖(chain w).term i * B - B * (chain w).term i‖ ≤
      ‖A‖ * bondCost w q r i * exp (K * |t|) := by
  let U := univ.filter fun j ↦ |q j - q y| < r
  have hu (j : Site) : j ∈ U ↔ |q j - q y| < r := by simp [U]
  have hU : Set.OrdConnected (U : Set Site) := by
    constructor
    intro a ha b hb j hj
    apply (hu j).mpr
    have h₁ := (abs_lt.mp ((hu _).mp ha)).1
    have h₂ := (abs_lt.mp ((hu _).mp hb)).2
    exact abs_lt.mpr ⟨by linarith [hq hj.1], by linarith [hq hj.2]⟩
  have hd : Disjoint U S :=
    disjoint_left.mpr fun j hj hs ↦ ((hu _).mp hj).not_ge (hr _ hs)
  have ho (j : Site) (hj : j ∈ Uᶜ) : r ≤ |q j - q y| :=
    le_of_not_gt fun hlt ↦ (mem_compl.mp hj) ((hu _).mpr hlt)
  refine (norm_commutator_term_le (h.distance (q y)) hU hd ho hA i t).trans_eq ?_
  simp only [chainBond, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl <;>
    simp only [sub_self, abs_zero, zero_sub, bondCost, exp_sub, div_eq_mul_inv, exp_neg]
  · ring
  rw [abs_sub_comm (q i.castSucc)]
  ring

/-- Open-boundary evolution. Each cut edge may have a different distance
certificate supplied from its exterior endpoint. -/
theorem norm_sub_inside_le_of_flux (h : HasFluxBound w q K) (hK : 0 < K) (hq : Monotone q)
    (hSD : S ⊆ D) (hA : A ∈ supportedOperators Spins S) (ρ : Fin n → ℝ)
    (hr : ∀ i ∈ crossingTerms (chainBond n) D, ∀ y ∈ chainBond n i, y ∉ D →
      ∀ j ∈ S, ρ i ≤ |q j - q y|) (t : ℝ) :
    ‖heisenbergEvolution (chain w).hamiltonian t A -
      heisenbergEvolution ((chain w).partialHamiltonian (insideTerms (chainBond n) D)) t A‖ ≤
      ‖A‖ * (∑ i ∈ crossingTerms (chainBond n) D, bondCost w q (ρ i) i) *
        ((exp (K * |t|) - 1) / K) := by
  refine (Interaction.norm_sub_inside_le_exp (isHermitian_chain w)
    (supportedOperators_mono hSD hA) (fun i ↦ ‖A‖ * bondCost w q (ρ i) i / K)
    (c := K) ?_ t).trans_eq ?_
  · intro i hi s
    obtain ⟨y, hy, hy'⟩ := (mem_crossingTerms.mp hi).2
    rw [div_mul_cancel₀ _ hK.ne']
    exact norm_commutator_term_le_of_endpoint h hq hy (hr i hi y hy hy') hA s
  rw [← sum_div, ← Finset.mul_sum]
  ring

end ManyBody.SpinTransfer
