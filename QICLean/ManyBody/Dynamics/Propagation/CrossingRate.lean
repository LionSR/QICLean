/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.CrossingStep

/-!
# The cost of exiting an interaction support

Charge a step to the sites of its departure boundary. The source is paid once
while the cost of leaving a multi-site support controls the growth rate. This
separates sparse initial cuts from uniform bounds on the subsequent propagation.
-/

@[expose] public section

open Matrix Real Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V κ : Type*} [Fintype κ] {T : κ → Finset V} {Z S Y : Finset V}
  {p a : κ → ℝ} {w : V → ℝ} {b k L c : ℝ}

open scoped Classical in
/-- Total strength through `x` of terms leaving `Z`. For a boundary site
this drops on-site fields and every interaction contained in `Z`. -/
noncomputable def exitStrength (T : κ → Finset V) (a : κ → ℝ) (Z : Finset V) (x : V) : ℝ :=
  ∑ i with x ∈ T i ∧ ¬T i ⊆ Z, a i

/-- A uniform budget on the sites of one boundary. -/
def HasExitBound (T : κ → Finset V) (a : κ → ℝ) (Z : Finset V) (b : ℝ) : Prop :=
  ∀ x ∈ interactionBoundary T Z, exitStrength T a Z x ≤ b

open scoped Classical in
/-- Bound every exit strength by a sum over multi-site terms. -/
theorem HasExitBound.of_site (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ x, ∑ i with x ∈ T i ∧ 1 < (T i).card, a i ≤ b) (Z : Finset V) :
    HasExitBound T a Z b := by
  intro x hx
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ ha i)) (hb x)
  intro i hi
  obtain ⟨hi', hx', hn⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi', hx', one_lt_card_of_crossing
    (not_disjoint_iff.mpr ⟨x, interactionBoundary_subset _ _ hx, hx'⟩) hn⟩

/-- Each crossed support can be charged to an actual boundary site. -/
theorem crossingLoad_le_exitStrength (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ x, 0 ≤ w x) (hL : 0 ≤ L)
    (hl : ∀ i, ∀ x ∈ T i, x ∈ Z → p i ≤ L * w x) :
    crossingLoad T a p Z ≤
      L * ∑ x ∈ interactionBoundary T Z, w x * exitStrength T a Z x := by
  classical
  unfold exitStrength
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  have hn (i : κ) (x : V) (_ : x ∈ interactionBoundary T Z) :
      0 ≤ if x ∈ T i ∧ ¬T i ⊆ Z then L * (w x * a i) else 0 :=
    ite_nonneg (mul_nonneg hL (mul_nonneg (hw x) (ha i))) le_rfl
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (subset_univ (crossingTerms T Z)) (fun i _ _ ↦ sum_nonneg (hn i)))
  intro i hi
  obtain ⟨hs, hd⟩ := mem_crossingTerms_iff_not.mp hi
  obtain ⟨x, hx, hi⟩ := not_disjoint_iff.mp
    (not_disjoint_interactionBoundary (fun h ↦ hd h.symm) hs)
  refine (mul_le_mul_of_nonneg_left (hl i x hi (interactionBoundary_subset _ _ hx))
    (ha i)).trans ?_
  refine le_trans ?_ (single_le_sum (hn i) hx)
  rw [ite_eq_left (And.intro hi hs)]
  exact le_of_eq (by ring)

/-- Budget form of the boundary estimate. -/
theorem HasExitBound.crossingLoad_le (hb : HasExitBound T a Z b) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ x, 0 ≤ w x) (hL : 0 ≤ L)
    (hl : ∀ i, ∀ x ∈ T i, x ∈ Z → p i ≤ L * w x) :
    crossingLoad T a p Z ≤ L * b * ∑ x ∈ interactionBoundary T Z, w x := by
  refine (crossingLoad_le_exitStrength ha hw hL hl).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  rw [mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (hb x hx) (hw x)

variable [DecidableEq V]

/-- Outside the target, use the weighted boundary of the next support.
Inside the target the unitary bound suffices. -/
noncomputable def crossingPotential (T : κ → Finset V) (Y : Finset V) (w : V → ℝ)
    (k : ℝ) (i : κ) : ℝ :=
  if Disjoint (T i) Y then (∑ x ∈ interactionBoundary T (T i), w x) / k else 1

omit [Fintype κ] in
theorem crossingPotential_nonneg (hw : ∀ x, 0 ≤ w x) (hk : 0 < k) (i : κ) :
    0 ≤ crossingPotential T Y w k i :=
  ite_nonneg (div_nonneg (sum_nonneg fun x _ ↦ hw x) hk.le) zero_le_one

theorem crossingLoad_potential_le (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ x, 0 ≤ w x) (hL : 0 ≤ L) (hk : 0 < k)
    (hl : ∀ i, ∀ x ∈ T i, x ∉ Y → crossingPotential T Y w k i ≤ L * w x)
    {j : κ} (hd : Disjoint (T j) Y) (hb : HasExitBound T a (T j) b) :
    crossingLoad T a (crossingPotential T Y w k) (T j) ≤
      k * L * b * crossingPotential T Y w k j := by
  refine (hb.crossingLoad_le ha hw hL
    (fun i x hx hx' ↦ hl i x hx (disjoint_left.mp hd hx'))).trans_eq ?_
  rw [crossingPotential, ite_eq_left hd]
  field_simp

variable {n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕]
  {U : ℝ → Matrix n n ℂ} {A B : Matrix n n ℂ}

/-- **Lieb–Robinson bound with a separate budget for the initial cut.**
The velocity needs exit budgets only at interaction supports away from the target. -/
theorem norm_heisenberg_commutator_le_exit {Φ : LocalInteraction 𝓡 T}
    (hH : ∀ i, (Φ.term i).IsHermitian) (hw : ∀ x, 0 ≤ w x) (hL : 0 ≤ L) (hk : 0 < k)
    (hl : ∀ i, ∀ x ∈ T i, x ∉ Y → crossingPotential T Y w k i ≤ L * w x)
    (hb : 0 ≤ b) (hstep : ∀ i, 1 < (T i).card → Disjoint (T i) Y →
      HasExitBound T (fun j ↦ ‖Φ.term j‖) (T i) b)
    (hfirst : HasExitBound T (fun j ↦ ‖Φ.term j‖) S (c * b))
    (hd : Disjoint S Y) (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 Y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * (‖A‖ * ‖B‖) * (c * (∑ x ∈ interactionBoundary T S, w x) / k) *
        (exp (2 * (k * L * b) * |t|) - 1) := by
  refine norm_heisenberg_commutator_le_of_crossing hH
    (crossingPotential_nonneg (T := T) (Y := Y) hw hk)
    (fun i hi ↦ (ite_eq_right hi).ge) (by positivity)
    (fun i hi hi' ↦ crossingLoad_potential_le (fun j ↦ norm_nonneg _) hw hL hk hl hi'
      (hstep i hi hi')) ?_ hd hA hB t
  refine (hfirst.crossingLoad_le (fun j ↦ norm_nonneg _) hw hL
    (fun i x hx hx' ↦ hl i x hx (disjoint_left.mp hd hx'))).trans_eq ?_
  field_simp

end ManyBody
