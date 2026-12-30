/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.OptimalCollar
public import QICLean.ManyBody.Sites.Lattice.CutBudget

/-!
# Surface cost of exponentially accurate corrections

The support factor is the exact unit capacity of the cut. One can also
supply any upper bound on this capacity. Couplings on a single site are
absent from both the cost and the propagation speed.
-/

@[expose] public section

open Matrix Real Telegraph SineStrip
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {Γ D : Finset V}
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T} {i : ι}
  {m : ℝ} {c : V → ℂ} {z : ι → ℂ} {w : ι → ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

variable [Fintype ι] {I I₁ I₂ : Finset ι} {G : SimpleGraph V} {W : ℕ → ℝ}
  {l : ℕ} {v M L r κ δ E τ : ℝ} {μ : Window τ}
  {U : ι → Finset V} {P : Matrix (Config X) (Config X) ℂ}

variable {B₁ B₂ : Finset V} {K K₁ K₂ : Matrix (Config X) (Config X) ℂ}

variable {R : ℕ} {C S A B J k N e : ℝ} {D₁ D₂ : Finset V}

omit [Fintype V] in
/-- Merge the budgets for sites away from the entry and for the entry itself. -/
theorem siteBudget_add {a : ι → ℝ}
    (h₁ : ∀ x, ∑ i with x ∈ T i, ((T i).card - 1 : ℝ) * a i ≤ A)
    (h₂ : ∀ x, ∑ i with x ∈ T i, a i ≤ B) (x : V) :
    ∑ i with x ∈ T i, (T i).card * a i ≤ A + B := by
  simpa only [sub_mul, one_mul, Finset.sum_sub_distrib, sub_add_cancel] using
    add_le_add (h₁ x) (h₂ x)

omit [Fintype V] in
/-- Any support-size weighted budget controls both types of cut strength. -/
theorem cutMoments_le_of_capacity [Finite V] (hw : ∀ i, 0 ≤ w i) (hJ : 0 ≤ J)
    (hj : ∀ x, ∑ i with x ∈ T i, (T i).card * w i ≤ J)
    (hC : cutCapacity T Γ 1 ≤ C) :
    cutMoment T Γ w 1 ≤ J * C / 2 ∧
      cutMoment T Γ (fun i ↦ (T i).card * w i) 1 ≤ J * C := by
  have h := (cutMoment_le_mul_cutCapacity Γ
    (fun i ↦ mul_nonneg (Nat.cast_nonneg (T i).card) (hw i)) hJ hj).trans
      (mul_le_mul_of_nonneg_left hC hJ)
  exact ⟨(cutMoment_one_le_two hw Γ).trans ((le_div_iff₀' zero_lt_two).mpr
    ((two_mul_cutMoment_two_le _ _ _ hw).trans h)), h⟩

namespace IsOnSiteObservable

/-- Corrections with norm and error at most linear in the cut capacity.
The first moment uses `B` and the size-weighted one uses `A+B`. -/
theorem surface_corrections
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (hA : 0 < A) (hB : 0 ≤ B)
    (h₁ : ∀ x, ∑ i with x ∈ T i, ((T i).card - 1 : ℝ) * Φ.multiWeight i ≤ A)
    (h₂ : ∀ x, ∑ i with x ∈ T i, Φ.multiWeight i ≤ B)
    (hC : cutCapacity T Γ 1 ≤ C)
    (hκ : 0 ≤ κ) (hκ' : κ < 1) (l : ℕ)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    HasChargeCorrections q Γ (graphNeighborhood G B₁ l) (graphNeighborhood G B₂ l)
      (kernelProjection (Φ.hamiltonian - (E : ℂ) • 1))
      (durationCost δ κ * (2 * m * (B * C)))
      (collarError δ A B κ m (B * C) ((A + B) * C) ((↑(l + 1) : ℝ) / R)) := by
  have hS := (cutMoments_le_of_capacity Φ.multiWeight_nonneg (add_nonneg hA.le hB)
    (siteBudget_add h₁ h₂) hC).2
  have h := (cutMoment_le_mul_cutCapacity Γ Φ.multiWeight_nonneg hB h₂).trans
    (mul_le_mul_of_nonneg_left hC hB)
  exact hq.split_range_corrections hc hm hm₀ hH hgap hδ hR₀ hR hA hB h₁ h₂ h hS hκ hκ' l hgeo

/-- A single weighted site budget suffices without any arity bound. -/
theorem total_corrections
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (hJ : 0 < J)
    (hj : ∀ x, ∑ i with x ∈ T i, (T i).card * Φ.multiWeight i ≤ J)
    (hC : cutCapacity T Γ 1 ≤ C)
    (hκ : 0 ≤ κ) (hκ' : κ < 1) (l : ℕ)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    HasChargeCorrections q Γ (graphNeighborhood G B₁ l) (graphNeighborhood G B₂ l)
      (kernelProjection (Φ.hamiltonian - (E : ℂ) • 1))
      (durationCost δ κ * (2 * m * (J * C / 2)))
      (collarError δ J 0 κ m (J * C / 2) (J * C) ((↑(l + 1) : ℝ) / R)) := by
  obtain ⟨h₁, h₂⟩ := cutMoments_le_of_capacity Φ.multiWeight_nonneg hJ.le hj hC
  exact hq.range_corrections hc hm hm₀ hH hgap hδ hJ le_rfl
    (.range_total δ Φ.multiWeight_nonneg hR₀ hR hj) h₁ h₂ hκ hκ' l hgeo

end IsOnSiteObservable

end ManyBody
