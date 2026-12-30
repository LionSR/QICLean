/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CollarVariance
public import QICLean.ManyBody.Dynamics.Propagation.RangeRate

/-!
# Exponentially accurate corrections at finite range

Use the optimized site moment for charges with a conserved total.
The speed budgets exclude on-site terms. The joint correction norm
does not depend on the requested accuracy. The estimates concern
the action on the entire ground space.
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

/-- Two neutral local corrections, with joint norm budget `N` and error
`e` on the original compression. The support regions need not be disjoint. -/
def HasChargeCorrections (q : V → Op) (Γ D₁ D₂ : Finset V) (P : Op) (N e : ℝ) : Prop :=
  ∃ K₁ K₂ : Op, IsNeutralOn q D₁ K₁ ∧ IsNeutralOn q D₂ K₂ ∧ ‖K₁‖ + ‖K₂‖ ≤ N ∧
    ‖(regionCharge q Γ - K₁ - K₂) * P - P * regionCharge q Γ * P‖ ≤ e

namespace HasChargeCorrections

theorem mono (h : HasChargeCorrections q Γ D₁ D₂ P N e) {N' e' : ℝ}
    (h₁ : D₁ ⊆ B₁) (h₂ : D₂ ⊆ B₂) (hN : N ≤ N') (he : e ≤ e') :
    HasChargeCorrections q Γ B₁ B₂ P N' e' := by
  obtain ⟨K₁, K₂, hk₁, hk₂, hn, ht⟩ := h
  exact ⟨K₁, K₂, ⟨supportedOperators_mono h₁ hk₁.mem, hk₁.isHermitian, hk₁.commute⟩,
    ⟨supportedOperators_mono h₂ hk₂.mem, hk₂.isHermitian, hk₂.commute⟩, hn.trans hN, ht.trans he⟩

theorem commutator (h : HasChargeCorrections q Γ D₁ D₂ P N e)
    (hq : IsOnSiteObservable q) (hP : IsStarProjection P) :
    ∃ K₁ K₂ : Op, IsNeutralOn q D₁ K₁ ∧ IsNeutralOn q D₂ K₂ ∧ ‖K₁‖ + ‖K₂‖ ≤ N ∧
      let Q := regionCharge q Γ - K₁ - K₂
      ‖Q * P - P * Q‖ ≤ e := by
  obtain ⟨K₁, K₂, h₁, h₂, hn, he⟩ := h
  have hh := ((hq.isHermitian_regionCharge Γ).sub h₁.isHermitian).sub h₂.isHermitian
  exact ⟨K₁, K₂, h₁, h₂, hn, (norm_commutator_le_sectorResidual hP hh _).trans he⟩

theorem variance {H : Op} (h : HasChargeCorrections q Γ D₁ D₂
    (kernelProjection (H - (E : ℂ) • 1)) N e) (hH : H.IsHermitian)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    (hline : groundSpace H E = Submodule.span ℂ {Ω}) :
    ∃ K₁ K₂ : Op, IsNeutralOn q D₁ K₁ ∧ IsNeutralOn q D₂ K₂ ∧ ‖K₁‖ + ‖K₂‖ ≤ N ∧
      vectorVariance Ω (regionCharge q Γ - K₁ - K₂) ≤ e ^ 2 := by
  obtain ⟨K₁, K₂, h₁, h₂, hn, he⟩ := h
  exact ⟨K₁, K₂, h₁, h₂, hn, vectorVariance_le_of_ground_residual hH hΩ hline he⟩

end HasChargeCorrections

/-- The parameter `r` is the separation in units of the interaction range. -/
noncomputable def collarError (δ A B κ m C S r : ℝ) :=
  4 * exp (-(κ * rangeRate δ A B * r)) * m *
    (min (2 * C / δ) √(S / δ) + S / rangeCost δ A B)

/-- The cut strength only sees multi-site terms. -/
theorem Interaction.cutMoment_multiWeight (Φ : Interaction X T) (Γ : Finset V)
    (g : ι → ℝ) (p : ℕ) :
    cutMoment T Γ (fun i ↦ g i * ‖Φ.term i‖) p =
      cutMoment T Γ (fun i ↦ g i * Φ.multiWeight i) p := by
  apply Finset.sum_congr rfl
  intro i hi
  have hk : 1 < (T i).card :=
    (Nat.mul_le_mul_left 2 (show 1 ≤ cutMultiplicity Γ (T i) from
      (cutMultiplicity_pos Γ _).mpr (mem_crossingTerms.mp hi))).trans
        (two_mul_cutMultiplicity_le _ _)
  simp only [Interaction.multiWeight, ite_eq_left hk]

namespace IsOnSiteObservable

/-- **Exponential accuracy in collar width**, with separate site budgets
for the moving and stationary parts of the propagation estimate. -/
theorem range_corrections
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hA : 0 < A) (hB : 0 ≤ B)
    (hM : HasSiteMoment G T Φ.multiWeight (rangeWeight δ A B R) (rangeCost δ A B))
    (hC : cutMoment T Γ Φ.multiWeight 1 ≤ C)
    (hS : cutMoment T Γ (fun i ↦ (T i).card * Φ.multiWeight i) 1 ≤ S)
    (hκ : 0 ≤ κ) (hκ' : κ < 1) (l : ℕ)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    HasChargeCorrections q Γ (graphNeighborhood G B₁ l) (graphNeighborhood G B₂ l)
      (kernelProjection (Φ.hamiltonian - (E : ℂ) • 1))
      (durationCost δ κ * (2 * m * C)) (collarError δ A B κ m C S ((↑(l + 1) : ℝ) / R)) := by
  have hc' : cutMoment T Γ (fun i ↦ ‖Φ.term i‖) 1 ≤ C := by
    have he := Φ.cutMoment_multiWeight Γ (fun _ ↦ 1) 1
    simp only [one_mul] at he
    exact he.trans_le hC
  have hs' := (Φ.cutMoment_multiWeight Γ (fun i ↦ (T i).card) 1).trans_le hS
  have hp := rangeCost_pos δ hA hB
  have he := hq.exists_ground_corrections hc hm
    (z := fun _ ↦ 0) (fun i ↦ show ‖Φ.term i - (0 : ℂ) • 1‖ ≤ ‖Φ.term i‖ by simp)
    hm₀ hH (rangeWeight_radial _ _ _ _) hp.le hM (by positivity) le_rfl
    hgap hδ hc' hs' hκ hκ' l hgeo
  rw [rangeWeight_pow hA, mul_div_mul_left S _ (by norm_num : (2 : ℝ) ≠ 0)] at he
  exact he

/-- Separate local budgets certify the optimized range estimate. -/
theorem split_range_corrections
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (hA : 0 < A) (hB : 0 ≤ B)
    (h₁ : ∀ x, ∑ i with x ∈ T i, ((T i).card - 1 : ℝ) * Φ.multiWeight i ≤ A)
    (h₂ : ∀ x, ∑ i with x ∈ T i, Φ.multiWeight i ≤ B)
    (hC : cutMoment T Γ Φ.multiWeight 1 ≤ C)
    (hS : cutMoment T Γ (fun i ↦ (T i).card * Φ.multiWeight i) 1 ≤ S)
    (hκ : 0 ≤ κ) (hκ' : κ < 1) (l : ℕ)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    HasChargeCorrections q Γ (graphNeighborhood G B₁ l) (graphNeighborhood G B₂ l)
      (kernelProjection (Φ.hamiltonian - (E : ℂ) • 1))
      (durationCost δ κ * (2 * m * C)) (collarError δ A B κ m C S ((↑(l + 1) : ℝ) / R)) :=
  hq.range_corrections hc hm hm₀ hH hgap hδ hA hB
    (.range_split δ (Φ.multiWeight_nonneg) hR₀ hR h₁ h₂) hC hS hκ hκ' l hgeo

end IsOnSiteObservable

end ManyBody
