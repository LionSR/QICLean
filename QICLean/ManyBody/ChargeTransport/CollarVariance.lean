/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CollarBound
public import QICLean.ManyBody.Hamiltonian.CorrectedSector
import QICLean.ManyBody.Hamiltonian.GroundFluctuation

/-!
# Surface estimates for the residual and the variance

Use the better of the current estimate and the quadratic fluctuation
estimate for the spectral term. Both reduce to the same two boundary
budgets as the norm and the cost of propagation.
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

namespace IsOnSiteObservable

variable {C S : ℝ}

/-- The transition out of the ground space is controlled by the smaller
of a first and a second moment estimate. -/
theorem norm_charge_transition_le
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hw : ∀ i, ‖Φ.term i - z i • 1‖ ≤ w i)
    (hm₀ : 0 ≤ m) (hH : Φ.hamiltonian.IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hC : cutMoment T Γ w 1 ≤ C)
    (hS : cutMoment T Γ (fun i ↦ (T i).card * w i) 1 ≤ S) :
    let P := kernelProjection (Φ.hamiltonian - (E : ℂ) • 1)
    ‖(1 - P) * regionCharge q Γ * P‖ ≤ m * min (2 * C / δ) √(S / δ) := by
  intro P
  have h₁ := (hgap.norm_ground_transition_le_commutator hH (regionCharge q Γ)).trans
    (hq.regionCharge_commutator_bounds hc hm Γ z).1
  have h₂ := hq.ground_regionCharge_le hc hm hH hgap hδ.le Γ z
  have hC' := (cutMoment_mono (T := T) hw Γ 1).trans hC
  have hw' : ∀ i, 0 ≤ w i := fun i ↦ (norm_nonneg _).trans (hw i)
  have hS' : 2 * cutMoment T Γ (fun i ↦ ‖Φ.term i - z i • 1‖) 2 ≤ S :=
    (mul_le_mul_of_nonneg_left (cutMoment_mono (T := T) hw Γ 2) zero_le_two).trans
      ((two_mul_cutMoment_two_le _ _ _ hw').trans hS)
  have hS₀ : 0 ≤ S := (cutMoment_nonneg (T := T)
    (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hw' i)) Γ 1).trans hS
  rw [mul_min_of_nonneg _ _ hm₀]
  apply le_min
  · rw [← mul_div_assoc, le_div_iff₀' hδ]
    exact h₁.trans ((mul_le_mul_of_nonneg_left hC' (by positivity : 0 ≤ 2 * m)).trans_eq
      (by ring))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀' hδ]
  exact h₂.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hS' (sq_nonneg m)))

/-- Two corrections with only the cut strength `C` and its support-size
weighted analogue `S` in their bounds. Both are uniform in the ground rank. -/
theorem exists_ground_corrections
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hw : ∀ i, ‖Φ.term i - z i • 1‖ ≤ w i)
    (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian) (hW : IsRadialWeight W)
    (hM : 0 ≤ M) (h : HasSiteMoment G T Φ.multiWeight W M) (hv : 0 < v) (hMv : 2 * M ≤ v)
    (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hC : cutMoment T Γ w 1 ≤ C)
    (hS : cutMoment T Γ (fun i ↦ (T i).card * w i) 1 ≤ S)
    (hκ : 0 ≤ κ) (hκ' : κ < 1) (l : ℕ)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    let P := kernelProjection (Φ.hamiltonian - (E : ℂ) • 1)
    ∃ K₁ K₂ : Op, IsNeutralOn q (graphNeighborhood G B₁ l) K₁ ∧
      IsNeutralOn q (graphNeighborhood G B₂ l) K₂ ∧
      ‖K₁‖ + ‖K₂‖ ≤ durationCost δ κ * (2 * m * C) ∧
      ‖(regionCharge q Γ - K₁ - K₂) * P - P * regionCharge q Γ * P‖ ≤
        4 * (1 / W (l + 1)) ^ (κ * stripPower δ v) * m *
          (min (2 * C / δ) √(S / δ) + 2 * S / v) := by
  intro P
  have hHerm := Φ.isHermitian_hamiltonian hH
  obtain ⟨K₁, K₂, h₁, h₂, hn, he⟩ := hq.exists_neutralCorrections hc hm hw hm₀
    hH hW hM h hv hMv (hgap.isLowEnergyPatch hHerm) hδ hκ hκ' l hgeo
  have hL := durationCost_pos hδ hκ'
  have ht := hq.norm_charge_transition_le hc hm hw hm₀ hHerm hgap hδ hC hS
  have := hW.pos (l + 1)
  refine ⟨K₁, K₂, h₁, h₂, hn.trans ?_, he.trans ?_⟩
  · gcongr
  rw [mul_assoc (4 * _) m]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_add]
  refine add_le_add ht ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hS
    (by positivity : 0 ≤ 2 * m)).trans_eq (by ring)) hv.le

/-- **Small variance on a ground line.** For an exponential weight
this estimate is exponential in the collar width. Local corrections
stay bounded as the width increases. -/
theorem exists_variance_corrections
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hw : ∀ i, ‖Φ.term i - z i • 1‖ ≤ w i)
    (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian) (hW : IsRadialWeight W)
    (hM : 0 ≤ M) (h : HasSiteMoment G T Φ.multiWeight W M) (hv : 0 < v) (hMv : 2 * M ≤ v)
    (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    (hline : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω})
    (hC : cutMoment T Γ w 1 ≤ C)
    (hS : cutMoment T Γ (fun i ↦ (T i).card * w i) 1 ≤ S)
    (hκ : 0 ≤ κ) (hκ' : κ < 1) (l : ℕ)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    ∃ K₁ K₂ : Op, IsNeutralOn q (graphNeighborhood G B₁ l) K₁ ∧
      IsNeutralOn q (graphNeighborhood G B₂ l) K₂ ∧
      ‖K₁‖ + ‖K₂‖ ≤ durationCost δ κ * (2 * m * C) ∧
      vectorVariance Ω (regionCharge q Γ - K₁ - K₂) ≤
        (4 * (1 / W (l + 1)) ^ (κ * stripPower δ v) * m *
          (min (2 * C / δ) √(S / δ) + 2 * S / v)) ^ 2 := by
  obtain ⟨K₁, K₂, h₁, h₂, hn, he⟩ := hq.exists_ground_corrections hc hm hw hm₀
    hH hW hM h hv hMv hgap hδ hC hS hκ hκ' l hgeo
  exact ⟨K₁, K₂, h₁, h₂, hn, vectorVariance_le_of_ground_residual (Φ.isHermitian_hamiltonian hH)
    hΩ hline he⟩

end IsOnSiteObservable

end ManyBody
