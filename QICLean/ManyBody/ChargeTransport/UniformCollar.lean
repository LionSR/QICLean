/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.SurfaceCollar
public import QICLean.ManyBody.Dynamics.UniformlyLocal

/-!
# Gapped charge corrections for a uniformly local family

The constants are explicit. The joint norm is bounded uniformly in
the collar width and the error is exponential in that width. Both
are at most linear in the cut capacity, bounded by half the system
size on every graph. No sphere growth bound enters the constants.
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

/-- Explicit linear prefactor, retaining any proper fraction `κ`
of the optimized correlation exponent. -/
theorem IsOnSiteObservable.arity_corrections
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (hk : 1 < k) (hB : 0 < B)
    (hcard : ∀ i, 0 < Φ.multiWeight i → ((T i).card : ℝ) ≤ k)
    (h₂ : ∀ x, ∑ i with x ∈ T i, Φ.multiWeight i ≤ B)
    (hC : cutCapacity T Γ 1 ≤ C)
    (hκ : 0 ≤ κ) (hκ' : κ < 1) (l : ℕ)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    HasChargeCorrections q Γ (graphNeighborhood G B₁ l) (graphNeighborhood G B₂ l)
      (kernelProjection (Φ.hamiltonian - (E : ℂ) • 1))
      (durationCost δ κ * (2 * m * (B * C)))
      (4 * m * B * C * (2 / δ + k / rangeCost δ ((k - 1) * B) B) *
        exp (-(κ * rangeRate δ ((k - 1) * B) B * ((↑(l + 1) : ℝ) / R)))) := by
  have hA := mul_pos (sub_pos.mpr hk) hB
  have h₁ := moving_cost_le Φ.multiWeight_nonneg hk.le hcard h₂
  have h := hq.surface_corrections hc hm hm₀ hH hgap hδ hR₀ hR hA hB.le h₁ h₂ hC hκ hκ' l hgeo
  refine h.mono (Finset.Subset.refl _) (Finset.Subset.refl _) le_rfl ?_
  unfold collarError
  refine (mul_le_mul_of_nonneg_left (add_le_add_left (min_le_left _ _) _)
    (by positivity)).trans_eq ?_
  ring

variable {vR kg : ℕ} {Kg : ℝ}

/-- **Exponential fluctuation correction for uniformly local spin systems**,
with only a global conservation law. Works on the entire ground space.
Take `B` to be any positive uniform upper bound on the local strength. -/
theorem IsUniformlyLocal.exponential_corrections
    (hΦ : IsUniformlyLocal G Φ R vR B Kg kg) (hB : 0 < B)
    (hq : IsOnSiteObservable q) (hc : Commute Φ.hamiltonian (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 < δ)
    (hκ : 0 ≤ κ) (hκ' : κ < 1) (l : ℕ)
    (hgeo : ∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) :
    let k := max (vR : ℝ) 2
    let C := cutCapacity T Γ 1
    HasChargeCorrections q Γ (graphNeighborhood G B₁ l) (graphNeighborhood G B₂ l)
      (kernelProjection (Φ.hamiltonian - (E : ℂ) • 1))
      (durationCost δ κ * (2 * m * (B * C)))
      (4 * m * B * C * (2 / δ + k / rangeCost δ ((k - 1) * B) B) *
        exp (-(κ * rangeRate δ ((k - 1) * B) B * ((↑(l + 1) : ℝ) / (max R 1 : ℕ))))) := by
  intro k C
  refine hq.arity_corrections hc hm hm₀ hH hgap hδ (lt_of_lt_of_le Nat.one_pos
    (le_max_right R 1)) ?_ (lt_of_lt_of_le one_lt_two (le_max_right _ _))
    hB ?_ ?_ (show cutCapacity T Γ 1 ≤ C from le_rfl) hκ hκ' l hgeo
  · exact fun i x hx y hy ↦ (hΦ.edist_le i x hx y hy).trans
      (Nat.cast_le.mpr (le_max_left _ _))
  · exact fun i _ ↦ (Nat.cast_le.mpr (hΦ.card_le i)).trans (le_max_left _ _)
  · exact fun x ↦ (Finset.sum_le_sum fun i _ ↦ Φ.multiWeight_le i).trans (hΦ.sum_norm_le x)

end ManyBody
