/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CutCurrent
public import QICLean.ManyBody.Hamiltonian.SpatialCorrection

/-!
# Localizing the charge fluctuations by open-boundary evolution

A current is assigned a collar containing its support, with the
choice of collar free for each term. A common collar retains all
cancellations between the individual currents. If each term conserves
the total charge, the localized corrections are neutral exactly.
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

/-- Local fluctuation operator of a group of terms. The minus sign
converts the outgoing current to the derivative of the charge. -/
noncomputable def collarFluctuation (Φ : Interaction X T) (μ : Window τ)
    (q : V → Op) (Γ : Finset V) (U : ι → Finset V) (I : Finset ι) : Op :=
  ∑ i ∈ I, Φ.localPrimitive μ (U i) (-chargeCurrent Φ (regionCharge q) Γ i)

theorem collarFluctuation_union [DecidableEq ι] (hI : Disjoint I₁ I₂) :
    collarFluctuation Φ μ q Γ U (I₁ ∪ I₂) =
      collarFluctuation Φ μ q Γ U I₁ + collarFluctuation Φ μ q Γ U I₂ :=
  Finset.sum_union hI

/-- For a common collar, one can integrate the net current in a single step. -/
theorem collarFluctuation_eq_of_const (hU : ∀ i ∈ I, U i = D) :
    collarFluctuation Φ μ q Γ U I =
      Φ.localPrimitive μ D (∑ i ∈ I, -chargeCurrent Φ (regionCharge q) Γ i) := by
  unfold collarFluctuation Interaction.localPrimitive
  rw [Window.integrated_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hU i hi]

theorem norm_collarFluctuation_le_of_const (hH : ∀ i, (Φ.term i).IsHermitian)
    (hU : ∀ i ∈ I, U i = D) :
    ‖collarFluctuation Φ μ q Γ U I‖ ≤
      μ.avg (fun t ↦ |t|) * ‖∑ i ∈ I, chargeCurrent Φ (regionCharge q) Γ i‖ := by
  rw [collarFluctuation_eq_of_const hU, Finset.sum_neg_distrib]
  exact (Interaction.norm_localPrimitive_le μ hH _ _).trans_eq (by rw [norm_neg])

theorem norm_collarFluctuation_le (hH : ∀ i, (Φ.term i).IsHermitian) :
    ‖collarFluctuation Φ μ q Γ U I‖ ≤
      μ.avg (fun t ↦ |t|) * ∑ i ∈ I, ‖chargeCurrent Φ (regionCharge q) Γ i‖ := by
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ ↦ ?_
  exact (Interaction.norm_localPrimitive_le μ hH (U i) _).trans_eq (by rw [norm_neg])

namespace IsOnSiteObservable

theorem collarFluctuation_mem (hq : IsOnSiteObservable q)
    (hU : ∀ i ∈ I, T i ⊆ U i) (hD : ∀ i ∈ I, U i ⊆ D) :
    collarFluctuation Φ μ q Γ U I ∈ supportedOperators X D :=
  sum_mem fun i hi ↦ supportedOperators_mono (hD i hi)
    (Φ.localPrimitive_mem μ (neg_mem (hq.chargeCurrent_mem Γ i)) (hU i hi))

theorem isHermitian_collarFluctuation (hq : IsOnSiteObservable q)
    (hH : ∀ i, (Φ.term i).IsHermitian) :
    (collarFluctuation Φ μ q Γ U I).IsHermitian :=
  isSelfAdjoint_sum _ fun i _ ↦ Interaction.isHermitian_localPrimitive μ hH _
    (isHermitian_chargeCurrent hH (hq.isHermitian_regionCharge Γ) i).neg

theorem commute_collarFluctuation
    (hq : IsOnSiteObservable q) (hc : ∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) :
    Commute (collarFluctuation Φ μ q Γ U I) (regionCharge q Finset.univ) :=
  Commute.sum_left _ _ _ fun i _ ↦ Interaction.commute_localPrimitive μ hc _
    (hq.commute_chargeCurrent (hc i) Γ).neg_left

theorem norm_collarFluctuation_le_cut
    (hq : IsOnSiteObservable q) (hc : ∀ i, Commute (Φ.term i) (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hw : ∀ i, ‖Φ.term i - z i • 1‖ ≤ w i)
    (hm₀ : 0 ≤ m) (hH : ∀ i, (Φ.term i).IsHermitian)
    (ht : μ.avg (fun t ↦ |t|) ≤ L) (Γ : Finset V) (U : ι → Finset V) (I : Finset ι) :
    ‖collarFluctuation Φ μ q Γ U I‖ ≤ L * (2 * m * cutMoment T Γ w 1) :=
  (norm_collarFluctuation_le hH).trans (mul_le_mul ht
    (hq.sum_norm_chargeCurrent_le hc hm hw hm₀ _ _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    ((μ.avg_nonneg fun _ _ ↦ abs_nonneg _).trans ht))

/-- Control of the entire ground-space action. The localization
prefactor is a cut sum of source sizes, with no volume term. -/
theorem collarFluctuation_le
    (hq : IsOnSiteObservable q) (hc : ∀ i, Commute (Φ.term i) (regionCharge q Finset.univ))
    (hm : ∀ x, ‖q x - c x • 1‖ ≤ m) (hw : ∀ i, ‖Φ.term i - z i • 1‖ ≤ w i)
    (hm₀ : 0 ≤ m)
    (hH : ∀ i, (Φ.term i).IsHermitian) (hW : IsRadialWeight W)
    (hM : 0 ≤ M) (h : HasSiteMoment G T Φ.multiWeight W M) (hv : 0 < v) (hMv : 2 * M ≤ v)
    (hP : IsStarProjection P) (hr : 0 ≤ r)
    (hf : μ.HasFilterBounds Φ.hamiltonian P v L (r * W (l + 1)) r)
    (hcross : ∀ i, i ∉ I → T i ⊆ Γ ∨ Disjoint (T i) Γ)
    (hU : ∀ i ∈ I, graphNeighborhood G (T i) l ⊆ U i) :
    ‖(regionCharge q Γ - collarFluctuation Φ μ q Γ U I) * P - P * regionCharge q Γ * P‖ ≤
      r * (‖(1 - P) * regionCharge q Γ * P‖ +
        2 * m * cutMoment T Γ (fun i ↦ (T i).card * w i) 1 / v) := by
  refine (Interaction.localPrimitive_sum_le hH hW hM h hv hMv hP hf
    (hq.sum_neg_chargeCurrent hc hcross)
    (fun i _ ↦ neg_mem (hq.chargeCurrent_mem Γ i)) hU).trans ?_
  simp only [norm_neg]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
    (hq.sum_weight_norm_chargeCurrent_le hc hm hw hm₀ (fun _ ↦ Nat.cast_nonneg _) Γ I)
    hv.le)) hr

end IsOnSiteObservable

end ManyBody
