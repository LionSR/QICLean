/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.DiameterSummation
public import QICLean.ManyBody.Dynamics.Propagation.InfluenceTail
public import QICLean.ManyBody.Dynamics.Propagation.TorusMass

/-!
# From an unweighted volume average to the cost of long terms

Charge the smaller of the volume, the inflated radius bound and
the sum of one-site costs. Apply finite summation by parts to
these increasing volume estimates, with no infinite series.
-/

@[expose] public section

open Real Finset

namespace ManyBody

variable {d n r K N : ℕ} {M t B : ℝ} {f : ℕ → ℝ}

/-- Ball volume bounded by both the lattice and the finite system. -/
noncomputable def supportCap (d n r : ℕ) : ℝ := min (n : ℝ) (Nat.delannoy d r : ℝ)

/-- Simultaneous bounds on the effective volume of a diameter-`r`
support, in a system of `n` sites. -/
noncomputable def influenceCap (d n K : ℕ) (M t : ℝ) (r : ℕ) : ℝ :=
  min (n : ℝ) (min (coneMass d K (exp 1 * M) t * supportCap d n r)
    (exp 1 * (1 + 2 * K * (1 + 2 * (exp 1 * M) * t) + 2 * r) ^ d))

theorem supportCap_nonneg (d n r : ℕ) : 0 ≤ supportCap d n r := by
  unfold supportCap
  positivity

theorem supportCap_mono (d n : ℕ) : Monotone (supportCap d n) :=
  fun _ _ h ↦ min_le_min le_rfl (Nat.cast_le.mpr (Nat.delannoy_mono d h))

theorem influenceCap_nonneg (d n K : ℕ) (hM : 0 ≤ M) (ht : 0 ≤ t) (r : ℕ) :
    0 ≤ influenceCap d n K M t r := by
  have := supportCap_nonneg d n r
  unfold influenceCap coneMass
  positivity

theorem influenceCap_mono (d n K : ℕ) (hM : 0 ≤ M) (ht : 0 ≤ t) :
    Monotone (influenceCap d n K M t) := by
  intro i j hij
  refine min_le_min le_rfl (min_le_min
    (mul_le_mul_of_nonneg_left (supportCap_mono d n hij)
      (coneMass_pos d K (by positivity) ht).le) ?_)
  gcongr

namespace rectangularTorusGraph

variable {L : Fin d → ℕ} [∀ i, NeZero (L i)] {D : Finset (∀ i, ZMod (L i))}

/-- Upper bound on all diameters, also with collapsed directions. -/
theorem supportDiameter_le (D : Finset (∀ i, ZMod (L i))) :
    supportDiameter (rectangularTorusGraph L) D ≤ ((∑ i, L i / 2 : ℕ) : ℕ∞) := by
  refine supportDiameter_le_iff.mpr fun x _ y _ ↦ ?_
  rw [edist]
  exact Nat.cast_le.mpr (sum_le_sum fun _ _ ↦ ZMod.natAbs_valMinAbs_le _)

theorem card_le_supportCap (hd : supportDiameter (rectangularTorusGraph L) D ≤ r) :
    (D.card : ℝ) ≤ supportCap d (Fintype.card (∀ i, ZMod (L i))) r := by
  refine le_min (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_le.mpr ?_)
  rcases D.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  exact (card_le_card (subset_graphBall_of_supportDiameter_le hx hd)).trans
    (card_graphBall_le_delannoy x r)

theorem regionMass_le_influenceCap (hK : 0 < K) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hd : supportDiameter (rectangularTorusGraph L) D ≤ r) :
    regionMass (rectangularTorusGraph L) (fun k ↦ exp ((K : ℝ)⁻¹ * k)) (exp 1 * M) t D ≤
      influenceCap d (Fintype.card (∀ i, ZMod (L i))) K M t r := by
  have hb : 0 ≤ exp 1 * M := by positivity
  exact le_min (regionMass_le_card _ _ _ _ _) (le_min
    ((regionMass_le_of_pairKernel (IsRadialWeight.exponential (by positivity)) hb
      (fun x ↦ sum_pairKernel_le_coneMass x hK hb ht) D).trans
        (mul_le_mul_of_nonneg_left (card_le_supportCap hd) (coneMass_pos d K hb ht).le))
    (regionMass_le_of_diameter hK hb ht hd))

private theorem le_cap (hN : ∑ i, L i / 2 ≤ N) (D : Finset (∀ i, ZMod (L i))) :
    supportDiameter (rectangularTorusGraph L) D ≤
      (capDistance N (supportDiameter (rectangularTorusGraph L) D) : ℕ∞) := by
  rw [coe_capDistance]
  exact le_min le_rfl ((supportDiameter_le D).trans (Nat.cast_le.mpr hN))

variable {ι : Type*} [Fintype ι] {T : ι → Finset (∀ i, ZMod (L i))} {a : ι → ℝ}

theorem siteTail_le_diameterSum (ha : ∀ i, 0 ≤ a i)
    (hKN : K ≤ N) (hN : ∑ i, L i / 2 ≤ N)
    (hf : ∀ r, K ≤ r → diameterTail (rectangularTorusGraph L) T a r ≤ B * f r) :
    siteTail (rectangularTorusGraph L) T a K ≤
      B * diameterSum (supportCap d (Fintype.card (∀ i, ZMod (L i)))) f K N :=
  diameterTail_mul_le_diameterSum ha
    (supportCap_mono d (Fintype.card (∀ i, ZMod (L i)))) (supportCap_nonneg _ _ _) hKN
    (fun i _ ↦ card_le_supportCap (le_cap hN (T i))) hf

theorem influenceTail_le_diameterSum (ha : ∀ i, 0 ≤ a i)
    (hK : 0 < K) (hM : 0 ≤ M) (ht : 0 ≤ t) (hKN : K ≤ N) (hN : ∑ i, L i / 2 ≤ N)
    (hf : ∀ r, K ≤ r → diameterTail (rectangularTorusGraph L) T a r ≤ B * f r) :
    influenceTail (rectangularTorusGraph L) T a K M t ≤
      B * diameterSum (influenceCap d (Fintype.card (∀ i, ZMod (L i))) K M t) f K N :=
  diameterTail_mul_le_diameterSum ha
    (influenceCap_mono d (Fintype.card (∀ i, ZMod (L i))) K hM ht)
    (influenceCap_nonneg _ _ _ hM ht _) hKN
    (fun i _ ↦ regionMass_le_influenceCap hK hM ht (le_cap hN (T i))) hf

end rectangularTorusGraph

end ManyBody
