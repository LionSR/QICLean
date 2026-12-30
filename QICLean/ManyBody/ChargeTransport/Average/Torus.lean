/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Average.Current
public import QICLean.ManyBody.ChargeTransport.CircleCover
import Mathlib.Tactic.Ring

/-!
# Averaged transport on finite tori

Work at any strip half width smaller than half the distance
between the two cuts. Keep three bounds separate so that local
evolution does not pay for the volume reached by a disturbance.
-/

@[expose] public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {d L w K : ℕ} {m b M t α δ ε η : ℝ} {j : Fin d}

variable [NeZero L] {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)}
  {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}

variable {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {Ua : ZMod L → ℝ → Matrix (Config X) (Config X) ℂ}

/-- Joint bounds for locality, the splitting of charge transport
and the comparison of currents at either boundary. -/
structure HasStripBounds (Φ : ℝ → Interaction X T)
    (q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ)
    (U : ℝ → Matrix (Config X) (Config X) ℂ)
    (Ua : ZMod L → ℝ → Matrix (Config X) (Config X) ℂ)
    (j : Fin d) (w : ℕ) (t : ℝ) (P : ℕ → ℝ) (B J : ℝ) : Prop where
  locality : ∀ S, ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
    ‖(U t)ᴴ * A * U t - regionExpectation (graphNeighborhood (torusGraph d L) S l)
      ((U t)ᴴ * A * U t)‖ ≤ ‖A‖ * S.card * P l
  increment : ‖chargeIncrement q (halfTorus j) (U t) - chargeIncrement q (halfTorus j) (Ua 0 t) -
      chargeIncrement q (halfTorus j) (Ua ((L / 2 : ℕ) : ZMod L) t)‖ ≤ B
  current : ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
    ‖(Ua a t)ᴴ * regionalCurrent (Φ t) q (halfTorus j) (torusStrip j a w) * Ua a t -
      (U t)ᴴ * regionalCurrent (Φ t) q (halfTorus j) (torusStrip j a w) * U t‖ ≤ J

theorem HasStripBounds.mono {P P' : ℕ → ℝ} {B J B' J' : ℝ}
    (h : HasStripBounds Φ q U Ua j w t P B J) (hp : ∀ l, P l ≤ P' l) (hb : B ≤ B') (hj : J ≤ J') :
    HasStripBounds Φ q U Ua j w t P' B' J' where
  locality S A hA l :=
    (h.locality S A hA l).trans (mul_le_mul_of_nonneg_left (hp l) (by positivity))
  increment := h.increment.trans hb
  current a ha := (h.current a ha).trans hj

theorem card_torus_sites (d L : ℕ) [NeZero L] :
    (Fintype.card (Fin d → ZMod L) : ℝ) = (L : ℝ) ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]

/-- The tail costs are, respectively, total norm, total effective
volume weighted by norm, and support size weighted by norm. -/
theorem IsChargeDrive.torus_of_influenceTail
    (hΦ : IsChargeDrive Φ q U) (j : Fin d) (hw : w + w < L / 2)
    (hm : ∀ v, ‖q v‖ ≤ m)
    (hK : 0 < K) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      truncatedStrength (torusGraph d L) T (Φ s).multiWeight K x ≤ M)
    (hδ : ∀ s ∈ Icc (0 : ℝ) t, diameterTail (torusGraph d L) T (Φ s).multiWeight K ≤ δ)
    (hη : ∀ s ∈ Icc (0 : ℝ) t,
      influenceTail (torusGraph d L) T (Φ s).multiWeight K M t ≤ η)
    (hε : siteTail (torusGraph d L) T (Φ t).multiWeight K ≤ ε)
    (hUa : ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
      IsRegionalFlow Φ (torusStrip j a w) (Ua a))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasStripBounds Φ q U Ua j w t
      (fun l ↦ 2 * (2 * (δ * t) + cutoffPropagation K M t (l + 1)))
      (m * ((L : ℝ) ^ d * cutoffPropagation K M t (w + 1) + 2 * (t * η)))
      (2 * m * (exp 1 * M * (L : ℝ) ^ d * cutoffPropagation K M t (w + 1) +
        (ε + 2 * M * (t * η)))) := by
  have hg : (torusGraph d L).Connected := rectangularTorusGraph.connected (fun _ : Fin d ↦ L)
  have hc := isCutCover_torusStrip (L := L) j hw
  have hm₀ := (norm_nonneg _).trans (hm 0)
  have hY := hUa 0 (.inl rfl)
  have hZ := hUa _ (.inr rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro S A hA l
    refine (norm_propagator_sub_regionExpectation_le_of_diameterTail hΦ.hermitian
      hΦ.continuous hΦ.zero hΦ.deriv hK hM₀ hM hδ hA l ht).trans_eq ?_
    ring
  · rw [← card_torus_sites d L]
    exact hc.norm_transport_sub_le_influenceTail hΦ hY hZ hg hm hm₀ hK hM₀ hM hη ht
  intro a ha
  rw [← card_torus_sites d L]
  rcases ha with rfl | rfl
  · exact hc.norm_regionalCurrent_sub_le_influenceTail hΦ hY hg hm hm₀ hK hM₀ hM hη hε ht
  exact hc.symm.norm_regionalCurrent_sub_le_influenceTail hΦ hZ hg hm hm₀ hK hM₀ hM hη hε ht

/-- A fallback using only the unweighted global tail at one cutoff.
The propagation estimate depends solely on the retained terms. -/
theorem IsChargeDrive.torus_of_diameterTail
    (hΦ : IsChargeDrive Φ q U) (j : Fin d) (hw : w + w < L / 2)
    (hm : ∀ v, ‖q v‖ ≤ m)
    (hK : 0 < K) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      truncatedStrength (torusGraph d L) T (Φ s).multiWeight K x ≤ M)
    (hδ : ∀ s ∈ Icc (0 : ℝ) t, diameterTail (torusGraph d L) T (Φ s).multiWeight K ≤ δ)
    (hUa : ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
      IsRegionalFlow Φ (torusStrip j a w) (Ua a))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasStripBounds Φ q U Ua j w t
      (fun l ↦ 2 * (2 * (δ * t) + cutoffPropagation K M t (l + 1)))
      (m * (L : ℝ) ^ d * (cutoffPropagation K M t (w + 1) + 2 * (t * δ)))
      (2 * m * (L : ℝ) ^ d * (exp 1 * M * cutoffPropagation K M t (w + 1) +
        (1 + 2 * M * t) * δ)) := by
  have hη (s : ℝ) (hs : s ∈ Icc 0 t) :
      influenceTail (torusGraph d L) T (Φ s).multiWeight K M t ≤ (L : ℝ) ^ d * δ := by
    rw [← card_torus_sites d L]
    exact (influenceTail_le_diameterTail (Φ s).multiWeight_nonneg).trans
      (mul_le_mul_of_nonneg_left (hδ s hs) (Nat.cast_nonneg _))
  have hε := (siteTail_le_influenceTail (Φ t).multiWeight_nonneg hM₀ ht.1).trans
    (hη t (right_mem_Icc.mpr ht.1))
  exact (hΦ.torus_of_influenceTail j hw hm hK hM₀ hM hδ hη hε hUa ht).mono
    (fun _ ↦ le_rfl) (by apply le_of_eq; ring) (by apply le_of_eq; ring)

end ManyBody
