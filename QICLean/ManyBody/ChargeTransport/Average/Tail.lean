/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Average.Torus
public import QICLean.ManyBody.Dynamics.Propagation.TorusTail
import Mathlib.Tactic.Ring

/-!
# Explicit transport estimate from an unweighted average

Only a single truncated strength at the chosen cutoff is needed.
Bound the remainder from the volume-normalized diameter profile
using the exact finite sum of successive volume increments.
-/

public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {d L w K : ℕ} {m b M t α δ ε η : ℝ} {j : Fin d}

variable [NeZero L] {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)}
  {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}

variable {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {Ua : ZMod L → ℝ → Matrix (Config X) (Config X) ℂ}

/-- At fixed cutoff, the transport and current errors contain a
single volume factor. Increasing the cutoff trades stronger local
propagation for a smaller omitted tail. -/
theorem IsChargeDrive.torus_of_averagedTail
    (hΦ : IsChargeDrive Φ q U) (j : Fin d) (hw : w + w < L / 2)
    (hm : ∀ v, ‖q v‖ ≤ m)
    (hK : 0 < K) (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      truncatedStrength (torusGraph d L) T (Φ s).multiWeight K x ≤ M)
    {f : ℕ → ℝ} (hf : ∀ s ∈ Icc (0 : ℝ) t, ∀ r, K ≤ r →
      diameterTail (torusGraph d L) T (Φ s).multiWeight r ≤ (L : ℝ) ^ d * f r)
    (hUa : ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
      IsRegionalFlow Φ (torusStrip j a w) (Ua a))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let N := max K (d * (L / 2))
    let H := diameterSum (supportCap d (L ^ d)) f K N
    let J := diameterSum (influenceCap d (L ^ d) K M t) f K N
    let p := cutoffPropagation K M t (w + 1)
    HasStripBounds Φ q U Ua j w t
      (fun l ↦ 2 * (2 * ((L : ℝ) ^ d * f K * t) + cutoffPropagation K M t (l + 1)))
      (m * (L : ℝ) ^ d * (p + 2 * t * J))
      (2 * m * (L : ℝ) ^ d * (exp 1 * M * p + H + 2 * M * t * J)) := by
  intro N H J p
  have hN : (∑ _i : Fin d, L / 2) ≤ N := by
    simp [N]
  have hc : Fintype.card (Fin d → ZMod L) = L ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hη (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      influenceTail (torusGraph d L) T (Φ s).multiWeight K M t ≤ (L : ℝ) ^ d * J := by
    unfold J
    rw [← hc]
    exact rectangularTorusGraph.influenceTail_le_diameterSum (L := fun _ : Fin d ↦ L)
      (Φ s).multiWeight_nonneg hK hM₀ ht.1 (le_max_left _ _) hN (hf s hs)
  have hε : siteTail (torusGraph d L) T (Φ t).multiWeight K ≤ (L : ℝ) ^ d * H := by
    unfold H
    rw [← hc]
    exact rectangularTorusGraph.siteTail_le_diameterSum (L := fun _ : Fin d ↦ L)
      (Φ t).multiWeight_nonneg (le_max_left _ _) hN (hf t (right_mem_Icc.mpr ht.1))
  refine (hΦ.torus_of_influenceTail j hw hm hK hM₀ hM
    (fun s hs ↦ hf s hs K le_rfl) hη hε hUa ht).mono ?_ ?_ ?_
  · intro l
    exact le_of_eq (by ring)
  all_goals apply le_of_eq; unfold p; ring

end ManyBody
