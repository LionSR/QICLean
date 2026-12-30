/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.TorusMoment
import Mathlib.Tactic.Ring

/-!
# Continuous transport on tori with rapid pair decay

Only multi-site terms at each instant need satisfy the pair bound.
The three error bounds separate local evolution, transport and
the comparison of currents. There is no condition on arity or
nonemptiness of the supports.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {d L : ℕ} {F : ℕ∞ → ℝ} {b b₁ m t α : ℝ}

variable [NeZero L] {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)}
  {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}

variable {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {Ua : ZMod L → ℝ → Matrix (Config X) (Config X) ℂ}

/-- A uniform theorem for tori, with explicit dependence on the
volume and on the strength of the drive. -/
theorem IsChargeDrive.torus
    (hΦ : IsChargeDrive Φ q U) (j : Fin d)
    (hF : HasRapidDecay (fun r : ℕ ↦ F r)) (htop : F ⊤ = 0)
    (hb : 0 ≤ b) (hb₁ : b ≤ b₁) (hm : ∀ v, ‖q v‖ ≤ m)
    (h : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDecayBound (torusGraph d L) T (Φ s).multiWeight F b)
    (hUa : ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
      IsRegionalFlow Φ (torusStrip j a (L / 8)) (Ua a))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∀ S, ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
      ‖(U t)ᴴ * A * U t - regionExpectation (graphNeighborhood (torusGraph d L) S l)
        ((U t)ᴴ * A * U t)‖ ≤ b * ‖A‖ * S.card * torusPropagation d F b₁ l) ∧
    ‖chargeIncrement q (halfTorus j) (U t) - chargeIncrement q (halfTorus j) (Ua 0 t) -
      chargeIncrement q (halfTorus j) (Ua ((L / 2 : ℕ) : ZMod L) t)‖ ≤
        b / 2 * torusTransport d F b₁ m L ∧
    ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
      ‖(Ua a t)ᴴ * regionalCurrent (Φ t) q (halfTorus j) (torusStrip j a (L / 8)) * Ua a t -
        (U t)ᴴ * regionalCurrent (Φ t) q (halfTorus j) (torusStrip j a (L / 8)) * U t‖ ≤
        b ^ 2 * torusTransport d F b₁ m L := by
  have hg := card_edist_eq_torusGraph_le_sharp (d := d) (L := L)
  have hb' := hb₁.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1 / 2))
  refine ⟨fun _ _ hA l ↦ norm_propagator_sub_regionExpectation_le_rapid hg hF htop
    hΦ.hermitian hΦ.continuous hb hb' h hΦ.zero hΦ.deriv hA l ht, ?_⟩
  have hm₀ : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  have hn := torusTransport_nonneg d F b₁ m L
  by_cases hL : 2 ≤ L
  · have hc := isCutCover_torusStrip (l := L / 8) (L := L) j (by omega)
    have hcard : (Fintype.card (Fin d → ZMod L) : ℝ) = (L : ℝ) ^ d := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
    obtain ⟨hY, hZ⟩ := And.intro (hUa 0 (.inl rfl)) (hUa _ (.inr rfl))
    constructor
    · refine (hc.norm_transport_sub_le_rapid hΦ hY hZ hg hF htop hm hm₀ hb hb₁ h ht).trans_eq ?_
      rw [hcard, torusTransport, abs_of_nonneg hm₀, torusPropagation]
      ring
    intro a ha
    have haux :
        ‖(Ua a t)ᴴ * regionalCurrent (Φ t) q (halfTorus j) (torusStrip j a (L / 8)) * Ua a t -
          (U t)ᴴ * regionalCurrent (Φ t) q (halfTorus j) (torusStrip j a (L / 8)) * U t‖ ≤
          b ^ 2 * m * Fintype.card (Fin d → ZMod L) * torusPropagation d F b₁ (L / 8) := by
      rcases ha with rfl | rfl
      · exact hc.norm_regionalCurrent_sub_le_rapid hΦ hY hg hF htop hm hm₀ hb hb₁ h ht
      exact hc.symm.norm_regionalCurrent_sub_le_rapid hΦ hZ hg hF htop hm hm₀ hb hb₁ h ht
    exact haux.trans_eq (by rw [hcard, torusTransport, abs_of_nonneg hm₀]; ring)
  have he : halfTorus j = (∅ : Finset (Fin d → ZMod L)) := by
    simp [halfTorus, show L / 2 = 0 by omega]
  rw [he]
  constructor
  · simpa [chargeIncrement, regionCharge] using mul_nonneg (div_nonneg hb zero_le_two) hn
  intro a _
  simpa [regionalCurrent, chargeCurrent, regionCharge] using mul_nonneg (sq_nonneg b) hn

end ManyBody
