/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.ExactPower
public import QICLean.Channel.Entanglement.SymmetricPower
import QICLean.Channel.FixedPoint.Stationary.StationaryStates

/-!
# The attainable breaking indices form an initial interval

If some map survives k uses, a channel of the same size with positive
definite Choi matrix can be chosen to break entanglement for the first
time on the next use. This works both for PPT maps and for maps fixed
under both partial transposes. Combining compression, normalization and
stationary resetting keeps the result true in all larger dimensions.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {d k : ℕ} {T : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)}
  {ρ : Matrix (Fin d) (Fin d) ℂ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- A strict channel has a faithful stationary reset. Using it preserves
any PPT or IPT constraint and produces a full-rank Choi matrix. -/
theorem exists_channel_exact_index_of_strict (hT : IsChannel T)
    (hstrict : ∀ X, X.PosSemidef → X ≠ 0 → (T X).PosDef)
    (hn : ¬ IsEntanglementBreaking (T ^ k)) :
    ∃ S : Module.End ℂ Mat, IsChannel S ∧ (choiMatrix S).PosDef ∧
      (∀ X, X.PosSemidef → X ≠ 0 → (S X).PosDef) ∧
      (IsCompletelyCopositiveMap T → IsCompletelyCopositiveMap S) ∧
      (IsIPTMap T → IsIPTMap S) ∧
      ∀ n : ℕ, IsEntanglementBreaking (S ^ n) ↔ k < n := by
  have hd := two_le_input_of_not_entanglementBreaking (hT.pow k).cp hn
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ρ, hρ, hs⟩ := IsStationaryMap.exists_stationaryState_of_linear T
    hT.cp.isPositiveMap hT.tp
  have hp : ρ.PosDef := by
    have h := hstrict ρ hρ.1 (fun hz => by simpa [hz] using hρ.2)
    rwa [hs] at h
  obtain ⟨p, h, hch, hpd, he⟩ := exists_withReset_exact_index hT hp hρ.2 hs hn
  have hq := sub_nonneg.mpr h.2.le
  refine ⟨_, hch, hpd, ?_, ?_, ?_, he⟩
  · intro X hx hx'
    rw [withReset_apply]
    have ht := hx.trace_nonneg
    have hq' : 0 ≤ ((1 - p : ℝ) : ℂ) := by positivity
    have hp' := h.1
    exact ((hstrict _ hx hx').smul (show 0 < (p : ℂ) by positivity)).add_posSemidef
      ((hρ.1.smul ht).smul hq')
  · intro hco
    exact (hco.smul_nonneg h.1.le).add
      ((tracePrepareMap_isCompletelyCopositiveMap hρ.1).smul_nonneg hq)
  · intro hi
    have ht : ρᵀ = ρ := by simpa only [hs] using hi.output ρ
    exact (hi.smul_nonneg h.1.le).add
      ((isIPTMap_tracePrepareMap hρ.1 ht).smul_nonneg hq)

/-- Survival of an IPT map through step k guarantees exact index k+1
for an IPT channel in any dimension at least as large. -/
theorem IsIPTMap.exists_channel_exact_index {a : ℕ} (hd : d ≤ a)
    (hT : IsIPTMap T) (hn : ¬ IsEntanglementBreaking (T ^ k)) :
    ∃ S : Module.End ℂ (Matrix (Fin a) (Fin a) ℂ), IsChannel S ∧ IsIPTMap S ∧
      (choiMatrix S).PosDef ∧ (∀ X, X.PosSemidef → X ≠ 0 → (S X).PosDef) ∧
      ∀ n : ℕ, IsEntanglementBreaking (S ^ n) ↔ k < n := by
  obtain ⟨L, hl, hi, hs, hb⟩ := hT.exists_strict_channel_pow_of_le hd hn
  obtain ⟨S, h, hp, hs', -, hi', he⟩ := exists_channel_exact_index_of_strict hl hs hb
  exact ⟨S, h, hi' hi, hp, hs', he⟩

/-- The same selection theorem holds with just complete positivity
and complete copositivity. -/
theorem exists_pptChannel_exact_index {a : ℕ} (hd : d ≤ a)
    (hT : IsCPMap T) (hT' : IsCompletelyCopositiveMap T)
    (hn : ¬ IsEntanglementBreaking (T ^ k)) :
    ∃ S : Module.End ℂ (Matrix (Fin a) (Fin a) ℂ), IsChannel S ∧
      IsCompletelyCopositiveMap S ∧ (choiMatrix S).PosDef ∧
      (∀ X, X.PosSemidef → X ≠ 0 → (S X).PosDef) ∧
      ∀ n : ℕ, IsEntanglementBreaking (S ^ n) ↔ k < n := by
  obtain ⟨L, hl, hi, hs, hb⟩ := QuantumInfo.exists_strict_pptChannel_pow_of_le hd hT hT' hn
  obtain ⟨S, h, hp, hs', hi', -, he⟩ := exists_channel_exact_index_of_strict hl hs hb
  exact ⟨S, h, hi' hi, hp, hs', he⟩

end Matrix
