/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.PPTRegularization
public import QICLean.Channel.Entanglement.PPTChannelSquare

/-!
# Entanglement-breaking times at fixed dimension

Allowing trace-changing PPT maps does not alter the universal time,
in any dimension. A failure persists at larger dimensions and can
always be realized by a positivity-improving channel.
-/

@[expose] public section

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

namespace QuantumInfo

variable {d : ℕ} {T L : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- An isometric corner preserves the action of every power on its sector. -/
theorem _root_.Matrix.filteredBranch_pow_frame {a : ℕ}
    {U : Matrix (Fin a) (Fin d) ℂ} (hu : Uᴴ * U = 1) (T : Module.End ℂ Mat)
    (k : ℕ) (X : Mat) :
    ((filteredBranch T U Uᴴ) ^ k) (singleKrausMap U X) = singleKrausMap U ((T ^ k) X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ' T, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      filteredBranch_apply, singleKrausMap_retract hu]

/-- An entanglement-breaking power on an isometric extension would also
break entanglement on the original space. -/
theorem _root_.Matrix.isEntanglementBreaking_pow_of_frame {a : ℕ}
    {U : Matrix (Fin a) (Fin d) ℂ} (hu : Uᴴ * U = 1) {k : ℕ}
    (he : IsEntanglementBreaking ((filteredBranch T U Uᴴ) ^ k)) :
    IsEntanglementBreaking (T ^ k) := by
  have h := (singleKrausMap_isCPMap Uᴴ).isPositiveMap.comp_isEntanglementBreaking
    (he.comp_isCPMap (singleKrausMap_isCPMap U))
  convert h using 1
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply, LinearMap.comp_apply, filteredBranch_pow_frame hu,
    singleKrausMap_retract hu]

/-- Failure at a fixed power propagates to every larger dimension,
including equality, with a trace-preserving and positivity-improving witness. -/
theorem exists_strict_pptChannel_pow_of_le {a : ℕ} (hd : d ≤ a)
    (hT : IsCPMap T) (hT' : IsCompletelyCopositiveMap T)
    {k : ℕ} (hn : ¬ IsEntanglementBreaking (T ^ k)) :
    ∃ S : Module.End ℂ (Matrix (Fin a) (Fin a) ℂ), IsChannel S ∧
      IsCompletelyCopositiveMap S ∧ (∀ X, X.PosSemidef → X ≠ 0 → (S X).PosDef) ∧
      ¬ IsEntanglementBreaking (S ^ k) := by
  obtain ⟨U, hu⟩ := exists_fin_isometry hd
  exact exists_strict_pptChannel_not_entanglementBreaking_pow
    (filteredBranch_isCPMap (V := U) (R := Uᴴ) hT)
    (filteredBranch_isCompletelyCopositiveMap hT')
    (fun he => hn (isEntanglementBreaking_pow_of_frame hu he))

/-- For each fixed dimension and power the universal test may be
restricted to positivity-improving PPT channels. -/
theorem pptPower_iff_strict_channels (k : ℕ) :
    (∀ S : Module.End ℂ Mat, IsCPMap S → IsCompletelyCopositiveMap S →
      IsEntanglementBreaking (S ^ k)) ↔
    (∀ S : Module.End ℂ Mat, IsChannel S → IsCompletelyCopositiveMap S →
      (∀ X, X.PosSemidef → X ≠ 0 → (S X).PosDef) → IsEntanglementBreaking (S ^ k)) := by
  refine ⟨fun h S hs hs' _ => h S hs.cp hs', ?_⟩
  intro h S hs hs'
  by_contra hn
  obtain ⟨R, hr, hr', hp, hb⟩ :=
    exists_strict_pptChannel_not_entanglementBreaking_pow hs hs' hn
  exact hb (h R hr hr' hp)

/-- A square counterexample can be made trace-preserving without padding. -/
theorem pptChannelSquare_iff :
    PPTChannelSquare d ↔
      ∀ S : Module.End ℂ Mat, IsCPMap S → IsCompletelyCopositiveMap S →
        IsEntanglementBreaking (S.comp S) := by
  refine ⟨fun h S hs hs' => ?_, fun h S hs => h S hs.cp⟩
  have hp := (pptPower_iff_strict_channels (d := d) 2).mpr
    (fun R hr hr' _ => by rw [pow_two]; exact h R hr hr') S hs hs'
  rw [pow_two] at hp
  exact hp

/-- If all PPT channel squares break entanglement, so do those in every
smaller dimension. -/
theorem PPTChannelSquare.of_le {a : ℕ} (h : PPTChannelSquare d) (ha : a ≤ d) :
    PPTChannelSquare a := by
  intro S hs hs'
  by_contra hn
  obtain ⟨T, ht, ht', _, hb⟩ :=
    exists_strict_pptChannel_pow_of_le ha hs.cp hs' (k := 2) (by rw [pow_two]; exact hn)
  rw [pow_two] at hb
  exact hb (h T ht ht')

end QuantumInfo
