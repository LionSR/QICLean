/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.InvariantTranspose
public import QICLean.Channel.Entanglement.PPTSameDimension
import QICLean.Algebra.Unitary.MatrixCoordinateInclusion

/-!
# Preserving both transpose symmetries under Perron normalization

In the IPT case the adjoint's whole range consists of symmetric matrices.
This allows real Perron filters. Padding by real coordinate inclusions
and regularizing the result preserves the two symmetries as well.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {d k : ℕ} {T : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)}
  {ρ : Matrix (Fin d) (Fin d) ℂ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- A positive definite left eigenmatrix for an IPT map automatically
provides a normalization that retains both partial transposes. -/
theorem IsIPTMap.exists_channel_of_posDef_eigenmatrix
    (hT : IsIPTMap T) {H : Mat} {r : ℝ}
    (hH : H.PosDef) (hr : 0 < r) (he : traceAdjointMap T H = (r : ℂ) • H) :
    ∃ L : Module.End ℂ Mat, IsChannel L ∧ IsIPTMap L ∧
      (∀ k : ℕ, IsEntanglementBreaking (L ^ k) ↔ IsEntanglementBreaking (T ^ k)) ∧
      ((∀ X, X.PosSemidef → X ≠ 0 → (T X).PosDef) →
        ∀ X, X.PosSemidef → X ≠ 0 → (L X).PosDef) := by
  have hh := hT.adjoint.output H
  rw [he, transpose_smul, smul_right_inj (Complex.ofReal_ne_zero.mpr hr.ne')] at hh
  obtain ⟨C, D, hcd, hdc, hreal, htp⟩ := exists_perron_filters hH hr he
  have hi := inv_pos.mpr hr
  have hu := (hT.filter (hreal hh).1 (hreal hh).2).smul_nonneg hi.le
  exact ⟨_, ⟨hu.cp, htp⟩, hu, isEntanglementBreaking_pow_filtered_iff hcd hdc hi rfl,
    posDef_of_filtered hcd hi rfl⟩

/-- There is no dimension cost in making an IPT power counterexample
both trace preserving and positivity improving. -/
theorem IsIPTMap.exists_strict_channel_pow
    (hT : IsIPTMap T) (hn : ¬ IsEntanglementBreaking (T ^ k)) :
    ∃ L : Module.End ℂ Mat, IsChannel L ∧ IsIPTMap L ∧
      (∀ X, X.PosSemidef → X ≠ 0 → (L X).PosDef) ∧ ¬ IsEntanglementBreaking (L ^ k) := by
  obtain ⟨t, ht, hn', hs, H, r, hH, hr, he⟩ := exists_strict_perturbation hT.cp hn
  have hu := hT.add ((isIPTMap_tracePrepareMap PosSemidef.one transpose_one).smul_nonneg ht.le)
  obtain ⟨L, hl, hl', hpow, hs'⟩ := hu.exists_channel_of_posDef_eigenmatrix hH hr he
  exact ⟨L, hl, hl', hs' hs, fun h => hn' ((hpow k).mp h)⟩

/-- A failure at one fixed power propagates to every larger dimension,
even when both partial transposes are required to act trivially. -/
theorem IsIPTMap.exists_strict_channel_pow_of_le {a : ℕ} (hd : d ≤ a)
    (hT : IsIPTMap T) (hn : ¬ IsEntanglementBreaking (T ^ k)) :
    ∃ S : Module.End ℂ (Matrix (Fin a) (Fin a) ℂ), IsChannel S ∧ IsIPTMap S ∧
      (∀ X, X.PosSemidef → X ≠ 0 → (S X).PosDef) ∧ ¬ IsEntanglementBreaking (S ^ k) := by
  let U := coordinateInclusion (Fin.castLEEmb hd)
  have hu : Uᴴ * U = 1 := coordinateInclusion_isometry _
  have hr : Uᴴ = Uᵀ := by
    ext i j
    simp [U, coordinateInclusion]
  have h : IsIPTMap (filteredBranch T U Uᴴ) := hT.filter hr (by
    rw [conjTranspose_conjTranspose, hr, transpose_transpose])
  exact h.exists_strict_channel_pow fun he => hn (isEntanglementBreaking_pow_of_frame hu he)

end Matrix
