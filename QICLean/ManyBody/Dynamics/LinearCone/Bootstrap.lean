/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LinearCone.SmallTime
import QICLean.Analysis.Real.LinearCone.Scale
import QICLean.Analysis.Norm.Commutator

/-!
# Initializing the cone at a uniform spatial scale
-/

@[expose] public section

open Matrix Finset Real Real.LinearCone Filter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe u v w

variable {a c α m N : ℝ}

/-- A large enough initial scale covers every drive of cost at most one.
The choice is uniform in the graph, terms and on-site state spaces. -/
theorem eventually_hasSiteBound_short (ha : 0 < a) (hc : a < c) (hα : 0 < α)
    (hα' : α ≤ 1) (hm : 0 ≤ m) (hN : 0 < N) :
    ∀ᶠ s : ℝ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), (∀ x, ∑ z, stretchedDecayFunction 0 1 m (G.edist x z) ≤ N) →
      ∀ {X : V → Type v} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        {ι : Type w} [Fintype ι] {T : ι → Finset V}
        (P : DrivenInteraction G X T (stretchedDecayFunction c α 0)), P.length ≤ 1 →
      HasSiteBound G X P.evolve (coneWeight a α s) := by
  obtain ⟨b, hab, hbc⟩ := exists_between hc
  obtain ⟨K, hK, h⟩ := exists_short_site_estimate.{u, v, w}
    (ha.trans hab) hbc hα hα' hm hN
  filter_upwards [eventually_initial ha hab hα K, eventually_ge_atTop 1] with s hs hs₀
  intro V _ _ G hG X _ _ ι _ T P hl x y A hA B hB hA' hB'
  have hs₁ := zero_le_one.trans (hs₀.trans (le_radius hs₀))
  by_cases hin : ∃ r : ℕ, G.edist x y = r ∧ (r : ℝ) ≤ radius s
  · obtain ⟨r, hr, hr'⟩ := hin
    rw [hr, coneWeight_natCast, weight, profile_of_le _ hα hr']
    exact (norm_commutator_le (P.evolve A) B).trans
      (mul_le_mul (mul_le_of_le_one_right zero_le_two hB') ((P.norm_evolve _).le.trans hA')
        (norm_nonneg _) zero_le_two)
  have hxy : x ≠ y := by
    rintro rfl
    exact hin ⟨0, by simp, by simpa using hs₁⟩
  refine (h G hG P hl x y hxy A hA B hB hA' hB').trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le hl)
    (stretchedDecayFunction_nonneg _ _ _ _)) ?_
  cases hr : G.edist x y using ENat.recTopCoe with
  | top => simp
  | coe r =>
    rw [coneWeight_natCast, stretchedDecayFunction_natCast, rpow_zero, div_one]
    exact hs r (le_of_not_ge fun h' ↦ hin ⟨r, hr, h'⟩)

end ManyBody
