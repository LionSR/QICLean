/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LinearCone.Iteration
import QICLean.ManyBody.Dynamics.LinearCone.SmallTime
import QICLean.ManyBody.Dynamics.LinearCone.Endpoint
import Mathlib.Tactic.Ring

/-!
# A summable propagation estimate at all integrated lengths

Combine the capped dyadic profile with a bound linear at time zero.
The result retains a summable factor in the actual distance of the
sites even when the requested localization radius is smaller.
-/

@[expose] public section

open Matrix Finset Real.LinearCone
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe u v w

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {G : SimpleGraph V} {F : ℕ∞ → ℝ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Site bound for a fixed drive outside a linear cone. For short drives
the same estimate holds at all positive separations. -/
def DrivenInteraction.HasCone (P : DrivenInteraction G X T F) (a α m v K : ℝ) : Prop :=
  ∀ (l : ℕ), P.length ≤ 1 ∨ v * P.length ≤ l → ∀ x y : V, x ≠ y →
    (l : ℕ∞) ≤ G.edist x y → ∀ A ∈ supportedOperators X {x}, ∀ B ∈ supportedOperators X {y},
    ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
    ‖P.evolve A * B - B * P.evolve A‖ ≤
      2 * (K * min 1 P.length * profile a α (v * P.length) l *
        stretchedDecayFunction 0 1 m (G.edist x y))

variable {a c α m N : ℝ}

private theorem stretchedDecayFunction_le_coneProfile (ha : 0 < a) (hα : 0 < α)
    {R : ℝ} (hR : 0 ≤ R) (d : ℕ∞) :
    stretchedDecayFunction a α 0 d ≤ coneProfile a α R d := by
  cases d using ENat.recTopCoe with
  | top => simp
  | coe r =>
    rw [stretchedDecayFunction_natCast, Real.rpow_zero, div_one, coneProfile_natCast, profile]
    have h : max ((r : ℝ) - R) 0 ≤ r := max_le (sub_le_self _ hR) (by positivity)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h hα.le) ha.le))

/-- Uniform site estimates with a summable radial factor. The amplitude
vanishes linearly with the integrated strength. -/
theorem exists_hasCone (ha : 0 < a) (hc : a < c) (hα : 0 < α)
    (hα' : α ≤ 1) (hm : 0 ≤ m) (hN : 0 < N) :
    ∃ v₀ K : ℝ, 0 < v₀ ∧ 0 < K ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), (∀ x, ∑ z, stretchedDecayFunction 0 1 m (G.edist x z) ≤ N) →
      ∀ {X : V → Type v} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        {ι : Type w} [Fintype ι] {T : ι → Finset V}
        (P : DrivenInteraction G X T (stretchedDecayFunction c α 0)),
        P.HasCone a α m v₀ K := by
  obtain ⟨b, hab, hbc⟩ := exists_between hc
  have hb := ha.trans hab
  obtain ⟨v₀, hv, hv'⟩ := exists_linear_site_bound.{u, v, w} hb hbc hα hα' hm hN
  obtain ⟨C, hC, hshort⟩ := exists_short_site_estimate.{u, v, w} hb hbc hα hα' hm hN
  obtain ⟨M, hM, h⟩ := exists_coneProfile_le_weight ha hab hα hα' m
  refine ⟨2 * v₀, max C 1 * M, by positivity, by positivity, ?_⟩
  intro V _ _ G hG X _ _ ι _ T P l hl x y hxy hd A hA B hB hA' hB'
  have ht := P.length_nonneg
  have hdist : (∃ r : ℕ, G.edist x y = r ∧ (l : ℝ) ≤ r) ∨ G.edist x y = ⊤ := by
    rcases eq_or_ne (G.edist x y) ⊤ with htop | htop
    · exact Or.inr htop
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hr] at hd
    exact Or.inl ⟨r, hr.symm, Nat.cast_le.mpr (Nat.cast_le.mp hd)⟩
  let v₁ := if P.length ≤ 1 then 0 else v₀
  have hv₁ : 0 ≤ v₁ := by unfold v₁; split <;> positivity
  have hv₁' : v₁ ≤ v₀ := by unfold v₁; split <;> simp [hv.le]
  have hsep : 2 * v₁ * P.length ≤ l := by
    unfold v₁
    split
    · simp
    · exact hl.resolve_left (by assumption)
  have he : ‖P.evolve A * B - B * P.evolve A‖ ≤
      2 * (max C 1 * min 1 P.length * coneProfile b α (v₁ * P.length) (G.edist x y)) := by
    by_cases hs : P.length ≤ 1
    · rw [min_eq_right hs]
      exact (hshort G hG P hs x y hxy A hA B hB hA' hB').trans
        (mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
          (stretchedDecayFunction_le_coneProfile hb hα (by positivity) _)
          (stretchedDecayFunction_nonneg _ _ _ _) (by positivity)) zero_le_two)
    · have hi := hv' G hG P x y A hA B hB hA' hB'
      rw [max_eq_right (not_le.mp hs).le] at hi
      rw [min_eq_left (not_le.mp hs).le, mul_one, show v₁ = v₀ from ite_eq_right hs]
      exact hi.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
        (coneProfile_nonneg _ _ _ _) (le_max_right _ _)) zero_le_two)
  have hw : coneProfile b α (v₁ * P.length) (G.edist x y) ≤
      M * profile a α (2 * v₀ * P.length) l * stretchedDecayFunction 0 1 m (G.edist x y) := by
    refine (h _ _ _ (by positivity) hsep _ hdist).trans ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (profile_mono ha.le le_rfl hα.le ?_ _) hM.le)
      (stretchedDecayFunction_nonneg _ _ _ _)
    gcongr
  refine he.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ max C 1 * min 1 P.length)).trans_eq (by ring)

end ManyBody
