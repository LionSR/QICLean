/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Spin.CubicGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering the position from the cubic exponent

At a positive rescaled tilt, test the peak against any fixed tilt
on either side. The two secants converge to the same slope.
-/

@[expose] public section

open Filter Topology

namespace SpinRotation

private theorem tendsto_secant (b : ℝ) :
    Tendsto (fun c ↦ (c ^ 2 + c * b + b ^ 2) / 3) (𝓝 b) (𝓝 (b ^ 2)) := by
  have h : Continuous (fun c : ℝ ↦ (c ^ 2 + c * b + b ^ 2) / 3) := by fun_prop
  convert h.tendsto b using 2
  ring

/-- Secant inequalities for a cubic determine the limiting slope. -/
theorem tendsto_of_cubic_secants {ι : Type*} {l : Filter ι} {x : ι → ℝ} {b : ℝ} (hb : 0 < b)
    (h : ∀ c : ℝ, 0 < c → ∀ d : ℝ, c ^ 3 / 3 - b ^ 3 / 3 < d →
      ∀ᶠ t in l, (c - b) * x t < d) :
    Tendsto x l (𝓝 (b ^ 2)) := by
  rw [tendsto_order]
  constructor
  · intro y hy
    have hs := (tendsto_secant b).mono_left (nhdsWithin_le_nhds
      (s := Set.Iio b))
    have hl : ∀ᶠ c in 𝓝[<] b, c < b := self_mem_nhdsWithin
    have hp : ∀ᶠ c in 𝓝[<] b, 0 < c := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)
    obtain ⟨c, hc, hc', hh⟩ := (hl.and (hp.and (hs.eventually (lt_mem_nhds hy)))).exists
    have hc₁ : c < b := hc
    have hc₂ : 0 < c := hc'
    have hm : c ^ 3 / 3 - b ^ 3 / 3 < (c - b) * y := by
      linarith only [mul_lt_mul_of_neg_left hh (sub_neg.mpr hc₁)]
    filter_upwards [h c hc₂ _ hm] with t ht
    by_contra! hx
    exact ht.not_ge (mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hc₁.le))
  intro y hy
  have hs := (tendsto_secant b).mono_left (nhdsWithin_le_nhds (s := Set.Ioi b))
  have hr : ∀ᶠ c in 𝓝[>] b, b < c := self_mem_nhdsWithin
  obtain ⟨c, hc, hh⟩ := (hr.and (hs.eventually (gt_mem_nhds hy))).exists
  have hc₁ : b < c := hc
  have hm : c ^ 3 / 3 - b ^ 3 / 3 < (c - b) * y := by
    linarith only [mul_lt_mul_of_pos_left hh (sub_pos.mpr hc₁)]
  filter_upwards [h c (hb.trans hc₁) _ hm] with t ht
  exact (mul_lt_mul_iff_right₀ (sub_pos.mpr hc₁)).mp ht

end SpinRotation
