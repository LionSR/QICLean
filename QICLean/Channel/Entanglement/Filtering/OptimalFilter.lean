/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Filtering.TradeoffBound

/-!
# Parametric optimum for one-shot X-state filtering

The trace after diagonal filtering is continuous and strictly increasing.
The gain bound has a supporting line at every point up to the point where
accepting failures becomes optimal.
-/

@[expose] public section

noncomputable section

namespace QuantumInfo.XState

open Matrix Finset
open scoped Matrix Kronecker ComplexOrder

variable {a b x y : ℝ}

/-- The ratio of the two accepted amplitudes on a block. -/
def ratio (a b y : ℝ) : ℝ := max y (Real.sqrt (b / a))

/-- Accepted mass of a block. The formula extends to zero continuously. -/
def weight (a b y : ℝ) : ℝ :=
  2 * a * ratio a b y * y - (a * ratio a b y ^ 2 - b)

private theorem root_sq (hb : 0 ≤ b) (hba : b ≤ a) :
    a * Real.sqrt (b / a) ^ 2 = b := by
  rcases (hb.trans hba).eq_or_lt with h | h
  · have hh := hba.trans h.ge
    rw [← h, zero_mul, hh.antisymm hb]
  rw [Real.sq_sqrt (div_nonneg hb h.le), mul_div_cancel₀ _ h.ne']

theorem ratio_le_one (hb : 0 ≤ b) (hba : b ≤ a) (hy : y ≤ 1) :
    ratio a b y ≤ 1 := by
  refine max_le hy (Real.sqrt_le_one.mpr ?_)
  rcases (hb.trans hba).eq_or_lt with h | h
  · simp [← h]
  exact (div_le_one h).mpr hba

theorem ratio_above (hb : 0 ≤ b) (hba : b ≤ a) (y : ℝ) : b ≤ a * ratio a b y ^ 2 := by
  have hr : Real.sqrt (b / a) ≤ ratio a b y := le_max_right _ _
  exact (root_sq hb hba).symm.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2) (hb.trans hba))

theorem weight_eq (hb : 0 ≤ b) (hba : b ≤ a) (hy : 0 < y) :
    weight a b y = a * (y * ratio a b y) + b * (y / ratio a b y) := by
  have hr : 0 < ratio a b y := hy.trans_le (le_max_left _ _)
  unfold weight
  rcases le_total (Real.sqrt (b / a)) y with h | h
  · rw [show ratio a b y = y from max_eq_left h, div_self hy.ne']
    ring
  have hh : a * ratio a b y ^ 2 = b := by
    rw [ratio, max_eq_right h, root_sq hb hba]
  field_simp
  linear_combination (y - ratio a b y) * hh

private theorem weight_zero (hb : 0 ≤ b) (hba : b ≤ a) : weight a b 0 = 0 := by
  simp [weight, ratio, root_sq hb hba]

private theorem weight_one (hb : 0 ≤ b) (hba : b ≤ a) : weight a b 1 = a + b := by
  have hh : ratio a b 1 = 1 := (ratio_le_one hb hba le_rfl).antisymm (le_max_left _ _)
  rw [weight, hh]
  ring

private theorem weight_diff (ha : 0 ≤ a) (h : x ≤ y) :
    a * (y ^ 2 - x ^ 2) ≤ weight a b y - weight a b x := by
  have hh (v : ℝ) : ratio a b v - v = max 0 (Real.sqrt (b / a) - v) := by
    rw [ratio, ← max_sub_sub_right, sub_self]
  have hv : (ratio a b y - y) ^ 2 ≤ (ratio a b x - x) ^ 2 := by
    rw [hh, hh]
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_left h _)) 2
  unfold weight
  linarith only [mul_le_mul_of_nonneg_left hv ha]

namespace Data

variable (X : Data) {Φ : Pair →ₗ[ℂ] Pair}

/-- The success probability on the diagonal-filter part of the curve. -/
def prob (y : ℝ) := weight X.a X.b y + weight X.c X.d y

/-- Excess Bell overlap on the diagonal-filter part of the curve. -/
def gain (y : ℝ) := 2 * X.k * y - weight X.c X.d y

/-- The last filter parameter before padding with accepted failures. -/
def cap := if X.c ≤ X.k then 1 else X.k / X.c

theorem cap_pos : 0 < X.cap := by
  unfold cap
  split
  · exact one_pos
  next h => exact div_pos X.hk (X.hk.trans (lt_of_not_ge h))

theorem cap_le_one : X.cap ≤ 1 := by
  unfold cap
  split
  · exact le_rfl
  next h => exact (div_le_one (X.hk.trans (lt_of_not_ge h))).mpr (lt_of_not_ge h).le

theorem prob_zero : X.prob 0 = 0 := by
  rw [prob, weight_zero X.hb X.hba, weight_zero X.hd X.hdc, add_zero]

theorem prob_one : X.prob 1 = 1 := by
  rw [prob, weight_one X.hb X.hba, weight_one X.hd X.hdc, X.norm]

theorem prob_strict (hx : 0 ≤ x) (h : x < y) : X.prob x < X.prob y := by
  have hs := sub_pos.mpr (pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0))
  unfold prob
  linarith only [mul_pos X.a_pos hs, mul_nonneg X.hc hs.le,
    weight_diff (b := X.b) X.ha h.le, weight_diff (b := X.d) X.hc h.le]

theorem prob_pos (hy : 0 < y) : 0 < X.prob y := by
  simpa only [X.prob_zero] using X.prob_strict le_rfl hy

theorem prob_le_one (hy : 0 < y) (hy' : y ≤ 1) : X.prob y ≤ 1 := by
  rcases hy'.eq_or_lt with h | h
  · rw [h, X.prob_one]
  simpa only [X.prob_one] using (X.prob_strict hy.le h).le

theorem prob_range {q : ℝ} (hq : 0 < q) (hq' : q ≤ X.prob X.cap) :
    ∃! y, 0 < y ∧ y ≤ X.cap ∧ X.prob y = q := by
  have hcont : Continuous X.prob := by
    unfold prob weight ratio
    fun_prop
  obtain ⟨y, ⟨hy, hy'⟩, he⟩ := intermediate_value_Icc X.cap_pos.le hcont.continuousOn
    (show q ∈ Set.Icc (X.prob 0) (X.prob X.cap) from ⟨X.prob_zero.le.trans hq.le, hq'⟩)
  refine ⟨y, ⟨hy.lt_of_ne ?_, hy', he⟩, ?_⟩
  · rintro rfl
    exact hq.ne (he.symm.trans X.prob_zero).symm
  rintro z ⟨hz, -, he'⟩
  rcases lt_trichotomy z y with h | h | h
  · exact ((X.prob_strict hz.le h).ne (he'.trans he.symm)).elim
  · exact h
  exact ((X.prob_strict hy h).ne (he.trans he'.symm)).elim

private theorem root_lt : X.c * Real.sqrt (X.d / X.c) < X.k := by
  have hh := root_sq X.hd X.hdc
  nlinarith only [X.entangled, X.hk, congrArg (fun t : ℝ ↦ X.c * t) hh]

private theorem below (hy : y ≤ X.cap) : X.c * ratio X.c X.d y ≤ X.k := by
  have hh : X.c * y ≤ X.k := by
    unfold cap at hy
    split at hy
    next h =>
      exact (mul_le_mul_of_nonneg_left hy X.hc).trans (by rwa [mul_one])
    next h => rwa [mul_comm, ← le_div_iff₀ (X.hk.trans (lt_of_not_ge h))]
  rw [ratio, mul_max_of_nonneg _ _ X.hc]
  exact max_le hh X.root_lt.le

/-- A tangent gives a simultaneous bound on all event probabilities. -/
theorem supporting_line (h : Allowed Φ) (hy : 0 < y) (hy' : y ≤ X.cap) :
    ∃ t : ℝ, 0 ≤ t ∧ t * X.prob y ≤ X.gain y ∧
      excess (Φ X.state) - t * mass (Φ X.state) ≤ X.gain y - t * X.prob y := by
  let r := ratio X.a X.b y
  let u := ratio X.c X.d y
  have hr : 0 < r := hy.trans_le (le_max_left _ _)
  have hu : 0 < u := hy.trans_le (le_max_left _ _)
  have hb : X.b ≤ X.a * r ^ 2 := ratio_above X.hb X.hba y
  have hd : X.d ≤ X.c * u ^ 2 := ratio_above X.hd X.hdc y
  let t := (X.k - X.c * u) / (X.a * r + X.c * u)
  have hp := add_pos_of_pos_of_nonneg (mul_pos X.a_pos hr) (mul_nonneg X.hc hu.le)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (X.below hy')) hp.le
  have he : X.k - t * (X.a * r) = (1 + t) * (X.c * u) := by
    have hh : t * (X.a * r + X.c * u) = X.k - X.c * u := div_mul_cancel₀ _ hp.ne'
    linarith only [hh]
  have hh : X.gain y - t * X.prob y =
      t * (X.a * r ^ 2 - X.b) + (1 + t) * (X.c * u ^ 2 - X.d) := by
    unfold gain prob weight
    unfold u r at *
    linear_combination 2 * y * he
  refine ⟨t, ht, sub_nonneg.mp (hh.symm ▸ ?_), hh.symm ▸ X.support h hr hb hu.le hd ht he⟩
  exact add_nonneg (mul_nonneg ht (sub_nonneg.mpr hb))
    (mul_nonneg (by positivity) (sub_nonneg.mpr hd))

theorem gain_bound (h : Allowed Φ) (hy : 0 < y) (hy' : y ≤ X.cap)
    (he : mass (Φ X.state) ≤ X.prob y) : excess (Φ X.state) ≤ X.gain y := by
  obtain ⟨t, ht, -, hh⟩ := X.supporting_line h hy hy'
  linarith only [hh, mul_le_mul_of_nonneg_left he ht]

/-- Requiring at least the specified probability cannot improve
the normalized Bell overlap over the boundary value. -/
theorem fidelity_bound (h : Allowed Φ) (hy : 0 < y) (hy' : y ≤ X.cap)
    (he : X.prob y ≤ mass (Φ X.state)) :
    excess (Φ X.state) * X.prob y ≤ X.gain y * mass (Φ X.state) := by
  obtain ⟨t, -, ht, hh⟩ := X.supporting_line h hy hy'
  linarith only [mul_le_mul_of_nonneg_right hh (X.prob_pos hy).le,
    mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr he)]

/-- Maximum excess at any probability, including deterministic use. -/
theorem global_bound (h : Allowed Φ) : excess (Φ X.state) ≤ X.gain X.cap := by
  by_cases hc : X.c ≤ X.k
  · apply X.gain_bound h X.cap_pos le_rfl
    apply (h.le X.state_psd).trans
    change X.state.trace.re ≤ _
    rw [X.state_trace, cap, ite_eq_left hc, X.prob_one, Complex.one_re]
  have hpos := X.hk.trans (lt_of_not_ge hc)
  have he : X.c * X.cap = X.k := by
    rw [cap, ite_eq_right hc, mul_div_cancel₀ _ hpos.ne']
  have hu : ratio X.c X.d X.cap = X.cap :=
    max_eq_left (le_of_mul_le_mul_left (X.root_lt.le.trans he.ge) hpos)
  have hh := X.support h (r := 1) one_pos (by simpa using X.hba) X.cap_pos.le
    (hu ▸ ratio_above X.hd X.hdc X.cap) (le_refl (0 : ℝ)) (by simp [he])
  unfold gain weight
  rw [hu]
  linarith only [hh, congrArg (fun s : ℝ ↦ s * X.cap) he]

end Data

end QuantumInfo.XState
