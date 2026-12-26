/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.Gibbs.FlipEquations
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The `ℤ₂` lattice gauge theory on a torus and its link-flip equations

The torus is `(ℤ/L)^D`; a link `(x, μ)` joins the site `x` to `x + e_μ`, and a configuration assigns
a sign `σ_ℓ = ±1` to every link. The action is `S = -J ∑_P σ_P`, summed over the plaquettes
`P = (x, μ, ν)` with `μ < ν`, where `σ_P = σ_μ(x) σ_ν(x+μ) σ_μ(x+ν) σ_ν(x)` (arXiv:2404.17071,
eq. `2DZ2action`, tex line 371); the Gibbs weight is `e^{-S}`.

`Z2Gauge.weight_flip`: flipping the link `ℓ = (x, μ)` multiplies the weight by
`exp (-2J σ_ℓ w_ℓ)`, where `w_ℓ = ∑_{|ν| ≠ μ} σ_ν(x+μ) σ_μ(x+ν) σ_ν(x)` is the sum of the `2(D-1)`
staples of `ℓ` (arXiv:2404.17071, the exponent of eq. `flipeq`, tex line 381, and the definition
of `w` at line 393). This is the identity behind the link-flip equation `flipeq`,
`(1 - 2χ_C(σ_ℓ)) W[C] = ⟨σ_C exp(-2J σ_ℓ w_ℓ)⟩`.
-/

@[expose] public section

open Finset

namespace Z2Gauge

variable {D L : ℕ}

/-- The sites of the torus `(ℤ/L)^D`. -/
abbrev Site (D L : ℕ) := Fin D → ZMod L

/-- The link `(x, μ)` joins `x` to `x + e_μ`. -/
abbrev Link (D L : ℕ) := Site D L × Fin D

/-- A configuration of the `ℤ₂` gauge field: a sign on every link. -/
abbrev Config (D L : ℕ) := Link D L → ℤˣ

/-- The unit vector `e_μ`. -/
def e (μ : Fin D) : Site D L := Pi.single μ 1

/-- The value `σ_ℓ ∈ {±1}` as a real number. -/
def sv (σ : Config D L) (ℓ : Link D L) : ℝ := ((σ ℓ : ℤ) : ℝ)

theorem sv_mul_self (σ : Config D L) (ℓ : Link D L) : sv σ ℓ * sv σ ℓ = 1 := by
  rcases Int.units_eq_one_or (σ ℓ) with h | h <;> simp [sv, h]

/-- The plaquette variable `σ_P = σ_μ(x) σ_ν(x+μ) σ_μ(x+ν) σ_ν(x)`. -/
def plaq (σ : Config D L) (x : Site D L) (μ ν : Fin D) : ℝ :=
  sv σ (x, μ) * sv σ (x + e μ, ν) * sv σ (x + e ν, μ) * sv σ (x, ν)

/-- `∑_P σ_P`, over the plaquettes `(x, μ, ν)` with `μ < ν`. -/
def plaqSum [NeZero L] (σ : Config D L) : ℝ :=
  ∑ x, ∑ μ, ∑ ν, if μ < ν then plaq σ x μ ν else 0

/-- The Gibbs weight `e^{-S} = exp (J ∑_P σ_P)` (arXiv:2404.17071, eq. `2DZ2action`,
tex line 371). -/
noncomputable def weight [NeZero L] (J : ℝ) (σ : Config D L) : ℝ := Real.exp (J * plaqSum σ)

theorem weight_pos [NeZero L] (J : ℝ) (σ : Config D L) : 0 < weight J σ := Real.exp_pos _

/-- The flip of the link `ℓ`, `σ_ℓ ↦ -σ_ℓ`. -/
def flip (ℓ : Link D L) : Config D L ≃ Config D L := FlipEquations.mulUpdate ℓ (-1)

theorem sv_flip (ℓ ℓ' : Link D L) (σ : Config D L) :
    sv (flip ℓ σ) ℓ' = if ℓ' = ℓ then -sv σ ℓ else sv σ ℓ' := by
  unfold flip
  rw [FlipEquations.mulUpdate_apply]
  by_cases h : ℓ' = ℓ
  · subst h; simp [sv]
  · simp [sv, h]

/-- The staple sum `w_ℓ = ∑_{|ν| ≠ μ} σ_ν(x+μ) σ_μ(x+ν) σ_ν(x)` of the link `ℓ = (x, μ)`, over the
`2(D-1)` directions `±ν` with `ν ≠ μ` (arXiv:2404.17071, tex lines 381 and 393); for `-ν` the
staple is `σ_ν(x+μ-ν) σ_μ(x-ν) σ_ν(x-ν)`. -/
def staple (σ : Config D L) (ℓ : Link D L) : ℝ :=
  ∑ ν, if ν = ℓ.2 then 0 else
    sv σ (ℓ.1 + e ℓ.2, ν) * sv σ (ℓ.1 + e ν, ℓ.2) * sv σ (ℓ.1, ν) +
      sv σ (ℓ.1 + e ℓ.2 - e ν, ν) * sv σ (ℓ.1 - e ν, ℓ.2) * sv σ (ℓ.1 - e ν, ν)

theorem e_apply_self (μ : Fin D) : (e μ : Site D L) μ = 1 := by simp [e]

theorem add_e_ne (hL : (1 : ZMod L) ≠ 0) (x : Site D L) (ν : Fin D) : x + e ν ≠ x := by
  intro h
  have := congrFun h ν
  simp only [e, Pi.add_apply, Pi.single_eq_same, add_eq_left] at this
  exact hL this

theorem sub_e_ne (hL : (1 : ZMod L) ≠ 0) (x : Site D L) (ν : Fin D) : x - e ν ≠ x := by
  intro h
  have := congrFun h ν
  simp only [e, Pi.sub_apply, Pi.single_eq_same, sub_eq_self] at this
  exact hL this

/-- The change of one plaquette under the flip of `ℓ`, when `ℓ` is none of its links. -/
theorem plaq_flip_of_notMem {ℓ : Link D L} {σ : Config D L} {x : Site D L} {μ ν : Fin D}
    (h1 : (x, μ) ≠ ℓ) (h2 : (x + e μ, ν) ≠ ℓ) (h3 : (x + e ν, μ) ≠ ℓ) (h4 : (x, ν) ≠ ℓ) :
    plaq (flip ℓ σ) x μ ν = plaq σ x μ ν := by
  simp [plaq, sv_flip, h1, h2, h3, h4]

theorem plaq_flip_sub_eq_zero_of_ne {ℓ : Link D L} {σ : Config D L} {x : Site D L} {μ ν : Fin D}
    (hμ : μ ≠ ℓ.2) (hν : ν ≠ ℓ.2) : plaq (flip ℓ σ) x μ ν - plaq σ x μ ν = 0 := by
  rw [plaq_flip_of_notMem, sub_self] <;> intro h <;> subst h <;> simp_all

/-- The sum over the sites of the change of the plaquettes `(x, μ, ν)`, for `ℓ = (y, μ)`. -/
theorem sum_plaq_flip_first (hL : (1 : ZMod L) ≠ 0) [NeZero L] (σ : Config D L) (y : Site D L)
    {μ ν : Fin D} (hμν : μ ≠ ν) :
    ∑ x, (plaq (flip (y, μ) σ) x μ ν - plaq σ x μ ν) =
      -2 * sv σ (y, μ) * (sv σ (y + e μ, ν) * sv σ (y + e ν, μ) * sv σ (y, ν) +
        sv σ (y + e μ - e ν, ν) * sv σ (y - e ν, μ) * sv σ (y - e ν, ν)) := by
  have hy := sub_e_ne hL y ν
  have hy' := add_e_ne hL y ν
  rw [Fintype.sum_eq_add y (y - e ν) (Ne.symm hy)]
  · have h1 : y - e ν + e ν = y := sub_add_cancel y (e ν)
    have h2 : y - e ν + e μ = y + e μ - e ν := by abel
    simp only [plaq, sv_flip, Prod.mk.injEq, h1, h2, hy, hy', hμν.symm, and_true, and_false,
      ite_true, ite_false]
    ring
  · intro x ⟨hx1, hx2⟩
    have hx3 : x + e ν ≠ y := fun h ↦ hx2 (by rw [← h, add_sub_cancel_right])
    rw [plaq_flip_of_notMem, sub_self] <;> simp [hx1, hx3, hμν.symm]

/-- The same for the plaquettes `(x, ν, μ)`, for `ℓ = (y, μ)`. -/
theorem sum_plaq_flip_second (hL : (1 : ZMod L) ≠ 0) [NeZero L] (σ : Config D L) (y : Site D L)
    {μ ν : Fin D} (hμν : μ ≠ ν) :
    ∑ x, (plaq (flip (y, μ) σ) x ν μ - plaq σ x ν μ) =
      -2 * sv σ (y, μ) * (sv σ (y + e μ, ν) * sv σ (y + e ν, μ) * sv σ (y, ν) +
        sv σ (y + e μ - e ν, ν) * sv σ (y - e ν, μ) * sv σ (y - e ν, ν)) := by
  have hy := sub_e_ne hL y ν
  have hy' := add_e_ne hL y ν
  rw [Fintype.sum_eq_add y (y - e ν) (Ne.symm hy)]
  · have h1 : y - e ν + e ν = y := sub_add_cancel y (e ν)
    have h2 : y - e ν + e μ = y + e μ - e ν := by abel
    simp only [plaq, sv_flip, Prod.mk.injEq, h1, h2, hy, hy', hμν.symm, and_true, and_false,
      ite_true, ite_false]
    ring
  · intro x ⟨hx1, hx2⟩
    have hx3 : x + e ν ≠ y := fun h ↦ hx2 (by rw [← h, add_sub_cancel_right])
    rw [plaq_flip_of_notMem, sub_self] <;> simp [hx1, hx3, hμν.symm]

/-- **The flip identity.** Flipping `ℓ` changes `∑_P σ_P` by `-2 σ_ℓ w_ℓ`. -/
theorem plaqSum_flip (hL : (1 : ZMod L) ≠ 0) [NeZero L] (σ : Config D L) (ℓ : Link D L) :
    plaqSum (flip ℓ σ) = plaqSum σ - 2 * sv σ ℓ * staple σ ℓ := by
  obtain ⟨y, μ⟩ := ℓ
  set g : Fin D → Fin D → ℝ := fun a b ↦ ∑ x, (plaq (flip (y, μ) σ) x a b - plaq σ x a b)
  have hsplit : plaqSum (flip (y, μ) σ) - plaqSum σ =
      ∑ a, ∑ b, if a < b then g a b else 0 := by
    simp only [plaqSum, g, ← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  have hg : ∀ a b, (if a < b then g a b else 0) =
      (if a = μ then (if μ < b then g μ b else 0) else 0) +
        (if b = μ then (if a < μ then g a μ else 0) else 0) := by
    intro a b
    by_cases ha : a = μ
    · subst ha
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb]
    · by_cases hb : b = μ
      · subst hb; simp [ha]
      · have : g a b = 0 := sum_eq_zero fun x _ ↦ plaq_flip_sub_eq_zero_of_ne ha hb
        simp [ha, hb, this]
  have hstaple : staple σ (y, μ) = ∑ ν, ((if μ < ν then
      (sv σ (y + e μ, ν) * sv σ (y + e ν, μ) * sv σ (y, ν) +
        sv σ (y + e μ - e ν, ν) * sv σ (y - e ν, μ) * sv σ (y - e ν, ν)) else 0) +
      (if ν < μ then (sv σ (y + e μ, ν) * sv σ (y + e ν, μ) * sv σ (y, ν) +
        sv σ (y + e μ - e ν, ν) * sv σ (y - e ν, μ) * sv σ (y - e ν, ν)) else 0)) := by
    refine sum_congr rfl fun ν _ ↦ ?_
    rcases lt_trichotomy μ ν with h | h | h
    · simp [h, h.ne', not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne, not_lt.mpr h.le]
  have key : plaqSum (flip (y, μ) σ) - plaqSum σ = -2 * sv σ (y, μ) * staple σ (y, μ) := by
    rw [hsplit, sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ hg a b]
    have hA : (∑ a, ∑ b, if a = μ then (if μ < b then g μ b else 0) else (0 : ℝ)) =
        ∑ b, if μ < b then g μ b else 0 := by
      rw [sum_comm]; simp
    have hB : (∑ a, ∑ b, if b = μ then (if a < μ then g a μ else 0) else (0 : ℝ)) =
        ∑ a, if a < μ then g a μ else 0 := by simp
    simp only [sum_add_distrib]
    rw [hA, hB]
    rw [hstaple, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ν _ ↦ ?_
    rcases lt_trichotomy μ ν with h | h | h
    · simp only [h, ite_true, not_lt.mpr h.le, ite_false, add_zero]
      exact sum_plaq_flip_first hL σ y h.ne
    · subst h; simp
    · simp only [h, ite_true, not_lt.mpr h.le, ite_false, zero_add]
      exact sum_plaq_flip_second hL σ y h.ne'
  linarith

/-- Flipping `ℓ` multiplies the Gibbs weight by `exp (-2J σ_ℓ w_ℓ)` (arXiv:2404.17071, eq.
`flipeq`, tex line 381). -/
theorem weight_flip (hL : (1 : ZMod L) ≠ 0) [NeZero L] (J : ℝ) (σ : Config D L) (ℓ : Link D L) :
    weight J (flip ℓ σ) / weight J σ = Real.exp (-2 * J * sv σ ℓ * staple σ ℓ) := by
  rw [weight, weight, ← Real.exp_sub, plaqSum_flip hL]
  ring_nf

end Z2Gauge
