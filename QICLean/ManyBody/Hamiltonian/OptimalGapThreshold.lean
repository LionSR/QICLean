/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.IntervalGap
public import QICLean.ManyBody.Hamiltonian.SingletGap

/-!
# The sharp one-dimensional local gap threshold

Consider all translation-invariant nearest-neighbor projector chains whose terms share a
nonzero kernel vector on each ring. A threshold at length `m` is sufficient if an open gap
above it on `m + 1` sites guarantees a uniform gap on all sufficiently large rings.
The eventual gap and the minimum volume may depend on the interaction.

The sufficient thresholds form the closed ray starting at the open singlet gap
`1 - cos (π / (m + 1))`. The infimum is attained at every positive length.
Its leading coefficient in the inverse square of the number of open sites is `π²/2`.

For the comparison with the earlier coefficient 6 and the spin-wave obstruction, see
Gosset and Mozgunov, arXiv:1512.00088, Theorem 3 and Section 2.
-/

@[expose] public section

open Filter Real ProjectionGeometry
open scoped Topology ComplexOrder MatrixOrder

namespace ManyBody.Interaction

/-- A universal sufficient threshold for a gap above zero. Here `m` counts terms.
The eventual quantifier uses `n + 2` so every volume is a valid ring. -/
def IsPeriodicGapThreshold (m : ℕ) (t : ℝ) : Prop :=
  ∀ d : ℕ, ∀ h : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ, IsStarProjection h →
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → (translationInvariant N h).zeroSpace ≠ ⊥) →
    ∀ γ : ℝ, t < γ → IsGapped (chainTranslates 2 (m + 1) h).hamiltonian 0 γ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, IsGapped (translationInvariant (n + 2) h).hamiltonian 0 δ

/-- Infimum over sufficient thresholds for all finite site dimensions. -/
noncomputable def optimalPeriodicGapThreshold (m : ℕ) : ℝ :=
  sInf {t : ℝ | IsPeriodicGapThreshold m t}

/-- A periodic lower bound from one open gap test. The bound is common to all
frustration-free projector interactions. The minimum ring size may depend on the bond. -/
def IsPeriodicGapBound (m : ℕ) (γ δ : ℝ) : Prop :=
  ∀ d : ℕ, ∀ h : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ, IsStarProjection h →
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → (translationInvariant N h).zeroSpace ≠ ⊥) →
    IsGapped (chainTranslates 2 (m + 1) h).hamiltonian 0 γ →
      ∀ᶠ n : ℕ in atTop, IsGapped (translationInvariant (n + 2) h).hamiltonian 0 δ

variable {m : ℕ} {γ δ : ℝ}

/-- Each of the three tests combined in `intervalGapBound` is uniform in the bond. -/
theorem isPeriodicGapBound_intervalGapBound (hm : 1 ≤ m) (γ : ℝ) :
    IsPeriodicGapBound m γ (intervalGapBound m γ) := by
  intro d h hp hff hg
  filter_upwards [eventually_ge_atTop m] with n hn
  exact isGapped_translationInvariant_of_chainTranslates hp.nonneg hp.le_one hm (by omega)
    (hff _ (by omega)) hg

/-- A single positive periodic lower bound works for all bonds passing the test
if and only if the prescribed local gap strictly exceeds the singlet value. -/
theorem exists_pos_periodicGapBound_iff (hm : 1 ≤ m) (γ : ℝ) :
    (∃ δ > 0, IsPeriodicGapBound m γ δ) ↔ intervalGapThreshold m < γ := by
  constructor
  · rintro ⟨δ, hδ, hb⟩
    by_contra! hle
    have hg := hb 2 SpinChain.singletBond SpinChain.singletBond_isStarProjection
      (fun _ _ h ↦ SpinChain.ring_singlet_zeroSpace h)
      ((SpinChain.open_singlet_isGapped m).mono hle)
    obtain ⟨n, hn, hn'⟩ := (hg.and (SpinChain.ring_singlet_gapless hδ)).exists
    exact hn' hn
  · exact fun ht ↦ ⟨_, intervalGapBound_pos ht, isPeriodicGapBound_intervalGapBound hm γ⟩

/-- Sufficiency follows from the finite-volume bound, including rings barely longer
than the tested interval. -/
theorem isPeriodicGapThreshold_intervalGapThreshold (hm : 1 ≤ m) :
    IsPeriodicGapThreshold m (intervalGapThreshold m) := by
  intro d h hp hff γ hγ hg
  exact ⟨_, intervalGapBound_pos hγ, isPeriodicGapBound_intervalGapBound hm γ d h hp hff hg⟩

/-- Necessity follows already from the translation-invariant qubit singlet projector. -/
theorem IsPeriodicGapThreshold.dirichlet_le {t : ℝ} (ht : IsPeriodicGapThreshold m t) :
    1 - cos (π / (m + 1)) ≤ t := by
  by_contra! hlt
  obtain ⟨δ, hδ, hgap⟩ := ht 2 SpinChain.singletBond SpinChain.singletBond_isStarProjection
    (fun _ _ h ↦ SpinChain.ring_singlet_zeroSpace h) _ hlt (SpinChain.open_singlet_isGapped m)
  obtain ⟨n, hn, hn'⟩ := (hgap.and (SpinChain.ring_singlet_gapless hδ)).exists
  exact hn' hn

/-- **Sharp threshold.** A number is sufficient exactly when it is at least the
open singlet gap. At the threshold itself the hypothesis requires a strict excess. -/
theorem isPeriodicGapThreshold_iff (hm : 1 ≤ m) (t : ℝ) :
    IsPeriodicGapThreshold m t ↔ 1 - cos (π / (m + 1)) ≤ t := by
  refine ⟨IsPeriodicGapThreshold.dirichlet_le, ?_⟩
  intro ht d h hp hff γ hγ hg
  exact isPeriodicGapThreshold_intervalGapThreshold hm d h hp hff γ (ht.trans_lt hγ) hg

/-- The least sufficient threshold for an interval of `m` terms. -/
theorem optimalPeriodicGapThreshold_eq (hm : 1 ≤ m) :
    optimalPeriodicGapThreshold m = 1 - cos (π / (m + 1)) := by
  unfold optimalPeriodicGapThreshold
  simp_rw [isPeriodicGapThreshold_iff hm]
  exact csInf_Ici

/-- **Quantitative obstruction at each open gap.** For every `γ` strictly above the
threshold and at most one, a qubit projector has open-chain gap exactly `γ` and periodic
gap exactly `δ` at every volume of at least three. No larger universal periodic lower
bound can follow from the open-chain hypothesis alone. -/
theorem exists_qubit_gap_obstruction {γ : ℝ}
    (hγ : intervalGapThreshold m < γ) (hγ' : γ ≤ 1) :
    let δ := (γ - intervalGapThreshold m) / (1 - intervalGapThreshold m)
    0 < δ ∧ ∃ h : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
      IsStarProjection h ∧ IsGapped (chainTranslates 2 (m + 1) h).hamiltonian 0 γ ∧
      (γ : ℂ) ∈ spectrum ℂ (chainTranslates 2 (m + 1) h).hamiltonian ∧
        ∀ (N : ℕ) [NeZero N], 2 ≤ N →
          (translationInvariant N h).zeroSpace ≠ ⊥ ∧
          (δ : ℂ) ∈ spectrum ℂ (translationInvariant N h).hamiltonian ∧
          (3 ≤ N → IsGapped (translationInvariant N h).hamiltonian 0 δ) := by
  intro δ
  have hc := sub_pos.mpr (hγ.trans_le hγ')
  let t := (1 - γ) / (2 * (1 - intervalGapThreshold m))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hγ') (by positivity)
  have ht' : t ≤ 1 / 2 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith only [hγ]
  let p := (1 + √(1 - 4 * t ^ 2)) / 2
  have hp : p * (1 - p) = t ^ 2 := by
    have he := sq_sqrt (show 0 ≤ 1 - 4 * t ^ 2 by nlinarith)
    unfold p
    linarith only [he]
  let b : SpinChain.XXZBond := ⟨p, t, ht, hp⟩
  have hm : 0 < m := by
    by_contra! h
    norm_num [show m = 0 by omega, intervalGapThreshold] at hc
  have he : 1 - 2 * b.t * cos (π / (m + 1)) = γ := by
    change 1 - 2 * t * _ = γ
    have ht₀ : t * (2 * (1 - intervalGapThreshold m)) = 1 - γ :=
      div_mul_cancel₀ _ (by positivity)
    unfold intervalGapThreshold at ht₀
    linarith only [ht₀]
  refine ⟨div_pos (sub_pos.mpr hγ) hc, b.interaction, b.isStarProjection, he ▸ b.open_isGapped m,
    ?_, ?_⟩
  · rw [← he]
    exact b.open_eigenvalue hm
  · intro N _ hN
    have hr : δ = 1 - 2 * b.t := by
      change δ = 1 - 2 * t
      unfold δ t
      field_simp
      ring
    rw [hr]
    exact ⟨b.ring_zeroSpace hN, b.ring_uniform_mode hN, b.ring_isGapped⟩

/-- The exactly solvable qubit interaction bounds every universal transfer from above. -/
theorem IsPeriodicGapBound.le_qubit (hb : IsPeriodicGapBound m γ δ)
    (hγ : intervalGapThreshold m < γ) (hγ' : γ ≤ 1) :
    δ ≤ (γ - intervalGapThreshold m) / (1 - intervalGapThreshold m) := by
  obtain ⟨hd, h, hp, hg, _, hall⟩ := exists_qubit_gap_obstruction hγ hγ'
  obtain ⟨n, hn⟩ := (hb 2 h hp (fun N _ hN ↦ (hall N hN).1) hg).exists
  have he := (isGapped_iff_spectrum.mp hn).2 _ (hall (n + 2) (by omega)).2.1
  simpa only [Complex.ofReal_zero, zero_add, Complex.ofReal_eq_zero, hd.ne',
    false_or, Complex.real_le_real] using he

/-- **Exact three-site test.** The best periodic lower bound from a prescribed gap
above one half on three sites is twice the gap minus one. -/
theorem isPeriodicGapBound_two_iff (hγ : 1 / 2 < γ) (hγ' : γ ≤ 1) :
    IsPeriodicGapBound 2 γ δ ↔ δ ≤ 2 * γ - 1 := by
  constructor
  · intro hb
    have ht : intervalGapThreshold 2 = 1 / 2 := by
      norm_num [intervalGapThreshold, cos_pi_div_three]
    apply (hb.le_qubit (ht.trans_lt hγ) hγ').trans
    rw [ht]
    exact le_of_eq (by ring)
  · intro hd d h hp hff hg
    have hb := isPeriodicGapBound_intervalGapBound (m := 2) (by decide) γ d h hp hff hg
    rw [intervalGapBound_two hγ.le] at hb
    exact hb.mono fun n hn ↦ hn.mono hd

/-- **Necessary loss at a prescribed limiting gap.** When the local test converges
to `g`, even a volume-dependent universal bound must lose at least
`(1 - g) π²/2` in the lower limit after rescaling by the square of the open size. -/
theorem periodicGapBound_loss_eventually {a b : ℕ → ℝ} {g c : ℝ}
    (ha : Tendsto a atTop (𝓝 g))
    (ht : ∀ᶠ m in atTop, intervalGapThreshold m < a m ∧ a m ≤ 1)
    (hb : ∀ᶠ m in atTop, IsPeriodicGapBound m (a m) (b m))
    (hc : c < (1 - g) * (π ^ 2 / 2)) :
    ∀ᶠ m : ℕ in atTop, c < (m + 1 : ℝ) ^ 2 * (a m - b m) := by
  have hl := ((tendsto_const_nhds (x := 1)).sub ha).mul tendsto_intervalGapThreshold
  filter_upwards [ht, hb, hl.eventually (lt_mem_nhds hc)] with m hm hb' hc'
  have h₁ := sub_pos.mpr (hm.1.trans_le hm.2)
  have hd := hb'.le_qubit hm.1 hm.2
  have he : (1 - a m) * intervalGapThreshold m ≤ a m - b m := by
    have hp := mul_nonneg (sub_nonneg.mpr hm.2) (sq_nonneg (intervalGapThreshold m))
    apply le_trans _ (sub_le_sub_left hd _)
    rw [le_sub_comm, div_le_iff₀ h₁]
    linarith only [hp]
  refine lt_of_lt_of_le hc' ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

/-- Even for one fixed XXZ interaction with `0 < t < 1/2`, the difference between
the open and periodic gaps has a nonzero inverse-square leading term. -/
theorem tendsto_xxz_gap_difference (b : SpinChain.XXZBond) :
    Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) ^ 2 *
      ((1 - 2 * b.t * cos (π / (m + 1))) - (1 - 2 * b.t)))
      atTop (𝓝 (b.t * π ^ 2)) := by
  have he := tendsto_intervalGapThreshold.const_mul (2 * b.t)
  rw [show 2 * b.t * (π ^ 2 / 2) = b.t * π ^ 2 by ring] at he
  refine he.congr fun m ↦ ?_
  unfold intervalGapThreshold
  ring

/-- **Optimal leading constant.** Measured in the number `m + 1` of open sites, the
best universal local gap threshold is asymptotic to `π² / (2 (m + 1)²)`. -/
theorem tendsto_optimalPeriodicGapThreshold :
    Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) ^ 2 * optimalPeriodicGapThreshold m)
      atTop (𝓝 (π ^ 2 / 2)) := by
  refine tendsto_intervalGapThreshold.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [optimalPeriodicGapThreshold_eq hm, intervalGapThreshold]

/-- **Sharp additive loss for local gaps vanishing more slowly than `1/m²`.**
Our bound loses exactly `π²/2` to leading order in units of the inverse square
of the open size. By `periodicGapBound_loss_eventually` no universal estimate
can improve that coefficient. -/
theorem tendsto_intervalGapBound_loss {g : ℕ → ℝ}
    (hg : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * g m) atTop atTop)
    (hg₀ : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) ^ 2 * (g m - intervalGapBound m (g m)))
      atTop (𝓝 (π ^ 2 / 2)) := by
  have ht : ∀ᶠ m in atTop, intervalGapThreshold m < g m ∧ g m ≤ 1 := by
    filter_upwards [hg.eventually (eventually_gt_atTop (π ^ 2 / 2)),
      hg₀.eventually (gt_mem_nhds zero_lt_one)] with m hm hm'
    refine ⟨?_, hm'.le⟩
    have hp : 0 < g m := pos_of_mul_pos_right (lt_trans (by positivity) hm) (sq_nonneg _)
    apply (intervalGapThreshold_le m).trans_lt
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hm, hp, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp.le]
  rw [tendsto_order]
  constructor
  · intro c hc
    refine periodicGapBound_loss_eventually hg₀ ht ?_ (by simpa using hc)
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact isPeriodicGapBound_intervalGapBound hm _
  · intro c hc
    have hratio := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hx := (hratio.pow 2).mul (tendsto_intervalGapLoss hg)
    rw [add_zero, one_pow, one_mul] at hx
    filter_upwards [hx.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with m hm hm'
    have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm'
    have he : (1 + 1 / (m : ℝ)) ^ 2 * (m ^ 2 * intervalGapLoss m (g m)) =
        (m + 1 : ℝ) ^ 2 * intervalGapLoss m (g m) := by field_simp
    rw [he] at hm
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (sub_le_comm.mp (sub_intervalGapLoss_le_intervalGapBound _ _)) (sq_nonneg _)) hm

end ManyBody.Interaction
