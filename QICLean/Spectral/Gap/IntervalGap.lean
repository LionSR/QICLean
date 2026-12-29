/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.IntervalCosine
public import QICLean.Spectral.Gap.IntervalLocalization
public import QICLean.Spectral.Gap.IntervalVariational
import QICLean.Spectral.Gap.WindowSecondMoment
import QICLean.Analysis.Projection.Geometry

/-!
# A local gap criterion with a sharp finite-length threshold

Consider positive contractions `h i` around a ring of `N` terms, commuting except possibly
at neighboring positions. A common lower bound `γ` on the nonzero eigenvalues of the sums
of `m` consecutive terms gives a lower bound
`intervalGapBound m γ ≥ (γ - intervalGapThreshold m) / 2` on the nonzero eigenvalues of
the full sum. Only `m < N` is needed. The proof does not use translation invariance or a
common kernel vector.

The threshold is the Dirichlet eigenvalue `1 - cos (π/(m+1))`. At every length it equals
the open gap of the qubit singlet chain. See `ManyBody.Hamiltonian.OptimalGapThreshold`
for optimality and the precise quantifiers.

The method projects a global eigenvector onto the supports of interval Hamiltonians.
`IntervalGrowth` estimates the norm gained when an interval grows. `IntervalRamp`
tests the final increment against a linear ramp of interactions. `IntervalTrial`
uses the increments on concentric intervals to make a local trial vector.
`IntervalVariational` evaluates its Rayleigh quotient with a discrete sine profile.
`IntervalLocalization` uses a linear profile to obtain a uniform inverse-square error.
`IntervalCosine` attains the sharp leading constant for vanishing supercritical gaps.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open LinearMap Submodule Filter Topology

namespace ProjectionGeometry

open IntervalGap Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N m : ℕ}
  {h : ZMod N → E →ₗ[ℂ] E} {γ : ℝ}

/-- Uniform additive loss. The cosine estimate improves the constant when
`m * √γ` is large. The denominator is clipped only where the linear test wins. -/
noncomputable def intervalGapLoss (m : ℕ) (γ : ℝ) : ℝ :=
  min (8 / (m : ℝ) ^ 2)
    (intervalGapThreshold (m - 1) * (1 + 8 / max 1 ((m : ℝ) * √γ - 4)))

theorem intervalGapLoss_nonneg (m : ℕ) (γ : ℝ) : 0 ≤ intervalGapLoss m γ := by
  refine le_min (by positivity) (mul_nonneg (intervalGapThreshold_nonneg _) ?_)
  positivity

theorem intervalGapLoss_le (m : ℕ) (γ : ℝ) : intervalGapLoss m γ ≤ 8 / (m : ℝ) ^ 2 :=
  min_le_left _ _

/-- The loss has coefficient `π²/2` throughout the regime `m² γ → ∞`. -/
theorem tendsto_intervalGapLoss {g : ℕ → ℝ}
    (hg : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * g m) atTop atTop) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * intervalGapLoss m (g m)) atTop (𝓝 (π ^ 2 / 2)) := by
  have hx : Tendsto (fun m : ℕ ↦ (m : ℝ) * √(g m)) atTop atTop := by
    refine (tendsto_sqrt_atTop.comp hg).congr fun m ↦ ?_
    simp only [Function.comp_apply, sqrt_mul (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _)]
  have hy : Tendsto (fun m : ℕ ↦ max 1 ((m : ℝ) * √(g m) - 4)) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [hx.eventually (eventually_ge_atTop (b + 4))] with m hm
    exact le_max_of_le_right (by linarith only [hm])
  have ht : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * intervalGapThreshold (m - 1))
      atTop (𝓝 (π ^ 2 / 2)) := by
    have hs : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop := by
      refine tendsto_atTop.2 fun b ↦ ?_
      filter_upwards [eventually_ge_atTop (b + 1)] with m hm
      omega
    refine (tendsto_intervalGapThreshold.comp hs).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    simp [Nat.cast_sub hm]
  have hc := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (8 : ℝ))).div_atTop hy)
  have hl := (tendsto_const_nhds (x := (8 : ℝ))).min (ht.mul hc)
  rw [add_zero, mul_one, min_eq_right (by linarith only [pi_sq_lt_ten] : π ^ 2 / 2 ≤ 8)] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [intervalGapLoss, mul_min_of_nonneg _ _ (sq_nonneg (m : ℝ)),
    mul_div_cancel₀ _ (by positivity : (m : ℝ) ^ 2 ≠ 0), mul_assoc]

/-- Lower bound from three tests on the same local data. The sine sets the threshold,
the unweighted test is exact for two terms, and localization loses at most `8/m²`. -/
noncomputable def intervalGapBound (m : ℕ) (γ : ℝ) : ℝ :=
  max ((γ - intervalGapThreshold m) / 2)
    (max ((m * γ - 1) / max 1 (m - 1 : ℝ)) (γ - intervalGapLoss m γ))

theorem half_le_intervalGapBound (m : ℕ) (γ : ℝ) :
    (γ - intervalGapThreshold m) / 2 ≤ intervalGapBound m γ :=
  le_max_left _ _

theorem sub_intervalGapLoss_le_intervalGapBound (m : ℕ) (γ : ℝ) :
    γ - intervalGapLoss m γ ≤ intervalGapBound m γ :=
  le_trans (le_max_right _ _) (le_max_right _ _)

theorem localized_le_intervalGapBound (m : ℕ) (γ : ℝ) :
    γ - 8 / (m : ℝ) ^ 2 ≤ intervalGapBound m γ :=
  (sub_le_sub_left (intervalGapLoss_le _ _) _).trans
    (sub_intervalGapLoss_le_intervalGapBound _ _)

theorem intervalGapBound_pos (hγ : intervalGapThreshold m < γ) :
    0 < intervalGapBound m γ :=
  (div_pos (sub_pos.mpr hγ) (by norm_num)).trans_le (half_le_intervalGapBound m γ)

/-- In the normalized range, the comparison recovers the input bound from below. -/
theorem intervalGapBound_le (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    intervalGapBound m γ ≤ γ := by
  refine max_le ?_ (max_le ?_ (sub_le_self _ (intervalGapLoss_nonneg _ _)))
  · linarith only [intervalGapThreshold_nonneg m, hγ]
  · rw [div_le_iff₀ (lt_max_of_lt_left zero_lt_one)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) hγ)
    linarith only [hγ']

/-- For a three-site test, the unweighted comparison gives the best of the three
bounds throughout the gapped regime. -/
theorem intervalGapBound_two (hγ : 1 / 2 ≤ γ) :
    intervalGapBound 2 γ = 2 * γ - 1 := by
  have he : 1 ≤ intervalGapLoss 2 γ := by
    have hp : 0 ≤ 8 / max 1 (2 * √γ - 4) := by positivity
    norm_num [intervalGapLoss, intervalGapThreshold, Real.cos_pi_div_two]
    exact hp
  norm_num [intervalGapBound, intervalGapThreshold, Real.cos_pi_div_three]
  rw [max_eq_left (by linarith : γ - intervalGapLoss 2 γ ≤ 2 * γ - 1)]
  exact max_eq_right (by linarith only [hγ])

/-- The certified fraction tends to one throughout the regime above inverse-square
scaling, including local gaps that approach zero. -/
theorem tendsto_intervalGapBound_div {g : ℕ → ℝ}
    (hg : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * g m) atTop atTop)
    (hg' : ∀ᶠ m in atTop, g m ≤ 1) :
    Tendsto (fun m ↦ intervalGapBound m (g m) / g m) atTop (𝓝 1) := by
  have hlow := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (8 : ℝ))).div_atTop hg)
  rw [sub_zero] at hlow
  have hp : ∀ᶠ m in atTop, 0 < g m :=
    (hg.eventually (eventually_gt_atTop 0)).mono fun m hm ↦
      pos_of_mul_pos_right hm (sq_nonneg _)
  refine hlow.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [hp, eventually_gt_atTop 0] with m hm hm'
    have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm'
    refine le_trans ?_ (div_le_div_of_nonneg_right (localized_le_intervalGapBound _ _) hm.le)
    field_simp
    linarith
  · filter_upwards [hp, hg'] with m hm hm'
    exact (div_le_one hm).mpr (intervalGapBound_le hm.le hm')

/-- Orthogonal projections satisfy the one-term contraction condition automatically. -/
theorem IntervalGap.IsChain.of_projections (hp : ∀ i, (h i).IsSymmetricProjection)
    (hc : ∀ (d : ℕ), 2 ≤ d → d + 2 ≤ N → ∀ i : ZMod N, Commute (h i) (h (i + d))) :
    IsChain h := by
  refine ⟨fun i ↦ (hp i).isPositive, fun i v ↦ ?_, hc⟩
  have hv := sq_nonneg ‖h i v - v‖
  have he := (hp i).re_inner_apply_apply_self v
  rw [inner_self_eq_norm_sq] at he
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex] at hv
  rw [RCLike.re_to_complex] at he
  unfold form
  linarith only [hv, he]

variable [FiniteDimensional ℂ E] [NeZero N]

private theorem cosine_loss {v : E} {lam : ℝ}
    (hc : IsChain h) (hm : 1 ≤ m) (hN : m < N) (hv : (∑ i, h i) v = (lam : ℂ) • v)
    (hl : 0 < lam) (he : 0 < form (∑ i, h i) v v)
    (hg : ∀ s x, x ∈ (ker (cyclicWindowSum h m s))ᗮ →
      γ * ‖x‖ ^ 2 ≤ form (cyclicWindowSum h m s) x x)
    (hu : (m : ℝ) * γ ≤ 1 + (m - 1 : ℝ) * lam)
    (h₈ : γ - 8 / (m : ℝ) ^ 2 ≤ lam) : γ - intervalGapLoss m γ ≤ lam := by
  rw [sub_le_comm, intervalGapLoss]
  refine le_min (sub_le_comm.mp h₈) ?_
  have ht := intervalGapThreshold_nonneg (m - 1)
  have hp : 0 ≤ 8 / max 1 ((m : ℝ) * √γ - 4) := by positivity
  rcases le_or_gt γ lam with hγ | hγ
  · exact (sub_nonpos.mpr hγ).trans (mul_nonneg ht (by positivity))
  rcases hm.eq_or_lt with h₁ | h₁
  · subst m
    norm_num [intervalGapThreshold] at hu ⊢
    norm_num at hp
    linarith
  rcases le_total 1 ((m : ℝ) * √γ - 4) with hx | hx
  · have hb := hc.cosine_bound hv hl he h₁ hN.le hγ.le hg
    rw [intervalGapThreshold, Nat.cast_sub hm, Nat.cast_one, sub_add_cancel, max_eq_right hx]
    have hpos : 0 < (m : ℝ) * √γ - 4 := zero_lt_one.trans_le hx
    field_simp
    linarith only [hb]
  rw [max_eq_left hx]
  apply le_trans (sub_le_comm.mp h₈)
  rw [div_le_iff₀ (by positivity)]
  rcases (show 2 ≤ m by omega).eq_or_lt with h₂ | h₂
  · subst m
    norm_num [intervalGapThreshold, cos_pi_div_two]
  have hlow := intervalGapThreshold_mul_sq_ge (show 2 ≤ m - 1 by omega)
  rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel] at hlow
  linarith only [hlow]

private theorem bound_of_eigenvector {v : E} {lam : ℝ}
    (hc : IsChain h) (hm : 1 ≤ m) (hN : m < N) (hv : (∑ i, h i) v = (lam : ℂ) • v)
    (hl : 0 < lam) (he : 0 < form (∑ i, h i) v v)
    (hg : ∀ s x, x ∈ (ker (cyclicWindowSum h m s))ᗮ →
      γ * ‖x‖ ^ 2 ≤ form (cyclicWindowSum h m s) x x) :
    intervalGapBound m γ ≤ lam := by
  rcases le_or_gt γ 0 with hγ | hγ
  · refine max_le ?_ (max_le ?_ ((sub_le_self _ (intervalGapLoss_nonneg _ _)).trans
      (hγ.trans hl.le)))
    · linarith only [hl, hγ, intervalGapThreshold_nonneg m]
    · apply le_trans _ hl.le
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hγ).trans zero_le_one))
        (le_max_of_le_left zero_le_one)
  have hu := hc.unweighted_bound hv he hm hN hγ.le hg
  have ha : (γ - intervalGapThreshold m) / 2 ≤ lam := by
    rcases hm.eq_or_lt with h₁ | h₁
    · subst m
      norm_num [intervalGapThreshold, Real.cos_pi_div_two] at hu ⊢
      linarith only [hu, hl]
    exact hc.eigenvector_bound hv hl he hN h₁ hg
  refine max_le ha (max_le ?_ ?_)
  · rw [div_le_iff₀ (lt_max_of_lt_left zero_lt_one)]
    exact le_trans (by linarith only [hu])
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hl.le)
  · apply cosine_loss hc hm hN hv hl he hg hu
    by_cases hm₃ : 3 ≤ m
    · rcases le_total 3 ((m : ℝ) ^ 2 * lam) with hx | hx
      · exact hc.localization_bound hv hl he hN.le hm₃ hx hg
      have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
      have ht := intervalGapThreshold_le m
      rw [le_div_iff₀ (by positivity)] at ht
      rw [sub_le_comm, le_div_iff₀ (by positivity)]
      linarith only [ht, hx, pi_sq_lt_ten, intervalGapThreshold_nonneg m,
        mul_nonneg (intervalGapThreshold_nonneg m) hm₀.le,
        mul_le_mul_of_nonneg_left ha (sq_nonneg (m : ℝ))]
    interval_cases m <;> norm_num at hu ⊢ <;> linarith only [hl, hu]

/-- **Finite-size criterion on a ring of positive contractions.** Here `m` counts interaction
terms, hence an open block on `m + 1` sites in the nearest-neighbor spin-chain application.
The local and global gaps are measured above the kernel. When the kernel is zero they are
lower bounds on the entire spectrum. -/
theorem cyclic_gap_of_window_gaps (hc : IsChain h) (hm : 1 ≤ m) (hN : m < N)
    (hgap : ∀ s : ZMod N, ∀ μ : ℂ, Module.End.HasEigenvalue (cyclicWindowSum h m s) μ →
      μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (∑ i, h i) μ →
      μ = 0 ∨ (intervalGapBound m γ : ℂ) ≤ μ := by
  have hg (s : ZMod N) (x : E) (hx : x ∈ (ker (cyclicWindowSum h m s))ᗮ) :
      γ * ‖x‖ ^ 2 ≤ form (cyclicWindowSum h m s) x x := by
    have he := (hc.window_pos m s).forall_hasEigenvalue_iff_re_inner.mp (hgap s) x hx
    exact he.trans_eq (inner_re_symm (𝕜 := ℂ) _ _)
  intro μ hμ
  obtain ⟨i, rfl⟩ := hc.sum_pos.isSymmetric.exists_eigenvalues_eq rfl hμ
  refine Or.imp Complex.ofReal_eq_zero.mpr Complex.real_le_real.mpr ?_
  rcases (hc.sum_pos.nonneg_eigenvalues rfl i).eq_or_lt with hi | hi
  · exact .inl hi.symm
  right
  change intervalGapBound m γ ≤ hc.sum_pos.isSymmetric.eigenvalues rfl i
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv' : (∑ j, h j) v = (hc.sum_pos.isSymmetric.eigenvalues rfl i : ℂ) • v :=
    hv.apply_eq_smul
  have he : 0 < form (∑ i, h i) v v := by
    rw [form_eigenvector hc.sum_pos.isSymmetric hv',
      ← RCLike.re_to_complex, inner_self_eq_norm_sq]
    exact mul_pos hi (pow_pos (norm_pos_iff.mpr hv.2) 2)
  exact bound_of_eigenvector hc hm hN hv' hi he hg

end ProjectionGeometry
