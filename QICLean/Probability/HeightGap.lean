/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.HeightMoments
public import QICLean.Spectral.Eigenvalue.HeatRate

/-!
# The gap from the height correlation

For a nonempty finite set of integer heights with positive rates and a
nonnegative, even, submodular potential having finite sublevels, the sum
of the two-time height correlations decays at precisely the gap above
the vacuum. The leading coefficient is strictly positive. No simplicity
assumption is needed for the first excited energy.

This is the general height model form of
[the compact QED problem, Theorem 2](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md).
The geometry only enters through the hypotheses on the potential.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {ι J E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sum over all ordered pairs of sites, where `u i` is the
vacuum multiplied by the height at site `i`. -/
noncomputable def heightCorrelationSum (S : ℝ → E →L[ℝ] E) (u : ι → E) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, ⟪u i, S t (u j)⟫_ℝ

/-- The sum of the correlations is one autocorrelation. -/
theorem heightCorrelationSum_eq (S : ℝ → E →L[ℝ] E) (u : ι → E) (t : ℝ) :
    heightCorrelationSum S u t = ⟪∑ i, u i, S t (∑ i, u i)⟫_ℝ := by
  rw [sum_inner]
  simp only [heightCorrelationSum, map_sum, inner_sum]

namespace IsHeightSpectrum

variable [DecidableEq ι] [CompleteSpace E]
    {b : HilbertBasis (ι → ℤ) ℝ E} {r : ι → ℝ} {V : (ι → ℤ) → ℝ}
    {v : HilbertBasis J ℝ E} {e : J → ℝ} {o : J} {S : ℝ → E →L[ℝ] E} {w : E}
    {u : ι → E}

/-- A bound on the height correlation sum with any finite prefactor
is equivalent to a lower bound for all excitation energies. -/
theorem rate_iff (h : IsHeightSpectrum b r V v e o S w)
    (hu : ∀ i x, b.repr (u i) x = (x i : ℝ) * b.repr w x) (m : ℝ) :
    (∀ j, j ≠ o → m ≤ e j - e o) ↔
      ∃ C : ℝ, ∀ t, 0 ≤ t → heightCorrelationSum S u t ≤ C * Real.exp (-m * t) := by
  obtain ⟨a, ha, he⟩ := h.ground (j := o) rfl
  rw [← h.heat.norm_le_iff o m]
  simpa only [he, real_inner_smul_left, mul_eq_zero, ha, false_or, heightCorrelationSum]
    using (h.flow.correlations hu).2 m

/-- The total height is orthogonal to the vacuum and, for a nonempty
set of sites, nonzero. Evaluate at the all-ones configuration. -/
theorem total_height [Nonempty ι] (h : IsHeightSpectrum b r V v e o S w)
    (hu : ∀ i x, b.repr (u i) x = (x i : ℝ) * b.repr w x) :
    v.repr (∑ i, u i) o = 0 ∧ ∑ i, u i ≠ 0 := by
  have H (x : ι → ℤ) : b.repr (∑ i, u i) x = (∑ i, (x i : ℝ)) * b.repr w x := by
    simp only [b.repr_apply_apply, inner_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa only [b.repr_apply_apply] using hu i x
  constructor
  · obtain ⟨a, _, he⟩ := h.ground (j := o) rfl
    rw [v.repr_apply_apply, he, real_inner_smul_left,
      h.flow.inner_eq_zero (f := fun x ↦ ∑ i, (x i : ℝ)) (by simp) H, mul_zero]
  · have hp : 0 < b.repr (∑ i, u i) 1 := by
      rw [H]
      exact mul_pos (Finset.sum_pos (fun i _ ↦ by simp) Finset.univ_nonempty)
        (h.flow.invariant.1 1)
    intro he
    rw [he, b.repr_apply_apply, inner_zero_right] at hp
    exact (lt_irrefl _ hp)

/-- The gap is attained on the support of the total height. In
particular its positive leading coefficient gives a finite-time
lower bound and the logarithmic decay rate is the spectral gap. -/
theorem gap [Nonempty ι] (h : IsHeightSpectrum b r V v e o S w)
    (hu : ∀ i x, b.repr (u i) x = (x i : ℝ) * b.repr w x) :
    ∃ k, k ≠ o ∧ 0 < e k - e o ∧ (∀ j, j ≠ o → e k - e o ≤ e j - e o) ∧
      v.repr (∑ i, u i) k ≠ 0 ∧
      Tendsto (fun t ↦ -Real.log (heightCorrelationSum S u t) / t) atTop (𝓝 (e k - e o)) ∧
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun t ↦ Real.exp ((e k - e o) * t) * heightCorrelationSum S u t)
          atTop (𝓝 c) ∧
        ∀ t, 0 ≤ t → c * Real.exp (-(e k - e o) * t) ≤ heightCorrelationSum S u t ∧
          heightCorrelationSum S u t ≤ ‖∑ i, u i‖ ^ 2 * Real.exp (-(e k - e o) * t) := by
  obtain ⟨hz, hn⟩ := h.total_height hu
  have hf (a : ℝ) : {j | e j - e o ≤ a}.Finite :=
    (h.spectrum.finite_le (a + e o)).subset fun j hj ↦ by
      exact show e j ≤ a + e o from sub_le_iff_le_add.mp (show e j - e o ≤ a from hj)
  obtain ⟨k, hk, _, c, hc, hl, hb⟩ := h.heat.exists_leading_rate hf hn
  have hko : k ≠ o := fun he ↦ hk (he.symm ▸ hz)
  have he := (h.rate_iff hu (e k - e o)).mpr
    ⟨‖∑ i, u i‖ ^ 2, fun t ht ↦ by rw [heightCorrelationSum_eq]; exact (hb t ht).2⟩
  refine ⟨k, hko, sub_pos.mpr (h.strict _ hko), he, hk, ?_, c, hc, ?_, ?_⟩
  · simp_rw [heightCorrelationSum_eq]
    exact Real.tendsto_neg_log_div_of_exp_mul hc hl
  · simpa only [heightCorrelationSum_eq] using hl
  · simpa only [heightCorrelationSum_eq] using hb

end IsHeightSpectrum

variable [DecidableEq ι] [CompleteSpace E]

/-- Simultaneous spectral data, vacuum and height vectors on a given
configuration basis. A point of this type records a choice of real
orthonormal eigenbasis and its associated heat evolution. -/
structure HeightSystem (b : HilbertBasis (ι → ℤ) ℝ E) (r : ι → ℝ) (V : (ι → ℤ) → ℝ) where
  J : Type
  v : HilbertBasis J ℝ E
  e : J → ℝ
  o : J
  S : ℝ → E →L[ℝ] E
  w : E
  u : ι → E
  spec : IsHeightSpectrum b r V v e o S w
  heights : ∀ i x, b.repr (u i) x = (x i : ℝ) * b.repr w x

/-- Construct all the data used in `IsHeightSpectrum.gap` and
`IsHeightSpectrum.rate_iff` from the rates and potential alone. -/
theorem HeightSystem.nonempty (b : HilbertBasis (ι → ℤ) ℝ E)
    {r : ι → ℝ} {V : (ι → ℤ) → ℝ}
    (hr : ∀ i, 0 < r i) (hV : ∀ x, 0 ≤ V x) (he : ∀ x, V (-x) = V x)
    (hsub : ∀ x y, V (x ⊓ y) + V (x ⊔ y) ≤ V x + V y)
    (hfin : ∀ s : ℝ, {x | V x ≤ s}.Finite) :
    Nonempty (HeightSystem b r V) := by
  obtain ⟨J, v, e, o, S, w, h⟩ := exists_height_spectrum b hr hV he hsub hfin
  obtain ⟨u, hu⟩ := h.exists_heights hfin
  exact ⟨J, v, e, o, S, w, u, h, hu⟩

/-- All two-time correlations of heights are nonnegative, including at
time zero. -/
theorem HeightSystem.nonneg {b : HilbertBasis (ι → ℤ) ℝ E}
    {r : ι → ℝ} {V : (ι → ℤ) → ℝ} (A : HeightSystem b r V)
    (i j : ι) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ ⟪A.u i, A.S t (A.u j)⟫_ℝ :=
  (A.spec.flow.correlations A.heights).1 i j t ht

end ProbabilityTheory
