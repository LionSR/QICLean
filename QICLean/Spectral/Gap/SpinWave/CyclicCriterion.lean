/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.CenteredChain
import QICLean.Spectral.Gap.PositiveSquareGap
import QICLean.Algebra.Combinatorics.ZModCyclicSums
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# A spin-wave threshold for the finite-size criterion

If every open window of `k` consecutive positive contractions has gap at least
`γ` above the kernel, then their sum on a ring has gap at least

`(γ - (1 - cos (π / (k+1)))) / 2`.

Only terms at cyclic distance one may fail to commute, and the ring has at least
`2k` terms. Neither translation invariance nor a tensor product structure is needed.
We take a direct sum over all translates of the interactions, so that the one- and
two-bond moments in a constant vector are independent of the starting point.

The same argument recovers both Knabe and Gosset–Mozgunov under these hypotheses.
Their explicit estimates, together with the spin-wave estimate, are combined in
`ProjectionGeometry.cyclicGapBound`. See arXiv:1512.00088, Theorem 3, for the
middle bound in the invariant projector case and its following example for the
obstruction. The centered projection proof is in
`docs/paper-gaps/gm16_spin_wave_threshold.tex`, Sections 2–6.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real LinearMap Finset ZModCyclicSums

namespace ProjectionGeometry

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The strongest of the spin-wave, Gosset–Mozgunov and Knabe comparisons for
a window of `k` bonds (`k+1` sites). -/
def cyclicGapBound (k : ℕ) (γ : ℝ) : ℝ :=
  max ((γ - (1 - cos (π / (k + 1)))) / 2)
    (max ((5 * (k + 1 : ℝ) * (k + 2 : ℝ) * γ - 30) / (6 * (k - 1 : ℝ) * (k + 3 : ℝ)))
      ((k * γ - 1) / (k - 1)))

namespace SpinWave

omit [NeZero N] in
/-- Projector families in the pointwise form used by the cyclic Knabe criterion
are chains of positive contractions. -/
theorem Chain.of_projections [FiniteDimensional ℂ E]
    (h : ZMod N → E →ₗ[ℂ] E) (hh : ∀ i, (h i).IsSymmetricProjection)
    (hcomm : ∀ d : ℕ, 2 ≤ d → d + 2 ≤ N → ∀ i : ZMod N, ∀ v : E,
      h i (h (i + d) v) = h (i + d) (h i v)) : Chain h := by
  refine ⟨fun i ↦ nonneg_iff_isPositive.mpr (hh i).isPositive, fun i ↦ le_def.mpr ?_,
    fun d hd hdN i ↦ LinearMap.ext (hcomm d hd hdN i)⟩
  exact ((hh i).sub_of_range_le_range ⟨one_mul _, IsSymmetric.one⟩
    (fun v _ ↦ ⟨v, rfl⟩)).isPositive

private abbrev Fibers (N : ℕ) (E : Type*) := PiLp 2 (fun _ : ZMod N ↦ E)

private def shifts (h : ZMod N → E →ₗ[ℂ] E) (i : ZMod N) :
    Fibers N E →ₗ[ℂ] Fibers N E where
  toFun v := WithLp.toLp 2 (fun s ↦ h (s + i) (v s))
  map_add' _ _ := PiLp.ext fun s ↦ map_add (h (s + i)) _ _
  map_smul' c _ := PiLp.ext fun s ↦ map_smul (h (s + i)) c _

variable {h : ZMod N → E →ₗ[ℂ] E}

omit [NeZero N] in
private theorem shifts_apply (h : ZMod N → E →ₗ[ℂ] E) (i : ZMod N) (v : Fibers N E)
    (s : ZMod N) : shifts h i v s = h (s + i) (v s) := rfl

private theorem fibers_nonneg (T : Fibers N E →ₗ[ℂ] Fibers N E)
    (f : ZMod N → E →ₗ[ℂ] E) (hf : ∀ i, 0 ≤ f i) (hT : ∀ v s, T v s = f s (v s)) :
    0 ≤ T := by
  refine nonneg_iff_isPositive.mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [PiLp.inner_apply, PiLp.inner_apply]
    exact sum_congr rfl fun i _ ↦ by
      rw [hT, hT, (nonneg_iff_isPositive.mp (hf i)).isSymmetric]
  · rw [PiLp.inner_apply, map_sum]
    refine sum_nonneg fun i _ ↦ ?_
    rw [hT]
    exact (nonneg_iff_isPositive.mp (hf i)).re_inner_nonneg_left _

private theorem Chain.shifts_chain (p : Chain h) : Chain (shifts h) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun d hd hdN i ↦ ?_⟩
  · exact fibers_nonneg _ (fun s ↦ h (s + i)) (fun _ ↦ p.nonneg _) (shifts_apply h i)
  · exact sub_nonneg.mp (fibers_nonneg _ (fun s ↦ 1 - h (s + i))
      (fun _ ↦ sub_nonneg.mpr (p.le_one _)) (fun _ _ ↦ rfl))
  · apply LinearMap.ext
    intro v
    refine PiLp.ext fun s ↦ ?_
    simp only [mul_apply_eq_comp, shifts_apply, ← add_assoc]
    exact DFunLike.congr_fun (p.far d hd hdN (s + i)).eq (v s)

private theorem shifts_total (h : ZMod N → E →ₗ[ℂ] E)
    (v : Fibers N E) (s : ZMod N) :
    (∑ i, shifts h i) v s = (∑ i, h i) (v s) := by
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, shifts_apply]
  rw [sum_congr rfl (fun i _ ↦ congrArg (fun j ↦ h j (v s)) (add_comm s i)),
    sum_comp_addRight (fun j ↦ h j (v s))]

private theorem Chain.moments (p : Chain h) {μ : ℝ} {x : E}
    (hx : (∑ i, h i) x = (μ : ℂ) • x) :
    Moments (shifts h) (WithLp.toLp 2 (fun _ ↦ x)) (⟪(∑ i, h i) x, x⟫_ℂ).re μ
      (fun d ↦ ∑ i, (⟪h i x, h (i + d) x⟫_ℂ).re) := by
  refine ⟨p.shifts_chain, ?_, ?_, ?_⟩
  · refine PiLp.ext fun s ↦ ?_
    rw [shifts_total, PiLp.smul_apply]
    exact hx
  · intro i
    simp only [PiLp.inner_apply, shifts_apply, LinearMap.sum_apply,
      sum_inner, Complex.re_sum]
    exact sum_comp_addRight (fun j ↦ (⟪h j x, x⟫_ℂ).re) i
  · intro i d
    simp only [PiLp.inner_apply, shifts_apply, Complex.re_sum, ← add_assoc]
    exact sum_comp_addRight (fun j ↦ (⟪h j x, h (j + d) x⟫_ℂ).re) i

private theorem shifts_gap {k : ℕ} {γ : ℝ}
    (gap : ∀ s v, γ * (⟪cyclicWindowSum h k s v, v⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s v, cyclicWindowSum h k s v⟫_ℂ).re) (a : ZMod N) (y : Fibers N E) :
    γ * (⟪cyclicWindowSum (shifts h) k a y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum (shifts h) k a y, cyclicWindowSum (shifts h) k a y⟫_ℂ).re := by
  have he (s : ZMod N) :
      cyclicWindowSum (shifts h) k a y s = cyclicWindowSum h k (s + a) (y s) := by
    simp only [cyclicWindowSum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      shifts_apply, ← add_assoc]
  simp only [PiLp.inner_apply, Complex.re_sum, mul_sum, he]
  exact sum_le_sum fun s _ ↦ gap (s + a) (y s)

/-- The simultaneous translate average realizes stationary moments and preserves
all window inequalities. Every eigenvalue of the resulting direct sum is already
an eigenvalue on the original space. -/
theorem Chain.stationary_realization (p : Chain h) {k : ℕ} {γ μ : ℝ}
    (gap : ∀ s v, γ * (⟪cyclicWindowSum h k s v, v⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s v, cyclicWindowSum h k s v⟫_ℂ).re)
    {v : E} (hμ : 0 < μ) (hv : v ≠ 0) (he : (∑ i, h i) v = (μ : ℂ) • v) :
    ∃ g : ZMod N → PiLp 2 (fun _ : ZMod N ↦ E) →ₗ[ℂ] PiLp 2 (fun _ : ZMod N ↦ E), ∃ x F,
      Moments g x 1 μ F ∧
      (∀ i d, ‖g i x + (2 : ℂ) • g i (g (i + d) x)‖ =
        ‖g 0 x + (2 : ℂ) • g 0 (g d x)‖) ∧
      (∀ s y, γ * (⟪cyclicWindowSum g k s y, y⟫_ℂ).re ≤
        (⟪cyclicWindowSum g k s y, cyclicWindowSum g k s y⟫_ℂ).re) ∧
      ∀ z : ℂ, Module.End.HasEigenvalue (∑ i, g i) z → Module.End.HasEigenvalue (∑ i, h i) z := by
  let e := (⟪(∑ i, h i) v, v⟫_ℂ).re
  have he0 : 0 < e := re_inner_pos_of_apply_eq_smul hμ hv he
  let a := (Real.sqrt e)⁻¹
  let u := (a : ℂ) • v
  have hu : (∑ i, h i) u = (μ : ℂ) • u := by
    unfold u
    rw [map_smul, he, smul_comm]
  have h1 : (⟪(∑ i, h i) u, u⟫_ℂ).re = 1 := by
    unfold u
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    change a * (a * e) = 1
    unfold a
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt he0.le, inv_mul_cancel₀ he0.ne']
  have hw := p.moments hu
  rw [h1] at hw
  refine ⟨shifts h, _, _, hw, ?_, shifts_gap gap, fun z hz ↦ ?_⟩
  · intro i d
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2, PiLp.add_apply, PiLp.smul_apply, shifts_apply,
      add_zero, ← add_assoc]
    exact sum_comp_addRight (fun j ↦ ‖h j u + (2 : ℂ) • h j (h (j + d) u)‖ ^ 2) i
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  obtain ⟨s, hs⟩ : ∃ s, w s ≠ 0 := by
    by_contra! hn
    exact hw.2 (PiLp.ext hn)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := w s) ⟨?_, hs⟩
  rw [Module.End.mem_eigenspace_iff, ← shifts_total, hw.apply_eq_smul, PiLp.smul_apply]

variable [FiniteDimensional ℂ E]

/-- Apply the three local-to-global bounds simultaneously. -/
theorem Chain.gap (p : Chain h) {k : ℕ} (hN : 2 * k ≤ N) (hk : 2 ≤ k) {γ : ℝ}
    (gap : ∀ s v, γ * (⟪cyclicWindowSum h k s v, v⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s v, cyclicWindowSum h k s v⟫_ℂ).re) (v : E) :
    cyclicGapBound k γ * (⟪(∑ i, h i) v, v⟫_ℂ).re ≤
      (⟪(∑ i, h i) v, (∑ i, h i) v⟫_ℂ).re := by
  have hp := nonneg_iff_isPositive.mp (sum_nonneg (s := univ) fun i _ ↦ p.nonneg i)
  refine hp.quadraticForm_sq_ge_of_pos_eigenvectors ?_ v
  intro μ hμ x hx hev
  have he := re_inner_pos_of_apply_eq_smul hμ hx hev
  obtain ⟨hs, hgm, hkn⟩ := (p.moments hev).gap_le he hμ.le hk hN (shifts_gap gap 0)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm : 0 < (k : ℝ) - 1 := by linarith
  refine max_le (by linarith only [hs]) (max_le ?_ ?_)
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hgm]
  · rw [div_le_iff₀ hkm]
    linarith only [hkn]

end SpinWave

variable [FiniteDimensional ℂ E]

/-- **Spin-wave finite-size criterion.** On a ring of positive contractions commuting
at distances at least two, a lower bound `γ` for all length-`k` open windows gives a
gap above zero of at least `(γ - (1 - cos (π / (k+1)))) / 2`. The local and global
gaps are stated as quadratic forms on the entire Hilbert space. -/
theorem quadraticForm_sum_contractions_of_cyclic_spin_wave {k : ℕ}
    (h : ZMod N → E →ₗ[ℂ] E) (hpos : ∀ i, 0 ≤ h i) (hle : ∀ i, h i ≤ 1)
    (hN : 2 * k ≤ N) (hk : 2 ≤ k)
    (hcomm : ∀ d : ℕ, 2 ≤ d → d + 2 ≤ N → ∀ i, Commute (h i) (h (i + d)))
    {γ : ℝ} (gap : ∀ s v, γ * (⟪cyclicWindowSum h k s v, v⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s v, cyclicWindowSum h k s v⟫_ℂ).re) (v : E) :
    ((γ - (1 - cos (π / (k + 1)))) / 2) * (⟪(∑ i, h i) v, v⟫_ℂ).re ≤
      (⟪(∑ i, h i) v, (∑ i, h i) v⟫_ℂ).re :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _)
    ((nonneg_iff_isPositive.mp (sum_nonneg fun i _ ↦ hpos i)).re_inner_nonneg_left v)).trans
      (SpinWave.Chain.gap ⟨hpos, hle, hcomm⟩ hN hk gap v)

/-- Projector version with the same input hypotheses as the nearest-neighbor
Knabe bound on a finite-dimensional complex space. A window contains `k` bonds
and `k+1` sites. -/
theorem quadraticForm_sum_projections_of_cyclic_spin_wave {k : ℕ}
    (h : ZMod N → E →ₗ[ℂ] E) (hh : ∀ i, (h i).IsSymmetricProjection)
    (hN : 2 * k ≤ N) (hk : 2 ≤ k)
    (hcomm : ∀ d : ℕ, 2 ≤ d → d + 2 ≤ N → ∀ i : ZMod N, ∀ v : E,
      h i (h (i + d) v) = h (i + d) (h i v))
    {γ : ℝ} (gap : ∀ s v, γ * (⟪cyclicWindowSum h k s v, v⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s v, cyclicWindowSum h k s v⟫_ℂ).re) (v : E) :
    ((γ - (1 - cos (π / (k + 1)))) / 2) * (⟪(∑ i, h i) v, v⟫_ℂ).re ≤
      (⟪(∑ i, h i) v, (∑ i, h i) v⟫_ℂ).re := by
  have p := SpinWave.Chain.of_projections h hh hcomm
  exact quadraticForm_sum_contractions_of_cyclic_spin_wave h p.nonneg p.le_one hN hk p.far gap v

end ProjectionGeometry
