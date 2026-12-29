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
`ProjectionGeometry.cyclicGapBound`.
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

private theorem Chain.moments (p : Chain h) {μ : ℝ} {x : E}
    (hx : (∑ i, h i) x = (μ : ℂ) • x) :
    Moments (shifts h) (WithLp.toLp 2 (fun _ ↦ x)) (⟪(∑ i, h i) x, x⟫_ℂ).re μ
      (fun d ↦ ∑ i, (⟪h i x, h (i + d) x⟫_ℂ).re) := by
  refine ⟨p.shifts_chain, ?_, ?_, ?_⟩
  · refine PiLp.ext fun s ↦ ?_
    simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, shifts_apply,
      PiLp.smul_apply]
    rw [sum_congr rfl (fun i _ ↦ congrArg (fun j ↦ h j x) (add_comm s i)),
      sum_comp_addRight (fun j ↦ h j x), ← LinearMap.sum_apply, hx]
  · intro i
    simp only [PiLp.inner_apply, shifts_apply, LinearMap.sum_apply,
      sum_inner, Complex.re_sum]
    exact sum_comp_addRight (fun j ↦ (⟪h j x, x⟫_ℂ).re) i
  · intro i d
    simp only [PiLp.inner_apply, shifts_apply, Complex.re_sum, ← add_assoc]
    exact sum_comp_addRight (fun j ↦ (⟪h j x, h (j + d) x⟫_ℂ).re) i

private theorem shifts_gap {k : ℕ} {γ : ℝ}
    (gap : ∀ s v, γ * (⟪cyclicWindowSum h k s v, v⟫_ℂ).re ≤
      (⟪cyclicWindowSum h k s v, cyclicWindowSum h k s v⟫_ℂ).re) (y : Fibers N E) :
    γ * (⟪cyclicWindowSum (shifts h) k 0 y, y⟫_ℂ).re ≤
      (⟪cyclicWindowSum (shifts h) k 0 y, cyclicWindowSum (shifts h) k 0 y⟫_ℂ).re := by
  have he (s : ZMod N) :
      cyclicWindowSum (shifts h) k 0 y s = cyclicWindowSum h k s (y s) := by
    simp only [cyclicWindowSum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      shifts_apply, zero_add]
  simp only [PiLp.inner_apply, Complex.re_sum, mul_sum, he]
  exact sum_le_sum fun s _ ↦ gap s (y s)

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
  obtain ⟨hs, hgm, hkn⟩ := (p.moments hev).gap_le he hμ.le hk hN (shifts_gap gap)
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
  refine quadraticForm_sum_contractions_of_cyclic_spin_wave h
    (fun i ↦ nonneg_iff_isPositive.mpr (hh i).isPositive) (fun i ↦ le_def.mpr ?_)
    hN hk (fun d hd hdN i ↦ LinearMap.ext (hcomm d hd hdN i)) gap v
  exact ((hh i).sub_of_range_le_range ⟨one_mul _, IsSymmetric.one⟩
    (fun v _ ↦ ⟨v, rfl⟩)).isPositive

end ProjectionGeometry
