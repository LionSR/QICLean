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
# Stationary moments by translation averaging

A direct sum over translates makes the one- and two-bond moments independent
of the starting point. Its components keep the original bond vectors.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open Real LinearMap Finset ZModCyclicSums

namespace ProjectionGeometry

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace SpinWave

omit [NeZero N] in
/-- Projector families in the pointwise form used by the cyclic Knabe criterion
are chains of positive contractions. -/
theorem Chain.of_projections [FiniteDimensional ℂ E]
    (h : ZMod N → E →ₗ[ℂ] E) (hh : ∀ i, (h i).IsSymmetricProjection)
    (hcomm : ∀ d : ℕ, 2 ≤ d → d + 2 ≤ N → ∀ i : ZMod N, ∀ v : E,
      h i (h (i + d) v) = h (i + d) (h i v)) : Chain h := by
  exact IntervalGap.IsChain.of_projections hh fun d hd hdN i ↦ LinearMap.ext (hcomm d hd hdN i)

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
  refine ⟨fun i ↦ ?_, fun i v ↦ ?_, fun d hd hdN i ↦ ?_⟩
  · exact nonneg_iff_isPositive.mp
      (fibers_nonneg _ (fun s ↦ h (s + i)) (fun _ ↦ p.nonneg _) (shifts_apply h i))
  · unfold IntervalGap.form
    rw [PiLp.inner_apply, Complex.re_sum, PiLp.norm_sq_eq_of_L2]
    exact sum_le_sum fun s _ ↦ p.bounded (s + i) (v s)
  · apply LinearMap.ext
    intro v
    refine PiLp.ext fun s ↦ ?_
    simp only [mul_apply_eq_comp, shifts_apply, ← add_assoc]
    exact DFunLike.congr_fun (p.commute d hd hdN (s + i)).eq (v s)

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
    {u : E} (hu : (∑ i, h i) u = (μ : ℂ) • u) (h1 : (⟪(∑ i, h i) u, u⟫_ℂ).re = 1) :
    ∃ g : ZMod N → PiLp 2 (fun _ : ZMod N ↦ E) →ₗ[ℂ] PiLp 2 (fun _ : ZMod N ↦ E), ∃ x F,
      Moments g x 1 μ F ∧
      (∀ i d, ‖g i x + (2 : ℂ) • g i (g (i + d) x)‖ =
        ‖g 0 x + (2 : ℂ) • g 0 (g d x)‖) ∧
      (∀ s y, γ * (⟪cyclicWindowSum g k s y, y⟫_ℂ).re ≤
        (⟪cyclicWindowSum g k s y, cyclicWindowSum g k s y⟫_ℂ).re) ∧
      (∀ i s, g i x s = h (s + i) u) ∧ (∀ y s, (∑ i, g i) y s = (∑ i, h i) (y s)) ∧
      ∀ z : ℂ, Module.End.HasEigenvalue (∑ i, g i) z → Module.End.HasEigenvalue (∑ i, h i) z := by
  have hw := p.moments hu
  rw [h1] at hw
  refine ⟨shifts h, _, _, hw, ?_, shifts_gap gap, fun _ _ ↦ rfl,
    shifts_total h, fun z hz ↦ ?_⟩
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

end SpinWave
end ProjectionGeometry
