/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Even powers of a symmetric contraction

For each vector the even powers form a Cauchy sequence. This follows
by expressing the squared distance between two terms through squared
norms along the original orbit. In particular a one-dimensional fixed
space of the square suffices for convergence to a rank-one projection.
There is no assumption on a rate.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {T : E →L[𝕜] E}

/-- The real part of the mixed inner product of two even iterates is
the squared norm of the iterate halfway between them. -/
theorem re_inner_even_pow (hT : T.toLinearMap.IsSymmetric) (x : E) (m n : ℕ) :
    RCLike.re ⟪(T ^ (m + m)) x, (T ^ (n + n)) x⟫_𝕜 = ‖(T ^ (m + n)) x‖ ^ 2 := by
  have hs (k : ℕ) : (T ^ k).toLinearMap.IsSymmetric := by
    rw [toLinearMap_pow]
    exact hT.pow k
  have he (i j : ℕ) : ⟪(T ^ i) x, (T ^ j) x⟫_𝕜 = ⟪x, (T ^ (i + j)) x⟫_𝕜 := by
    rw [(hs i).apply_clm, pow_add]
    rfl
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), he, he (m + n), add_add_add_comm]

/-- Every orbit of even powers of a symmetric contraction is Cauchy. -/
theorem cauchySeq_even_pow (hT : T.toLinearMap.IsSymmetric)
    (h : ∀ y, ‖T y‖ ≤ ‖y‖) (x : E) :
    CauchySeq (fun n : ℕ ↦ (T ^ (n + n)) x) := by
  let a (n : ℕ) := ‖(T ^ n) x‖ ^ 2
  have ha : Antitone a := antitone_nat_of_succ_le fun n ↦ by
    unfold a
    rw [pow_succ' T]
    exact pow_le_pow_left₀ (norm_nonneg _) (h ((T ^ n) x)) 2
  have ht := tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  have h₁ : Tendsto (fun p : ℕ × ℕ ↦ p.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have h₂ : Tendsto (fun p : ℕ × ℕ ↦ p.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have haa := ht.comp (tendsto_atTop_mono (fun p : ℕ × ℕ ↦ Nat.le_add_right p.1 p.1) h₁)
  have hab := ht.comp (tendsto_atTop_mono (fun p : ℕ × ℕ ↦ Nat.le_add_right p.1 p.2) h₁)
  have hbb := ht.comp (tendsto_atTop_mono (fun p : ℕ × ℕ ↦ Nat.le_add_right p.2 p.2) h₂)
  have hs := (haa.sub (hab.const_mul 2)).add hbb
  have hz : (⨅ i, a i) - 2 * (⨅ i, a i) + (⨅ i, a i) = 0 := by ring
  rw [hz] at hs
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hdist : Tendsto (fun p : ℕ × ℕ ↦
      dist ((T ^ (p.1 + p.1)) x) ((T ^ (p.2 + p.2)) x) ^ 2) atTop (𝓝 0) := by
    simp only [dist_eq_norm, norm_sub_sq (𝕜 := 𝕜), re_inner_even_pow hT]
    exact hs
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hdist.sqrt

/-- If the fixed space of the square is a line then the even iterates
converge strongly to the orthogonal projection onto that line. -/
theorem tendsto_even_pow_of_fixed_line [CompleteSpace E]
    (hT : T.toLinearMap.IsSymmetric) (h : ∀ y, ‖T y‖ ≤ ‖y‖)
    {w : E} (hw : ‖w‖ = 1) (hTw : T w = w)
    (hline : ∀ y, T (T y) = y → ∃ c : 𝕜, y = c • w) (x : E) :
    Tendsto (fun n : ℕ ↦ (T ^ (n + n)) x) atTop (𝓝 (⟪w, x⟫_𝕜 • w)) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_even_pow hT h x)
  have hfix : T (T y) = y := by
    refine tendsto_nhds_unique
      (T.continuous.continuousAt.tendsto.comp (T.continuous.continuousAt.tendsto.comp hy)) ?_
    refine (hy.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    simp only [Function.comp_apply, show n + 1 + (n + 1) = n + n + 1 + 1 by omega,
      pow_succ', ContinuousLinearMap.mul_def, comp_apply]
  obtain ⟨c, rfl⟩ := hline y hfix
  have hc : ⟪w, c • w⟫_𝕜 = ⟪w, x⟫_𝕜 := by
    have H (k : ℕ) : ⟪w, (T ^ k) x⟫_𝕜 = ⟪w, x⟫_𝕜 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply,
          ← hT.apply_clm, hTw, ih]
    exact tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := 𝕜) hy)
      (tendsto_const_nhds.congr fun n ↦ (H (n + n)).symm)
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hw] at hc
  simp only [RCLike.ofReal_one, one_pow, mul_one] at hc
  rwa [← hc]

end ContinuousLinearMap
