/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.Distant
import Mathlib.Tactic.Linarith

/-!
# Distant bonds on low-energy vectors

A small deficit in the second-moment inequality has two consequences. Every
bond acts nearly as a projection on the chosen vector, and the product of any
two distant bonds acts nearly as zero. This is a statement on that vector,
without operator norm assumptions on these differences.
-/

@[expose] public section

open scoped InnerProductSpace
open Finset LinearMap

namespace ProjectionGeometry.SpinWave

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h : ZMod N → E →ₗ[ℂ] E} {x : E} {μ ε : ℝ} {F : ZMod N → ℝ} {k : ℕ}

/-- Single-bond norms and suppression of double occupation throughout the ring. -/
structure Dilute (h : ZMod N → E →ₗ[ℂ] E) (x : E) (ε : ℝ) : Prop
    extends Chain h where
  error_nonneg : 0 ≤ ε
  norm_le : ∀ i, ‖h i x‖ ≤ 1
  norm_lower : ∀ i, 1 - ε ^ 2 ≤ ‖h i x‖ ^ 2
  distant_sum_le : ∀ i, ∑ j, distant h x i j ≤ ε ^ 2
  defect : ∀ i, ‖h i (h i x) - h i x‖ ≤ ε

variable [FiniteDimensional ℂ E]

theorem Moments.dilute (w : Moments h x 1 μ F) (hk : 2 ≤ k)
    (hN : 2 * k ≤ N) (hε : 0 ≤ ε) {s : ZMod N}
    (hs : 1 + (k - 1 : ℝ) * μ - ‖cyclicWindowSum h k s x‖ ^ 2 ≤ ε ^ 2) :
    Dilute h x ε := by
  have hb := w.distant_slack hk hN s
  have h0 : 1 - ε ^ 2 ≤ F 0 := by
    have ht := sum_nonneg (s := univ) (fun j _ ↦ Chain.distant_nonneg w.toIsChain x 0 j)
    rw [w.distant_sum (by omega)] at ht
    linarith only [hb, ht, hs]
  have hn (i : ZMod N) : ‖h i x‖ ^ 2 = F 0 := by
    rw [← w.pair i 0, add_zero, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
  refine ⟨w.toIsChain, hε, fun i ↦ ?_, fun i ↦ (hn i).symm ▸ h0, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact le_of_sq_le_sq ((hn i).trans_le (by simpa using w.diagonal_le)) zero_le_one
  · rw [w.distant_sum (by omega)]
    linarith only [w.diagonal_le, hb, hs]
  · refine le_of_sq_le_sq ((norm_sq_defect_le (w.nonneg i) (w.le_one i) x).trans ?_) hε
    rw [w.mean, hn]
    linarith

end ProjectionGeometry.SpinWave
