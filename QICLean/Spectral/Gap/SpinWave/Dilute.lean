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
  {h : ZMod N → E →ₗ[ℂ] E} {x : E} {μ ε : ℝ} {F : ZMod N → ℝ} {k K : ℕ}

/-- Single-bond norms and suppression of double occupation on the first `K` bonds. -/
structure Dilute (h : ZMod N → E →ₗ[ℂ] E) (x : E) (K : ℕ) (ε : ℝ) : Prop
    extends Chain h where
  error_nonneg : 0 ≤ ε
  norm_le : ∀ i, ‖h i x‖ ≤ 1
  norm_lower : ∀ i, 1 - ε ^ 2 ≤ ‖h i x‖ ^ 2
  distant_sum_le : ∀ i, ∑ j, distant h x i j ≤ ε ^ 2
  defect : ∀ i, ‖h i (h i x) - h i x‖ ≤ ε
  separated : ∀ i j : ℕ, i < K → j < K → i + 2 ≤ j ∨ j + 2 ≤ i →
    ‖h i (h j x)‖ ≤ ε

variable [FiniteDimensional ℂ E]

theorem Moments.dilute (w : Moments h x 1 μ F) (hk : 2 ≤ k) (hK : k ≤ K)
    (hN : 2 * K ≤ N) (hε : 0 ≤ ε)
    (hs : 1 + (k - 1 : ℝ) * μ - ‖cyclicWindowSum h k 0 x‖ ^ 2 ≤ ε ^ 2) :
    Dilute h x K ε := by
  have hm : 1 ≤ k := by omega
  have hd := w.pair_slack hm (by omega) hK hN 0 (mem_Ico.mpr ⟨le_refl 1, by omega⟩)
  rw [Nat.cast_sub hm, Nat.cast_one, sub_self, zero_mul, add_zero] at hd
  have h0 : 1 - ε ^ 2 ≤ F 0 := by linarith
  have hn (i : ZMod N) : ‖h i x‖ ^ 2 = F 0 := by
    rw [← w.pair i 0, add_zero, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
  have hF (d : ℕ) (hd : 2 ≤ d) (hdK : d < K) : F d ≤ ε ^ 2 := by
    have h1 := w.pair_slack hm (by omega) hK hN 0 (mem_Ico.mpr ⟨by omega, hdK⟩)
    have h2 : (1 : ℝ) ≤ k - 1 - ((k - d : ℕ) : ℝ) := by
      have h3 : (((k - d : ℕ) : ℝ) + 2) ≤ k := by exact_mod_cast (show k - d + 2 ≤ k by omega)
      linarith
    have hp := w.pair_nonneg hd (by omega)
    linarith only [mul_le_mul_of_nonneg_right h2 hp, hs, h1, hp, w.diagonal_le]
  have hpair (i j : ℕ) (hij : i + 2 ≤ j) (hj : j < K) :
      0 ≤ h i * h j ∧ h i * h j ≤ 1 ∧ (⟪(h i * h j) x, x⟫_ℂ).re ≤ ε ^ 2 ∧
        Commute (h i) (h j) := by
    have hc := w.far (j - i) (by omega) (by omega) i
    have he : (i : ZMod N) + ↑(j - i) = j := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
    rw [he] at hc
    refine ⟨mul_nonneg_of_commute (w.nonneg _) (w.nonneg _) hc,
      (mul_le_left_of_commute (w.nonneg _) (w.le_one _) hc).trans (w.le_one _), ?_, hc⟩
    simpa only [he] using (w.pair_mul i ↑(j - i)).trans_le (hF (j - i) (by omega) (by omega))
  refine ⟨w.toChain, hε, fun i ↦ ?_, fun i ↦ (hn i).symm ▸ h0, fun i ↦ ?_,
    fun i ↦ ?_, fun i j hi hj hij ↦ ?_⟩
  · exact le_of_sq_le_sq ((hn i).trans_le (by simpa using w.diagonal_le)) zero_le_one
  · rw [w.distant_sum (by omega)]
    have hb := w.distant_slack hk (by omega) 0
    linarith only [w.diagonal_le, hb, hs]
  · refine le_of_sq_le_sq ((norm_sq_defect_le (w.nonneg i) (w.le_one i) x).trans ?_) hε
    rw [w.mean, hn]
    linarith
  · rcases hij with hij | hji
    · obtain ⟨hp, hl, hf, _⟩ := hpair i j hij hj
      exact le_of_sq_le_sq ((norm_sq_apply_le_re_inner_of_le_one hp hl x).trans hf) hε
    obtain ⟨hp, hl, hf, hc⟩ := hpair j i hji hi
    rw [← mul_apply_eq_comp, ← hc.eq]
    exact le_of_sq_le_sq ((norm_sq_apply_le_re_inner_of_le_one hp hl x).trans hf) hε

end ProjectionGeometry.SpinWave
