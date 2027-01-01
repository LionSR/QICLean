/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Dirichlet form estimate at a single pair

A symmetric kernel with nonnegative entries which fixes a strictly
positive vector has a useful estimate on each pair of coordinates.
We restrict both indices to a finite set and use the exact stationary
equation to control the omitted boundary. The limit requires only
convergence in Hilbert space.
-/

@[expose] public section

open Finset Filter Topology
open scoped InnerProductSpace

namespace HilbertBasis

variable {α E : Type*}

private theorem finite_pair (s : Finset α) (K : α → α → ℝ) (w u : α → ℝ)
    (hs : ∀ i j, K i j = K j i) (hK : ∀ i j, 0 ≤ K i j) (hw : ∀ i, 0 < w i)
    (h : ∀ i, ∑ j ∈ s, K i j * w j ≤ w i) {i j : α} (hi : i ∈ s) (hj : j ∈ s) :
    w i * (w j * K i j) * (u i / w i - u j / w j) ^ 2 ≤
      2 * ((∑ k ∈ s, u k ^ 2) - ∑ k ∈ s, ∑ l ∈ s, u k * (u l * K k l)) := by
  let A (k l : α) := u k ^ 2 / w k * (K k l * w l)
  let D (k l : α) := w k * (w l * K k l) * (u k / w k - u l / w l) ^ 2
  have hn (k l : α) : 0 ≤ D k l :=
    mul_nonneg (mul_nonneg (hw k).le (mul_nonneg (hw l).le (hK k l))) (sq_nonneg _)
  have he (k l : α) : D k l = A k l + A l k - 2 * (u k * (u l * K k l)) := by
    unfold A D
    rw [hs l k]
    have hk := (hw k).ne'
    have hl := (hw l).ne'
    field_simp
    ring
  have hA : ∑ k ∈ s, ∑ l ∈ s, A k l ≤ ∑ k ∈ s, u k ^ 2 := by
    refine sum_le_sum fun k _ ↦ ?_
    unfold A
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (h k) (div_nonneg (sq_nonneg _) (hw k).le)).trans_eq
      (div_mul_cancel₀ _ (hw k).ne')
  calc
    D i j ≤ ∑ l ∈ s, D i l := single_le_sum (fun l _ ↦ hn i l) hj
    _ ≤ ∑ k ∈ s, ∑ l ∈ s, D k l :=
      single_le_sum (fun k _ ↦ sum_nonneg (fun l _ ↦ hn k l)) hi
    _ ≤ _ := by
      simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      rw [sum_comm (f := fun k l ↦ A l k)]
      linarith

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : HilbertBasis α ℝ E) {T : E →L[ℝ] E} {w : E}

/-- Each ordered pair contributes at most the full Dirichlet form with
the convention of summing both orientations. No lower bound on the
stationary coordinates is required beyond their strict positivity. -/
theorem stationary_pair_le (hT : T.toLinearMap.IsSymmetric)
    (hK : ∀ i j, 0 ≤ ⟪b i, T (b j)⟫_ℝ)
    (hw : ∀ i, 0 < b.repr w i) (hTw : T w = w) (x : E) (i j : α) :
    b.repr w i * (b.repr w j * ⟪b i, T (b j)⟫_ℝ) *
      (b.repr x i / b.repr w i - b.repr x j / b.repr w j) ^ 2 ≤
        2 * (‖x‖ ^ 2 - ⟪x, T x⟫_ℝ) := by
  classical
  let K (k l : α) := ⟪b k, T (b l)⟫_ℝ
  have hs (k l : α) : K k l = K l k := by
    unfold K
    rw [← hT.apply_clm, real_inner_comm]
  have hrow (s : Finset α) (k : α) : ∑ l ∈ s, K k l * b.repr w l ≤ b.repr w k := by
    have H : HasSum (fun l ↦ K k l * b.repr w l) (b.repr w k) := by
      simpa only [K, hT.apply_clm, hTw, b.repr_apply_apply] using
        b.hasSum_inner_mul_inner (T (b k)) w
    exact (H.summable.sum_le_tsum s
      (fun l _ ↦ mul_nonneg (hK k l) (hw l).le)).trans_eq H.tsum_eq
  have hu : Tendsto (fun s : Finset α ↦ ∑ k ∈ s, (b.repr x k) ^ 2)
      atTop (𝓝 (‖x‖ ^ 2)) := by
    have H : HasSum (fun k ↦ (b.repr x k) ^ 2) (‖x‖ ^ 2) := by
      simpa only [b.repr_apply_apply, real_inner_comm _ x, real_inner_self_eq_norm_sq,
        sq] using b.hasSum_inner_mul_inner x x
    exact H
  have hx : Tendsto (fun s : Finset α ↦ ∑ k ∈ s, b.repr x k • b k) atTop (𝓝 x) :=
    b.hasSum_repr x
  have hQ := hx.inner (𝕜 := ℝ) (T.continuous.continuousAt.tendsto.comp hx)
  refine ge_of_tendsto ((hu.sub hQ).const_mul 2) ?_
  filter_upwards [eventually_ge_atTop ({i, j} : Finset α)] with s h
  have hi : i ∈ s := h (by simp)
  have hj : j ∈ s := h (by simp)
  have hf := finite_pair s K (fun k ↦ b.repr w k) (fun k ↦ b.repr x k)
    hs hK hw (hrow s) hi hj
  simp only [Function.comp_apply, map_sum, map_smul, sum_inner]
  simpa only [inner_sum, real_inner_smul_left, real_inner_smul_right, K, mul_left_comm] using hf

/-- A symmetric kernel with strictly positive entries and a strictly
positive stationary vector is a contraction. Every vector on which
the norm is preserved is proportional to the stationary vector.
The index type need not be finite. -/
theorem norm_le_and_eq_of_positive (hT : T.toLinearMap.IsSymmetric)
    (hK : ∀ i j, 0 < ⟪b i, T (b j)⟫_ℝ)
    (hw : ∀ i, 0 < b.repr w i) (hTw : T w = w) (x : E) :
    ‖T x‖ ≤ ‖x‖ ∧ (‖T x‖ = ‖x‖ → ∃ c : ℝ, x = c • w) := by
  cases isEmpty_or_nonempty α with
  | inl he =>
    have hx : x = 0 := by rw [← (b.hasSum_repr x).tsum_eq]; simp
    rw [hx, map_zero]
    exact ⟨le_rfl, fun _ ↦ ⟨0, (zero_smul ℝ w).symm⟩⟩
  | inr he =>
    obtain ⟨j⟩ := he
    have hs : (T ^ 2).toLinearMap.IsSymmetric := by
      rw [ContinuousLinearMap.toLinearMap_pow]
      exact hT.pow _
    have hp (k l : α) : 0 < ⟪b k, (T ^ 2) (b l)⟫_ℝ := by
      have H : HasSum (fun a ↦ ⟪b k, T (b a)⟫_ℝ * ⟪b a, T (b l)⟫_ℝ)
          ⟪b k, (T ^ 2) (b l)⟫_ℝ := by
        simpa only [hT.apply_clm, sq, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply] using b.hasSum_inner_mul_inner (T (b k)) (T (b l))
      rw [← H.tsum_eq]
      exact H.summable.tsum_pos (fun l' ↦ (mul_pos (hK k l') (hK l' l)).le)
        j (mul_pos (hK k j) (hK j l))
    have ht : (T ^ 2) w = w := by
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hTw, hTw]
    have hq : ⟪x, (T ^ 2) x⟫_ℝ = ‖T x‖ ^ 2 := by
      rw [sq T, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ← hT.apply_clm, real_inner_self_eq_norm_sq]
    have H (i : α) := b.stationary_pair_le hs (fun k l ↦ (hp k l).le) hw ht x i j
    simp only [hq] at H
    have hpos (i : α) := mul_pos (hw i) (mul_pos (hw j) (hp i j))
    constructor
    · have h₀ := (mul_nonneg (hpos j).le (sq_nonneg _)).trans (H j)
      exact le_of_sq_le_sq (by linarith only [h₀]) (norm_nonneg _)
    · intro heq
      refine ⟨b.repr x j / b.repr w j, b.repr.injective (lp.ext (funext fun i ↦ ?_))⟩
      have hi := H i
      rw [heq, sub_self, mul_zero] at hi
      have hc := nonpos_of_mul_nonpos_right hi (hpos i)
      have hd := sub_eq_zero.mp (sq_eq_zero_iff.mp (hc.antisymm (sq_nonneg _)))
      rw [map_smul]
      exact (div_eq_iff (hw i).ne').mp hd

end HilbertBasis
