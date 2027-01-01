/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.PowerDecay
public import QICLean.Probability.GramCovariance
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Detecting the gap by one increasing rank

For a symmetric evolution with a stationary unit vector, one rank
correlation detects the norm on the orthogonal complement. The total
family in the theorem need not be orthogonal. For example, take the
coordinate vectors multiplied by their strictly positive stationary
amplitudes. The Gram entries after `n` steps are then the joint masses
at time separation `2n`.

This is the operator part of Theorem 2 of
[the compact QED problem](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md).
The log-supermodularity of the joint masses and the existence of the
rank vector are hypotheses here. No spectral decomposition is used.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : E →L[ℝ] E} {w : E}

private theorem symmetric_pow (hT : T.toLinearMap.IsSymmetric) (n : ℕ) :
    (T ^ n).toLinearMap.IsSymmetric := by
  rw [toLinearMap_pow]
  exact hT.pow n

private theorem fixed_pow (hTw : T w = w) (n : ℕ) : (T ^ n) w = w := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ih, hTw]

private theorem inner_pow (hT : T.toLinearMap.IsSymmetric) (hTw : T w = w)
    (n : ℕ) (x : E) : ⟪w, (T ^ n) x⟫_ℝ = ⟪w, x⟫_ℝ := by
  rw [← (symmetric_pow hT n).apply_clm, fixed_pow hTw]

private theorem norm_pow_sq (hT : T.toLinearMap.IsSymmetric) (n : ℕ) (x : E) :
    ‖(T ^ n) x‖ ^ 2 = ⟪x, (T ^ (n + n)) x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, (symmetric_pow hT n).apply_clm, pow_add]
  rfl

/-- At even times a connected correlation is a squared norm. -/
theorem norm_pow_sub_sq (hT : T.toLinearMap.IsSymmetric) (hTw : T w = w)
    (hw : ‖w‖ = 1) (n : ℕ) (x : E) :
    ‖(T ^ n) (x - ⟪w, x⟫_ℝ • w)‖ ^ 2 = ⟪x, (T ^ (n + n)) x⟫_ℝ - ⟪w, x⟫_ℝ ^ 2 := by
  rw [map_sub, map_smul, fixed_pow hTw, norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm w ((T ^ n) x), inner_pow hT hTw, norm_smul,
    hw, Real.norm_eq_abs, mul_one, sq_abs, norm_pow_sq hT]
  ring

/-- An MTP₂ joint law at each positive even time and the convergence
of two vector sums suffice. A rate with arbitrary prefactor for the
connected rank correlation is equivalent to a norm bound with constant
one on every vector perpendicular to the stationary vector. -/
theorem norm_le_iff_rank_decay {α : Type*} [DistribLattice α] [LocallyFiniteOrder α]
    (hT : T.toLinearMap.IsSymmetric) (hTw : T w = w) (hw : ‖w‖ = 1)
    {a : α → E} (ha : Dense (↑(Submodule.span ℝ (Set.range a)) : Set E))
    (ha₀ : HasSum a w) {r : α → ℝ} (hr : ∀ x y, x < y → r x + 1 ≤ r y)
    {u : E} (hu : HasSum (fun i ↦ r i • a i) u)
    (hp : ∀ n : ℕ, 0 < n →
      IsMTP2 (fun z : α × α ↦ ⟪(T ^ n) (a z.1), (T ^ n) (a z.2)⟫_ℝ))
    {q : ℝ} (hq : 0 ≤ q) :
    (∀ y, ⟪w, y⟫_ℝ = 0 → ‖T y‖ ≤ q * ‖y‖) ↔
      ∃ C : ℝ, ∀ n : ℕ,
        ⟪u, (T ^ (n + n)) u⟫_ℝ - ⟪w, u⟫_ℝ ^ 2 ≤ C * q ^ (n + n) := by
  let P := ContinuousLinearMap.id ℝ E - (innerSL ℝ w).smulRight w
  have hP (x : E) : P x = x - ⟪w, x⟫_ℝ • w := rfl
  have hsq (x : E) (n : ℕ) :
      ‖(T ^ n) (P x)‖ ^ 2 = ⟪x, (T ^ (n + n)) x⟫_ℝ - ⟪w, x⟫_ℝ ^ 2 := by
    rw [hP, norm_pow_sub_sq hT hTw hw]
  constructor
  · intro h
    have hu₀ : ⟪w, P u⟫_ℝ = 0 := by
      rw [hP, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw]
      ring
    have hpow (n : ℕ) : ‖(T ^ n) (P u)‖ ≤ ‖P u‖ * q ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, pow_succ, ← mul_assoc, mul_comm _ q]
        exact (h _ ((inner_pow hT hTw n _).trans hu₀)).trans
          (mul_le_mul_of_nonneg_left ih hq)
    refine ⟨‖P u‖ ^ 2, fun n ↦ ?_⟩
    rw [← hsq, pow_add, ← sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpow n) _
  · rintro ⟨C, hC⟩ y hy
    have hbound (i : α) : ∃ K : ℝ, ∀ n : ℕ, ‖(T ^ n) (P (a i))‖ ≤ K * q ^ n := by
      refine ⟨max ‖P (a i)‖ (Real.sqrt C), fun n ↦ ?_⟩
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      have hw' : HasSum (fun j ↦ (T ^ n) (a j)) w :=
        fixed_pow hTw n ▸ ha₀.mapL (T ^ n)
      have hu' : HasSum (fun j ↦ r j • (T ^ n) (a j)) ((T ^ n) u) := by
        simpa only [map_smul] using hu.mapL (T ^ n)
      have h := (hp n hn).gram_le_rank_of_hasSum (a := fun j ↦ (T ^ n) (a j)) hr hw' hu' i
      simp only [hw, one_pow, one_mul, inner_pow hT hTw, norm_pow_sq hT] at h
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq n))
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg C) (pow_nonneg hq n))
      have hc : 0 ≤ C := by
        have h₀ := hC 0
        rw [← hsq] at h₀
        exact (sq_nonneg _).trans (by simpa using h₀)
      rw [hsq, mul_pow, Real.sq_sqrt hc, sq (q ^ n), ← pow_add]
      exact h.trans (hC n)
    have h := norm_apply_le_of_pow_le_on_total hT hq P a ha hbound y
    simpa only [hP, hy, zero_smul, sub_zero] using h

/-- For a symmetric semigroup the criterion holds at all real times.
In a family of finite volumes `m` may be common to all volumes even if
the constant `C` is different for each. The two-time joint masses are
required to be log-supermodular at positive separations only. -/
theorem norm_le_iff_rank_decay_semigroup {α : Type*} [DistribLattice α] [LocallyFiniteOrder α]
    {S : ℝ → E →L[ℝ] E} (h₀ : S 0 = 1)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t)
    (hS : ∀ t, 0 ≤ t → (S t).toLinearMap.IsSymmetric)
    (hSw : ∀ t, 0 ≤ t → S t w = w) (hw : ‖w‖ = 1)
    {a : α → E} (ha : Dense (↑(Submodule.span ℝ (Set.range a)) : Set E))
    (ha₀ : HasSum a w) {r : α → ℝ} (hr : ∀ x y, x < y → r x + 1 ≤ r y)
    {u : E} (hu : HasSum (fun i ↦ r i • a i) u)
    (hp : ∀ t, 0 < t → IsMTP2 (fun z : α × α ↦ ⟪a z.1, S t (a z.2)⟫_ℝ))
    (m : ℝ) :
    (∀ t, 0 ≤ t → ∀ y, ⟪w, y⟫_ℝ = 0 → ‖S t y‖ ≤ Real.exp (-m * t) * ‖y‖) ↔
      ∃ C : ℝ, ∀ t, 0 ≤ t → ⟪u, S t u⟫_ℝ - ⟪w, u⟫_ℝ ^ 2 ≤ C * Real.exp (-m * t) := by
  constructor
  · intro h
    let v := u - ⟪w, u⟫_ℝ • w
    have hv : ⟪w, v⟫_ℝ = 0 := by
      unfold v
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw]
      ring
    refine ⟨‖v‖ ^ 2, fun t ht ↦ ?_⟩
    have ht' : 0 ≤ t / 2 := by positivity
    have he := norm_pow_sub_sq (hS _ ht') (hSw _ ht') hw 1 u
    rw [pow_one, pow_add, pow_one, ← hadd _ _ ht' ht', add_halves] at he
    rw [← he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (h _ ht' v hv) 2).trans_eq ?_
    rw [mul_pow, mul_comm, sq (Real.exp _), ← Real.exp_add, ← mul_add, add_halves]
  · rintro ⟨C, hC⟩ t ht
    rcases ht.eq_or_lt with rfl | ht'
    · simp [h₀]
    have hpow (n : ℕ) : S t ^ n = S (n * t) := by
      induction n with
      | zero => simp [h₀]
      | succ n ih =>
        rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, hadd _ _ (by positivity) ht]
    have hj (n : ℕ) (hn : 0 < n) :
        IsMTP2 (fun z : α × α ↦ ⟪(S t ^ n) (a z.1), (S t ^ n) (a z.2)⟫_ℝ) := by
      have hpair (x y : E) :
          ⟪(S t ^ n) x, (S t ^ n) y⟫_ℝ = ⟪x, S (↑(n + n) * t) y⟫_ℝ := by
        rw [(symmetric_pow (hS t ht) n).apply_clm, ← hpow, pow_add]
        rfl
      simp only [hpair]
      exact hp (↑(n + n) * t) (by positivity)
    apply (norm_le_iff_rank_decay (hS t ht) (hSw t ht) hw ha ha₀ hr hu hj
      (Real.exp_pos _).le).mpr
    refine ⟨C, fun n ↦ ?_⟩
    rw [hpow, ← Real.exp_natCast_mul, mul_left_comm]
    exact hC _ (by positivity)

end ProbabilityTheory
