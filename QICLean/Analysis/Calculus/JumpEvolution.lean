/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.CoordinateBarrier
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite family of jumps with killing

On an arbitrary state space, a jump takes `x` to `σ j x` at rate `r j`.
The nonnegative killing rate `V` may be unbounded. A compact constraint
preserved by each two-point average and by the diagonal factors is
preserved by bounded solutions of the heat equation, provided a growing
weight changes by a bounded factor at a jump.

These results apply to the continuous-time limit in Theorem 2 of
[the compact QED problem](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md).
No existence theorem for the solution is assumed in the proof of
invariance. The solution and its coordinate equations are inputs.
-/

@[expose] public section

open Set Filter Topology

namespace JumpEvolution

variable {α J : Type*}

/-- Backward generator of finitely many jumps and a killing potential. -/
noncomputable def generator (s : Finset J) (σ : J → α → α) (r : J → ℝ)
    (V f : α → ℝ) (x : α) : ℝ :=
  (∑ j ∈ s, r j * f (σ j x)) - (V x + ∑ j ∈ s, r j) * f x

variable {s : Finset J} {σ : J → α → α} {r : J → ℝ} {V : α → ℝ} {K : Set (α → ℝ)}

private theorem tangent (hr : ∀ j ∈ s, 0 ≤ r j)
    (hjump : ∀ j ∈ s, ∀ p ∈ Icc (0 : ℝ) 1, ∀ f ∈ K,
      (fun x ↦ (1 - p) * f x + p * f (σ j x)) ∈ K)
    (hkill : ∀ t : ℝ, 0 ≤ t → ∀ f ∈ K, (fun x ↦ Real.exp (-V x * t) * f x) ∈ K)
    (f : α → ℝ) (hf : f ∈ K) :
    ∃ g : ℝ → α → ℝ, g 0 = f ∧ (∀ᶠ h in 𝓝[>] (0 : ℝ), g h ∈ K) ∧
      ∀ i, HasDerivWithinAt (fun h ↦ g h i) (generator s σ r V f i) (Ioi 0) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun t x ↦ Real.exp (-V x * t) * f x, by simp, ?_, fun x ↦ ?_⟩
    · exact eventually_mem_nhdsWithin.mono fun _ ht ↦ hkill _ (le_of_lt ht) f hf
    · have h := ((((hasDerivAt_id' (0 : ℝ)).const_mul (-V x)).exp).mul_const (f x))
      simpa [generator] using h.hasDerivWithinAt (s := Ioi 0)
  | @insert j s hj ih =>
    obtain ⟨g, hg, hgK, hd⟩ := ih (fun i hi ↦ hr _ (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hjump _ (Finset.mem_insert_of_mem hi))
    have hjr := hr j (Finset.mem_insert_self _ _)
    refine ⟨fun t x ↦ (1 - t * r j) * g t x + t * r j * g t (σ j x),
      by simpa using hg, ?_, fun x ↦ ?_⟩
    · have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * r j < 1 := by
        have h : Tendsto (fun t ↦ t * r j) (𝓝[>] (0 : ℝ)) (𝓝 (0 * r j)) :=
          (continuousWithinAt_id.mul continuousWithinAt_const).tendsto
        exact h.eventually (gt_mem_nhds (by simp))
      filter_upwards [hgK, hp, self_mem_nhdsWithin] with t ht ht' ht₀
      exact hjump j (Finset.mem_insert_self _ _) _ ⟨mul_nonneg (le_of_lt ht₀) hjr, ht'.le⟩ _ ht
    · have h := (hasDerivAt_id' (0 : ℝ)).mul_const (r j)
      have hd' := ((h.const_sub 1).hasDerivWithinAt.fun_mul (hd x)).fun_add
        (h.hasDerivWithinAt.fun_mul (hd (σ j x)))
      convert hd' using 1
      simp only [generator, Finset.sum_insert hj, hg]
      ring

private theorem contact (hr : ∀ j ∈ s, 0 ≤ r j) (hV : ∀ x, 0 ≤ V x)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {C : ℝ} (hC : ∀ j ∈ s, ∀ x, w (σ j x) ≤ C * w x)
    (f g : α → ℝ) (c : ℝ) (hc : 0 < c) (hle : ∀ y, f y - g y ≤ c * w y)
    (x : α) (hx : f x - g x = c * w x) :
    generator s σ r V f x - generator s σ r V g x <
      c * (C * (∑ j ∈ s, r j) + 1) * w x := by
  have H : (∑ j ∈ s, r j * f (σ j x)) - (∑ j ∈ s, r j * g (σ j x)) ≤
      (∑ j ∈ s, r j) * (c * (C * w x)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left
      ((hle _).trans (mul_le_mul_of_nonneg_left (hC j hj x) hc.le)) (hr _ hj)
  have he := mul_nonneg (add_nonneg (hV x) (Finset.sum_nonneg hr))
    (show 0 ≤ f x - g x by rw [hx]; exact (mul_pos hc (hw _)).le)
  unfold generator
  linarith only [H, he, mul_pos hc (hw x)]

/-- Invariance under the individual averages and the killing factors
passes to solutions of the heat equation. The growth assumption concerns
the jumps, with no upper bound required on the killing potential. -/
theorem mem_of_generator (hr : ∀ j ∈ s, 0 ≤ r j) (hV : ∀ x, 0 ≤ V x)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) (hfin : ∀ b : ℝ, {x | w x < b}.Finite)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ j ∈ s, ∀ x, w (σ j x) ≤ C * w x)
    (hK : IsCompact K)
    (hjump : ∀ j ∈ s, ∀ p ∈ Icc (0 : ℝ) 1, ∀ f ∈ K,
      (fun x ↦ (1 - p) * f x + p * f (σ j x)) ∈ K)
    (hkill : ∀ t : ℝ, 0 ≤ t → ∀ f ∈ K, (fun x ↦ Real.exp (-V x * t) * f x) ∈ K)
    {u : ℝ → α → ℝ} (h₀ : u 0 ∈ K)
    (hsol : ∀ t, 0 ≤ t → ∀ x,
      HasDerivWithinAt (fun h ↦ u h x) (generator s σ r V (u t) x) (Ici 0) t)
    {T B : ℝ} (hT : 0 ≤ T)
    (hb : ∀ t ∈ Icc 0 T, ∀ f ∈ K, ∀ x, |f x - u t x| ≤ B) :
    u T ∈ K :=
  hK.mem_of_coordinate_ode (tangent hr hjump hkill) hw hfin
    (add_nonneg (mul_nonneg hC₀ (Finset.sum_nonneg hr)) zero_le_one)
    (contact hr hV hw hC) h₀ hsol hT hb

variable {u : ℝ → α → ℝ} {x : α}

/-- Uniqueness with only a bound on the difference of two solutions,
uniform in space on the given time interval. -/
theorem eq_of_initial (hr : ∀ j ∈ s, 0 ≤ r j) (hV : ∀ y, 0 ≤ V y)
    {w : α → ℝ} (hw : ∀ y, 0 < w y) (hfin : ∀ b : ℝ, {y | w y < b}.Finite)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ j ∈ s, ∀ y, w (σ j y) ≤ C * w y)
    {v : ℝ → α → ℝ} (h₀ : u 0 = v 0)
    (hu : ∀ t, 0 ≤ t → ∀ y,
      HasDerivWithinAt (fun h ↦ u h y) (generator s σ r V (u t) y) (Ici 0) t)
    (hv : ∀ t, 0 ≤ t → ∀ y,
      HasDerivWithinAt (fun h ↦ v h y) (generator s σ r V (v t) y) (Ici 0) t)
    {T B : ℝ} (hT : 0 ≤ T) (hb : ∀ t ∈ Icc 0 T, ∀ y, |u t y - v t y| ≤ B) :
    u T = v T := by
  suffices (u - v) T ∈ ({0} : Set (α → ℝ)) from sub_eq_zero.mp this
  refine mem_of_generator hr hV hw hfin hC₀ hC isCompact_singleton ?_ ?_ ?_ ?_ hT (B := B) ?_
  · rintro j _ p _ f rfl
    simp [Pi.zero_def]
  · rintro t _ f rfl
    simp [Pi.zero_def]
  · simp [h₀]
  · intro t ht y
    convert (hu t ht y).fun_sub (hv t ht y) using 1
    simp only [generator, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  · rintro t ht f rfl y
    simpa only [Pi.zero_apply, zero_sub, abs_neg, Pi.sub_apply] using hb t ht y

/-- At a site with positive initial data the no-jump term stays positive. -/
theorem pos_of_initial (hr : ∀ j ∈ s, 0 ≤ r j)
    (hu : ∀ t, 0 ≤ t → ∀ y, 0 ≤ u t y)
    (hsol : ∀ t, 0 ≤ t → ∀ y,
      HasDerivWithinAt (fun h ↦ u h y) (generator s σ r V (u t) y) (Ici 0) t)
    (hx : 0 < u 0 x) {t : ℝ} (ht : 0 ≤ t) : 0 < u t x := by
  let a := V x + ∑ j ∈ s, r j
  let v (b : ℝ) := Real.exp (a * b) * u b x
  let D (b : ℝ) := Real.exp (a * b) * ∑ j ∈ s, r j * u b (σ j x)
  have hd (b : ℝ) (hb : 0 ≤ b) : HasDerivWithinAt v (D b) (Ici 0) b := by
    have H := (((hasDerivAt_id' b).const_mul a).exp.hasDerivWithinAt).fun_mul (hsol b hb x)
    convert H using 1
    unfold D generator a
    ring
  have hm : MonotoneOn v (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Ici _)
      (fun b hb ↦ (hd _ hb).continuousWithinAt)
      (fun b hb ↦ (hd _ (interior_subset hb)).mono interior_subset) ?_
    exact fun b hb ↦ mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hr _ hj) (hu b (interior_subset hb) _))
  have H := lt_of_lt_of_le (show 0 < v 0 by simpa [v] using hx)
    (hm (mem_Ici.mpr le_rfl) ht ht)
  exact pos_of_mul_pos_right H (Real.exp_pos _).le

/-- At positive time strict positivity propagates backwards along a
jump of positive rate. A zero would have zero time derivative and so
force every such successor also to vanish. -/
theorem pos_of_jump (hr : ∀ j ∈ s, 0 ≤ r j)
    (hu : ∀ t, 0 ≤ t → ∀ y, 0 ≤ u t y)
    (hsol : ∀ t, 0 ≤ t → ∀ y,
      HasDerivWithinAt (fun h ↦ u h y) (generator s σ r V (u t) y) (Ici 0) t)
    {t : ℝ} (ht : 0 < t) {j : J} (hj : j ∈ s) (hp : 0 < r j)
    (hx : 0 < u t (σ j x)) : 0 < u t x := by
  refine (hu t ht.le x).lt_of_ne fun he ↦ ?_
  have hmin : IsLocalMin (fun b ↦ u b x) t := by
    filter_upwards [Ici_mem_nhds ht] with b hb
    exact he ▸ hu b hb x
  have hd := hmin.hasDerivAt_eq_zero ((hsol t ht.le x).hasDerivAt (Ici_mem_nhds ht))
  rw [generator, ← he, mul_zero, sub_zero] at hd
  exact (Finset.sum_pos' (fun k hk ↦ mul_nonneg (hr _ hk) (hu _ ht.le (σ k x)))
    ⟨j, hj, mul_pos hp hx⟩).ne hd.symm

end JumpEvolution
