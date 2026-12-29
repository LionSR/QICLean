/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Order.CommutingContractions
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import QICLean.Analysis.Projection.Geometry
import QICLean.Spectral.Gap.PositiveComparisonGap
import QICLean.Spectral.Gap.ReducingProjectionGap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Nested windows and their excitation projections

For a nested family of partial Hamiltonians `A i` the support projections `P i` are
increasing. If the part of `H` outside a larger window commutes with the inner window,
the only contribution to the excess energy of `P i x` on an eigenvector `x` is a cross
term between consecutive differences of projections.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open LinearMap

namespace ProjectionGeometry.SpinWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Increasing partial Hamiltonians starting at the empty window, with a buffer of one
step around each window. The index `l + 1` denotes the last window. -/
structure NestedWindows (A : ℕ → E →ₗ[ℂ] E) (H : E →ₗ[ℂ] E) (l : ℕ) : Prop where
  empty : A 0 = 0
  mono : ∀ {i j}, i ≤ j → j ≤ l + 1 → A i ≤ A j
  le : A (l + 1) ≤ H
  outside : ∀ {i j}, i < j → j ≤ l + 1 → Commute (H - A j) (A i)

variable [FiniteDimensional ℂ E]

/-- Projection off the kernel. -/
def excited (T : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (ker T)ᗮ.starProjection.toLinearMap

/-- The part first detected when enlarging the window from `i` to `i+1`. -/
def shell (A : ℕ → E →ₗ[ℂ] E) (x : E) (i : ℕ) : E :=
  excited (A (i + 1)) x - excited (A i) x

theorem excited_proj (T : E →ₗ[ℂ] E) : (excited T).IsSymmetricProjection :=
  Submodule.isSymmetricProjection_starProjection _

theorem excited_mul (T : E →ₗ[ℂ] E) (x : E) : T (excited T x) = T x := by
  have h : T ((ker T).starProjection x) = 0 := mem_ker.mp (Submodule.starProjection_apply_mem _ _)
  change T ((ker T)ᗮ.starProjection x) = _
  rw [Submodule.starProjection_orthogonal_val, map_sub, h, sub_zero]

theorem excited_mem {T S : E →ₗ[ℂ] E} (hT : 0 ≤ T) (h : T ≤ S) (x : E) :
    excited T x ∈ (ker S)ᗮ :=
  Submodule.orthogonal_le ((nonneg_iff_isPositive.mp hT).ker_le_of_le h)
    (Submodule.starProjection_apply_mem _ x)

theorem excited_norm_mono {T S : E →ₗ[ℂ] E} (hT : 0 ≤ T) (h : T ≤ S) (x : E) :
    ‖excited T x‖ ≤ ‖excited S x‖ := by
  have hx : excited S (excited T x) = excited T x :=
    Submodule.starProjection_eq_self_iff.mpr (excited_mem hT h x)
  have hi : (⟪excited T x, excited S x⟫_ℂ).re = ‖excited T x‖ ^ 2 := by
    rw [← (excited_proj S).isSymmetric, hx]
    rw [← (excited_proj T).isIdempotentElem.apply_apply x, (excited_proj T).isSymmetric,
      (excited_proj T).isIdempotentElem.apply_apply]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h0 := sq_nonneg ‖excited T x - excited S x‖
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hi] at h0
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

theorem commute_excited_of_commute {L T : E →ₗ[ℂ] E} (hs : L.IsSymmetric) (h : Commute L T) :
    Commute L (excited T) := by
  apply Submodule.commute_starProjection_of_invariant _ _ hs
  rintro _ ⟨y, hy, rfl⟩
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  rw [← hs]
  apply (Submodule.mem_orthogonal _ _).mp hy
  change T (L u) = 0
  rw [show T (L u) = L (T u) from DFunLike.congr_fun h.symm.eq u, mem_ker.mp hu, map_zero]

omit [FiniteDimensional ℂ E] in
private theorem outer_eq {P T : E →ₗ[ℂ] E} (hP : P.IsSymmetricProjection)
    (hc : Commute T P) (x : E) : ⟪T x, P x⟫_ℂ = ⟪T (P x), P x⟫_ℂ := by
  have h : P (T x) = T (P x) := DFunLike.congr_fun hc.symm.eq x
  calc
    _ = ⟪T x, P (P x)⟫_ℂ := by rw [hP.isIdempotentElem.apply_apply]
    _ = _ := by rw [← hP.isSymmetric, h]

omit [FiniteDimensional ℂ E] in
private theorem projected_le {P S H : E →ₗ[ℂ] E} (hP : P.IsSymmetricProjection)
    (hle : S ≤ H) (hc : Commute (H - S) P) {x : E} {μ : ℝ} (hx : H x = (μ : ℂ) • x) :
    (⟪S x, P x⟫_ℂ).re ≤ μ * ‖P x‖ ^ 2 := by
  have h : 0 ≤ (⟪(H - S) x, P x⟫_ℂ).re := by
    rw [outer_eq hP hc]
    exact (le_def.mp hle).re_inner_nonneg_left _
  have h' : (⟪x, P x⟫_ℂ).re = ‖P x‖ ^ 2 := by
    rw [← hP.isIdempotentElem.apply_apply x, ← hP.isSymmetric, hP.isIdempotentElem.apply_apply]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [LinearMap.sub_apply, hx, inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
    Complex.re_ofReal_mul, h', sub_nonneg] at h
  exact h

namespace NestedWindows

variable {A : ℕ → E →ₗ[ℂ] E} {H : E →ₗ[ℂ] E} {l i j : ℕ}
    (w : NestedWindows A H l) {x : E} {μ : ℝ}

include w

omit [FiniteDimensional ℂ E] in
theorem nonneg (hi : i ≤ l + 1) : 0 ≤ A i :=
  w.empty ▸ w.mono (Nat.zero_le i) hi

omit [FiniteDimensional ℂ E] in
theorem le_total (hi : i ≤ l + 1) : A i ≤ H := (w.mono hi le_rfl).trans w.le

theorem excited_zero (x : E) : excited (A 0) x = 0 := by simp [w.empty, excited]

theorem commute_excited (hij : i < j) (hj : j ≤ l + 1) :
    Commute (H - A j) (excited (A i)) :=
  commute_excited_of_commute (le_def.mp (w.le_total hj)).isSymmetric (w.outside hij hj)

theorem shell_inner_eq_zero (hij : i ≤ j) (hj : j < l + 1) (x y : E) :
    ⟪excited (A i) y, shell A x j⟫_ℂ = 0 := by
  have h (k : ℕ) (hk : i ≤ k) (hkl : k ≤ l + 1) :
      ⟪excited (A i) y, excited (A k) x⟫_ℂ = ⟪excited (A i) y, x⟫_ℂ := by
    rw [← (excited_proj _).isSymmetric]
    have hm := excited_mem (w.nonneg (hk.trans hkl)) (w.mono hk hkl) y
    rw [show excited (A k) (excited (A i) y) = excited (A i) y from
      Submodule.starProjection_eq_self_iff.mpr hm]
  rw [shell, inner_sub_right, h _ (by omega) (by omega), h _ hij (by omega), sub_self]

theorem map_shell_eq_zero (hij : i ≤ j) (hj : j ≤ l) (x : E) :
    A i (shell A x j) = 0 := by
  have hker (k : ℕ) (hk : i ≤ k) (hkl : k ≤ l + 1) : x - excited (A k) x ∈ ker (A i) := by
    apply (nonneg_iff_isPositive.mp (w.nonneg (hk.trans hkl))).ker_le_of_le (w.mono hk hkl)
    rw [mem_ker, map_sub, excited_mul, sub_self]
  have h := (ker (A i)).sub_mem (hker j hij (by omega)) (hker (j + 1) (by omega) (by omega))
  rw [sub_sub_sub_cancel_left] at h
  exact mem_ker.mp h

theorem shell_orthogonal (hij : i < j) (hj : j < l + 1) (x : E) :
    ⟪shell A x i, shell A x j⟫_ℂ = 0 := by
  rw [shell, inner_sub_left, w.shell_inner_eq_zero hij hj,
    w.shell_inner_eq_zero hij.le hj, sub_self]

theorem norm_shell (hi : i ≤ l) (x : E) :
    ‖excited (A (i + 1)) x‖ ^ 2 = ‖excited (A i) x‖ ^ 2 + ‖shell A x i‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) (excited (A i) x) (shell A x i)
  rw [w.shell_inner_eq_zero le_rfl (by omega), show excited (A i) x + shell A x i =
    excited (A (i + 1)) x by simp [shell], map_zero, mul_zero, add_zero] at h
  exact h

theorem previous_le (hi : i ≤ l) (hx : H x = (μ : ℂ) • x) :
    (⟪A (i + 1) x, excited (A i) x⟫_ℂ).re ≤ μ * ‖excited (A i) x‖ ^ 2 :=
  projected_le (excited_proj _) (w.le_total (Nat.succ_le_succ hi))
    (w.commute_excited (Nat.lt_succ_self i) (Nat.succ_le_succ hi)) hx

theorem shell_lower (hi : i ≤ l) (hx : H x = (μ : ℂ) • x) :
    (⟪A (i + 1) x, x⟫_ℂ).re - μ * ‖excited (A i) x‖ ^ 2 ≤
      (⟪A (i + 1) x, shell A x i⟫_ℂ).re := by
  have h := w.previous_le hi hx
  have hs := (nonneg_iff_isPositive.mp (w.nonneg (Nat.succ_le_succ hi))).isSymmetric
  rw [shell, inner_sub_right, Complex.sub_re, hs x (excited (A (i + 1)) x), excited_mul, ← hs]
  exact sub_le_sub_left h _

theorem shell_upper (hi : i < l) (hx : H x = (μ : ℂ) • x) :
    (⟪A (i + 2) x, shell A x i⟫_ℂ).re ≤ μ * ‖shell A x i‖ ^ 2 := by
  have hr : LinearMap.range (excited (A i)) ≤ LinearMap.range (excited (A (i + 1))) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨excited (A i) v, Submodule.starProjection_eq_self_iff.mpr
      (excited_mem (w.nonneg (by omega)) (w.mono (by omega) (by omega)) v)⟩
  exact projected_le ((excited_proj _).sub_of_range_le_range (excited_proj _) hr)
    (w.le_total (by omega : i + 2 ≤ l + 1))
    ((w.commute_excited (by omega) (by omega)).sub_right
      (w.commute_excited (by omega) (by omega))) hx

private theorem inner_outside {T : E →ₗ[ℂ] E} (hc : Commute T (excited (A i)))
    (hij : i ≤ j) (hj : j ≤ l) (x : E) :
    ⟪T (excited (A i) x), shell A x j⟫_ℂ = 0 := by
  rw [show T (excited (A i) x) = excited (A i) (T x) from DFunLike.congr_fun hc.eq x]
  exact w.shell_inner_eq_zero hij (by omega) _ _

private theorem cross_to_full {T : E →ₗ[ℂ] E} (hij : i < j) (hj : j ≤ l + 1)
    (hc : Commute (T - A j) (excited (A i))) (x : E) :
    ⟪T (excited (A i) x), excited (A j) x⟫_ℂ = ⟪T (excited (A i) x), x⟫_ℂ := by
  have hs := (nonneg_iff_isPositive.mp (w.nonneg hj)).isSymmetric
  have h : ⟪(T - A j) (excited (A i) x), excited (A j) x⟫_ℂ =
      ⟪(T - A j) (excited (A i) x), x⟫_ℂ := by
    rw [show (T - A j) (excited (A i) x) = excited (A i) ((T - A j) x)
      from DFunLike.congr_fun hc.eq x, ← (excited_proj _).isSymmetric]
    have hm := excited_mem (w.nonneg (hij.le.trans hj)) (w.mono hij.le hj) ((T - A j) x)
    rw [show excited (A j) (excited (A i) ((T - A j) x)) = excited (A i) ((T - A j) x)
      from Submodule.starProjection_eq_self_iff.mpr hm]
  rw [LinearMap.sub_apply, inner_sub_left, inner_sub_left,
    hs _ (excited (A j) x), excited_mul, ← hs] at h
  exact sub_left_injective h

/-- Cross terms of the last window on nested projections are no larger than
the eigenvalue times their overlap. -/
theorem cross_le (hij : i < j) (hj : j ≤ l + 1) (hx : H x = (μ : ℂ) • x) :
    (⟪A (l + 1) (excited (A i) x), excited (A j) x⟫_ℂ).re ≤
      μ * (⟪excited (A i) x, excited (A j) x⟫_ℂ).re := by
  have hc := w.commute_excited (hij.trans_le hj) le_rfl
  have hc' := (w.commute_excited hij hj).sub_left hc
  rw [sub_sub_sub_cancel_left] at hc'
  have ha := w.cross_to_full hij hj hc' x
  have hs := (nonneg_iff_isPositive.mp (w.nonneg (le_refl (l + 1)))).isSymmetric
  have hm := excited_mem (w.nonneg (hij.le.trans hj)) (w.mono hij.le hj) x
  rw [ha, hs, ← (excited_proj (A j)).isSymmetric,
    show excited (A j) (excited (A i) x) = excited (A i) x from
      Submodule.starProjection_eq_self_iff.mpr hm]
  have he (u v : E) : (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [he, show (⟪excited (A i) x, x⟫_ℂ).re = ‖excited (A i) x‖ ^ 2 from
    (ker (A i))ᗮ.re_inner_starProjection_eq_normSq x]
  exact projected_le (excited_proj _) w.le hc hx

/-- Only the two new boundary terms contribute to the excess energy of a projection. -/
theorem diagonal_le (hi : i < l) (hx : H x = (μ : ℂ) • x) :
    (⟪A (l + 1) (excited (A (i + 1)) x), excited (A (i + 1)) x⟫_ℂ).re -
        μ * ‖excited (A (i + 1)) x‖ ^ 2 ≤
      -(⟪(A (i + 2) - A (i + 1)) (shell A x i), shell A x (i + 1)⟫_ℂ).re := by
  have hi' : i + 2 ≤ l + 1 := by omega
  have hc := w.commute_excited (Nat.lt_succ_self (i + 1)) hi'
  have hc' := (w.commute_excited (show i < i + 1 by omega) (by omega)).sub_left
    (w.commute_excited (show i < i + 2 by omega) hi')
  rw [sub_sub_sub_cancel_left] at hc'
  have h1 := w.inner_outside hc le_rfl hi x
  have h2 := w.inner_outside hc' (by omega : i ≤ i + 1) hi x
  have h3 : ⟪A (i + 1) (excited (A (i + 1)) x), shell A x (i + 1)⟫_ℂ = 0 := by
    have hs := (nonneg_iff_isPositive.mp (w.nonneg (by omega : i + 1 ≤ l + 1))).isSymmetric
    rw [hs, w.map_shell_eq_zero le_rfl hi x, inner_zero_right]
  have h4 := w.cross_to_full (Nat.lt_succ_self (i + 1)) hi' hc x
  have h5 : (⟪H (excited (A (i + 1)) x), x⟫_ℂ).re = μ * ‖excited (A (i + 1)) x‖ ^ 2 := by
    have hs := (nonneg_iff_isPositive.mp ((w.nonneg le_rfl).trans w.le)).isSymmetric
    rw [hs, hx, inner_smul_right, Complex.re_ofReal_mul]
    exact congrArg (μ * ·) ((ker (A (i + 1)))ᗮ.re_inner_starProjection_eq_normSq x)
  have h6 := re_inner_apply_le_of_le w.le (excited (A (i + 1)) x)
  rw [← h4] at h5
  have h7 : ⟪(A (i + 2) - A (i + 1)) (shell A x i), shell A x (i + 1)⟫_ℂ =
      ⟪H (excited (A (i + 1)) x), shell A x (i + 1)⟫_ℂ := by
    rw [shell, map_sub, inner_sub_left, h2, sub_zero,
      LinearMap.sub_apply, inner_sub_left, h3, sub_zero]
    rw [LinearMap.sub_apply, inner_sub_left, sub_eq_zero] at h1
    exact h1.symm
  rw [h7, shell, inner_sub_right, Complex.sub_re]
  linarith

end NestedWindows

end ProjectionGeometry.SpinWave
