/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Projection.FrameLift
public import QICLean.Spectral.Gap.SpinWave.Stationary
public import QICLean.Spectral.Gap.SpinWave.PathOverlap
public import QICLean.Spectral.Gap.SpinWave.Stability
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A magnetic cycle as a sum of projections

A phase on each edge shifts the periodic dispersion while preserving every
open-window lower bound. The sum is the normalized discrete magnetic Laplacian
of arXiv:2208.07280, equation (2.5), on a cycle with unit edge weights.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Real LinearMap Finset

namespace ProjectionGeometry.SpinWave.MagneticCycle

variable {N : ℕ} [NeZero N] {z : ℂ}

/-- The one-particle space over the cycle. -/
abbrev Space (N : ℕ) := EuclideanSpace ℂ (ZMod N)

/-- The difference vector on an edge with phase z. -/
def edge (z : ℂ) (i : ZMod N) : Space N :=
  EuclideanSpace.single i 1 - EuclideanSpace.single (i + 1) z

/-- Projection onto the edge difference. -/
def bond (z : ℂ) (i : ZMod N) : Space N →ₗ[ℂ] Space N :=
  (ℂ ∙ edge z i).starProjection.toLinearMap

theorem bond_projection (z : ℂ) (i : ZMod N) : (bond z i).IsSymmetricProjection :=
  Submodule.isSymmetricProjection_starProjection _

omit [NeZero N] in
theorem edge_apply (z : ℂ) (i j : ZMod N) :
    edge z i j = (if j = i then 1 else 0) - (if j = i + 1 then z else 0) := by
  simp only [edge, PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply]

theorem edge_inner (z : ℂ) (i : ZMod N) (x : Space N) :
    ⟪edge z i, x⟫_ℂ = x i - conj z * x (i + 1) := by
  rw [edge, inner_sub_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, map_one, one_mul]

omit [NeZero N] in
private theorem next_ne (hN : 2 ≤ N) (i : ZMod N) : i ≠ i + 1 := by
  simpa using cyclic_add_cast_ne i (by omega : 0 < N) (by omega : 1 < N) (by omega)

theorem edge_norm_sq (hN : 2 ≤ N) (hz : ‖z‖ = 1) (i : ZMod N) :
    ‖edge z i‖ ^ 2 = 2 := by
  have h : ⟪edge z i, edge z i⟫_ℂ = 2 := by
    rw [edge_inner, edge_apply, edge_apply, ite_eq_left rfl, ite_eq_right (next_ne hN i),
      ite_eq_right (next_ne hN i).symm, ite_eq_left rfl, zero_sub, mul_neg,
      Complex.conj_mul', hz]
    norm_num
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  norm_num

theorem bond_apply (hN : 2 ≤ N) (hz : ‖z‖ = 1) (i : ZMod N) (x : Space N) :
    bond z i x = (⟪edge z i, x⟫_ℂ / 2) • edge z i := by
  change (ℂ ∙ edge z i).starProjection x = _
  rw [Submodule.starProjection_singleton, edge_norm_sq hN hz]
  norm_num

/-- Vectors on disjoint edges are orthogonal. -/
theorem inner_zero_of_edge_support (e : ZMod N → Space N)
    (hs : ∀ i j, j ≠ i → j ≠ i + 1 → e i j = 0)
    (d : ℕ) (hd : 2 ≤ d) (hdN : d + 2 ≤ N) (i : ZMod N) :
    ⟪e i, e (i + d)⟫_ℂ = 0 := by
  have h0 : i ≠ i + d := by
    simpa using cyclic_add_cast_ne i (by omega : 0 < N) (by omega : d < N) (by omega)
  have h1 : i + 1 ≠ i + d := by
    simpa using cyclic_add_cast_ne i (by omega : 1 < N) (by omega : d < N) (by omega)
  have h2 : i ≠ i + d + 1 := by
    simpa [add_assoc] using cyclic_add_cast_ne i (by omega : 0 < N)
      (by omega : d + 1 < N) (by omega)
  have h3 : i + 1 ≠ i + d + 1 := fun he ↦ h0 (add_right_cancel he)
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  by_cases hji : j = i
  · rw [hji, hs _ _ h0 h2, inner_zero_right]
  by_cases hji' : j = i + 1
  · rw [hji', hs _ _ h1 h3, inner_zero_right]
  rw [hs _ _ hji hji', inner_zero_left]

/-- Projections onto vectors supported on the ends of disjoint edges commute. -/
theorem commute_of_edge_support (e : ZMod N → Space N)
    (hs : ∀ i j, j ≠ i → j ≠ i + 1 → e i j = 0)
    (d : ℕ) (hd : 2 ≤ d) (hdN : d + 2 ≤ N) (i : ZMod N) (x : Space N) :
    (ℂ ∙ e i).starProjection ((ℂ ∙ e (i + d)).starProjection x) =
      (ℂ ∙ e (i + d)).starProjection ((ℂ ∙ e i).starProjection x) :=
  FrameLift.line_commute (inner_zero_of_edge_support e hs d hd hdN i) x

theorem bond_commute (z : ℂ) (d : ℕ) (hd : 2 ≤ d) (hdN : d + 2 ≤ N)
    (i : ZMod N) (x : Space N) :
    bond z i (bond z (i + (d : ZMod N)) x) = bond z (i + (d : ZMod N)) (bond z i x) := by
  exact commute_of_edge_support (edge z) (fun u v h h' ↦ by simp [edge_apply, h, h']) d hd hdN i x

theorem chain (z : ℂ) : Chain (bond z : ZMod N → Space N →ₗ[ℂ] Space N) :=
  Chain.of_projections (N := N) (E := Space N) (bond z) (bond_projection z) (bond_commute z)

private theorem edge_overlap (hN : 3 ≤ N) (hz : ‖z‖ = 1) (i : ZMod N) :
    ‖⟪edge z i, edge z (i + 1)⟫_ℂ‖ = 1 := by
  have hn : i ≠ i + 1 + 1 := by
    simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, ← add_assoc] using
      cyclic_add_cast_ne i (by omega : 0 < N) (by omega : 1 + 1 < N) (by omega)
  simp only [edge_inner, edge_apply, ite_eq_right (next_ne (by omega : 2 ≤ N) _),
    ite_eq_right hn, ite_true, sub_zero, zero_sub, mul_one, norm_neg,
    Complex.norm_conj, hz]

/-- Lower control on the angle between the images of two rank-one projections. -/
theorem line_overlap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v w : E} (hv : ‖v‖ ^ 2 = 2) (hw : ‖w‖ ^ 2 = 2) (x : E) :
    let P := (ℂ ∙ v).starProjection
    let Q := (ℂ ∙ w).starProjection
    (-‖⟪v, w⟫_ℂ‖) * (‖P x‖ * ‖Q x‖) ≤ 2 * (⟪P x, Q x⟫_ℂ).re := by
  intro P Q
  have he : ‖v‖ * ‖w‖ = 2 := by
    have hs := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hv.trans hw.symm)
    rw [← hs, ← sq, hv]
  have hm : ‖⟪v, w⟫_ℂ‖ * (‖P x‖ * ‖Q x‖) = 2 * ‖⟪P x, Q x⟫_ℂ‖ := by
    simp only [P, Q, Submodule.starProjection_singleton, norm_smul, inner_smul_left,
      inner_smul_right, norm_mul, Complex.norm_conj]
    rw [mul_mul_mul_comm _ ‖v‖, he]
    ring
  rw [neg_mul, hm]
  linarith only [(abs_le.mp (Complex.abs_re_le_norm ⟪P x, Q x⟫_ℂ)).1]

private theorem bond_overlap (hN : 3 ≤ N) (hz : ‖z‖ = 1) (i : ZMod N) (x : Space N) :
    -(‖bond z i x‖ * ‖bond z (i + 1) x‖) ≤ 2 * (⟪bond z i x, bond z (i + 1) x⟫_ℂ).re := by
  have h2 : 2 ≤ N := by omega
  have h := line_overlap (edge_norm_sq h2 hz i) (edge_norm_sq h2 hz (i + 1)) x
  dsimp only at h
  rw [edge_overlap hN hz, neg_one_mul] at h
  exact h

/-- The same open-window lower bound holds for every value of the phase. -/
theorem window_gap {k : ℕ} (hk : 2 ≤ k) (hN : k + 1 ≤ N) (hz : ‖z‖ = 1)
    (s : ZMod N) (x : Space N) :
    intervalGapThreshold k * (⟪cyclicWindowSum (bond z) k s x, x⟫_ℂ).re ≤
      (⟪cyclicWindowSum (bond z) k s x, cyclicWindowSum (bond z) k s x⟫_ℂ).re :=
  quadraticForm_cyclicWindowSum_of_overlap (N := N) (V := Space N) (bond z)
    (bond_projection z) (bond_commute z) (bond_overlap (by omega) hz) hk hN s x

/-- The normalized discrete magnetic Laplacian, arXiv:2208.07280, equation (2.5). -/
theorem sum_bond_apply (hN : 2 ≤ N) (hz : ‖z‖ = 1) (x : Space N) (i : ZMod N) :
    (∑ j, bond z j) x i = x i - (z * x (i - 1) + conj z * x (i + 1)) / 2 := by
  let f (j : ZMod N) := (x j - conj z * x (j + 1)) / 2
  have he (j : ZMod N) :
      bond z j x i = (if i = j then f j else 0) - (if i - 1 = j then z * f j else 0) := by
    simp only [bond_apply hN hz, edge_inner, PiLp.smul_apply, smul_eq_mul, edge_apply,
      sub_eq_iff_eq_add, mul_sub, mul_ite, mul_zero, mul_one, f]
    rw [mul_comm _ z, sub_add_cancel]
  have hs : (∑ j, bond z j) x i = ∑ j, bond z j x i := by
    rw [LinearMap.sum_apply]
    exact map_sum (EuclideanSpace.projₗ i) (fun j ↦ bond z j x) univ
  rw [hs, sum_congr rfl (fun j _ ↦ he j), sum_sub_distrib, sum_ite_eq, sum_ite_eq,
    ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
  unfold f
  rw [sub_add_cancel]
  have hc : z * conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  linear_combination x i / 2 * hc

omit [NeZero N] in
/-- A ring of length divisible by four has a frequency of energy one. -/
theorem center_frequency {L : ℕ} (hN : 2 ≤ N) (hL : 2 * L = N) (hl : Even L) :
    ∃ j : ℤ, 1 - cos (2 * π * j / N) = 1 := by
  obtain ⟨j, hj⟩ := hl
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs : (4 : ℝ) * j = N := by exact_mod_cast (by omega : 4 * j = N)
  refine ⟨j, ?_⟩
  rw [Int.cast_natCast, show 2 * π * j / N = π / 2 by
    rw [div_eq_iff hn.ne']
    linear_combination π / 2 * hs, Real.cos_pi_div_two, sub_zero]

/-- The constant vector sees the twist as a small positive energy. -/
theorem constant_mode (hN : 2 ≤ N) (hz : ‖z‖ = 1) :
    Module.End.HasEigenvalue (∑ j : ZMod N, bond z j) (↑(1 - z.re) : ℂ) := by
  let x : Space N := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · ext i
    rw [sum_bond_apply hN hz, PiLp.smul_apply, smul_eq_mul]
    change 1 - (z * 1 + conj z * 1) / 2 = _ * 1
    rw [mul_one, mul_one, mul_one, Complex.add_conj]
    push_cast
    ring
  · intro h
    exact one_ne_zero (α := ℂ) (congrArg (fun v : Space N ↦ v 0) h)

end ProjectionGeometry.SpinWave.MagneticCycle
