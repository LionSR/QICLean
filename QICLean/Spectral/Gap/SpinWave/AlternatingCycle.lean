/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Gap.SpinWave.MagneticCycle
public import QICLean.Analysis.Real.AlternatingPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An alternating chain saturating the relative error scale

On the vertices of an even cycle, put alternating weights `1+a` and `1-a`.
Apply the diagonal matrix of their square roots to each edge difference,
then project onto the resulting vector. The local Gram matrix has alternating
off-diagonal entries. For odd window lengths its gap loses only a fraction
`2a²` of the spin-wave threshold.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Real LinearMap Finset
open ProjectionGeometry.SpinWave.MagneticCycle (Space)

namespace ProjectionGeometry.SpinWave.AlternatingCycle

variable {N k : ℕ} [NeZero N] {a : ℝ}

/-- The sign of the two sublattices. -/
def parity (i : ZMod N) : ℝ := if Even i.val then 1 else -1

omit [NeZero N] in
theorem parity_sq (i : ZMod N) : parity i ^ 2 = 1 := by
  unfold parity
  split <;> norm_num

theorem parity_next (hN : Even N) (i : ZMod N) : parity (i + 1) = -parity i := by
  have hd := even_iff_two_dvd.mp hN
  have h : 1 < N := by have := NeZero.ne N; omega
  have he : Even (i + 1).val ↔ ¬Even i.val := by
    rw [← Nat.even_add_one, Nat.even_iff, Nat.even_iff, ZMod.val_add,
      Nat.mod_mod_of_dvd _ hd, show (1 : ZMod N).val = 1 by
        simpa using ZMod.val_natCast_of_lt h]
  unfold parity
  by_cases hi : Even i.val <;> simp [he, hi]

/-- A real diagonal multiplier on the one-particle space. -/
def diagonal (f : ZMod N → ℝ) : Space N →ₗ[ℂ] Space N where
  toFun x := WithLp.toLp 2 (fun i ↦ (f i : ℂ) * x i)
  map_add' _ _ := PiLp.ext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := PiLp.ext fun _ ↦ mul_left_comm _ _ _

omit [NeZero N] in
theorem diagonal_apply (f : ZMod N → ℝ) (x : Space N) (i : ZMod N) :
    diagonal f x i = (f i : ℂ) * x i := rfl

theorem diagonal_symmetric (f : ZMod N → ℝ) : (diagonal f).IsSymmetric := by
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  change ⟪(f i : ℂ) • x i, y i⟫_ℂ = ⟪x i, (f i : ℂ) • y i⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- The diagonal rescaling of the ordinary cycle Laplacian. -/
def scale (a : ℝ) : Space N →ₗ[ℂ] Space N := diagonal (fun i ↦ √(1 + a * parity i))

omit [NeZero N] in
theorem weight_bounds (ha : 0 ≤ a) (ha' : a < 1) (i : ZMod N) :
    0 < 1 + a * parity i ∧ 1 + a * parity i ≤ 2 := by
  unfold parity
  split <;> constructor <;> linarith

omit [NeZero N] in
theorem scale_sq (ha : 0 ≤ a) (ha' : a < 1) (x : Space N) (i : ZMod N) :
    scale a (scale a x) i = ((1 + a * parity i : ℝ) : ℂ) * x i := by
  rw [scale, diagonal_apply, diagonal_apply, ← mul_assoc, ← sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (weight_bounds ha ha' i).1.le]

/-- A difference of neighboring coordinate vectors with alternating amplitudes. -/
def edge (a : ℝ) (i : ZMod N) : Space N := scale a (MagneticCycle.edge 1 i)

/-- The rank-one terms of the alternating cycle. -/
def bond (a : ℝ) (i : ZMod N) : Space N →ₗ[ℂ] Space N :=
  (ℂ ∙ edge a i).starProjection.toLinearMap

theorem bond_projection (a : ℝ) (i : ZMod N) : (bond a i).IsSymmetricProjection :=
  Submodule.isSymmetricProjection_starProjection _

theorem chain (a : ℝ) : Chain (bond a : ZMod N → Space N →ₗ[ℂ] Space N) := by
  refine Chain.of_projections _ (bond_projection a) ?_
  exact MagneticCycle.commute_of_edge_support (edge a) fun i j h₁ h₂ ↦ by
    simp [edge, scale, diagonal_apply, MagneticCycle.edge_apply, h₁, h₂]

theorem scale_symmetric (a : ℝ) : (scale (N := N) a).IsSymmetric :=
  diagonal_symmetric _

private theorem edge_inner (ha : 0 ≤ a) (ha' : a < 1) (i j : ZMod N) :
    ⟪edge a i, edge a j⟫_ℂ =
      ((1 + a * parity i : ℝ) : ℂ) * MagneticCycle.edge 1 j i -
      ((1 + a * parity (i + 1) : ℝ) : ℂ) * MagneticCycle.edge 1 j (i + 1) := by
  rw [edge, edge, scale_symmetric, MagneticCycle.edge_inner, scale_sq ha ha', scale_sq ha ha',
    map_one, one_mul]

theorem edge_norm_sq (hN : Even N) (ha : 0 ≤ a) (ha' : a < 1) (i : ZMod N) :
    ‖edge a i‖ ^ 2 = 2 := by
  have h : i ≠ i + 1 := by
    have hn := even_iff_two_dvd.mp hN
    have := NeZero.ne N
    simpa using cyclic_add_cast_ne i (by omega : 0 < N) (by omega : 1 < N) (by omega)
  have he : ⟪edge a i, edge a i⟫_ℂ = 2 := by
    rw [edge_inner ha ha', parity_next hN, MagneticCycle.edge_apply, MagneticCycle.edge_apply,
      ite_eq_left rfl, ite_eq_right h, ite_eq_right h.symm, ite_eq_left rfl]
    push_cast
    ring
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), he]
  norm_num

theorem edge_overlap (hN : 3 ≤ N) (ha : 0 ≤ a) (ha' : a < 1) (i : ZMod N) :
    ‖⟪edge a i, edge a (i + 1)⟫_ℂ‖ = 1 + a * parity (i + 1) := by
  have hn : i ≠ i + 1 + 1 := by
    simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, ← add_assoc] using
      cyclic_add_cast_ne i (by omega : 0 < N) (by omega : 1 + 1 < N) (by omega)
  have h : ∀ j : ZMod N, j ≠ j + 1 := fun j ↦ by
    simpa using cyclic_add_cast_ne j (by omega : 0 < N) (by omega : 1 < N) (by omega)
  rw [edge_inner ha ha', MagneticCycle.edge_apply, MagneticCycle.edge_apply,
    ite_eq_right (h i), ite_eq_right hn, ite_eq_left rfl, ite_eq_right (h (i + 1)),
    sub_zero, mul_zero, sub_zero, mul_one, zero_sub, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (weight_bounds ha ha' _).1]

theorem bond_eq (hN : Even N) (ha : 0 ≤ a) (ha' : a < 1) (i : ZMod N) :
    bond a i = scale a * MagneticCycle.bond 1 i * scale a := by
  have hm : 2 ≤ N := by have := even_iff_two_dvd.mp hN; have := NeZero.ne N; omega
  apply LinearMap.ext
  intro x
  change (ℂ ∙ edge a i).starProjection x = scale a (MagneticCycle.bond 1 i (scale a x))
  rw [Submodule.starProjection_singleton, edge_norm_sq hN ha ha', MagneticCycle.bond_apply hm
    (norm_one : ‖(1 : ℂ)‖ = 1), edge, scale_symmetric, map_smul]
  norm_num

/-- The complete alternating chain is a diagonal congruence of the ordinary cycle. -/
theorem sum_eq (hN : Even N) (ha : 0 ≤ a) (ha' : a < 1) :
    ∑ i : ZMod N, bond a i = scale a * (∑ i, MagneticCycle.bond 1 i) * scale a := by
  simp only [bond_eq hN ha ha', Finset.mul_sum, Finset.sum_mul]

/-- A uniform overlap factor and a relative alternation can be varied
independently on an odd window. -/
theorem gap_of_alternating_overlaps {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : ZMod N → E) (p : Chain (fun i ↦ FrameLift.line (e i)))
    (hnorm : ∀ i, ‖e i‖ ^ 2 = 2)
    {b : ℝ} (hb₀ : 0 ≤ b)
    (hadj : ∀ i, ‖⟪e i, e (i + 1)⟫_ℂ‖ = b * (1 + a * parity (i + 1)))
    (hk : 2 ≤ k) (ho : Odd k) (hn : k + 1 ≤ N)
    (hN : Even N) (ha : 0 ≤ a) (ha' : a < 1) (s : ZMod N) (x : E) :
    let A := cyclicWindowSum (fun i ↦ FrameLift.line (e i)) k s
    (1 - b * (1 - (1 - 2 * a ^ 2) * intervalGapThreshold k)) * (⟪A x, x⟫_ℂ).re ≤
      (⟪A x, A x⟫_ℂ).re := by
  let t := a * parity (s + 1)
  let c (i : ℕ) := 1 + a * parity (s + (i : ZMod N) + 1)
  have hpar (j : ℕ) : parity (s + ((2 * j : ℕ) : ZMod N) + 1) = parity (s + 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Nat.cast_add, Nat.cast_ofNat, ← add_assoc,
        show (2 : ZMod N) = 1 + 1 from one_add_one_eq_two.symm, ← add_assoc,
        parity_next hN, parity_next hN, neg_neg, ih]
  have ht : t ^ 2 = a ^ 2 := by unfold t; rw [mul_pow, parity_sq, mul_one]
  have h1 : t ^ 2 ≤ 1 := by rw [ht]; nlinarith
  have he (j : ℕ) : c (2 * j) = 1 + t := by simp only [c, t, hpar]
  have hf (j : ℕ) : c (2 * j + 1) = 1 - t := by
    unfold c t
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, parity_next hN, hpar, mul_neg, sub_eq_add_neg]
  have hb := alternating_path_le hk ho h1 he hf
  rw [ht] at hb
  refine quadraticForm_cyclicWindowSum_of_weighted_overlap (fun i ↦ FrameLift.line (e i))
    (fun _ ↦ FrameLift.line_projection _) (fun d hd hdN i y ↦ DFunLike.congr_fun
      (p.commute d hd hdN i).eq y) hk hn s (c := fun i ↦ b * c i) ?_ ?_ x
  · intro v
    simp only [mul_assoc, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hb v) hb₀
  intro i y
  have h := MagneticCycle.line_overlap (hnorm (s + i)) (hnorm (s + i + 1)) y
  rw [hadj] at h
  exact h

/-- All odd windows obey the same relative estimate, in both orientations. -/
theorem window_gap (hk : 2 ≤ k) (ho : Odd k) (hn : k + 1 ≤ N)
    (hN : Even N) (ha : 0 ≤ a) (ha' : a < 1) (s : ZMod N) (x : Space N) :
    (1 - 2 * a ^ 2) * intervalGapThreshold k * (⟪cyclicWindowSum (bond a) k s x, x⟫_ℂ).re ≤
      (⟪cyclicWindowSum (bond a) k s x, cyclicWindowSum (bond a) k s x⟫_ℂ).re := by
  have h := gap_of_alternating_overlaps (edge a) (chain a) (edge_norm_sq hN ha ha') zero_le_one
    (fun i ↦ (edge_overlap (by omega) ha ha' i).trans (one_mul _).symm) hk ho hn hN ha ha' s x
  dsimp only at h
  rw [one_mul, sub_sub_cancel] at h
  exact h

end ProjectionGeometry.SpinWave.AlternatingCycle
