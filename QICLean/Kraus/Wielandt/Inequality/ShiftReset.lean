/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ZeroErrorCapacity
public import QICLean.Kraus.Wielandt.Inequality.Shitov
import QICLean.Kraus.Wielandt.SpanGrowth.VectorToMatrixSpan
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Block
import QICLean.Algebra.Matrix.MatrixSingleSpan

/-!
# A rank-two channel with both Wielandt indices equal to `D² - D + 1`

A nilpotent shift moves a basis vector up one site. At the last site a
second operator resets it to a coherent superposition of the first two
sites. All nonzero words involving a reset have the form `c A^i B A^j`.
The intermediate resets have gaps `D - 1` and `D`. Their additive semigroup
controls exactly which matrix units occur after an invertible change of
output coordinates.

Compare the cyclic-shift example of Sanz, Pérez-García, Wolf and Cirac,
arXiv:0909.5347. Here the pure shift vanishes at length `D`, so it cannot
supply the missing coordinate one step before saturation.
-/

@[expose] public section

noncomputable section

open Matrix Module
open scoped Matrix

namespace Kraus

variable {D : ℕ} {a b : ℂ}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

namespace ShiftReset

/-- The truncated forward shift, with no edge from the last site. -/
def shift (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0

/-- Coordinates adapted to the reset vector and its translates. -/
def outputBasis (D : ℕ) (a b : ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  a • (1 : Matrix (Fin D) (Fin D) ℂ) + b • shift D

variable [NeZero D]

/-- The last column is `a e₀ + b e₁` in dimension at least two. -/
def reset (D : ℕ) [NeZero D] (a b : ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  outputBasis D a b * single 0 (Fin.rev 0) 1

end ShiftReset

open ShiftReset

/-- Two Kraus operators implementing motion and coherent reset. -/
def twoAmplitudeShiftReset (D : ℕ) [NeZero D] (a b : ℂ) : Bool → Matrix (Fin D) (Fin D) ℂ
  | false => shift D
  | true => reset D a b

namespace ShiftReset

/-- A power of the truncated shift translates a basis vector or kills it. -/
theorem shift_pow_apply (n : ℕ) (i j : Fin D) :
    (shift D ^ n) i j = if i.val = j.val + n then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases h : j.val + n < D
    · let k : Fin D := ⟨j.val + n, h⟩
      have he (u : Fin D) : u.val = j.val + n ↔ u = k := by rw [Fin.ext_iff]
      simp_rw [ih, he]
      simp [k, shift, Nat.add_assoc]
    · have he (u : Fin D) : u.val ≠ j.val + n := by omega
      simp [ih, he, show i.val ≠ j.val + (n + 1) by omega]

private theorem shift_pow_zero {n : ℕ} (h : D ≤ n) : shift D ^ n = 0 := by
  ext i j
  simp [shift_pow_apply, show i.val ≠ j.val + n by omega]

/-- The reset vector and its translates form a basis whenever `a ≠ 0`. -/
theorem outputBasis_det_isUnit (D : ℕ) (ha : a ≠ 0) (b : ℂ) :
    IsUnit (outputBasis D a b).det := by
  have ht : (outputBasis D a b).IsLowerTriangular := by
    intro i j hij
    have h : i < j := hij
    simp [outputBasis, shift, h.ne, show i.val ≠ j.val + 1 by omega]
  rw [Matrix.det_of_isLowerTriangular _ ht, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simp [outputBasis, shift, ha]

private theorem commute_outputBasis (n : ℕ) :
    Commute (shift D ^ n) (outputBasis D a b) := by
  apply Commute.pow_left
  change shift D * (a • (1 : Mat) + b • shift D) = (a • (1 : Mat) + b • shift D) * shift D
  simp [mul_add, add_mul]

variable [NeZero D]

private theorem shift_effect :
    (shift D)ᴴ * shift D = 1 - single (Fin.rev 0) (Fin.rev 0) 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val + 1 < D
  · let k : Fin D := ⟨i.val + 1, hi⟩
    have he (u : Fin D) : u.val = i.val + 1 ↔ u = k := by rw [Fin.ext_iff]
    have hne : (Fin.rev 0 : Fin D) ≠ i := by
      rw [Ne, Fin.ext_iff, Fin.val_rev, Fin.val_zero]; omega
    rw [Finset.sum_eq_single k]
    · simp [shift, hne, Matrix.one_apply, k, Fin.ext_iff]
    · intro u _ hu
      simp [shift, (he u).not.mpr hu]
    · simp
  · have he (u : Fin D) : u.val ≠ i.val + 1 := by omega
    have hl : (Fin.rev 0 : Fin D) = i := by
      rw [Fin.ext_iff, Fin.val_rev, Fin.val_zero]; omega
    simp [shift, he, hl, Matrix.one_apply, Matrix.single_apply]

private theorem reset_effect (hD : 2 ≤ D) (hab : star a * a + star b * b = 1) :
    (reset D a b)ᴴ * reset D a b = single (Fin.rev 0) (Fin.rev 0) 1 := by
  let i : Fin D := ⟨1, hD⟩
  have hne : i ≠ 0 := by simp [i, Fin.ext_iff]
  have hreset : reset D a b = single 0 (Fin.rev 0) a + single i (Fin.rev 0) b := by
    ext j k
    by_cases hk : k = Fin.rev 0
    · subst k
      rw [reset, mul_single_apply_same, mul_one]
      rw [outputBasis, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.one_apply, shift, Matrix.of_apply, Matrix.single_apply, Matrix.single_apply]
      simp only [Fin.val_zero, and_true, smul_eq_mul]
      have hj : j.val = 0 + 1 ↔ i = j := by rw [Fin.ext_iff]; dsimp [i]; omega
      simp only [hj, show j = 0 ↔ 0 = j from eq_comm, mul_ite, mul_one, mul_zero]
    · simp [reset, hk, Ne.symm hk]
  rw [hreset, conjTranspose_add, conjTranspose_single, conjTranspose_single, add_mul,
    mul_add, mul_add, single_mul_single_same, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hne, single_mul_single_of_ne _ _ _ _ hne.symm,
    add_zero, zero_add, ← single_add, hab]

end ShiftReset

variable [NeZero D]

/-- Unit normalization of the two amplitudes makes the family trace preserving. -/
theorem twoAmplitudeShiftReset_isTP (hD : 2 ≤ D) (hab : star a * a + star b * b = 1) :
    IsTP (twoAmplitudeShiftReset D a b) := by
  unfold IsTP
  rw [Fintype.sum_bool]
  change (reset D a b)ᴴ * reset D a b + (shift D)ᴴ * shift D = _
  rw [reset_effect hD hab, shift_effect, add_sub_cancel]

namespace ShiftReset

/-- The words with a single reset are the matrix units in the output basis. -/
theorem shift_reset_shift (a b : ℂ) (i j : Fin D) :
    shift D ^ i.val * reset D a b * shift D ^ j.val =
      outputBasis D a b * single i j.rev 1 := by
  have h₁ : shift D ^ i.val * single 0 (Fin.rev 0) 1 =
      (single i (Fin.rev 0) 1 : Mat) := by
    ext u v
    by_cases hv : v = Fin.rev 0
    · subst v
      simp [shift_pow_apply, single_apply, Fin.ext_iff, eq_comm]
    · simp [hv, Ne.symm hv]
  have h₂ : (single i (Fin.rev 0) 1 : Mat) * shift D ^ j.val = single i j.rev 1 := by
    ext u v
    by_cases hu : u = i
    · subst u
      rw [single_mul_apply_same, shift_pow_apply, single_apply, one_mul]
      simp only [true_and, Fin.ext_iff, Fin.val_rev, Fin.val_zero]
      have hj : D - (0 + 1) = v.val + j.val ↔ D - (j.val + 1) = v.val := by omega
      simp only [hj]
    · simp [hu, Ne.symm hu]
  rw [reset, ← mul_assoc, (commute_outputBasis i.val).eq, mul_assoc _ _ (single _ _ _), h₁,
    mul_assoc, h₂]

private theorem reset_shift_reset (a b : ℂ) (i : Fin D) :
    reset D a b * (shift D ^ i.val * reset D a b) =
      (if i.val + 1 = D then a else if i.val + 2 = D then b else 0) • reset D a b := by
  have h := shift_reset_shift a b i 0
  rw [Fin.val_zero, pow_zero, Matrix.mul_one] at h
  have hv : (outputBasis D a b) (Fin.rev 0) i =
      if i.val + 1 = D then a else if i.val + 2 = D then b else 0 := by
    rw [outputBasis, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply, shift, Matrix.of_apply, Fin.val_rev, Fin.val_zero]
    simp only [smul_eq_mul, Fin.ext_iff, Fin.val_rev, Fin.val_zero]
    split_ifs <;> first | omega | ring
  rw [h, reset, mul_assoc, ← mul_assoc (single _ _ _), single_mul_mul_single, one_mul, mul_one,
    ← hv, ← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- The time for a reset word with `j` shifts before its first reset,
`i` after its last, and arbitrary internal gaps of lengths `D-1` and `D`. -/
def Reachable (n : ℕ) (i j : Fin D) : Prop :=
  ∃ x y : ℕ, n = i.val + 1 + j.val + x * (D - 1) + y * D

omit [NeZero D] in
private theorem reachable_of_ge (hD : 2 ≤ D) {n : ℕ} (hn : D * (D - 1) + 1 ≤ n)
    (i j : Fin D) : Reachable n i j := by
  let m := n - (i.val + 1 + j.val)
  let q := m / (D - 1)
  let r := m % (D - 1)
  have hk : D - 2 ≤ q := by
    unfold q
    rw [Nat.le_div_iff_mul_le (by omega)]
    dsimp [m]
    have he : D * (D - 1) + 1 = (D - 2) * (D - 1) + (D - 1) + 1 + (D - 1) := by
      conv_lhs => lhs; lhs; rw [show D = D - 2 + 2 by omega]
      ring
    omega
  have hr : r < D - 1 := Nat.mod_lt _ (by omega)
  have hrq : r ≤ q := by omega
  refine ⟨q - r, r, ?_⟩
  have he : (q - r) * (D - 1) + r * D = m := by
    calc
      _ = r + (D - 1) * (q - r + r) := by
        rw [show r * D = r * (D - 1) + r by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]]
        ring
      _ = m := by rw [Nat.sub_add_cancel hrq]; exact Nat.mod_add_div m _
  have hbig' : 2 * (D - 1) ≤ D * (D - 1) := Nat.mul_le_mul_right _ hD
  dsimp [m] at he
  omega

omit [NeZero D] in
private theorem last_not_reachable (hD : 2 ≤ D) (i j : Fin D)
    (hi : i.val + 1 = D) (hj : j.val + 1 = D) : ¬ Reachable (D * (D - 1)) i j := by
  rintro ⟨x, y, h⟩
  have he : D * (D - 1) = (2 + x + y) * (D - 1) + (y + 1) := by
    rw [h, show y * D = y * (D - 1) + y by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have hd : D - 1 ∣ y + 1 := by
    apply (Nat.dvd_add_right (dvd_mul_left (D - 1) (2 + x + y))).mp
    rw [← he]
    exact dvd_mul_left _ _
  have hle := Nat.le_of_dvd (Nat.succ_pos y) hd
  have := Nat.mul_le_mul_right (D - 1) (show D ≤ 2 + x + y by omega)
  omega

private theorem evalWord_cases (a b : ℂ) (w : List Bool) :
    evalWord (twoAmplitudeShiftReset D a b) w = 0 ∨
      evalWord (twoAmplitudeShiftReset D a b) w = shift D ^ w.length ∨
      ∃ i j : Fin D, Reachable w.length i j ∧ ∃ c : ℂ, evalWord (twoAmplitudeShiftReset D a b) w =
        c • (shift D ^ i.val * reset D a b * shift D ^ j.val) := by
  induction w with
  | nil => exact Or.inr (Or.inl (by simp))
  | cons t w ih =>
    rw [evalWord_cons, List.length_cons]
    rcases ih with hz | ha | ⟨i, j, ⟨x, y, hlen⟩, c, hc⟩
    · exact Or.inl (by rw [hz, mul_zero])
    · rw [ha]
      cases t with
      | false => exact Or.inr (Or.inl (pow_succ' (shift D) _).symm)
      | true =>
        by_cases hw : w.length < D
        · refine Or.inr (Or.inr ⟨0, ⟨w.length, hw⟩, ⟨0, 0, by simp [Nat.add_comm]⟩, 1, ?_⟩)
          simp [twoAmplitudeShiftReset]
        · exact Or.inl (by rw [shift_pow_zero (not_lt.mp hw), mul_zero])
    · rw [hc, Matrix.mul_smul]
      cases t with
      | false =>
        rw [twoAmplitudeShiftReset, ← mul_assoc, ← mul_assoc, ← pow_succ']
        by_cases hi : i.val + 1 < D
        · refine Or.inr (Or.inr ⟨⟨_, hi⟩, j, ⟨x, y, ?_⟩, c, rfl⟩)
          dsimp only
          omega
        · exact Or.inl (by rw [shift_pow_zero (not_lt.mp hi), zero_mul, zero_mul, smul_zero])
      | true =>
        rw [twoAmplitudeShiftReset, ← mul_assoc, reset_shift_reset, Matrix.smul_mul, smul_smul]
        split_ifs with h₁ h₂
        · refine Or.inr (Or.inr ⟨0, j, ⟨x, y + 1, ?_⟩, c * a, by simp⟩)
          rw [Nat.add_mul, one_mul, Fin.val_zero]
          omega
        · refine Or.inr (Or.inr ⟨0, j, ⟨x + 1, y, ?_⟩, c * b, by simp⟩)
          rw [Nat.add_mul, one_mul, Fin.val_zero]
          omega
        · exact Or.inl (by simp)

private theorem reset_mem_wordSpan_step {n : ℕ}
    (hm : reset D a b ∈ wordSpan (twoAmplitudeShiftReset D a b) n)
    (i : Fin D) (hi : (if i.val + 1 = D then a else if i.val + 2 = D then b else 0) ≠ 0) :
    reset D a b ∈ wordSpan (twoAmplitudeShiftReset D a b) (n + (i.val + 1)) := by
  apply (Submodule.smul_mem_iff _ hi).mp
  rw [← reset_shift_reset, wordSpan_add, wordSpan_add]
  exact Submodule.mul_mem_mul hm (Submodule.mul_mem_mul
    (pow_mem_wordSpan (twoAmplitudeShiftReset D a b) false _) (by
      rw [wordSpan_one]
      exact Submodule.subset_span ⟨true, rfl⟩))

private theorem reset_mem_wordSpan (hD : 2 ≤ D) (ha : a ≠ 0) (hb : b ≠ 0) (x y : ℕ) :
    reset D a b ∈ wordSpan (twoAmplitudeShiftReset D a b) (1 + x * (D - 1) + y * D) := by
  induction y with
  | zero =>
    rw [zero_mul, add_zero]
    induction x with
    | zero =>
      simp only [zero_mul, add_zero, wordSpan_one]
      exact Submodule.subset_span ⟨true, rfl⟩
    | succ x ih =>
      let i : Fin D := ⟨D - 2, by omega⟩
      have hi : i.val + 2 = D := by dsimp [i]; omega
      have h := reset_mem_wordSpan_step ih i
        (by rw [ite_eq_right (by omega), ite_eq_left hi]; exact hb)
      rw [show i.val + 1 = D - 1 by omega] at h
      rwa [Nat.succ_mul, ← add_assoc]
  | succ y ih =>
    let i : Fin D := ⟨D - 1, by omega⟩
    have hi : i.val + 1 = D := by dsimp [i]; omega
    have h := reset_mem_wordSpan_step ih i (by rw [ite_eq_left hi]; exact ha)
    rw [hi] at h
    rwa [Nat.succ_mul, ← add_assoc]

/-- Each reachable pair contributes an individual matrix unit, expressed
in the output basis. Both amplitudes must be nonzero. -/
theorem unit_mem_wordSpan (hD : 2 ≤ D) (ha : a ≠ 0) (hb : b ≠ 0)
    {n : ℕ} {i j : Fin D} (h : Reachable n i j) :
    outputBasis D a b * single i j.rev 1 ∈ wordSpan (twoAmplitudeShiftReset D a b) n := by
  obtain ⟨x, y, rfl⟩ := h
  rw [← shift_reset_shift, show i.val + 1 + j.val + x * (D - 1) + y * D =
    i.val + (1 + x * (D - 1) + y * D) + j.val by omega,
    wordSpan_add, wordSpan_add]
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul
    (pow_mem_wordSpan (twoAmplitudeShiftReset D a b) false _) (reset_mem_wordSpan hD ha hb x y))
    (pow_mem_wordSpan (twoAmplitudeShiftReset D a b) false _)

/-- At length `n ≥ D` the word space is precisely the coordinate space
indexed by the reachable pairs in the output basis. -/
theorem wordSpan_eq_span_reachable (hD : 2 ≤ D) (ha : a ≠ 0) (hb : b ≠ 0)
    {n : ℕ} (hn : D ≤ n) :
    wordSpan (twoAmplitudeShiftReset D a b) n = Submodule.span ℂ (Set.range fun p :
      {p : Fin D × Fin D // Reachable n p.1 p.2} ↦
        outputBasis D a b * single p.val.1 p.val.2.rev 1) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨σ, rfl⟩
    change evalWord (twoAmplitudeShiftReset D a b) (List.ofFn σ) ∈ _
    rcases evalWord_cases (D := D) a b (List.ofFn σ) with h | h | ⟨i, j, hij, c, h⟩
    · rw [h]
      exact Submodule.zero_mem _
    · rw [h, List.length_ofFn, shift_pow_zero hn]
      exact Submodule.zero_mem _
    · rw [h, shift_reset_shift]
      rw [List.length_ofFn] at hij
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(i, j), hij⟩, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    exact unit_mem_wordSpan hD ha hb p.prop

/-- The exact word dimension at each length `n ≥ D` counts reachable pairs. -/
theorem finrank_wordSpan (hD : 2 ≤ D) (ha : a ≠ 0) (hb : b ≠ 0)
    {n : ℕ} (hn : D ≤ n) :
    finrank ℂ (wordSpan (twoAmplitudeShiftReset D a b) n) =
      Nat.card {p : Fin D × Fin D // Reachable n p.1 p.2} := by
  classical
  let J := {p : Fin D × Fin D // Reachable n p.1 p.2}
  let : Fintype J := Fintype.ofFinite _
  let f (p : J) := (p.val.1, p.val.2.rev)
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    have hl := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    exact Prod.ext hl (Fin.rev_involutive.injective hr)
  let L := LinearMap.mulLeft ℂ (outputBasis D a b)
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro X Y hXY
    have h := congrArg ((outputBasis D a b)⁻¹ * ·) hXY
    simpa only [L, LinearMap.mulLeft_apply, ← mul_assoc,
      Matrix.nonsing_inv_mul _ (outputBasis_det_isUnit D ha b), one_mul] using h
  have hi := ((Matrix.stdBasis ℂ (Fin D) (Fin D)).linearIndependent.comp f hf).map' L hL
  have he : L ∘ ((Matrix.stdBasis ℂ (Fin D) (Fin D)) ∘ f) =
      fun p : J ↦ outputBasis D a b * single p.val.1 p.val.2.rev 1 := by
    funext p
    change outputBasis D a b * (Matrix.stdBasis ℂ _ _) (p.val.1, p.val.2.rev) = _
    rw [Matrix.stdBasis_eq_single]
  rw [he] at hi
  rw [wordSpan_eq_span_reachable hD ha hb hn, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card hi

private theorem coordinate_zero (hD : 2 ≤ D) (ha : a ≠ 0) (hb : b ≠ 0)
    {n : ℕ} (hn : D ≤ n) {i j : Fin D} (hij : ¬ Reachable n i j)
    {X : Mat} (hX : X ∈ wordSpan (twoAmplitudeShiftReset D a b) n) :
    ((outputBasis D a b)⁻¹ * X) i j.rev = 0 := by
  rw [wordSpan_eq_span_reachable hD ha hb hn] at hX
  induction hX using Submodule.span_induction with
  | mem x h =>
    obtain ⟨⟨⟨u, v⟩, huv⟩, rfl⟩ := h
    rw [← mul_assoc, Matrix.nonsing_inv_mul _ (outputBasis_det_isUnit D ha b),
      one_mul, Matrix.single_apply]
    apply ite_eq_right
    rintro ⟨rfl, hv⟩
    exact hij (Fin.rev_involutive.injective hv ▸ huv)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, Matrix.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.smul_apply, hx, smul_zero]

private theorem full_span_of_reachable (hD : 2 ≤ D) (ha : a ≠ 0) (hb : b ≠ 0)
    {n : ℕ} (h : ∀ i j : Fin D, Reachable n i j) :
    wordSpan (twoAmplitudeShiftReset D a b) n = ⊤ := by
  let S := wordSpan (twoAmplitudeShiftReset D a b) n
  have htop : S.comap (LinearMap.mulLeft ℂ (outputBasis D a b)) = ⊤ := by
    refine Submodule.eq_top_of_forall_single_mem _ fun i j ↦ ?_
    have hu := unit_mem_wordSpan hD ha hb (h i j.rev)
    rw [Fin.rev_rev] at hu
    exact hu
  refine top_unique fun X _ ↦ ?_
  have hmem : outputBasis D a b * ((outputBasis D a b)⁻¹ * X) ∈ S :=
    (show (outputBasis D a b)⁻¹ * X ∈ S.comap (LinearMap.mulLeft ℂ (outputBasis D a b))
      from htop.symm ▸ Submodule.mem_top)
  rwa [← mul_assoc, Matrix.mul_nonsing_inv _ (outputBasis_det_isUnit D ha b), one_mul] at hmem

/-- In this family, positivity improvement at length `n ≥ D` requires
every single pair to be reachable. The input and missing output directions
are respectively `e_{D-1-j}` and `outputBasis e_i`. -/
theorem reachable_of_isPositivityImproving (hD : 2 ≤ D) (ha : a ≠ 0) (hb : b ≠ 0)
    {n : ℕ} (hn : D ≤ n)
    (h : IsPositivityImproving ((mapLM (twoAmplitudeShiftReset D a b)) ^ n)) (i j : Fin D) :
    Reachable n i j := by
  by_contra hij
  let v : Fin D → ℂ := Pi.single j.rev 1
  have hv : v ≠ 0 := by simp [v]
  have he := (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan _ _).mp h v hv
  rw [← map_wordSpan_eq_vectorSpreadSpan] at he
  have hmem := he.symm ▸ (Submodule.mem_top (R := ℂ)
    (x := outputBasis D a b *ᵥ Pi.single i 1))
  obtain ⟨X, hX, hXv⟩ := hmem
  change X *ᵥ Pi.single j.rev 1 = _ at hXv
  have hY := congrArg (fun w ↦ ((outputBasis D a b)⁻¹ *ᵥ w) i) hXv
  simp only [mulVec_mulVec, Matrix.nonsing_inv_mul _ (outputBasis_det_isUnit D ha b),
    one_mulVec, Pi.single_eq_same] at hY
  rw [mulVec_single_one] at hY
  exact zero_ne_one ((coordinate_zero hD ha hb hn hij hX).symm.trans hY)

end ShiftReset

/-- The exact threshold for full word span of the shift and reset family. -/
theorem twoAmplitudeShiftReset_wordSpan_eq_top_iff (hD : 2 ≤ D) (ha : a ≠ 0) (hb : b ≠ 0)
    (n : ℕ) : wordSpan (twoAmplitudeShiftReset D a b) n = ⊤ ↔ D * (D - 1) + 1 ≤ n := by
  constructor
  · intro ht
    by_contra! hn
    have hpos : 0 < n := by
      by_contra! he
      have hr := sq_le_krausRank_pow_of_wordSpan_eq_top _ ht
      rw [show n = 0 by omega, pow_zero] at hr
      nlinarith
    have ht' : wordSpan (twoAmplitudeShiftReset D a b) (D * (D - 1)) = ⊤ :=
      isNBlkInjective_of_le hpos ht (by omega)
    have hp := (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan _ _).mpr
      (vectorSpreadSpan_eq_top_of_wordSpan_eq_top _ ht')
    have hd := Nat.le_mul_of_pos_right D (by omega : 0 < D - 1)
    exact last_not_reachable hD (Fin.rev 0) (Fin.rev 0)
      (by rw [Fin.val_rev, Fin.val_zero]; omega) (by rw [Fin.val_rev, Fin.val_zero]; omega)
      (reachable_of_isPositivityImproving hD ha hb hd hp _ _)
  · exact fun hn ↦ full_span_of_reachable hD ha hb (reachable_of_ge hD hn)

/-- Both indices attain `D² - D + 1` for every choice of two nonzero
amplitudes on the unit sphere. -/
theorem twoAmplitudeShiftReset_indices (hD : 2 ≤ D) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : star a * a + star b * b = 1) :
    positivityImprovingIndex (mapLM (twoAmplitudeShiftReset D a b)) = D * (D - 1) + 1 ∧
      wielandtIndex (twoAmplitudeShiftReset D a b) = D * (D - 1) + 1 := by
  apply indices_eq_succ_of_wordSpan_eq_top_of_not_isPositivityImproving _
    (twoAmplitudeShiftReset_isTP hD hab)
    ((twoAmplitudeShiftReset_wordSpan_eq_top_iff hD ha hb _).mpr le_rfl)
  intro hp
  have hd := Nat.le_mul_of_pos_right D (by omega : 0 < D - 1)
  exact last_not_reachable hD (Fin.rev 0) (Fin.rev 0)
    (by rw [Fin.val_rev, Fin.val_zero]; omega) (by rw [Fin.val_rev, Fin.val_zero]; omega)
    (reachable_of_isPositivityImproving hD ha hb hd hp _ _)

/-- A quadratic lower bound even for binary Kraus families and an actual
trace-preserving channel. This gives three steps in dimension two and
seven in dimension three. -/
theorem exists_rank_two_indices (hD : 2 ≤ D) :
    ∃ K : Bool → Mat, IsTP K ∧ IsNormal K ∧ krausRank K = 2 ∧
      positivityImprovingIndex (mapLM K) = D ^ 2 - D + 1 ∧
      wielandtIndex K = D ^ 2 - D + 1 := by
  have ha : (3 / 5 : ℂ) ≠ 0 := by norm_num
  have hb : (4 / 5 : ℂ) ≠ 0 := by norm_num
  have hab : star (3 / 5 : ℂ) * (3 / 5) + star (4 / 5 : ℂ) * (4 / 5) = 1 := by norm_num
  let K := twoAmplitudeShiftReset D (3 / 5) (4 / 5)
  have hN : IsNormal K :=
    ⟨_, Nat.succ_pos _, (twoAmplitudeShiftReset_wordSpan_eq_top_iff hD ha hb _).mpr le_rfl⟩
  refine ⟨K, twoAmplitudeShiftReset_isTP hD hab, hN, le_antisymm ?_ (hN.two_le_krausRank hD), ?_⟩
  · rw [krausRank, wordSpan_one]
    exact (finrank_range_le_card K).trans (by simp)
  · rw [show D ^ 2 - D = D * (D - 1) by rw [sq, Nat.mul_sub, mul_one]]
    exact twoAmplitudeShiftReset_indices hD ha hb hab

end Kraus

end
