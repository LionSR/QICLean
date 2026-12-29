/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Kraus
public import QICLean.Spectral.Jordan.BlockPower
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# A shift and a coherent reset

On `d + 1` levels one Kraus operator lowers the level, the other takes level zero
to the difference of the two highest levels, normalized to length one. This is
a trace-preserving version of the two return lengths in Yi Yu, *A Better Lower Bound
for the Quantum Wielandt Inequality*, Theorem 1.2 and §3 (2026),
DOI 10.5281/zenodo.24562446.

Every word of length `d * (d + 1)` applied to the highest level always has zero sum
of coordinates. Just one more step spans the full matrix algebra.
-/

@[expose] public section

noncomputable section

namespace Kraus

open Matrix
open scoped Matrix ComplexConjugate

private abbrev down (d : ℕ) := nilpotentShift (d + 1)

private def reset (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  (1 - down d) * single (Fin.last d) 0 1

private def coeff : ℂ := (↑(Real.sqrt 2) : ℂ)⁻¹

/-- Lower each positive level by one. At level zero, reset to the normalized
difference of the two highest levels. The system dimension is `d + 1`, with `d ≥ 1`. -/
def shiftReset (d : ℕ) : Bool → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
  | false => nilpotentShift (d + 1)
  | true => (↑(Real.sqrt 2) : ℂ)⁻¹ •
      ((1 - nilpotentShift (d + 1)) * single (Fin.last d) 0 1)

variable {d : ℕ}

private theorem shiftReset_true (d : ℕ) : shiftReset d true = coeff • reset d := rfl

private theorem shiftReset_false (d : ℕ) : shiftReset d false = down d := rfl

private theorem down_gram (d : ℕ) :
    (down d)ᴴ * down d = 1 - single 0 0 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, down, nilpotentShift_apply,
    star_ite, star_one, star_zero, ite_mul, one_mul, zero_mul, ← ite_and,
    Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · simp [hi]
    · have hiv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      rw [Finset.sum_eq_single_of_mem ⟨i.val - 1, by omega⟩ (Finset.mem_univ _)
        (fun a _ ha ↦ ite_eq_right fun h ↦ ha (Fin.ext (show a.val = i.val - 1 by omega)))]
      simp [Ne.symm hi, Nat.sub_add_cancel (show 1 ≤ i.val by omega)]
  · rw [Finset.sum_eq_zero (fun a _ ↦ ite_eq_right (by omega))]
    simp [hij, show ¬(0 = i ∧ 0 = j) by omega]

private theorem reset_gram (hd : 0 < d) :
    (reset d)ᴴ * reset d = single 0 0 2 := by
  let j := Fin.last d
  have hne : (0 : Fin (d + 1)) ≠ j := fun he ↦ (Nat.ne_of_gt hd) (congrArg Fin.val he.symm)
  have hdiag : ((1 - down d)ᴴ * (1 - down d) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) j j = 2 := by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, one_mul, mul_sub, mul_one, down_gram]
    simp [down, nilpotentShift_apply, hne]
    norm_num
  rw [reset, conjTranspose_mul, conjTranspose_single, ← mul_assoc, mul_assoc _ (_ - _)ᴴ,
    single_mul_mul_single, hdiag, star_one, one_mul, mul_one]

private theorem coeff_ne : coeff ≠ 0 := by unfold coeff; positivity

private theorem coeff_sq : star coeff * coeff * 2 = 1 := by
  have hs : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [coeff, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← sq, inv_pow, hs]
  norm_num

/-- The shift and coherent reset give a trace-preserving channel. -/
theorem shiftReset_isTP (hd : 0 < d) : IsTP (shiftReset d) := by
  rw [IsTP, Fintype.sum_bool, shiftReset_true, shiftReset_false, conjTranspose_smul,
    Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, reset_gram hd, down_gram, smul_single, smul_eq_mul,
    coeff_sq, add_sub_cancel]

private theorem down_reset_down (d i j : ℕ) :
    down d ^ i * reset d * down d ^ j =
      ((down d ^ i) * (1 - down d)) * (single (Fin.last d) 0 1 * down d ^ j) := by
  rw [reset, mul_assoc, mul_assoc, mul_assoc]

private theorem reset_return (d i : ℕ) :
    reset d * down d ^ i * reset d =
      ((if d = i then (1 : ℂ) else 0) - (if d = i + 1 then 1 else 0)) • reset d := by
  let E : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := single (Fin.last d) 0 1
  have he : E * (down d ^ i * (1 - down d)) * E =
      ((if d = i then (1 : ℂ) else 0) - (if d = i + 1 then 1 else 0)) • E := by
    unfold E
    rw [single_mul_mul_single, Matrix.mul_sub, Matrix.mul_one, ← pow_succ, Matrix.sub_apply,
      nilpotentShift_pow_apply, nilpotentShift_pow_apply, smul_single]
    simp
  change (1 - down d) * E * down d ^ i * ((1 - down d) * E) =
    _ • ((1 - down d) * E)
  rw [← Matrix.mul_smul, ← he]
  simp only [mul_assoc]

private theorem reset_mem (d : ℕ) : reset d ∈ wordSpan (shiftReset d) 1 := by
  have hm := pow_mem_wordSpan (shiftReset d) true 1
  rw [pow_one, shiftReset_true] at hm
  simpa only [inv_smul_smul₀ coeff_ne] using (wordSpan (shiftReset d) 1).smul_mem coeff⁻¹ hm

private theorem reset_rank (d : ℕ) : (reset d).rank = 1 := by
  let u : Fin (d + 1) → ℂ := fun i ↦ (1 - down d) i (Fin.last d)
  have hu : u ≠ 0 := by
    intro h
    have he := congrFun h (Fin.last d)
    simp [u, Matrix.sub_apply, down, nilpotentShift_apply] at he
  have he : (reset d).mulVecLin = (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) ↦ ℂ)
      0).smulRight u := by
    apply LinearMap.ext
    intro x
    funext i
    change (reset d *ᵥ x) i = x 0 * u i
    rw [mulVec, dotProduct, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · rw [reset, mul_single_apply_same, mul_one, mul_comm]
    · intro j _ hj
      rw [reset, mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]
  rw [← Matrix.finrank_range_mulVecLin, he, LinearMap.range_smulRight_apply _ u,
    finrank_span_singleton hu]
  intro h
  have hh := LinearMap.congr_fun h (fun _ ↦ 1)
  exact one_ne_zero hh

/-- The one-letter span contains a rank-one operator, given by the unnormalized reset. -/
theorem shiftReset_has_rank_one (d : ℕ) :
    ∃ B ∈ Submodule.span ℂ (Set.range (shiftReset d)), B.rank = 1 := by
  rw [← wordSpan_one]
  exact ⟨reset d, reset_mem d, reset_rank d⟩

private theorem pad_reset (hd : 0 < d) {t : ℕ}
    (ht : t ∈ AddSubmonoid.closure {d, d + 1}) :
    ∀ m, reset d ∈ wordSpan (shiftReset d) m → reset d ∈ wordSpan (shiftReset d) (m + t) := by
  have hstep (m i : ℕ) (hm : reset d ∈ wordSpan (shiftReset d) m) (hi : d = i ∨ d = i + 1) :
      reset d ∈ wordSpan (shiftReset d) (m + (i + 1)) := by
    have hx := Submodule.mul_mem_mul (Submodule.mul_mem_mul hm
      (pow_mem_wordSpan (shiftReset d) false i)) (reset_mem d)
    rw [shiftReset_false, reset_return, ← wordSpan_add, ← wordSpan_add, add_assoc] at hx
    rcases hi with h | h
    · simpa only [ite_eq_left h, ite_eq_right (show d ≠ i + 1 by omega),
        sub_zero, one_smul] using hx
    · simpa only [ite_eq_right (show d ≠ i by omega), ite_eq_left h, zero_sub, neg_smul,
        one_smul, Submodule.neg_mem_iff] using hx
  induction ht using AddSubmonoid.closure_induction with
  | mem t h =>
    intro m hm
    rcases (show t = d ∨ t = d + 1 by simpa using h) with ht | ht
    · rw [ht]
      simpa only [Nat.sub_add_cancel hd] using hstep m (d - 1) hm (Or.inr (by omega))
    · rw [ht]
      exact hstep m d hm (Or.inl rfl)
  | zero => exact fun _ h ↦ h
  | add x y _ _ ih ix =>
    intro m hm
    rw [← add_assoc]
    exact ix _ (ih _ hm)

private theorem reset_sandwich (i j : Fin (d + 1)) :
    down d ^ (d - i.val) * reset d * down d ^ j.val = (1 - down d) * single i j 1 := by
  have hcomm : down d ^ (d - i.val) * (1 - down d) =
      (1 - down d) * down d ^ (d - i.val) := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← pow_succ, ← pow_succ']
  rw [down_reset_down, hcomm, mul_assoc]
  congr 1
  rw [← mul_assoc]
  have he : down d ^ (d - i.val) * single (Fin.last d) 0 1 = single i 0 1 := by
    ext a b
    by_cases hb : b = 0
    · subst b
      rw [mul_single_apply_same, nilpotentShift_pow_apply, single_apply]
      simp only [Fin.val_last, mul_one, and_true]
      split_ifs <;> first | rfl | omega
    · rw [mul_single_apply_of_ne _ _ _ _ _ hb, single_apply, ite_eq_right (by omega)]
  rw [he]
  ext a b
  by_cases ha : a = i
  · subst a
    rw [single_mul_apply_same, nilpotentShift_pow_apply, single_apply]
    simp [Fin.ext_iff, eq_comm]
  · rw [single_mul_apply_of_ne _ _ _ _ _ ha, single_apply, ite_eq_right (by omega)]

/-- The return times generated by the two loops contain every length at least
`d * (d - 1)`. -/
theorem shiftReset_mem_return_times (hd : 0 < d) {t : ℕ} (ht : d * (d + 1) ≤ t + 2 * d) :
    t ∈ AddSubmonoid.closure {d, d + 1} := by
  by_cases hh : d = 1
  · subst d
    have hm : 1 ∈ AddSubmonoid.closure ({1, 1 + 1} : Set ℕ) :=
      AddSubmonoid.subset_closure (by simp)
    simpa using (AddSubmonoid.closure ({1, 1 + 1} : Set ℕ)).nsmul_mem hm t
  have hf := frobeniusNumber_pair (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d))
    (by omega : 1 < d) (by omega : 1 < d + 1)
  have hl := Nat.mul_le_mul_right (d + 1) (show 2 ≤ d by omega)
  exact (frobeniusNumber_iff.mp hf).2 t (by omega)

/-- At length `d * (d + 1) + 1` the channel has full Kraus rank. -/
theorem shiftReset_wordSpan_eq_top (hd : 0 < d) :
    wordSpan (shiftReset d) (d * (d + 1) + 1) = ⊤ := by
  let W := wordSpan (shiftReset d) (d * (d + 1) + 1)
  have hw (i j : Fin (d + 1)) : (1 - down d) * single i j 1 ∈ W := by
    let t := d * (d + 1) - (d - i.val + j.val)
    have hle := Nat.mul_le_mul_left d (show 2 ≤ d + 1 by omega)
    have hs : t ∈ AddSubmonoid.closure {d, d + 1} :=
      shiftReset_mem_return_times hd (by unfold t; omega)
    have h := Submodule.mul_mem_mul (Submodule.mul_mem_mul
      (pow_mem_wordSpan (shiftReset d) false (d - i.val)) (pad_reset hd hs _ (reset_mem d)))
      (pow_mem_wordSpan (shiftReset d) false j.val)
    rw [shiftReset_false, reset_sandwich, ← wordSpan_add, ← wordSpan_add,
      show d - i.val + (1 + t) + j.val = d * (d + 1) + 1 by unfold t; omega] at h
    exact h
  have hm (X : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) : (1 - down d) * X ∈ W := by
    rw [matrix_eq_sum_single X, Finset.mul_sum]
    refine W.sum_mem fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine W.sum_mem fun j _ ↦ ?_
    simpa only [← Matrix.mul_smul, smul_single, smul_eq_mul, mul_one] using
      W.smul_mem (X i j) (hw i j)
  have hn : IsNilpotent (down d) := ⟨d + 1, nilpotentShift_pow_D_eq_zero _⟩
  obtain ⟨Y, hY⟩ := hn.isUnit_one_sub.exists_right_inv
  apply top_unique
  intro X _
  have h := hm (Y * X)
  rwa [← mul_assoc, hY, one_mul] at h

/-- Normality of the shift and coherent reset. -/
theorem shiftReset_isNormal (hd : 0 < d) : IsNormal (shiftReset d) :=
  ⟨_, Nat.succ_pos _, shiftReset_wordSpan_eq_top hd⟩

private theorem reduce_word (d : ℕ) (w : List Bool) :
    evalWord (shiftReset d) w = down d ^ w.length ∨ evalWord (shiftReset d) w = 0 ∨
      ∃ (i j t : ℕ) (c : ℂ), t ∈ AddSubmonoid.closure {d, d + 1} ∧
        i + 1 + j + t = w.length ∧
        evalWord (shiftReset d) w = c • (down d ^ i * reset d * down d ^ j) := by
  induction w with
  | nil => exact Or.inl (by simp)
  | cons a w ih =>
    rw [List.length_cons, evalWord_cons]
    rcases ih with h | h | ⟨i, j, t, c, ht, he, h⟩
    · rw [h]
      cases a with
      | false => exact Or.inl (by rw [shiftReset_false, pow_succ'])
      | true =>
        exact Or.inr (Or.inr ⟨0, w.length, 0, coeff, zero_mem _, by omega, by
          rw [shiftReset_true, Matrix.smul_mul, pow_zero, one_mul]⟩)
    · exact Or.inr (Or.inl (by rw [h, mul_zero]))
    · rw [h]
      cases a with
      | false =>
        refine Or.inr (Or.inr ⟨i + 1, j, t, c, ht, by omega, ?_⟩)
        rw [shiftReset_false, Matrix.mul_smul, pow_succ']
        simp only [mul_assoc]
      | true =>
        rw [shiftReset_true, Matrix.smul_mul, Matrix.mul_smul,
          ← mul_assoc, ← mul_assoc, reset_return, Matrix.smul_mul]
        by_cases hi : d = i ∨ d = i + 1
        · have hmem : i + 1 ∈ AddSubmonoid.closure {d, d + 1} := by
            apply AddSubmonoid.subset_closure
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            omega
          refine Or.inr (Or.inr ⟨0, j, t + (i + 1),
            coeff * c * ((if d = i then 1 else 0) - if d = i + 1 then 1 else 0),
            add_mem ht hmem, by omega, ?_⟩)
          rw [pow_zero, one_mul, smul_smul, smul_smul]
        · push Not at hi
          exact Or.inr (Or.inl (by simp [hi.1, hi.2]))

/-- The preceding length is missing from the return times. The additive form
also covers `d = 1`, where there is no nonnegative gap. -/
theorem shiftReset_return_times_gap (hd : 0 < d) {t : ℕ}
    (ht : t ∈ AddSubmonoid.closure {d, d + 1}) :
    d + 1 + d + t ≠ d * (d + 1) := by
  intro he
  by_cases h : d = 1
  · subst d
    omega
  have hf := frobeniusNumber_pair (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d))
    (by omega : 1 < d) (by omega : 1 < d + 1)
  apply (frobeniusNumber_iff.mp hf).1
  rwa [show d * (d + 1) - d - (d + 1) = t by omega]

private theorem missing_entry (hd : 0 < d)
    {L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hL : L * (1 - down d) = 1)
    (w : List Bool) (hw : w.length = d * (d + 1)) :
    (L * evalWord (shiftReset d) w) 0 (Fin.last d) = 0 := by
  rcases reduce_word d w with h | h | ⟨i, j, t, c, ht, he, h⟩
  · have hle := Nat.le_mul_of_pos_left (d + 1) hd
    rw [h, hw, nilpotentShift_pow_eq_zero_of_ge_D _ hle, mul_zero, Matrix.zero_apply]
  · rw [h, mul_zero, Matrix.zero_apply]
  · rw [h]
    by_cases hi : d + 1 ≤ i
    · rw [nilpotentShift_pow_eq_zero_of_ge_D _ hi, zero_mul, zero_mul, smul_zero, mul_zero,
        Matrix.zero_apply]
    by_cases hj : d + 1 ≤ j
    · rw [nilpotentShift_pow_eq_zero_of_ge_D _ hj, mul_zero, smul_zero, mul_zero, Matrix.zero_apply]
    let a : Fin (d + 1) := ⟨d - i, by omega⟩
    let b : Fin (d + 1) := ⟨j, by omega⟩
    have hs := reset_sandwich a b
    rw [show d - a.val = i by exact Nat.sub_sub_self (by omega), show b.val = j from rfl] at hs
    have hne : ¬ (a = 0 ∧ b = Fin.last d) := by
      rintro ⟨ha, hb⟩
      have ha' : d - i = 0 := congrArg Fin.val ha
      have hb' : j = d := congrArg Fin.val hb
      exact shiftReset_return_times_gap hd ht (by omega)
    rw [hs, Matrix.mul_smul, ← mul_assoc, hL, one_mul, Matrix.smul_apply, single_apply,
      ite_eq_right hne, smul_zero]

/-- After `d * (d + 1)` steps the highest basis state has not yet spread to
the full space. This is a rank-one witness against strict positivity. -/
theorem shiftReset_vectorSpreadSpan_ne_top (hd : 0 < d) :
    vectorSpreadSpan (shiftReset d) (Pi.single (Fin.last d) 1) (d * (d + 1)) ≠ ⊤ := by
  have hn : IsNilpotent (down d) := ⟨d + 1, nilpotentShift_pow_D_eq_zero _⟩
  obtain ⟨L, hL⟩ := hn.isUnit_one_sub.exists_left_inv
  let f : (Fin (d + 1) → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj 0).comp L.mulVecLin
  have hle : vectorSpreadSpan (shiftReset d) (Pi.single (Fin.last d) 1) (d * (d + 1)) ≤
      LinearMap.ker f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, rfl⟩
    change (L *ᵥ (evalWord (shiftReset d) (List.ofFn σ) *ᵥ Pi.single (Fin.last d) 1)) 0 = 0
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    exact missing_entry hd hL (List.ofFn σ) List.length_ofFn
  intro he
  rw [he] at hle
  have h := hle (Submodule.mem_top (x := (1 - down d) *ᵥ (fun _ ↦ 1)))
  change (L *ᵥ ((1 - down d) *ᵥ (fun _ ↦ 1))) 0 = 0 at h
  rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec] at h
  exact one_ne_zero h

/-- Exact injectivity length of the trace-preserving shift and reset. -/
theorem shiftReset_wielandtIndex (hd : 0 < d) :
    wielandtIndex (shiftReset d) = d * (d + 1) + 1 := by
  refine le_antisymm (wielandtIndex_le_of_wordSpan_eq_top_of_isTP _ (shiftReset_isTP hd)
    (shiftReset_wordSpan_eq_top hd)) (Nat.succ_le_of_lt ?_)
  by_contra! h
  have hh := hasFullWordSpanFrom_wielandtIndex _ (shiftReset_isNormal hd) _ h
  apply shiftReset_vectorSpreadSpan_ne_top hd
  exact vectorSpreadSpan_eq_top_of_wordSpan_eq_top _ hh _ (by simp)

end Kraus
