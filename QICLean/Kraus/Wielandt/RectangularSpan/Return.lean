/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.RectangularSpan.Universality
public import QICLean.Kraus.Wielandt.QuantumWielandt
import QICLean.Kraus.Wielandt.RectangularSpan.Growth
import QICLean.Kraus.Wielandt.RectangularSpan.UniversalityAux.Basic
import QICLean.Kraus.Wielandt.SpanGrowth.VectorToMatrixSpan
import QICLean.Algebra.Matrix.MatrixMulRange
import QICLean.Algebra.Matrix.MatrixSingleSpan
import QICLean.Algebra.Matrix.RankOneFactorization

/-!
# Return times and quantum Wielandt bounds

If `P R = P` with `R` in the length-`p` span, then `P Sⁿ ⊆ P Sⁿ⁺ᵖ`.
Any equality persists on appending arbitrary words. Hence the progression
reaches the full right ideal within `D rank(P) - 1` returns. Any nonzero
right ideal in an exact word space suffices to finish in another `D - 1`
steps by cumulative vector spreading.

In particular, a rank-one generator with a nonzero return `P X P` for
`X ∈ Sᵐ` gives the bound `D + (m+1)(D-1)`.
-/

@[expose] public section

open Matrix Module
open scoped Matrix

namespace Kraus

variable {ι : Type*} {D : ℕ}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
variable {K : ι → Matrix (Fin D) (Fin D) ℂ} {P : Matrix (Fin D) (Fin D) ℂ}

private theorem rectSpan_le_add_of_le {n m : ℕ} (h : rectSpan P K n ≤ rectSpan P K m) (k : ℕ) :
    rectSpan P K (n + k) ≤ rectSpan P K (m + k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, rectSpan_succ_eq_iSup_mulRight,
      rectSpan_succ_eq_iSup_mulRight]
    exact iSup_mono fun _ ↦ Submodule.map_mono ih

/-- If a later rectangular span is contained in an earlier one, the
earlier span is full. Exact word dimensions need not be monotone. -/
theorem IsNormal.rectSpan_eq_range_of_le_self (hK : IsNormal K) {n p : ℕ} (hp : 0 < p)
    (h : rectSpan P K (n + p) ≤ rectSpan P K n) :
    rectSpan P K n = LinearMap.range (LinearMap.mulLeft ℂ P) := by
  have hrep (u : ℕ) : rectSpan P K (n + u * p) ≤ rectSpan P K n := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.succ_mul, Nat.add_comm (u * p), ← Nat.add_assoc]
      exact (rectSpan_le_add_of_le h _).trans ih
  obtain ⟨N, hN, hfull⟩ := hK
  have htop := rectSpan_eq_range_of_wordSpan_eq_top P K (isNBlkInjective_of_le hN hfull
    ((Nat.le_mul_of_pos_right N hp).trans (Nat.le_add_left _ n)))
  exact le_antisymm (rectSpan_le_range _ _ _) (htop.ge.trans (hrep N))

/-- Fullness of one rectangular span persists at every later length. -/
theorem IsNormal.rectSpan_eq_range_of_le (hK : IsNormal K) {m n : ℕ}
    (h : rectSpan P K m = LinearMap.range (LinearMap.mulLeft ℂ P)) (hle : m ≤ n) :
    rectSpan P K n = LinearMap.range (LinearMap.mulLeft ℂ P) := by
  obtain ⟨N, hN, hfull⟩ := hK
  have htop := rectSpan_eq_range_of_wordSpan_eq_top P K hfull
  have h' := rectSpan_le_add_of_le (htop.le.trans h.ge) (n - m)
  rw [Nat.add_sub_of_le hle] at h'
  rw [rectSpan_eq_range_of_wordSpan_eq_top _ _
    (isNBlkInjective_of_le hN hfull (Nat.le_add_right _ _))] at h'
  exact le_antisymm (rectSpan_le_range _ _ _) h'

/-- A return after `p` steps bounds the length required to generate all
right multiples, with a linear dependence on the rank of `P`. -/
theorem IsNormal.rectSpan_eq_range_of_return (hK : IsNormal K)
    {R : Mat} {p n : ℕ} (hp : 0 < p) (hR : R ∈ wordSpan K p)
    (hP : P ≠ 0) (hret : P * R = P) (hn : (D * P.rank - 1) * p ≤ n) :
    rectSpan P K n = LinearMap.range (LinearMap.mulLeft ℂ P) := by
  let H (k : ℕ) := rectSpan P K (k * p)
  let a (k : ℕ) := finrank ℂ (H k)
  let C := D * P.rank
  have hinc (k : ℕ) : H k ≤ H (k + 1) := by
    rintro _ ⟨X, hX, rfl⟩
    change P * X ∈ rectSpan P K ((k + 1) * p)
    rw [Nat.succ_mul, Nat.add_comm, rectSpan, wordSpan_add]
    refine ⟨R * X, Submodule.mul_mem_mul hR hX, ?_⟩
    rw [LinearMap.mulLeft_apply, ← Matrix.mul_assoc, hret]
  have he (k : ℕ) (h : H k = H (k + 1)) : a k = C := by
    have h' : rectSpan P K (k * p) = rectSpan P K (k * p + p) := by
      simpa only [H, Nat.succ_mul] using h
    rw [show a k = finrank ℂ (rectSpan P K (k * p)) from rfl,
      hK.rectSpan_eq_range_of_le_self hp h'.ge, Matrix.finrank_range_mulLeft]
  have hbound (k : ℕ) : a k ≤ C := by
    rw [show C = D * P.rank from rfl, ← Matrix.finrank_range_mulLeft]
    exact Submodule.finrank_mono (rectSpan_le_range P K _)
  have hstrict (k : ℕ) (h : a k < C) : a k < a (k + 1) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hinc k) fun t ↦ h.ne (he k t))
  have hsat := strict_growth_reaches_ceiling (fun k ↦ Submodule.finrank_mono (hinc k))
    hbound hstrict
  have h0 : 1 ≤ a 0 := by
    apply Submodule.one_le_finrank_iff.mpr
    have hmem : P ∈ H 0 := by
      refine ⟨1, ?_, by simp⟩
      simp [wordSpan_zero]
    intro h
    rw [h] at hmem
    exact hP hmem
  apply hK.rectSpan_eq_range_of_le (m := (C - a 0) * p)
  · apply rectSpan_eq_range_of_finrank_eq_range
    rw [Matrix.finrank_range_mulLeft]
    exact hsat
  · exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h0 _)).trans hn

/-- With a normal family every nonzero vector spreads cumulatively in
at most `D-1` steps, without an eigenvector assumption. -/
theorem IsNormal.cumulativeVectorSpan_eq_top [NeZero D] (hK : IsNormal K)
    {φ : Fin D → ℂ} (hφ : φ ≠ 0) : cumulativeVectorSpan K φ (D - 1) = ⊤ := by
  obtain ⟨N, _, hN⟩ := hK
  have hcum : cumulativeSpan K N = ⊤ :=
    top_unique ((show wordSpan K N = ⊤ from hN).ge.trans (wordSpan_le_cumulativeSpan K le_rfl))
  exact eigenvector_spreading_of_cumulativeSpan_eq_top K φ hφ hcum

/-- A full row of rank-one maps available at every length from `m`
onwards suffices for a full span after `D-1` more letters. -/
theorem IsNormal.wordSpan_eq_top_of_rank_one_tail [NeZero D] (hK : IsNormal K)
    {φ : Fin D → ℂ} (hφ : φ ≠ 0) {m : ℕ}
    (hrow : ∀ n ≥ m, ∀ ψ, vecMulVec φ ψ ∈ wordSpan K n) :
    wordSpan K (m + (D - 1)) = ⊤ := by
  have hvec := hK.cumulativeVectorSpan_eq_top hφ
  apply Submodule.eq_top_of_forall_single_mem
  intro i j
  rw [Matrix.single_eq_single_vecMulVec_single]
  suffices ∀ v ∈ cumulativeVectorSpan K φ (D - 1),
      vecMulVec v (Pi.single j 1) ∈ wordSpan K (m + (D - 1)) by
    exact this _ (hvec.symm ▸ Submodule.mem_top)
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w, hw, rfl⟩ := h
    rw [← Matrix.mul_vecMulVec, show m + (D - 1) = w.length + (m + (D - 1 - w.length)) by omega,
      wordSpan_add]
    exact Submodule.mul_mem_mul (evalWord_mem_wordSpan K w) (hrow _ (Nat.le_add_right _ _) _)
  | zero => simp
  | add x y _ _ hx hy => rw [add_vecMulVec]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_vecMulVec]; exact Submodule.smul_mem _ _ hx

private theorem exists_mulVec_ne (hne : P ≠ 0) : ∃ v, P *ᵥ v ≠ 0 := by
  by_contra! h
  apply hne
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply]
    using congrFun (h (Pi.single j 1)) i

/-- An exact right return of a nonzero matrix `P ∈ Sᵏ` yields a bound
depending on both its rank and the length of the return. -/
theorem IsNormal.wordSpan_eq_top_of_return [NeZero D] (hK : IsNormal K)
    {R : Mat} {k p : ℕ} (hP : P ∈ wordSpan K k) (hne : P ≠ 0)
    (hp : 0 < p) (hR : R ∈ wordSpan K p) (hret : P * R = P) :
    wordSpan K (k + (D * P.rank - 1) * p + (D - 1)) = ⊤ := by
  obtain ⟨v, hv⟩ := exists_mulVec_ne hne
  apply hK.wordSpan_eq_top_of_rank_one_tail hv
  intro n hn ψ
  have hm := hK.rectSpan_eq_range_of_return hp hR hne hret
    (show (D * P.rank - 1) * p ≤ n - k by omega)
  have hvec : vecMulVec (P *ᵥ v) ψ ∈ rectSpan P K (n - k) := by
    rw [hm]
    exact ⟨vecMulVec v ψ, Matrix.mul_vecMulVec P v ψ⟩
  have ht := rectSpan_le_wordSpan K P hP hvec
  rwa [Nat.add_sub_of_le (by omega)] at ht

/-- A rank-one sandwich is always a scalar multiple of the same matrix. -/
theorem rank_one_sandwich (hr : P.rank = 1) (X : Mat) :
    ∃ c : ℂ, P * X * P = c • P := by
  obtain ⟨u, v, _, _, hfac⟩ := P.exists_eq_vecMulVec_of_rank_eq_one hr
  exact ⟨(v ᵥ* X) ⬝ᵥ u, by rw [hfac, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul]⟩


/-- For a rank-one element `P` in the one-letter span it suffices to
return to its range in `p = m+1` steps. This includes nilpotent `P`. -/
theorem wielandtIndex_le_of_rank_one_return [NeZero D] (hK : IsNormal K)
    (hP : P ∈ wordSpan K 1) (hr : P.rank = 1)
    {m : ℕ} {X : Mat} (hX : X ∈ wordSpan K m) (hret : P * X * P ≠ 0) :
    wielandtIndex K ≤ D + (D - 1) * (m + 1) := by
  obtain ⟨c, he⟩ := rank_one_sandwich hr X
  have hc : c ≠ 0 := by
    rintro h
    exact hret (by rw [he, h, zero_smul])
  have hne : P ≠ 0 := by rintro rfl; simp at hr
  have hR : c⁻¹ • (X * P) ∈ wordSpan K (m + 1) := by
    rw [wordSpan_add]
    exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul hX hP)
  have hr' : P * (c⁻¹ • (X * P)) = P := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, he, inv_smul_smul₀ hc]
  have h := hK.wordSpan_eq_top_of_return hP hne (Nat.succ_pos _) hR hr'
  rw [hr, mul_one, Nat.succ_eq_add_one] at h
  have hD := NeZero.pos D
  exact wielandtIndex_minimal K fun n hn ↦ isNBlkInjective_of_le (by omega) h (by omega)

/-- Normality connects any two nonzero matrices with a word of length
at most `D-1`. This is cumulative vector spreading applied to a nonzero
column, paired with the kernel of the left matrix. -/
theorem IsNormal.exists_nonzero_sandwich [NeZero D] (hK : IsNormal K)
    {Q : Mat} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ n < D, ∃ X ∈ wordSpan K n, P * X * Q ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_mulVec_ne hQ
  have hvec := hK.cumulativeVectorSpan_eq_top hv
  by_contra! h
  have hle : cumulativeVectorSpan K (Q *ᵥ v) (D - 1) ≤ LinearMap.ker P.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    have hD := NeZero.pos D
    change P *ᵥ (evalWord K w *ᵥ (Q *ᵥ v)) = 0
    rw [mulVec_mulVec, mulVec_mulVec, h w.length (by omega) _
      (evalWord_mem_wordSpan K w), Matrix.zero_mulVec]
  rw [hvec, top_le_iff, LinearMap.ker_eq_top] at hle
  exact hP (Matrix.mulVecLin_injective (by simpa using hle))

end Kraus
