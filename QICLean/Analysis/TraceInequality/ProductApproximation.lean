/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.GramPacking
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quantitative dimension gap for product decompositions

Compress a sum of product matrices to a subspace on which all the
left factors are in a prescribed ratio. The subspace dimension and
the right trace-norm deficit multiply. Applying the packing bound
to all ratios shows that the full map has positive distance from
every isometry, uniformly under scaling of the external dimensions.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Matrix.ProductIsometry

variable {X L Y R I K : Type}

section Distance

variable [Fintype L] [Fintype X]

theorem distance (T U : Matrix L X ℂ) :
    frobeniusNormSq (T - U) = frobeniusNormSq T + frobeniusNormSq U -
      2 * (Tᴴ * U).trace.re := by
  have h : (Uᴴ * T).trace.re = (Tᴴ * U).trace.re := by
    rw [← conjTranspose_conjTranspose T, ← conjTranspose_mul, trace_conjTranspose,
      Complex.star_def, Complex.conj_re, conjTranspose_conjTranspose]
  simp only [frobenius_gram, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, Complex.sub_re, h]
  ring

open scoped Matrix.Norms.Frobenius in
theorem trace_sq [DecidableEq X] (T : Matrix L X ℂ) :
    traceNorm T ^ 2 ≤ Fintype.card X * frobeniusNormSq T := by
  have h := pow_le_pow_left₀ (traceNorm_nonneg T)
    (traceNorm_le_sqrt_dim_mul_frobenius_norm T) 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  exact h

theorem compress [Fintype K] [DecidableEq K] (T : Matrix L X ℂ)
    {W : Matrix X K ℂ} (hw : Wᴴ * W = 1) :
    frobeniusNormSq (T * W) ≤ frobeniusNormSq T := by
  classical
  have hc := IsIsometry.l2_opNorm_le_one (show W.IsIsometry from hw)
  have h := re_trace_gram_mul_le
    (U := Wᴴ) (by rw [l2_opNorm_conjTranspose]; exact hc) Tᴴ
  rw [frobeniusNormSq_eq_re_trace_mul_conjTranspose,
    frobeniusNormSq_eq_re_trace_mul_conjTranspose]
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h

private theorem complete_square {x y u v c k n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk₀ : 0 ≤ k) (hu' : u ^ 2 ≤ k * x) (hc : c ≤ u * v) :
    k * (n * y - v ^ 2) ≤ (x * y + k * n - 2 * c) * y := by
  have h₁ := mul_le_mul_of_nonneg_right hu' (sq_nonneg y)
  have h₂ := mul_le_mul_of_nonneg_right hc hy
  rcases eq_or_ne k 0 with hk | hk
  · subst k
    have hu₀ : u = 0 := by nlinarith
    rw [hu₀, zero_mul] at hc
    simp only [zero_mul, add_zero]
    exact mul_nonneg (sub_nonneg.mpr ((by linarith : 2 * c ≤ 0).trans
      (mul_nonneg hx hy))) hy
  have hk' : 0 < k := lt_of_le_of_ne hk₀ (Ne.symm hk)
  apply le_of_mul_le_mul_left _ hk'
  nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ hk'.le, sq_nonneg (u * y - k * v)]

variable [Fintype R] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Restricting to a single product map forces this much squared
distance from any isometry, including for rectangular products. -/
theorem restricted (A : Matrix L X ℂ) (B : Matrix R Y ℂ)
    {U : Matrix (L × R) (X × Y) ℂ} (hu : Uᴴ * U = 1) :
    Fintype.card X * (Fintype.card Y * frobeniusNormSq B - traceNorm B ^ 2) ≤
      frobeniusNormSq (A ⊗ₖ B - U) * frobeniusNormSq B := by
  have hm : frobeniusNormSq (A ⊗ₖ B) = frobeniusNormSq A * frobeniusNormSq B := by
    rw [frobenius_gram, conjTranspose_kronecker, ← mul_kronecker_mul,
      trace_kronecker, gram_trace, gram_trace, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hm' : frobeniusNormSq U = (Fintype.card X : ℝ) * Fintype.card Y := by
    rw [frobenius_gram, hu, trace_one, Complex.natCast_re, Fintype.card_prod, Nat.cast_mul]
  have ht : ((A ⊗ₖ B)ᴴ * U).trace.re ≤ traceNorm A * traceNorm B := by
    rw [← traceNorm_kronecker]
    exact (Complex.re_le_norm _).trans (norm_trace_conjTranspose_mul_le_traceNorm _ _
      (IsIsometry.l2_opNorm_le_one (show U.IsIsometry from hu)))
  rw [distance, hm, hm']
  exact complete_square (frobeniusNormSq_nonneg _) (frobeniusNormSq_nonneg _)
    (Nat.cast_nonneg _) (trace_sq A) ht

end Distance


section Probe

variable [Fintype X] [Fintype L] [Fintype I]

/-- All prescribed ratios of the left factors occur on a subspace
of dimension at least `|X| - (|I| - 1) * |L|`. -/
theorem probe_space (A : I → Matrix L X ℂ) {a : I → ℂ} (ha : a ≠ 0) :
    ∃ k, Fintype.card X ≤ (Fintype.card I - 1) * Fintype.card L + k ∧
      ∃ (W : Matrix X (Fin k) ℂ) (P : Matrix L (Fin k) ℂ),
        Wᴴ * W = 1 ∧ ∀ i, A i * W = a i • P := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  let M : Matrix ({j // j ≠ i} × L) X ℂ := Matrix.of fun p x ↦
    a i * A p.1.val p.2 x - a p.1.val * A i p.2 x
  obtain ⟨k, hk, W, hw, hm⟩ := kernel M
  refine ⟨k, by simpa using hk, W, (a i)⁻¹ • (A i * W), hw, ?_⟩
  intro j
  by_cases hj : j = i
  · rw [hj]; simp [smul_smul, hi]
  ext l v
  have hv := congrArg (fun N ↦ N (⟨j, hj⟩, l) v) hm
  simp only [M, Matrix.mul_apply, of_apply, sub_mul, sum_sub_distrib, mul_assoc,
    ← mul_sum, Matrix.zero_apply] at hv
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  field_simp
  rw [mul_comm _ (a i)]
  exact sub_eq_zero.mp hv

variable [Fintype R] [Fintype Y] [DecidableEq Y]

omit [Fintype L] [Fintype R] in
private theorem restrict_eq {A : I → Matrix L X ℂ} (B : I → Matrix R Y ℂ)
    {a : I → ℂ} {W : Matrix X K ℂ} {P : Matrix L K ℂ}
    (hw : ∀ i, A i * W = a i • P) :
    (∑ i, A i ⊗ₖ B i) * (W ⊗ₖ (1 : Matrix Y Y ℂ)) = P ⊗ₖ combine B a := by
  rw [Matrix.sum_mul]
  simp only [← mul_kronecker_mul, Matrix.mul_one, hw]
  ext ⟨l, u⟩ ⟨v, y⟩
  simp only [Matrix.sum_apply, kronecker_apply, combine, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

variable [DecidableEq X] {A : I → Matrix L X ℂ} {B : I → Matrix R Y ℂ}
    {T U : Matrix (L × R) (X × Y) ℂ}

private theorem compress_product {k : ℕ} (hu : Uᴴ * U = 1)
    {W : Matrix X (Fin k) ℂ} (hw : Wᴴ * W = 1) (T : Matrix (L × R) (X × Y) ℂ) :
    let Z := W ⊗ₖ (1 : Matrix Y Y ℂ)
    (U * Z)ᴴ * (U * Z) = 1 ∧ frobeniusNormSq (T * Z - U * Z) ≤ frobeniusNormSq (T - U) := by
  let Z := W ⊗ₖ (1 : Matrix Y Y ℂ)
  have hz : Zᴴ * Z = 1 := by
    rw [show Z = _ from rfl, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      hw, Matrix.one_mul, one_kronecker_one]
  constructor
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul]
    exact hz
  rw [← Matrix.sub_mul]
  exact compress _ hz

/-- The entire right factor space has small deficit if the joint
product sum is close to any isometry. -/
theorem deficit_of_distance (ht : T = ∑ i, A i ⊗ₖ B i) (hu : Uᴴ * U = 1)
    {α : ℕ} (hα : 0 < α)
    (hd : (Fintype.card I - 1) * Fintype.card L + α ≤ Fintype.card X)
    (a : I → ℂ) :
    Deficit (combine B a) (frobeniusNormSq (T - U) / α) := by
  by_cases ha : a = 0
  · subst a
    simp [Deficit, combine, frobenius_gram]
  obtain ⟨k, hk, W, P, hw, hp⟩ := probe_space A ha
  obtain ⟨hi, he⟩ := compress_product hu hw T
  rw [ht, restrict_eq B hp] at he
  have h := (restricted P (combine B a) hi).trans
    (mul_le_mul_of_nonneg_right he (frobeniusNormSq_nonneg _))
  have hak : (α : ℝ) ≤ k := by exact_mod_cast (by omega : α ≤ k)
  have ha' : (0 : ℝ) < α := by exact_mod_cast hα
  rw [Deficit, div_mul_eq_mul_div, le_div_iff₀ ha', mul_comm]
  rw [← ht, Fintype.card_fin] at h
  exact (mul_le_mul_of_nonneg_right hak (sub_nonneg.mpr (trace_sq _))).trans h

end Probe


section Bound

variable [Fintype X] [Fintype L] [Fintype R] [Fintype Y] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y]
    {s r α β : ℕ} {A : Fin s → Matrix L X ℂ} {B : Fin s → Matrix R Y ℂ}
    {T U : Matrix (L × R) (X × Y) ℂ}

omit [Nonempty Y] in
private theorem shortage (ht : T = ∑ i, A i ⊗ₖ B i) (hu : Uᴴ * U = 1)
    (hd : s * Fintype.card L + α ≤ Fintype.card X) :
    (α : ℝ) * Fintype.card Y ≤ frobeniusNormSq (T - U) := by
  let M : Matrix (Fin s × L) X ℂ := Matrix.of fun p x ↦ A p.1 p.2 x
  obtain ⟨k, hk, W, hw, hm⟩ := kernel M
  rw [Fintype.card_prod, Fintype.card_fin] at hk
  have h (i : Fin s) : A i * W = (0 : Fin s → ℂ) i • (0 : Matrix L (Fin k) ℂ) := by
    rw [Pi.zero_apply, zero_smul]
    ext l v
    exact congrArg (fun N ↦ N (i, l) v) hm
  obtain ⟨hi, he⟩ := compress_product hu hw T
  rw [ht, restrict_eq B h] at he
  simp only [zero_kronecker, zero_sub, frobeniusNormSq_neg, ← ht] at he
  rw [frobenius_gram, hi, trace_one, Complex.natCast_re, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul] at he
  exact (mul_le_mul_of_nonneg_right
    (show (α : ℝ) ≤ k from by exact_mod_cast (by omega : α ≤ k)) (Nat.cast_nonneg _)).trans he

/-- **Dimension-uniform squared distance.** With an orthonormal right
frame and at most `r` terms, a gap of `α` levels on the left and `β`
on the right forces squared distance at least `α β / (24 r²)`
from every isometry. The coefficients on the left are arbitrary. -/
theorem distance_lower (ht : T = ∑ i, A i ⊗ₖ B i) (hf : Frame B)
    (hu : Uᴴ * U = 1) (hr : 0 < r) (hs : s ≤ r) (hα : 0 < α)
    (hl : (r - 1) * Fintype.card L + α ≤ Fintype.card X)
    (hh : Fintype.card R + β ≤ r * Fintype.card Y) :
    (α : ℝ) * β ≤ 24 * (r : ℝ) ^ 2 * frobeniusNormSq (T - U) := by
  have hb : (Fintype.card R : ℝ) + β ≤ r * (Fintype.card Y : ℝ) := by exact_mod_cast hh
  rcases hs.eq_or_lt with hsr | hsr
  · subst s
    have hd := hf.packing (deficit_of_distance ht hu hα (by simpa only [Fintype.card_fin]))
    rw [Fintype.card_fin] at hd
    have h₁ := le_of_add_le_add_left (hb.trans hd)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < α), mul_comm] at h₁
    exact h₁
  have hd : s * Fintype.card L + α ≤ Fintype.card X :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : s ≤ r - 1)) _).trans hl
  have hv := shortage ht hu hd
  have hv' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  calc
    _ ≤ (α : ℝ) * (r * (Fintype.card Y : ℝ)) :=
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hb)
        (Nat.cast_nonneg _)
    _ = (r : ℝ) * (α * (Fintype.card Y : ℝ)) := by ring
    _ ≤ (r : ℝ) * frobeniusNormSq (T - U) := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hv'])
      (frobeniusNormSq_nonneg _)

end Bound
end Matrix.ProductIsometry
