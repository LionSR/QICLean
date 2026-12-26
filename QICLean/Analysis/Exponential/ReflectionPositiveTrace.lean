/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Normed
import QICLean.Analysis.Exponential.ProductFormula

/-!
# The trace inequality behind reflection positivity

For complex matrices `a, cᵢ` on one system and `b, dᵢ` on a second one,
`|Tr e^{a ⊗ 1 + 1 ⊗ b + ∑ᵢ cᵢ ⊗ dᵢ}|² ≤
  Tr e^{a ⊗ 1 + 1 ⊗ ā + ∑ᵢ cᵢ ⊗ c̄ᵢ} · Tr e^{b̄ ⊗ 1 + 1 ⊗ b + ∑ᵢ d̄ᵢ ⊗ dᵢ}`,
where the bar is the entrywise complex conjugate. This is the key inequality of reflection
positivity for quantum spin systems.

The source expands the exponential by the Duhamel formula and applies the Cauchy–Schwarz
inequality to the resulting integral. Here the exponential is the limit of the powers `G(1/N)^N`
of `G(t) = (1 + t a) ⊗ (1 + t b) + t ∑ᵢ cᵢ ⊗ dᵢ`. Each power is a sum of Kronecker products
`∑ₖ pₖ ⊗ qₖ`, its trace is `∑ₖ Tr pₖ Tr qₖ`, and the Cauchy–Schwarz inequality for finite sums
applies.

## Main results

* `NormedSpace.tendsto_pow_exp_of_hasDerivAt`: if `G(0) = 1` and `G'(0) = x`, then
  `G(1/N)^N → e^x`.
* `Matrix.norm_trace_exp_kronecker_sq_le`: the trace inequality.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, Lemma `lem RP`.
* F. J. Dyson, E. H. Lieb and B. Simon, J. Stat. Phys. 18 (1978) 335.
-/

@[expose] public section

open Filter Topology Matrix
open scoped Kronecker

section PowerLimit

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- If `G(0) = 1` and `G'(0) = x`, then `G(1/N)^N` converges to `e^x`. -/
theorem NormedSpace.tendsto_pow_exp_of_hasDerivAt {G : ℝ → 𝔸} {x : 𝔸} (h0 : G 0 = 1)
    (hG : HasDerivAt G x 0) :
    Tendsto (fun N : ℕ ↦ G (1 / (N : ℝ)) ^ N) atTop (𝓝 (NormedSpace.exp x)) := by
  have hE : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • x)) x 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) x (0 : ℝ)
  have hinv : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  -- the difference of the two curves is `o(t)`
  have hdiff : (fun t : ℝ ↦ G t - NormedSpace.exp (t • x)) =o[𝓝 0] fun t : ℝ ↦ t := by
    simpa [h0] using hasDerivAt_iff_isLittleO.mp (hG.sub hE)
  have hbd : ∀ {F : ℝ → 𝔸}, F 0 = 1 → HasDerivAt F x 0 →
      ∀ᶠ t : ℝ in 𝓝 0, ‖F t‖ ≤ Real.exp ((‖x‖ + 1) * |t|) := by
    intro F hF0 hF
    have h := hF.isLittleO.def one_pos
    filter_upwards [h] with t ht
    simp only [hF0, sub_zero, one_mul, Real.norm_eq_abs] at ht
    calc ‖F t‖ = ‖1 + t • x + (F t - 1 - t • x)‖ := by congr 1; abel
      _ ≤ 1 + |t| * ‖x‖ + |t| := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ht)
          rw [norm_one, norm_smul, Real.norm_eq_abs]
      _ = (‖x‖ + 1) * |t| + 1 := by ring
      _ ≤ _ := Real.add_one_le_exp _
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K := Real.exp (‖x‖ + 1) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have hsmall := hdiff.def (c := ε / (2 * K)) (by positivity)
  have hev := (hinv.eventually ((hbd h0 hG).and ((hbd (by simp) hE).and hsmall))).and
    (eventually_gt_atTop 0)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, hpos⟩ := hN₀ N hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hpos
  have habs : |1 / (N : ℝ)| = 1 / N := abs_of_pos (by positivity)
  rw [habs] at h1 h2
  rw [Real.norm_eq_abs, habs] at h3
  have hexp : NormedSpace.exp ((1 / (N : ℝ)) • x) ^ N = NormedSpace.exp x := by
    let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_one_div_cancel hN0.ne', one_smul]
  have hM : Real.exp ((‖x‖ + 1) * (1 / N)) ^ (N - 1) ≤ K := by
    rw [← Real.exp_natCast_mul, hK]
    refine Real.exp_le_exp.mpr ?_
    have h4 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    calc ((N - 1 : ℕ) : ℝ) * ((‖x‖ + 1) * (1 / N)) ≤ N * ((‖x‖ + 1) * (1 / N)) := by gcongr
      _ = ‖x‖ + 1 := by field_simp
  rw [dist_eq_norm, ← hexp]
  calc _ ≤ N * Real.exp ((‖x‖ + 1) * (1 / N)) ^ (N - 1) *
        ‖G (1 / N) - NormedSpace.exp ((1 / (N : ℝ)) • x)‖ :=
        ProductFormula.norm_pow_sub_pow_le h1 h2 N
    _ ≤ N * K * (ε / (2 * K) * (1 / N)) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end PowerLimit

namespace Matrix

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Entrywise conjugation is multiplicative. -/
theorem map_star_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    (A * B).map star = A.map star * B.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

/-- A power of `∑ⱼ Pⱼ ⊗ Qⱼ` is a sum of Kronecker products of words, and the same words appear
in the powers of `∑ⱼ Pⱼ ⊗ P̄ⱼ` and `∑ⱼ Q̄ⱼ ⊗ Qⱼ`. -/
private theorem exists_pow_sum_kronecker {J : Type*} [Fintype J] (P : J → Matrix α α ℂ)
    (Q : J → Matrix β β ℂ) (N : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (p : κ → Matrix α α ℂ) (q : κ → Matrix β β ℂ),
      (∑ j, P j ⊗ₖ Q j) ^ N = ∑ k, p k ⊗ₖ q k ∧
      (∑ j, P j ⊗ₖ (P j).map star) ^ N = ∑ k, p k ⊗ₖ (p k).map star ∧
      (∑ j, (Q j).map star ⊗ₖ Q j) ^ N = ∑ k, (q k).map star ⊗ₖ q k := by
  induction N with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ 1, ?_, ?_, ?_⟩ <;>
    simp [Matrix.map_one]
  | succ N ih =>
    obtain ⟨κ, hκ, p, q, h1, h2, h3⟩ := ih
    refine ⟨κ × Fin (Fintype.card J), inferInstance,
      fun k ↦ p k.1 * P ((Fintype.equivFin J).symm k.2),
      fun k ↦ q k.1 * Q ((Fintype.equivFin J).symm k.2), ?_, ?_, ?_⟩
    · rw [pow_succ, h1, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← (Fintype.equivFin J).symm.sum_comp]
      simp only [mul_kronecker_mul]
    · rw [pow_succ, h2, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← (Fintype.equivFin J).symm.sum_comp]
      simp only [map_star_mul, mul_kronecker_mul]
    · rw [pow_succ, h3, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← (Fintype.equivFin J).symm.sum_comp]
      simp only [map_star_mul, mul_kronecker_mul]

private theorem map_star_smul {γ : Type*} (t : ℝ) (A : Matrix γ γ ℂ) :
    (t • A).map star = t • A.map star := by
  ext i j; simp

private theorem map_star_one_add_smul {γ : Type*} [DecidableEq γ] (t : ℝ) (A : Matrix γ γ ℂ) :
    (1 + t • A).map star = 1 + t • A.map star := by
  ext i j; simp [Matrix.one_apply, apply_ite]

private theorem trace_map_star {γ : Type*} [Fintype γ] (A : Matrix γ γ ℂ) :
    (A.map star).trace = star A.trace := by
  simp [Matrix.trace]

/-- The Cauchy–Schwarz inequality for the traces of the powers of `∑ⱼ Pⱼ ⊗ Qⱼ`. -/
theorem norm_trace_pow_sum_kronecker_sq_le {J : Type*} [Fintype J] (P : J → Matrix α α ℂ)
    (Q : J → Matrix β β ℂ) (N : ℕ) :
    ‖((∑ j, P j ⊗ₖ Q j) ^ N).trace‖ ^ 2 ≤
      ((∑ j, P j ⊗ₖ (P j).map star) ^ N).trace.re *
        ((∑ j, (Q j).map star ⊗ₖ Q j) ^ N).trace.re := by
  obtain ⟨κ, _, p, q, h1, h2, h3⟩ := exists_pow_sum_kronecker P Q N
  rw [h1, h2, h3]
  simp only [trace_sum, trace_kronecker, trace_map_star, Complex.re_sum]
  have hsq : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [mul_comm (star (_ : ℂ)), hsq]
  calc ‖∑ k, (p k).trace * (q k).trace‖ ^ 2
      ≤ (∑ k, ‖(p k).trace‖ * ‖(q k).trace‖) ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ norm_mul _ _)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

open scoped Matrix.Norms.Operator in
/-- The curve `(1 + t a) ⊗ (1 + t b) + t ∑ᵢ cᵢ ⊗ dᵢ` raised to the power `N` at `t = 1/N`
converges to the exponential of `a ⊗ 1 + 1 ⊗ b + ∑ᵢ cᵢ ⊗ dᵢ`. -/
private theorem tendsto_trace_pow {ι : Type*} [Fintype ι] (a : Matrix α α ℂ) (b : Matrix β β ℂ)
    (c : ι → Matrix α α ℂ) (d : ι → Matrix β β ℂ) :
    Tendsto (fun N : ℕ ↦ (((1 + (1 / (N : ℝ)) • a) ⊗ₖ (1 + (1 / (N : ℝ)) • b) +
        (1 / (N : ℝ)) • ∑ i, c i ⊗ₖ d i) ^ N).trace) atTop
      (𝓝 (NormedSpace.exp (a ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix α α ℂ) ⊗ₖ b +
        ∑ i, c i ⊗ₖ d i)).trace) := by
  cases isEmpty_or_nonempty (α × β) with
  | inl _ => simp [Matrix.trace]
  | inr _ =>
    refine ((continuous_id.matrix_trace).tendsto _).comp
      (NormedSpace.tendsto_pow_exp_of_hasDerivAt
        (G := fun t : ℝ ↦ (1 + t • a) ⊗ₖ (1 + t • b) + t • ∑ i, c i ⊗ₖ d i) (by simp) ?_)
    have hform : (fun t : ℝ ↦ (1 + t • a) ⊗ₖ (1 + t • b) + t • ∑ i, c i ⊗ₖ d i) =
        fun t : ℝ ↦ 1 + t • (a ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix α α ℂ) ⊗ₖ b +
          ∑ i, c i ⊗ₖ d i) + t ^ 2 • (a ⊗ₖ b) := by
      funext t
      simp only [add_kronecker, kronecker_add, smul_kronecker, kronecker_smul, smul_add,
        one_kronecker_one, smul_smul, sq]
      abel
    rw [hform]
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (a ⊗ₖ (1 : Matrix β β ℂ) +
      (1 : Matrix α α ℂ) ⊗ₖ b + ∑ i, c i ⊗ₖ d i)).const_add 1
    have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).smul_const (a ⊗ₖ b)
    exact ((h1.add h2).congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t ↦ rfl)

/-- **The trace inequality of reflection positivity.** For complex matrices `a, cᵢ` on one
system and `b, dᵢ` on another, with `M̄ = M.map star` the entrywise complex conjugate,
`|Tr e^{a ⊗ 1 + 1 ⊗ b + ∑ᵢ cᵢ ⊗ dᵢ}|² ≤
  Tr e^{a ⊗ 1 + 1 ⊗ ā + ∑ᵢ cᵢ ⊗ c̄ᵢ} · Tr e^{b̄ ⊗ 1 + 1 ⊗ b + ∑ᵢ d̄ᵢ ⊗ dᵢ}`
(arXiv:2204.12896, Lemma `lem RP`, for finite matrices and a finite sum in place of the
integral). -/
theorem norm_trace_exp_kronecker_sq_le {ι : Type*} [Fintype ι] (a : Matrix α α ℂ)
    (b : Matrix β β ℂ) (c : ι → Matrix α α ℂ) (d : ι → Matrix β β ℂ) :
    ‖(NormedSpace.exp (a ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix α α ℂ) ⊗ₖ b +
        ∑ i, c i ⊗ₖ d i)).trace‖ ^ 2 ≤
      (NormedSpace.exp (a ⊗ₖ (1 : Matrix α α ℂ) + (1 : Matrix α α ℂ) ⊗ₖ a.map star +
        ∑ i, c i ⊗ₖ (c i).map star)).trace.re *
      (NormedSpace.exp (b.map star ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ b +
        ∑ i, (d i).map star ⊗ₖ d i)).trace.re := by
  have hL := ((tendsto_trace_pow a b c d).norm).pow 2
  have hR := ((Complex.continuous_re.tendsto _).comp
      (tendsto_trace_pow a (a.map star) c fun i ↦ (c i).map star)).mul
    ((Complex.continuous_re.tendsto _).comp
      (tendsto_trace_pow (b.map star) b (fun i ↦ (d i).map star) d))
  refine le_of_tendsto_of_tendsto' hL hR fun N ↦ ?_
  set t : ℝ := 1 / (N : ℝ)
  have ht : 0 ≤ t := by positivity
  have hs : √t * √t = t := Real.mul_self_sqrt ht
  have h := norm_trace_pow_sum_kronecker_sq_le
    (fun j : Option ι ↦ j.elim (1 + t • a) fun i ↦ √t • c i)
    (fun j : Option ι ↦ j.elim (1 + t • b) fun i ↦ √t • d i) N
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, map_star_one_add_smul,
    map_star_smul,
    smul_kronecker, kronecker_smul, smul_smul, hs, ← Finset.smul_sum] at h
  exact h

end Matrix
