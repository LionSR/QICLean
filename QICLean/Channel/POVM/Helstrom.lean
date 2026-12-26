/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.TraceNormContractivity
public import QICLean.Channel.POVM.TraceMemory
public import QICLean.Analysis.TraceNorm.JordanSupport

/-!
# Total variation, trace distance and the Holevo–Helstrom theorems

For two finite probability distributions `p, q` the total variation distance is
$d_{TV}(p,q)=\tfrac12\sum_x\lvert p_x-q_x\rvert$. It is the largest difference of the
probabilities of an event, and $\tfrac12+\tfrac12d_{TV}(p,q)$ is the largest probability of
guessing correctly, from one sample, which of two equally likely distributions produced it
(the classical Holevo–Helstrom theorem).

For two states $\rho,\sigma$ the largest total variation distance between the outcome
distributions of a measurement is $\tfrac12\lVert\rho-\sigma\rVert_1$, attained by the
two-outcome projective measurement onto the positive part of $\rho-\sigma$ and its
complement. Combining the two statements gives the quantum Holevo–Helstrom theorem: the
largest probability of telling $\rho$ from $\sigma$ with a measurement followed by a guess
is $\tfrac12+\tfrac14\lVert\rho-\sigma\rVert_1$.

## Main definitions

* `totalVariationDistance` — $d_{TV}(p,q)$ (Definition 1.10).
* `IsProbDist` — a function on a finite type is a probability distribution.
* `classicalGuessSuccess` — the success probability of a randomized guessing rule.
* `POVM.outcomeProb` — the outcome distribution
  $i\mapsto\operatorname{Re}\operatorname{tr}(E_i\rho)$.
* `POVM.helstrom` — the two-outcome measurement onto the positive part of a Hermitian matrix.

## Main results

* `isGreatest_eventDifference_totalVariationDistance` — $d_{TV}$ as the largest event
  difference (Remark after Definition 1.10).
* `totalVariationDistance_triangle`, `totalVariationDistance_le_one` — metric properties.
* `totalVariationDistance_map_le` — coarse-graining the outcomes does not increase $d_{TV}$.
* `totalVariationDistance_mixture_le` — a mixture whose components agree with `e` outside a set
  of bad indices is within the weight of the bad indices of `e`
  (Gottesman, *Surviving as a Quantum Computer in a Classical World*, eq. (14.59)).
* `isGreatest_classicalGuessSuccess` — Theorem 1.11 (classical Holevo–Helstrom).
* `POVM.totalVariationDistance_outcomeProb_le` and
  `POVM.isGreatest_totalVariationDistance_outcomeProb` — Theorem 1.13.
* `POVM.isGreatest_guessSuccess` — Theorem 1.14 (quantum Holevo–Helstrom).

## References

* R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
  Preliminaries: Quantum Information, Section 1.2, Definition 1.10, Theorem 1.11,
  Definition 1.12, Theorem 1.13 and Theorem 1.14.

`IsProbDist` and the lemmas from `totalVariationDistance_eq_half_mul` to
`totalVariationDistance_mixture_le` are moved from FTQCLean,
`FTQCLean/ForMathlib/Probability/TotalVariation.lean` at commit `951350f2a7` (Apache-2.0); unchanged
apart from variable names.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Finset Matrix

noncomputable section

/-! ### Classical distributions -/

section Classical

variable {α : Type*} [Fintype α]

/-- **Total variation distance** $d_{TV}(p,q)=\tfrac12\sum_x\lvert p_x-q_x\rvert$ of two
functions on a finite sample space (the notes call it the trace norm distance of the two
distributions).

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 1.10. -/
def totalVariationDistance (p q : α → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

/-- The total variation distance is nonnegative.

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 1.10. -/
theorem totalVariationDistance_nonneg (p q : α → ℝ) : 0 ≤ totalVariationDistance p q :=
  div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_two

/-- The total variation distance is symmetric.

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 1.10. -/
theorem totalVariationDistance_comm (p q : α → ℝ) :
    totalVariationDistance p q = totalVariationDistance q p := by
  simp only [totalVariationDistance, abs_sub_comm]

/-- A real function on a finite type is a probability distribution: its values are nonnegative
and sum to one. -/
structure IsProbDist (p : α → ℝ) : Prop where
  /-- The values are nonnegative. -/
  nonneg : ∀ x, 0 ≤ p x
  /-- The values sum to one. -/
  sum_eq_one : ∑ x, p x = 1

/-- The total variation distance is half the `ℓ¹` distance, written as a product. -/
theorem totalVariationDistance_eq_half_mul (p q : α → ℝ) :
    totalVariationDistance p q = (1 / 2) * ∑ x, |p x - q x| := by
  rw [totalVariationDistance]
  ring

@[simp]
theorem totalVariationDistance_self (p : α → ℝ) : totalVariationDistance p p = 0 := by
  simp [totalVariationDistance]

/-- The triangle inequality for the total variation distance. -/
theorem totalVariationDistance_triangle (p₁ p₂ p₃ : α → ℝ) :
    totalVariationDistance p₁ p₃ ≤
      totalVariationDistance p₁ p₂ + totalVariationDistance p₂ p₃ := by
  simp only [totalVariationDistance_eq_half_mul]
  rw [← mul_add, ← sum_add_distrib]
  gcongr with x
  exact abs_sub_le _ _ _

/-- The `ℓ¹` distance of two probability distributions is at most `2`. -/
theorem sum_abs_sub_le_two {p q : α → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    ∑ x, |p x - q x| ≤ 2 := by
  calc ∑ x, |p x - q x| ≤ ∑ x, (p x + q x) := by
        refine sum_le_sum fun x _ => ?_
        have h1 := hp.nonneg x
        have h2 := hq.nonneg x
        rw [abs_le]
        constructor <;> linarith
    _ = 2 := by rw [sum_add_distrib, hp.sum_eq_one, hq.sum_eq_one]; norm_num

/-- The total variation distance of two probability distributions is at most `1`. -/
theorem totalVariationDistance_le_one {p q : α → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) : totalVariationDistance p q ≤ 1 := by
  have h := sum_abs_sub_le_two hp hq
  rw [totalVariationDistance_eq_half_mul]
  linarith

/-- Coarse-graining the outcomes along a map `g` does not increase the total variation
distance. -/
theorem totalVariationDistance_map_le {β : Type*} [Fintype β] [DecidableEq β] (g : α → β)
    (p q : α → ℝ) :
    totalVariationDistance (fun y => ∑ x with g x = y, p x) (fun y => ∑ x with g x = y, q x)
      ≤ totalVariationDistance p q := by
  simp only [totalVariationDistance_eq_half_mul]
  gcongr
  calc ∑ y, |∑ x with g x = y, p x - ∑ x with g x = y, q x|
      ≤ ∑ y, ∑ x with g x = y, |p x - q x| := by
        refine sum_le_sum fun y _ => ?_
        rw [← sum_sub_distrib]
        exact abs_sum_le_sum_abs _ _
    _ = ∑ x, |p x - q x| :=
        sum_fiberwise_of_maps_to (g := g) (fun x _ => mem_univ _) _

/-- A mixture of probability distributions whose components outside a set of bad indices are
all equal to `e` is within the total weight of the bad indices of `e`: the total variation
distance is at most the probability of the bad event. -/
theorem totalVariationDistance_mixture_le {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {d : ι → α → ℝ} (hd : ∀ i, IsProbDist (d i))
    {e : α → ℝ} (he : IsProbDist e) (bad : ι → Prop) [DecidablePred bad]
    (hgood : ∀ i, ¬ bad i → d i = e) :
    totalVariationDistance (fun x => ∑ i, w i * d i x) e ≤ ∑ i with bad i, w i := by
  have hdiff : ∀ x, ∑ i, w i * d i x - e x = ∑ i with bad i, w i * (d i x - e x) := by
    intro x
    have h1 : ∑ i, w i * e x = e x := by rw [← sum_mul, hw1, one_mul]
    rw [sum_filter]
    calc ∑ i, w i * d i x - e x = ∑ i, (w i * d i x - w i * e x) := by
          rw [sum_sub_distrib, h1]
      _ = ∑ i, if bad i then w i * (d i x - e x) else 0 := by
          refine sum_congr rfl fun i _ => ?_
          by_cases h : bad i
          · simp [h, mul_sub]
          · simp [h, hgood i h]
  rw [totalVariationDistance_eq_half_mul]
  calc (1 / 2) * ∑ x, |∑ i, w i * d i x - e x|
      ≤ (1 / 2) * ∑ x, ∑ i with bad i, w i * |d i x - e x| := by
        gcongr with x
        rw [hdiff x]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hw i)]
    _ = (1 / 2) * ∑ i with bad i, w i * ∑ x, |d i x - e x| := by
        rw [sum_comm]
        simp_rw [mul_sum]
    _ ≤ (1 / 2) * ∑ i with bad i, w i * 2 := by
        gcongr with i
        · exact hw i
        · exact sum_abs_sub_le_two (hd i) he
    _ = ∑ i with bad i, w i := by
        rw [← sum_mul]
        ring

/-- **Event form of the total variation distance**: for two distributions of equal total
mass, $d_{TV}(p,q)=\max_{E}\bigl(p(E)-q(E)\bigr)$ over events $E$, attained at
$E=\{x: p_x\ge q_x\}$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Definition 1.10. -/
theorem isGreatest_eventDifference_totalVariationDistance {p q : α → ℝ}
    (hpq : ∑ x, p x = ∑ x, q x) :
    IsGreatest (Set.range fun s : Finset α ↦ ∑ x ∈ s, p x - ∑ x ∈ s, q x)
      (totalVariationDistance p q) := by
  have h := Finset.isGreatest_sum_subset_of_sum_eq_zero (fun x ↦ p x - q x)
    (by rw [sum_sub_distrib, hpq, sub_self])
  simpa only [sum_sub_distrib, totalVariationDistance] using h

/-- Every event changes probability by at most the total variation distance,
$\lvert p(E)-q(E)\rvert\le d_{TV}(p,q)$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Definition 1.10. -/
theorem abs_eventDifference_le_totalVariationDistance {p q : α → ℝ}
    (hpq : ∑ x, p x = ∑ x, q x) (s : Finset α) :
    |∑ x ∈ s, p x - ∑ x ∈ s, q x| ≤ totalVariationDistance p q := by
  rw [abs_le]
  refine ⟨?_, (isGreatest_eventDifference_totalVariationDistance hpq).2 ⟨s, rfl⟩⟩
  have h := (isGreatest_eventDifference_totalVariationDistance hpq.symm).2 ⟨s, rfl⟩
  rw [totalVariationDistance_comm] at h
  linarith

/-- The success probability $\tfrac12\sum_x p_x g_x+\tfrac12\sum_x q_x(1-g_x)$ of the guessing
rule that, on sample `x`, answers "`p`" with probability `g x` and "`q`" otherwise, when the
sample is drawn from `p` or from `q` with probability one half each.

Source: Trivedi, NAT3045 (2026), Preliminaries, Theorem 1.11 and its proof. -/
def classicalGuessSuccess (p q g : α → ℝ) : ℝ :=
  (∑ x, p x * g x + ∑ x, q x * (1 - g x)) / 2

private theorem classicalGuessSuccess_eq {p q : α → ℝ} (hq : ∑ x, q x = 1) (g : α → ℝ) :
    classicalGuessSuccess p q g = 1 / 2 + (∑ x, g x * (p x - q x)) / 2 := by
  have h : ∑ x, q x * (1 - g x) = ∑ x, q x - ∑ x, g x * q x := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [classicalGuessSuccess, h, hq]
  have h' : ∑ x, g x * (p x - q x) = ∑ x, p x * g x - ∑ x, g x * q x := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [h']
  ring

/-- **Classical Holevo–Helstrom theorem.** For probability distributions `p, q` on a finite
sample space, the largest success probability of a (possibly randomized) rule guessing which
of the two equally likely distributions produced one sample is
$\tfrac12+\tfrac12d_{TV}(p,q)$; the deterministic rule "answer `p` iff $p_x>q_x$" attains it.
Only the normalizations $\sum_xp_x=\sum_xq_x=1$ are used.

Source: Trivedi, NAT3045 (2026), Preliminaries, Theorem 1.11 (both the attainment proved in
the notes and the upper bound left there as a tutorial problem). -/
theorem isGreatest_classicalGuessSuccess {p q : α → ℝ} (hp : ∑ x, p x = 1)
    (hq : ∑ x, q x = 1) :
    IsGreatest {v | ∃ g : α → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ v = classicalGuessSuccess p q g}
      (1 / 2 + totalVariationDistance p q / 2) := by
  classical
  have hsum : ∑ x, (p x - q x) = 0 := by rw [sum_sub_distrib, hp, hq, sub_self]
  -- `∑ max (p - q) 0` is the total variation distance.
  have hmax : ∑ x, max (p x - q x) 0 = totalVariationDistance p q := by
    have h (x : α) : max (p x - q x) 0 = (|p x - q x| + (p x - q x)) / 2 := by
      rcases le_total 0 (p x - q x) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    simp only [h, ← sum_div, sum_add_distrib, hsum, add_zero, totalVariationDistance]
  constructor
  · refine ⟨fun x ↦ if q x < p x then 1 else 0, fun x ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [classicalGuessSuccess_eq hq, ← hmax]
    congr 2
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs with h
    · rw [one_mul, max_eq_left (by linarith)]
    · rw [zero_mul, max_eq_right (by linarith)]
  · rintro v ⟨g, hg, rfl⟩
    rw [classicalGuessSuccess_eq hq, ← hmax]
    have : ∑ x, g x * (p x - q x) ≤ ∑ x, max (p x - q x) 0 := by
      refine sum_le_sum fun x _ ↦ ?_
      obtain ⟨hg0, hg1⟩ := hg x
      rcases le_total 0 (p x - q x) with h | h
      · rw [max_eq_left h]; nlinarith
      · rw [max_eq_right h]; nlinarith
    linarith

end Classical

/-! ### Measurements of quantum states -/

namespace POVM

variable {D k : ℕ}

/-- The outcome distribution $i\mapsto\operatorname{Re}\operatorname{tr}(E_i\rho)$ of a
measurement applied to `ρ`.

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 1.4. -/
def outcomeProb (E : POVM D k) (ρ : Matrix (Fin D) (Fin D) ℂ) : Fin k → ℝ :=
  fun i ↦ ((E.ops i * ρ).trace).re

/-- The outcome probabilities of a trace-one input sum to one. -/
theorem sum_outcomeProb (E : POVM D k) {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.trace = 1) :
    ∑ i, E.outcomeProb ρ i = 1 := by
  simp only [outcomeProb, ← Complex.re_sum, ← Matrix.trace_sum, ← sum_mul, E.sum_eq_one,
    one_mul, hρ, Complex.one_re]

/-- The outcome probabilities of a positive semidefinite input are nonnegative. -/
theorem outcomeProb_nonneg (E : POVM D k) {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosSemidef) (i : Fin k) : 0 ≤ E.outcomeProb ρ i :=
  (E.posSemidef i).re_trace_mul_nonneg hρ

/-- **Measurements do not increase the trace norm of a Hermitian matrix**:
$\sum_i\lvert\operatorname{Re}\operatorname{tr}(E_iX)\rvert\le\lVert X\rVert_1$.

Source: Trivedi, NAT3045 (2026), Preliminaries, proof of Theorem 1.13. -/
theorem sum_abs_re_trace_mul_le_traceNorm (E : POVM D k) {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X.IsHermitian) : ∑ i, |((E.ops i * X).trace).re| ≤ traceNorm X := by
  have hP : (X⁺).PosSemidef := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)
  have hN : (X⁻).PosSemidef := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)
  have hdecomp : X = X⁺ - X⁻ := (CFC.posPart_sub_negPart X hX).symm
  have hsum (Y : Matrix (Fin D) (Fin D) ℂ) : ∑ i, ((E.ops i * Y).trace).re = (Y.trace).re := by
    simp only [← Complex.re_sum, ← Matrix.trace_sum, ← sum_mul, E.sum_eq_one, one_mul]
  calc
    ∑ i, |((E.ops i * X).trace).re|
        ≤ ∑ i, (((E.ops i * X⁺).trace).re + ((E.ops i * X⁻).trace).re) := by
      refine sum_le_sum fun i _ ↦ ?_
      have h1 := (E.posSemidef i).re_trace_mul_nonneg hP
      have h2 := (E.posSemidef i).re_trace_mul_nonneg hN
      have hX' : ((E.ops i * X).trace).re =
          ((E.ops i * X⁺).trace).re - ((E.ops i * X⁻).trace).re := by
        conv_lhs => rw [hdecomp]
        rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
      rw [hX', abs_le]
      constructor <;> linarith
    _ = traceNorm X := by
      rw [sum_add_distrib, hsum, hsum, hX.traceNorm_eq_re_trace_posPart_add_negPart]

/-- **Upper half of Theorem 1.13**: every measurement gives outcome distributions with
$d_{TV}(p_E,q_E)\le\tfrac12\lVert\rho-\sigma\rVert_1$. Only Hermiticity of $\rho-\sigma$ is
used.

Source: Trivedi, NAT3045 (2026), Preliminaries, Theorem 1.13 and its proof. -/
theorem totalVariationDistance_outcomeProb_le (E : POVM D k)
    {ρ σ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    totalVariationDistance (E.outcomeProb ρ) (E.outcomeProb σ) ≤ traceNorm (ρ - σ) / 2 := by
  have h := E.sum_abs_re_trace_mul_le_traceNorm (hρ.sub hσ)
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re] at h
  exact div_le_div_of_nonneg_right h zero_le_two

/-- The **Helstrom measurement** of a Hermitian matrix `X`: the projection onto the span of
the eigenvectors of `X` with positive eigenvalue, and its complement. Both effects are
orthogonal projections.

Source: Trivedi, NAT3045 (2026), Preliminaries, proof of Theorem 1.13. -/
def helstrom {X : Matrix (Fin D) (Fin D) ℂ} (hX : X.IsHermitian) : POVM D 2 where
  ops := ![hX.posPartSupportProj, 1 - hX.posPartSupportProj]
  posSemidef i := by
    fin_cases i
    · exact hX.posPartSupportProj_posSemidef
    · exact Matrix.le_iff.mp hX.posPartSupportProj_le_one
  sum_eq_one := by simp [Fin.sum_univ_two]

/-- The Helstrom measurement of `X` turns the trace norm of `X` into the sum of the moduli of
its two outcome weights. -/
theorem sum_abs_re_trace_helstrom {X : Matrix (Fin D) (Fin D) ℂ} (hX : X.IsHermitian) :
    ∑ i, |(((helstrom hX).ops i * X).trace).re| = traceNorm X := by
  have hP : (X⁺).PosSemidef := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)
  have hN : (X⁻).PosSemidef := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)
  have hdecomp : X = X⁺ - X⁻ := (CFC.posPart_sub_negPart X hX).symm
  have h0 : ((hX.posPartSupportProj * X).trace).re = ((X⁺).trace).re := by
    rw [hX.posPartSupportProj_mul_self]
  have h1 : (((1 - hX.posPartSupportProj) * X).trace).re = -((X⁻).trace).re := by
    have hX' : (X.trace).re = ((X⁺).trace).re - ((X⁻).trace).re := by
      conv_lhs => rw [hdecomp]
      rw [trace_sub, Complex.sub_re]
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, h0]
    linarith
  have hp := (Complex.nonneg_iff.mp hP.trace_nonneg).1
  have hn := (Complex.nonneg_iff.mp hN.trace_nonneg).1
  simp only [helstrom, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [h0, h1, abs_of_nonneg hp, abs_neg, abs_of_nonneg hn,
    hX.traceNorm_eq_re_trace_posPart_add_negPart]

/-- **Theorem 1.13 (trace-norm distance).** For Hermitian `ρ, σ` (in particular for two
states) the largest total variation distance between the outcome distributions of a
measurement, over measurements with any finite number of outcomes, is
$\tfrac12\lVert\rho-\sigma\rVert_1$; the Helstrom measurement of $\rho-\sigma$ attains it. Thus
the trace-norm distance of Definition 1.12 equals $\tfrac12\lVert\rho-\sigma\rVert_1$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 1.12 and Theorem 1.13. -/
theorem isGreatest_totalVariationDistance_outcomeProb {ρ σ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    IsGreatest {v | ∃ (k : ℕ) (E : POVM D k),
        v = totalVariationDistance (E.outcomeProb ρ) (E.outcomeProb σ)}
      (traceNorm (ρ - σ) / 2) := by
  refine ⟨⟨2, helstrom (hρ.sub hσ), ?_⟩, ?_⟩
  · have h := sum_abs_re_trace_helstrom (hρ.sub hσ)
    simp only [Matrix.mul_sub, trace_sub, Complex.sub_re] at h
    simp only [totalVariationDistance, outcomeProb, h]
  · rintro v ⟨k, E, rfl⟩
    exact E.totalVariationDistance_outcomeProb_le hρ hσ

/-- **Quantum Holevo–Helstrom theorem.** A system is prepared in the state `ρ` or in the state
`σ` with probability one half each. Over all measurements with finitely many outcomes followed
by a (possibly randomized) guess `g` from the outcome, the largest probability of identifying
the state is $\tfrac12+\tfrac12d_{tr}(\rho,\sigma)=\tfrac12+\tfrac14\lVert\rho-\sigma\rVert_1$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Theorem 1.14. -/
theorem isGreatest_guessSuccess {ρ σ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    IsGreatest {v | ∃ (k : ℕ) (E : POVM D k) (g : Fin k → ℝ), (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧
        v = classicalGuessSuccess (E.outcomeProb ρ) (E.outcomeProb σ) g}
      (1 / 2 + traceNorm (ρ - σ) / 4) := by
  have hrw : 1 / 2 + traceNorm (ρ - σ) / 4 = 1 / 2 + traceNorm (ρ - σ) / 2 / 2 := by ring
  rw [hrw]
  constructor
  · set H := helstrom (hρ.sub hσ)
    obtain ⟨⟨g, hg, hval⟩, _⟩ := isGreatest_classicalGuessSuccess (H.sum_outcomeProb hρ1)
      (H.sum_outcomeProb hσ1)
    have htv : totalVariationDistance (H.outcomeProb ρ) (H.outcomeProb σ) =
        traceNorm (ρ - σ) / 2 := by
      have h := sum_abs_re_trace_helstrom (hρ.sub hσ)
      simp only [Matrix.mul_sub, trace_sub, Complex.sub_re] at h
      simp only [totalVariationDistance, outcomeProb]
      exact congrArg (· / 2) h
    exact ⟨2, H, g, hg, by rw [← htv]; exact hval⟩
  · rintro v ⟨k, E, g, hg, rfl⟩
    have h := (isGreatest_classicalGuessSuccess (E.sum_outcomeProb hρ1)
      (E.sum_outcomeProb hσ1)).2 ⟨g, hg, rfl⟩
    have htv := E.totalVariationDistance_outcomeProb_le hρ hσ
    linarith

end POVM
