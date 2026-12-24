/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Irreducible.Growth.Exponential
public import Mathlib.Tactic.TFAE
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.Irreducible.Growth.KernelDescent
import QICLean.Channel.Irreducible.Growth.Preservation

/-!
# Growth conditions for irreducible positive maps (Wolf Theorem 6.2, items 2–4)

This module packages the four equivalent characterizations of an irreducible
positive map $E$ on $M_D(\mathbb{C})$ from Wolf's Theorem 6.2, including the
orthogonal-trace condition (item 4) and the headline `wolf_theorem_6_2_tfae`
at the source's positive-map scope.

* **Item 2** — Growth condition: $(\mathrm{id} + E)^{D - 1}(A) > 0$ for every
  nonzero PSD matrix $A$, together with the underlying structural lemma on the
  support projection and strict kernel decrease.
* **Item 3** — Exponential condition: $\exp(tE)(A) > 0$ for every $t > 0$ and
  every nonzero PSD $A$, and its logical equivalence with irreducibility.
* **Item 4** — Orthogonal trace condition: every pair of nonzero PSD matrices
  $A$, $B$ with $\operatorname{tr}(BA) = 0$ admits an iterate $E^t(A)$ with
  $1 \leq t \leq D - 1$ and $\operatorname{tr}(B \cdot E^t(A)) > 0$.

The proof is organized across three supporting sub-modules plus this file:

* `QICLean.Channel.Irreducible.Growth.Preservation` — preservation lemmas for
  `id + E` and `E^n` under positivity, plus the binomial expansion of
  `(id + E)^n`.
* `QICLean.Channel.Irreducible.Growth.KernelDescent` — the structural
  `posDef_of_ker_subset_irreducible` lemma and kernel-dimension induction
  yielding `growth_posDef_of_irreducible`.
* `QICLean.Channel.Irreducible.Growth.Exponential` — normed-algebra setup and
  `exp_posDef_of_irreducible`,
  `irreducible_iff_exp_posDef_forall_of_positive`.

## Main statements

* `orthogonal_trace_pos_of_growth` — Wolf's implication `(2) → (4)`.
* `orthogonal_trace_pos_of_irreducible` — Wolf Theorem 6.2, item 4.
* `irreducible_of_orthogonal_trace_pos_forall` — Wolf's implication `(4) → (1)`.
* `wolf_theorem_6_2_tfae` — all four source conditions are equivalent.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 6.2,
  Theorem 6.2][Wolf2012QChannels]

## Tags

irreducible, positive map, growth condition, exponential, Wolf theorem
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators
open Matrix Finset

variable {D : ℕ}

/-! ## Orthogonal trace condition (Wolf Theorem 6.2, item 4) -/

section OrthogonalTrace

/-- **Wolf Theorem 6.2, `(2) → (4)`.**  If the growth matrix
`(id + E)^(D - 1) A` is positive definite, then every nonzero positive
semidefinite `B` orthogonal to `A` has positive trace overlap with some
`E^t A`, where `1 ≤ t ≤ D - 1`.

The proof is Wolf's binomial expansion and uses only positivity of `E`. -/
theorem orthogonal_trace_pos_of_growth
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hE : IsPositiveMap E)
    (A B : Matrix (Fin D) (Fin D) ℂ)
    (hA : A.PosSemidef)
    (hGrowth :
      ((((LinearMap.id : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) + E) ^ (D - 1)) A).PosDef)
    (hB : B.PosSemidef) (hB_ne : B ≠ 0)
    (horth : Matrix.trace (B * A) = 0) :
    ∃ t : ℕ, 0 < t ∧ t ≤ D - 1 ∧ 0 < Matrix.trace (B * ((E ^ t) A)) := by
  classical
  let T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) := LinearMap.id + E
  let n : ℕ := D - 1
  have h_growth : ((T ^ n) A).PosDef := by
    simpa only [T, n] using hGrowth
  have htrace_growth : 0 < Matrix.trace (B * ((T ^ n) A)) :=
    hB.trace_mul_pos_of_ne_zero_of_posDef hB_ne h_growth
  have h_expand :
      (T ^ n) A = ∑ k ∈ Finset.range (n + 1), n.choose k • ((E ^ k) A) := by
    simpa only [nsmul_eq_mul] using idPlusE_pow_apply_eq_sum (E := E) (n := n) A
  let f : Matrix (Fin D) (Fin D) ℂ →+ ℂ :=
    (Matrix.traceAddMonoidHom (Fin D) ℂ).comp (Matrix.addMonoidHomMulLeft B)
  have hf_apply : ∀ X : Matrix (Fin D) (Fin D) ℂ, f X = Matrix.trace (B * X) := by
    intro X
    rfl
  have htrace_expand :
      Matrix.trace (B * ((T ^ n) A)) =
        ∑ k ∈ Finset.range (n + 1), n.choose k • Matrix.trace (B * ((E ^ k) A)) := by
    rw [h_expand]
    change f (∑ k ∈ Finset.range (n + 1), n.choose k • ((E ^ k) A)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [map_nsmul, hf_apply]
  by_contra hno
  have hterm_zero :
      ∀ t ∈ Finset.range (n + 1), Matrix.trace (B * ((E ^ t) A)) = 0 := by
    intro t ht
    by_cases ht0 : t = 0
    · simpa only [ht0, pow_zero, one_apply_eq_self] using horth
    · have ht_pos : 0 < t := Nat.pos_iff_ne_zero.mpr ht0
      have ht_le : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hterm_nonneg : 0 ≤ Matrix.trace (B * ((E ^ t) A)) :=
        Matrix.PosSemidef.trace_mul_nonneg hB (iterate_posSemidef hE hA t)
      have hterm_not_pos : ¬ 0 < Matrix.trace (B * ((E ^ t) A)) := by
        intro hpos
        exact hno ⟨t, ht_pos, ht_le, hpos⟩
      rcases RCLike.nonneg_iff.mp hterm_nonneg with ⟨hre_nonneg, him_zero⟩
      have h_re_not_pos : ¬ 0 < (Matrix.trace (B * ((E ^ t) A))).re := by
        intro hre_pos
        exact hterm_not_pos (RCLike.pos_iff.2 ⟨hre_pos, him_zero⟩)
      have h_re_le : (Matrix.trace (B * ((E ^ t) A))).re ≤ 0 := le_of_not_gt h_re_not_pos
      have h_re_zero : (Matrix.trace (B * ((E ^ t) A))).re = 0 :=
        le_antisymm h_re_le hre_nonneg
      exact Complex.ext h_re_zero him_zero
  have hsum_zero :
      ∑ k ∈ Finset.range (n + 1), n.choose k • Matrix.trace (B * ((E ^ k) A)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k hk
    simp [hterm_zero k hk]
  have : Matrix.trace (B * ((T ^ n) A)) = 0 := by
    rw [htrace_expand, hsum_zero]
  exact (ne_of_gt htrace_growth) this

/-- Wolf Theorem 6.2, `(1) → (4)`, at the source's positive-map scope. -/
theorem orthogonal_trace_pos_of_irreducible
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hE : IsPositiveMap E) (hIrr : IsIrreducibleMap E)
    (A B : Matrix (Fin D) (Fin D) ℂ)
    (hA : A.PosSemidef) (hA_ne : A ≠ 0)
    (hB : B.PosSemidef) (hB_ne : B ≠ 0)
    (horth : Matrix.trace (B * A) = 0) :
    ∃ t : ℕ, 0 < t ∧ t ≤ D - 1 ∧ 0 < Matrix.trace (B * ((E ^ t) A)) :=
  orthogonal_trace_pos_of_growth E hE A B hA
    (growth_posDef_of_irreducible E hE hIrr A hA hA_ne) hB hB_ne horth

/-- Wolf Theorem 6.2, `(4) → (1)`: the orthogonal trace-connectivity
condition implies irreducibility.  If a proper nonzero projection `P`
preserved a corner, then every iterate `E^t P` would remain in that corner,
so its trace overlap with `1 - P` would vanish. -/
theorem irreducible_of_orthogonal_trace_pos_forall
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hTrace :
      ∀ A B : Matrix (Fin D) (Fin D) ℂ,
        A.PosSemidef → A ≠ 0 → B.PosSemidef → B ≠ 0 →
        Matrix.trace (B * A) = 0 →
        ∃ t : ℕ, 0 < t ∧ t ≤ D - 1 ∧ 0 < Matrix.trace (B * ((E ^ t) A))) :
    IsIrreducibleMap E := by
  intro P hP hP_invariant
  by_cases hP_zero : P = 0
  · exact Or.inl hP_zero
  by_cases hP_one : P = 1
  · exact Or.inr hP_one
  exfalso
  have hP_psd : P.PosSemidef := isOrthogonalProjection_posSemidef hP
  have hP_compl_psd : (1 - P).PosSemidef :=
    isOrthogonalProjection_posSemidef hP.one_sub
  have hP_compl_ne : 1 - P ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hP_one)
  have horth : Matrix.trace ((1 - P) * P) = 0 := by
    rw [IsIdempotentElem.one_sub_mul_self hP.2, Matrix.trace_zero]
  obtain ⟨t, _ht_pos, _ht_le, ht_trace_pos⟩ :=
    hTrace P (1 - P) hP_psd hP_zero hP_compl_psd hP_compl_ne horth
  have hiterate_supported :
      ∀ n : ℕ, P * ((E ^ n) P) * P = (E ^ n) P := by
    intro n
    induction n with
    | zero => simp only [pow_zero, one_apply_eq_self, hP.2]
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp]
        simpa only [ih] using hP_invariant ((E ^ n) P)
  have hcomplement_mul : (1 - P) * ((E ^ t) P) = 0 := by
    calc
      (1 - P) * ((E ^ t) P) = (1 - P) * (P * ((E ^ t) P) * P) := by
        rw [hiterate_supported t]
      _ = ((1 - P) * P) * (((E ^ t) P) * P) := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [IsIdempotentElem.one_sub_mul_self hP.2, Matrix.zero_mul]
  have ht_trace_zero : Matrix.trace ((1 - P) * ((E ^ t) P)) = 0 := by
    rw [hcomplement_mul, Matrix.trace_zero]
  exact (ne_of_gt ht_trace_pos) ht_trace_zero

end OrthogonalTrace

/-! ## Four-way equivalence (Wolf Theorem 6.2) -/

/-- **Wolf Theorem 6.2 (irreducible positive maps).**  For a positive linear
map `E` on `M_D(ℂ)`, the following four source conditions are equivalent:

1. `E` has no nontrivial invariant projection;
2. `(id + E)^(D - 1) A` is positive definite for every nonzero `A ≥ 0`;
3. `exp(tE) A` is positive definite for every `t > 0` and nonzero `A ≥ 0`;
4. every orthogonal pair of nonzero positive semidefinite matrices `A, B`
   has positive trace overlap `tr(B E^t(A))` for some `1 ≤ t ≤ D - 1`.

The proof follows Wolf's implication graph
`(1) → (2) → (3) → (1)` and `(2) → (4) → (1)`.  Complete positivity is not
assumed. -/
theorem wolf_theorem_6_2_tfae
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hE : IsPositiveMap E) :
    List.TFAE [
      IsIrreducibleMap E,
      ∀ A : Matrix (Fin D) (Fin D) ℂ, A.PosSemidef → A ≠ 0 →
        ((((LinearMap.id : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) + E) ^ (D - 1)) A).PosDef,
      ∀ t : ℝ, 0 < t → ∀ A : Matrix (Fin D) (Fin D) ℂ, A.PosSemidef → A ≠ 0 →
        ((NormedSpace.exp ((endEquiv (D := D)) ((t : ℂ) • E))) A).PosDef,
      ∀ A B : Matrix (Fin D) (Fin D) ℂ,
        A.PosSemidef → A ≠ 0 → B.PosSemidef → B ≠ 0 →
        Matrix.trace (B * A) = 0 →
        ∃ t : ℕ, 0 < t ∧ t ≤ D - 1 ∧ 0 < Matrix.trace (B * ((E ^ t) A))] := by
  tfae_have h12 : 1 → 2 := by
    intro hIrr A hA hA_ne
    exact growth_posDef_of_irreducible E hE hIrr A hA hA_ne
  tfae_have h23 : 2 → 3 := by
    intro hGrowth t ht A hA hA_ne
    exact exp_posDef_of_growth E hE A hA hA_ne (hGrowth A hA hA_ne) ht
  tfae_have h31 : 3 → 1 := by
    exact irreducible_of_exp_posDef_forall E
  tfae_have h24 : 2 → 4 := by
    intro hGrowth A B hA hA_ne hB hB_ne horth
    exact orthogonal_trace_pos_of_growth E hE A B hA
      (hGrowth A hA hA_ne) hB hB_ne horth
  tfae_have h41 : 4 → 1 := by
    exact irreducible_of_orthogonal_trace_pos_forall E
  tfae_finish
