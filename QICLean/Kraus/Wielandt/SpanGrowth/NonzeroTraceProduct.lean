/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Wielandt.SpanGrowth.CumulativeSpan
import QICLean.Kraus.Wielandt.SpanGrowth.CumulativeToWordSpan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Bound

/-!
# Nonzero Trace Product at Bounded Word Length (Lemma 1)

This file formalizes **Lemma 1** of arXiv:0909.5347
(Sanz, Pérez-García, Wolf, Cirac).

**Paper statement**: "If E_A is primitive, then there exists
K^(n) ∈ S_n(K) with n ≤ D² − d + 1 such that tr(K^(n)) ≠ 0."

We prove both the coarse and sharp versions:

### Coarse results (bound D²):
1. `cumulativeSpan_eq_top_of_wordSpan_eq_top_bound`: Assuming some exact word span is full,
   the cumulative span T_n reaches ⊤ by step D².
2. `exists_nonzero_trace_word`: There exists a word product of
   length ≤ D² with nonzero trace.

### Sharp results (bound D² − dim(S₁) + 1):
3. `cumulativeSpan_eq_top_of_wordSpan_eq_top_sharp`: Assuming some exact word span is full,
   T_{D²−dim(S₁)+1} = M_D(ℂ), where dim(S₁) = krausRank(K).
4. `exists_nonzero_trace_word_sharp`: There exists a word product of
   length ≤ D² − dim(S₁) + 1 with nonzero trace.
5. `exists_nonzero_trace_word_sharp_pos`: The same with a word of positive length.

All three span statements are instances of one dimension count
(`Submodule.eq_top_of_monotone_of_eq_succ`): a monotone chain of subspaces that is the whole
space as soon as it stops growing reaches the whole space after at most as many steps as its
codimension.

The sharp bound uses `dim(S₁(K))` instead of the ambient alphabet size `d`
since `dim(S₁(K)) ≤ d` in general. When the Kraus operators are
linearly independent, `dim(S₁(K)) = d` and the bounds coincide.

## References

- [Sanz, Pérez-García, Wolf, Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347](https://arxiv.org/abs/0909.5347),
  Lemma 1
-/

@[expose] public section

open scoped Matrix

namespace Kraus

variable {ι : Type*} {D : ℕ}

/-! ### The dimension count -/

/-- **The dimension count of Lemma 1** (arXiv:0909.5347, proof of Lemma 1, paragraphs 1–3).
A monotone chain of subspaces `V₀ ≤ V₁ ≤ ⋯` of a finite-dimensional space `M`, which from step
`a` on is all of `M` as soon as `V_n = V_{n+1}`, is all of `M` at step
`a + (dim M − dim V_a)`: until it is full, its dimension grows at every step. -/
theorem _root_.Submodule.eq_top_of_monotone_of_eq_succ {𝕜 M : Type*} [Field 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [FiniteDimensional 𝕜 M] {V : ℕ → Submodule 𝕜 M} (hV : Monotone V) {a : ℕ}
    (hstab : ∀ n, a ≤ n → V n = V (n + 1) → V n = ⊤) :
    V (a + (Module.finrank 𝕜 M - Module.finrank 𝕜 (V a))) = ⊤ := by
  suffices h : ∀ k, V (a + k) = ⊤ ∨
      Module.finrank 𝕜 (V a) + k ≤ Module.finrank 𝕜 (V (a + k)) by
    rcases h (Module.finrank 𝕜 M - Module.finrank 𝕜 (V a)) with h | h
    · exact h
    · refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      have := Submodule.finrank_le (V a)
      omega
  intro k
  induction k with
  | zero => exact Or.inr le_rfl
  | succ k ih =>
    rcases ih with h | h
    · exact Or.inl (eq_top_iff.mpr (h ▸ hV (by omega)))
    · by_cases heq : V (a + k) = V (a + k + 1)
      · exact Or.inl (eq_top_iff.mpr (hstab _ (by omega) heq ▸ hV (by omega)))
      · refine Or.inr ?_
        have hlt : V (a + k) < V (a + k + 1) := lt_of_le_of_ne (hV (by omega)) heq
        have := Submodule.finrank_lt_finrank_of_lt hlt
        rw [show a + (k + 1) = a + k + 1 by omega]
        omega

private theorem finrank_matrix_fin : Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) = D ^ 2 := by
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

/-- Once an exact word span is full, the cumulative span is all of `M_D(ℂ)` as soon as it
stops growing. -/
private theorem cumulativeSpan_eq_top_of_eq_succ (K : ι → Matrix (Fin D) (Fin D) ℂ) {N : ℕ}
    (hN : wordSpan K N = ⊤) {n : ℕ} (h : cumulativeSpan K n = cumulativeSpan K (n + 1)) :
    cumulativeSpan K n = ⊤ :=
  eq_top_iff.mpr <| hN ▸ (wordSpan_le_cumulativeSpan K le_sup_left).trans
    (cumulativeSpan_stable K h _ le_sup_right).le

/-! ### The cumulative span reaches ⊤ by step D² -/

/-- If some exact word span is full, then `cumulativeSpan K (D ^ 2) = ⊤`.

Paper: The dimension-counting argument in Lemma 1 shows that
T_{D²−d+1}(K) = M_D(ℂ). We use the coarser bound D² to avoid
natural number subtraction.
(arXiv:0909.5347, Lemma 1 proof, paragraphs 1-3) -/
theorem cumulativeSpan_eq_top_of_wordSpan_eq_top_bound
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {N : ℕ}
    (hN : wordSpan K N = ⊤) :
    cumulativeSpan K (D ^ 2) = ⊤ := by
  have h := Submodule.eq_top_of_monotone_of_eq_succ (V := cumulativeSpan K) (a := 0)
    (fun _ _ hmn ↦ cumulativeSpan_mono' K hmn)
    fun _ _ ↦ cumulativeSpan_eq_top_of_eq_succ K hN
  rw [finrank_matrix_fin] at h
  exact eq_top_iff.mpr (h ▸ cumulativeSpan_mono' K (by omega))

/-! ### Nonzero trace product exists -/

/-- **Lemma 1** (arXiv:0909.5347), main statement:
Assuming some exact word span is full, there exists a word `w` of length ≤ D² such
that `tr(Kraus.evalWord K w) ≠ 0`.

Paper: "If E_A is primitive, then there exists K^(n) ∈ S_n(K)
with n ≤ D²−d+1 such that tr(K^(n)) ≠ 0."

Deviation: We use the coarser bound D² instead of D²−d+1 to
simplify natural number arithmetic. We assume directly that one exact word span is full.
(arXiv:0909.5347, Lemma 1) -/
theorem exists_nonzero_trace_word [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {N : ℕ}
    (hN : wordSpan K N = ⊤) :
    ∃ w : List ι,
      w.length ≤ D ^ 2 ∧ Matrix.trace (Kraus.evalWord K w) ≠ 0 :=
  exists_nonzero_trace_word_of_cumulativeSpan_eq_top K
    (cumulativeSpan_eq_top_of_wordSpan_eq_top_bound K hN)

/-! ### Sharp bound: D² − dim(S₁) + 1

The sharp version of Lemma 1 tracks that dim(T₁) ≥ dim(S₁(K)) = krausRank(K),
which saves krausRank(K) − 1 steps in the dimension-counting argument. -/

/-- The finrank of the cumulative span at step 1 is at least the finrank of
the word span at step 1. This is `dim(T₁) ≥ dim(S₁) = krausRank(K)`. -/
theorem finrank_cumulativeSpan_one_ge_wordSpan_one (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    Module.finrank ℂ (cumulativeSpan K 1) ≥
    Module.finrank ℂ (wordSpan K 1) :=
  Submodule.finrank_mono (wordSpan_le_cumulativeSpan K le_rfl)

/-- The key step for the sharp bound: if an exact word span is full and
`dim(S₁) = r`, then `cumulativeSpan K (D² − r + 1) = ⊤`.

This is the argument from arXiv:0909.5347, Lemma 1: the dimension of T_n
starts at ≥ r at step 1, and strictly increases at each step until
stabilization. If it doesn't stabilize for D²−r+1 steps past step 0,
the dimension would exceed D².

Paper: "If E_A is primitive, then T_{D²−d+1}(K) = M_D(ℂ)."
We use `dim(S₁)` instead of `d` since in general `dim(S₁) ≤ d` but
`dim(S₁)` is the tight quantity. -/
theorem cumulativeSpan_eq_top_of_wordSpan_eq_top_sharp
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {N : ℕ}
    (hN : wordSpan K N = ⊤) :
    cumulativeSpan K (D ^ 2 - Module.finrank ℂ (wordSpan K 1) + 1) = ⊤ := by
  have h := Submodule.eq_top_of_monotone_of_eq_succ (V := cumulativeSpan K) (a := 1)
    (fun _ _ hmn ↦ cumulativeSpan_mono' K hmn)
    fun _ _ ↦ cumulativeSpan_eq_top_of_eq_succ K hN
  rw [finrank_matrix_fin] at h
  have := finrank_cumulativeSpan_one_ge_wordSpan_one K
  exact eq_top_iff.mpr (h ▸ cumulativeSpan_mono' K (by omega))

/-- **Lemma 1, sharp version** (arXiv:0909.5347):
Assuming some exact word span is full, there exists a word `w` of length
≤ D² − dim(S₁(K)) + 1 such that `tr(Kraus.evalWord K w) ≠ 0`.

Paper: "If E_A is primitive, then there exists K^(n) ∈ S_n(K)
with n ≤ D²−d+1 such that tr(K^(n)) ≠ 0."

We use `dim(S₁(K))` (which equals `krausRank K` in the Wielandt inequality
notation) instead of the ambient alphabet size `d`, since in general
`dim(S₁(K)) ≤ d` and `dim(S₁(K))` is the tight quantity.
(arXiv:0909.5347, Lemma 1) -/
theorem exists_nonzero_trace_word_sharp [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {N : ℕ}
    (hN : wordSpan K N = ⊤) :
    ∃ w : List ι,
      w.length ≤ D ^ 2 - Module.finrank ℂ (wordSpan K 1) + 1 ∧
        Matrix.trace (Kraus.evalWord K w) ≠ 0 :=
  exists_nonzero_trace_word_of_cumulativeSpan_eq_top K
    (cumulativeSpan_eq_top_of_wordSpan_eq_top_sharp K hN)

/-! ### Positive-length nonzero trace word

For positive `D`, the positive-length word products alone span M_D(ℂ) within the
sharp bound. This gives a positive-length word with nonzero trace, which is
needed for the blocking argument in Theorem 1 case (1).

The key insight is that the positive-level cumulative span
`V_n = span{Kraus.evalWord K w : 1 ≤ |w| ≤ n}` satisfies the same growth and
stabilization properties as the full cumulative span `T_n`, so
`V_{D²−d'+1} = M_D(ℂ)` for positive `D`. -/

/-- The span of the evaluated words of length between `1` and `n`. -/
private def posCumulativeSpan (K : ι → Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :
    Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  Submodule.span ℂ {M | ∃ w : List ι, 1 ≤ w.length ∧ w.length ≤ n ∧ M = Kraus.evalWord K w}

private theorem posCumulativeSpan_mono (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    Monotone (posCumulativeSpan K) := fun _ _ hab ↦
  Submodule.span_mono fun _ ⟨w, hw1, hw2, hM⟩ ↦ ⟨w, hw1, hw2.trans hab, hM⟩

private theorem mem_posCumulativeSpan (K : ι → Matrix (Fin D) (Fin D) ℂ) {w : List ι} {n : ℕ}
    (hw1 : 1 ≤ w.length) (hw2 : w.length ≤ n) : Kraus.evalWord K w ∈ posCumulativeSpan K n :=
  Submodule.subset_span ⟨w, hw1, hw2, rfl⟩

private theorem wordSpan_le_posCumulativeSpan (K : ι → Matrix (Fin D) (Fin D) ℂ) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : wordSpan K m ≤ posCumulativeSpan K n :=
  Submodule.span_le.mpr fun _ ⟨σ, hσ⟩ ↦ hσ ▸
    mem_posCumulativeSpan K (by simpa using hm) (by simpa using hmn)

/-- Left multiplication by a Kraus operator maps `V_n` into `V_{n+1}`. -/
private theorem mul_mem_posCumulativeSpan_succ (K : ι → Matrix (Fin D) (Fin D) ℂ) (i : ι)
    {n : ℕ} {x : Matrix (Fin D) (Fin D) ℂ} (hx : x ∈ posCumulativeSpan K n) :
    K i * x ∈ posCumulativeSpan K (n + 1) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, -, hw2, rfl⟩ := h
    exact mem_posCumulativeSpan K (w := i :: w) (by simp) (by simpa using hw2)
  | zero => simp
  | add _ _ _ _ hx hy => rw [Matrix.mul_add]; exact add_mem hx hy
  | smul _ _ _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hx

/-- Once a positive exact word span is full, `V_n` is all of `M_D(ℂ)` as soon as it stops
growing, for `n ≥ 1`. -/
private theorem posCumulativeSpan_eq_top_of_eq_succ (K : ι → Matrix (Fin D) (Fin D) ℂ) {N : ℕ}
    (hN : wordSpan K N = ⊤) (hNpos : 1 ≤ N) {n : ℕ} (hn : 1 ≤ n)
    (h : posCumulativeSpan K n = posCumulativeSpan K (n + 1)) :
    posCumulativeSpan K n = ⊤ := by
  have hword : ∀ w : List ι, 1 ≤ w.length → Kraus.evalWord K w ∈ posCumulativeSpan K n := by
    intro w hw
    induction w with
    | nil => simp at hw
    | cons i w ih =>
      by_cases hle : (i :: w).length ≤ n
      · exact mem_posCumulativeSpan K hw hle
      · have hw' : 1 ≤ w.length := by simp at hle; omega
        exact h ▸ mul_mem_posCumulativeSpan_succ K i (ih hw')
  refine eq_top_iff.mpr (hN ▸ Submodule.span_le.mpr ?_)
  rintro _ ⟨σ, rfl⟩
  exact hword _ (by simpa using hNpos)

/-- **Lemma 1, sharp positive-length version** (arXiv:0909.5347):
For positive `D`, assume a positive exact word span is full. Then there exists a
**positive-length** word `w` with
`|w| ≤ D² − dim(S₁(K)) + 1` such that `tr(Kraus.evalWord K w) ≠ 0`.

This strengthens `exists_nonzero_trace_word_sharp` by additionally requiring
`1 ≤ w.length`, which is needed for the blocking argument in Theorem 1 case (1).

The proof shows that the positive-level cumulative span
`V_{D²−d'+1} = span{Kraus.evalWord K w : 1 ≤ |w| ≤ D²−d'+1}`
equals `M_D(ℂ)`, so it cannot be contained in `ker(trace)`: left multiplication by a Kraus
operator maps `V_n` into `V_{n+1}`, so once `V_n = V_{n+1}` with `n ≥ 1` every
positive-length word lies in `V_n`, and the dimension count applies from step `1`. -/
theorem exists_nonzero_trace_word_sharp_pos [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {N : ℕ}
    (hN : wordSpan K N = ⊤) (hNpos : 1 ≤ N) :
    ∃ (w : List ι),
      1 ≤ w.length ∧
      w.length ≤ D ^ 2 - Module.finrank ℂ (wordSpan K 1) + 1 ∧
        Matrix.trace (Kraus.evalWord K w) ≠ 0 := by
  have h := Submodule.eq_top_of_monotone_of_eq_succ (a := 1) (posCumulativeSpan_mono K)
    fun _ hn ↦ posCumulativeSpan_eq_top_of_eq_succ K hN hNpos hn
  rw [finrank_matrix_fin] at h
  have h1 := Submodule.finrank_mono (wordSpan_le_posCumulativeSpan K le_rfl le_rfl)
  have htop : posCumulativeSpan K (D ^ 2 - Module.finrank ℂ (wordSpan K 1) + 1) = ⊤ :=
    eq_top_iff.mpr (h ▸ posCumulativeSpan_mono K (by omega))
  by_contra hall
  push Not at hall
  have hvanish : Set.EqOn (Matrix.traceLinearMap (Fin D) ℂ ℂ) (0 : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ)
      {M | ∃ w : List ι, 1 ≤ w.length ∧
        w.length ≤ D ^ 2 - Module.finrank ℂ (wordSpan K 1) + 1 ∧ M = Kraus.evalWord K w} := by
    rintro _ ⟨w, hw1, hw2, rfl⟩
    exact hall w hw1 hw2
  have htr := LinearMap.eqOn_span hvanish (htop ▸ Submodule.mem_top :
    (1 : Matrix (Fin D) (Fin D) ℂ) ∈ posCumulativeSpan K _)
  simp only [Matrix.traceLinearMap_apply, LinearMap.zero_apply, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_eq_zero] at htr
  exact NeZero.ne D htr

end Kraus
