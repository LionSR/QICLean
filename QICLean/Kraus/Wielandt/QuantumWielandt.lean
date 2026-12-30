/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Injectivity
public import QICLean.Kraus.Wielandt.PrimitiveCriterion
public import QICLean.Kraus.Wielandt.SpanGrowth.EigenvectorSpreading
import QICLean.Spectral.Eigenvalue.NonzeroTraceEigenvalue
import QICLean.Kraus.Blocking
import QICLean.Kraus.Wielandt.RectangularSpan.Universality
import QICLean.Kraus.Wielandt.SpanGrowth.InvertibleWordSpan
import QICLean.Kraus.Wielandt.SpanGrowth.NonzeroTraceProduct
import QICLean.Kraus.Wielandt.SpanGrowth.VectorToMatrixSpan
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Data.Nat.Log
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive

/-!
# Wolf's quantum Wielandt inequality

This file packages the two precursor lemmas and all three bounds in Wolf,
Theorem 6.9, for a trace-preserving finite Kraus family whose Kraus map is
irreducible and primitive. The latter conjunction is Wolf's primitive-channel
hypothesis; `IsPrimitive` alone records only the peripheral-spectrum clause in
QICLean. The finite Kraus representation supplies complete positivity.

The proof follows the notation and route of the source. The exact word spans
`Kraus.wordSpan K n` are Wolf's spaces \(K_n\), `Kraus.krausRank K` is the
dimension \(k=\dim K_1\), and `Kraus.wielandtIndex K` is the least threshold
\(q\) from Theorem 6.8(3). For the general bound, a nonzero-trace word of
length \(n\le D^2-k+1\) is made into a generator of the blocked family; the
invertible and noninvertible branches then both give a full blocked word span
at length \(D^2\).

Source: `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines
1001--1108; Sanz--Pérez-García--Wolf--Cirac, arXiv:0909.5347, Lemmas 1--2
and Theorem 1.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators
open Matrix Module

namespace Kraus

variable {ι : Type*} {D : ℕ}

/-- The Kraus rank \(k\) of a finite family is the dimension of its one-letter
span \(K_1\). This agrees with the minimal number of Kraus operators after
removing linear dependencies.

Source: Wolf, Theorem 6.9; arXiv:0909.5347, Theorem 1. -/
noncomputable def krausRank (K : ι → Matrix (Fin D) (Fin D) ℂ) : ℕ :=
  finrank ℂ (wordSpan K 1)

/-- Counting words after removing linearly dependent letters gives an intrinsic
dimension bound, even for a family indexed by an infinite type. -/
theorem wordSpan_finrank_le_krausRank_pow (K : ι → Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :
    finrank ℂ (wordSpan K n) ≤ krausRank K ^ n := by
  obtain ⟨B, _, hB, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range K)
  have heq : wordSpan K n = wordSpan B n := by
    induction n with
    | zero => simp
    | succ m ih => rw [wordSpan_succ K m, wordSpan_succ B m, ih, wordSpan_one K, wordSpan_one B, hB]
  rw [heq, wordSpan]
  refine (finrank_range_le_card _).trans_eq ?_
  rw [krausRank, wordSpan_one]
  simp

/-- A full span at length `n` needs at least `D²` words in any basis of letters. -/
theorem sq_le_krausRank_pow_of_wordSpan_eq_top (K : ι → Matrix (Fin D) (Fin D) ℂ)
    {n : ℕ} (hn : wordSpan K n = ⊤) : D ^ 2 ≤ krausRank K ^ n := by
  have h := wordSpan_finrank_le_krausRank_pow K n
  rw [hn, finrank_top] at h
  simpa [finrank_matrix, sq] using h

/-- In dimension at least two, no single line of matrices generates a normal family. -/
theorem IsNormal.two_le_krausRank {K : ι → Matrix (Fin D) (Fin D) ℂ}
    (hK : IsNormal K) (hD : 2 ≤ D) : 2 ≤ krausRank K := by
  obtain ⟨n, _, hn⟩ := hK
  by_contra! h
  have hle := (sq_le_krausRank_pow_of_wordSpan_eq_top K hn).trans
    (Nat.pow_le_pow_left (show krausRank K ≤ 1 by omega) n)
  rw [one_pow] at hle
  exact (by nlinarith : 1 < D ^ 2).not_ge hle

/-- The quantum Wielandt index is the least threshold `q` such that every
word span `K_m` with `m ≥ q` is the full matrix algebra. This is the minimal
`q` in Wolf, Theorem 6.8(3), used in Theorem 6.9. The source interpretation
applies when the word spans are eventually full, as assumed below. -/
noncomputable def wielandtIndex
    (K : ι → Matrix (Fin D) (Fin D) ℂ) : ℕ :=
  sInf {q : ℕ | HasFullWordSpanFrom K q}

/-- Eventual full word span makes the quantum Wielandt index an admissible
threshold. -/
theorem hasFullWordSpanFrom_wielandtIndex
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hFull : IsNormal K) :
    HasFullWordSpanFrom K (wielandtIndex K) := by
  have hNonempty : {q : ℕ | HasFullWordSpanFrom K q}.Nonempty := by
    obtain ⟨q, hq⟩ :=
      (isNormal_iff_exists_hasFullWordSpanFrom K).mp hFull
    exact ⟨q, hq⟩
  exact Nat.sInf_mem hNonempty

/-- The ceiling logarithm gives a necessary word length in terms of Kraus rank. -/
theorem clog_le_wielandtIndex (K : ι → Matrix (Fin D) (Fin D) ℂ) (hK : IsNormal K) :
    Nat.clog (krausRank K) (D ^ 2) ≤ wielandtIndex K :=
  Nat.clog_le_of_le_pow (sq_le_krausRank_pow_of_wordSpan_eq_top K
    (hasFullWordSpanFrom_wielandtIndex K hK _ le_rfl))

/-- The quantum Wielandt index is no larger than any admissible threshold. -/
theorem wielandtIndex_minimal
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {q : ℕ}
    (hq : HasFullWordSpanFrom K q) :
    wielandtIndex K ≤ q := by
  exact Nat.sInf_le hq

/-- For a trace-preserving family, one full word span supplies an admissible
threshold and hence an upper bound on the quantum Wielandt index. -/
theorem wielandtIndex_le_of_wordSpan_eq_top_of_isTP [Fintype ι]
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hTP : IsTP K)
    {q : ℕ} (hq : wordSpan K q = ⊤) :
    wielandtIndex K ≤ q := by
  exact wielandtIndex_minimal K fun m hqm =>
    wordSpan_eq_top_of_ge_of_isTP K hTP hq hqm

private theorem isNormal_oneStepAugment
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : X ∈ wordSpan K 1)
    (hFull : IsNormal K) :
    IsNormal (oneStepAugment K X) := by
  obtain ⟨n, hnpos, hn⟩ := hFull
  exact ⟨n, hnpos, by simpa only [IsNBlkInjective, wordSpan_oneStepAugment_eq K hX n] using hn⟩

/-! ## Wolf's precursor lemmas -/

/-- **Lemma 2(a), finite-Kraus form.**

Suppose the exact word spans of `K` are eventually the full matrix algebra. If
`φ` is a nonzero eigenvector of `K i₀` with nonzero eigenvalue `μ`, then the
length-`D - 1` word images of `φ` span `ℂ^D`.

Paper: arXiv:0909.5347, Lemma 2(a); Wolf, Chapter 6. -/
theorem vectorSpreadSpan_eq_top_of_isNormal_of_eigenvector
    [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hFull : IsNormal K)
    (φ : Fin D → ℂ) (hφ : φ ≠ 0)
    (i₀ : ι) (μ : ℂ) (hμ : μ ≠ 0)
    (heig : K i₀ *ᵥ φ = μ • φ) :
    vectorSpreadSpan K φ (D - 1) = ⊤ := by
  obtain ⟨N, -, hN⟩ := hFull
  replace hN : wordSpan K N = ⊤ := hN
  have hCum : cumulativeSpan K N = ⊤ := by
    rw [eq_top_iff]
    exact hN.ge.trans (wordSpan_le_cumulativeSpan K (le_refl N))
  have hCumVec : cumulativeVectorSpan K φ (D - 1) = ⊤ :=
    eigenvector_spreading_of_cumulativeSpan_eq_top K φ hφ hCum
  exact
    vectorSpreadSpan_eq_top_of_cumulativeVectorSpan_eq_top_of_eigenvector
      K φ (D - 1) i₀ μ hμ heig hCumVec

/-- **Wolf, Lemma 6.2, primitive-channel form.** A primitive quantum channel
with Kraus rank `k` has a positive-length Kraus word of length at most
`D² - k + 1` whose trace is nonzero.

Source: `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines
1001--1016; arXiv:0909.5347, Lemma 1. -/
theorem wolf_lemma_6_2 [Fintype ι] [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : IsTP K)
    (hIrr : IsIrreducibleMap (mapLM K))
    (hPrim : IsPrimitive (mapLM K)) :
    ∃ w : List ι,
      1 ≤ w.length ∧
      w.length ≤ D ^ 2 - krausRank K + 1 ∧
      Matrix.trace (evalWord K w) ≠ 0 := by
  have hFull :=
    isNormal_of_isIrreducibleMap_of_isPrimitive K hTP hIrr hPrim
  obtain ⟨N, hNpos, hN⟩ := hFull
  simpa only [krausRank] using exists_nonzero_trace_word_sharp_pos K hN hNpos

/-- **Wolf, Lemma 6.3, primitive-channel form.** If a Kraus operator has a
nonzero eigenvalue `μ` with eigenvector `φ`, then its length-`D - 1` word
images span the vector space. If that operator is noninvertible, every
`|φ⟩⟨ψ|` belongs to `K_{D²-D+1}`.

Source: `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines
1018--1067; arXiv:0909.5347, Lemma 2. -/
theorem wolf_lemma_6_3 [Fintype ι] [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : IsTP K)
    (hIrr : IsIrreducibleMap (mapLM K))
    (hPrim : IsPrimitive (mapLM K))
    (i₀ : ι) {μ : ℂ} {φ : Fin D → ℂ}
    (hμ : μ ≠ 0) (hφ : φ ≠ 0) (heig : K i₀ *ᵥ φ = μ • φ) :
    vectorSpreadSpan K φ (D - 1) = ⊤ ∧
      (¬ IsUnit (K i₀) →
        ∀ ψ : Fin D → ℂ,
          vecMulVec φ ψ ∈ wordSpan K (D ^ 2 - D + 1)) := by
  have hFull :=
    isNormal_of_isIrreducibleMap_of_isPrimitive K hTP hIrr hPrim
  exact ⟨vectorSpreadSpan_eq_top_of_isNormal_of_eigenvector
      K hFull φ hφ i₀ μ hμ heig,
    fun hNotInv =>
      vecMulVec_eigenvector_mem_wordSpan_of_isNormal
        K i₀ hFull (fun h => hNotInv (Matrix.isUnit_mulVecLin_iff.mp h)) hμ heig⟩

/-! ## Exact-span forms of the three bounds -/

/-- Start the invertible-element bound at any measured word length.
Once the span contains an invertible generator every further step
removes at least one missing dimension, until the space is full. -/
theorem wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit_at
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hFull : IsNormal K)
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : X ∈ wordSpan K 1) (hInv : IsUnit X) (n : ℕ) :
    wordSpan K (n + (D ^ 2 - finrank ℂ (wordSpan K n))) = ⊤ := by
  have hu : IsUnit (oneStepAugment K X none) := by simpa only [oneStepAugment_none] using hInv
  have h := wordSpan_eq_top_of_isNormal_of_isUnit_at _ none hu
    (isNormal_oneStepAugment K hX hFull) n
  rw [wordSpan_oneStepAugment_eq K hX n, wordSpan_oneStepAugment_eq K hX] at h
  exact h

/-- A posteriori bound on the Wielandt index in terms of a single
exact-length word dimension. -/
theorem wielandtIndex_le_of_isUnit_at
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (hFull : IsNormal K)
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : X ∈ wordSpan K 1) (hInv : IsUnit X)
    {n : ℕ} (hn : 0 < n) :
    wielandtIndex K ≤ n + (D ^ 2 - finrank ℂ (wordSpan K n)) :=
  wielandtIndex_minimal K fun _ h ↦ isNBlkInjective_of_le (by omega)
    (wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit_at K hFull hX hInv n) h

/-- The invertible branch of Wolf, Theorem 6.9: if `K₁` contains an
invertible element, then `K_{D²-k+1}` is the full matrix algebra. -/
theorem wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hFull : IsNormal K)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X ∈ wordSpan K 1) (hInv : IsUnit X) :
    wordSpan K (D ^ 2 - krausRank K + 1) = ⊤ := by
  rw [Nat.add_comm]
  exact wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit_at K hFull hX hInv 1

/-- The nonzero-eigenvalue branch of Wolf, Theorem 6.9: if `K₁` contains
an element with a nonzero eigenvalue, then `K_{D²}` is the full matrix
algebra. -/
theorem wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue
    [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hFull : IsNormal K)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X ∈ wordSpan K 1)
    {μ : ℂ} {φ : Fin D → ℂ}
    (hμ : μ ≠ 0) (hφ : φ ≠ 0) (heig : X *ᵥ φ = μ • φ) :
    wordSpan K (D ^ 2) = ⊤ := by
  by_cases hInv : IsUnit X
  · have hRank : 0 < krausRank K := finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨X, hX⟩, fun h ↦ hInv.ne_zero (congrArg Subtype.val h)⟩
    exact isNBlkInjective_of_le (Nat.succ_pos _)
      (wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit K hFull hX hInv)
      (by
        have : 0 < D ^ 2 := pow_pos (NeZero.pos D) _
        omega)
  · let B := oneStepAugment K X
    have hFullB : IsNormal B := isNormal_oneStepAugment K hX hFull
    have heigB : B none *ᵥ φ = μ • φ := heig
    have hNotInvB : ¬ IsUnit (toLin' (B none)) := by
      intro h
      apply hInv
      have h' : IsUnit (B none) := Matrix.isUnit_mulVecLin_iff.mp h
      simpa only [B, oneStepAugment_none] using h'
    have hVec : vectorSpreadSpan B φ (D - 1) = ⊤ :=
      vectorSpreadSpan_eq_top_of_isNormal_of_eigenvector
        B hFullB φ hφ none μ hμ heigB
    have hRankOne : ∀ ψ : Fin D → ℂ,
        vecMulVec φ ψ ∈ wordSpan B (D ^ 2 - D + 1) :=
      vecMulVec_eigenvector_mem_wordSpan_of_isNormal
        B none hFullB hNotInvB hμ heigB
    have hAssembly :=
      wordSpan_eq_top_of_vectorSpreadSpan_eq_top_of_rankOneBasis
        B φ hVec (fun j => hRankOne (Pi.single j 1))
    have hDpos : 0 < D := NeZero.pos D
    have hDleSq : D ≤ D ^ 2 := by
      nlinarith
    have hLength : (D - 1) + (D ^ 2 - D + 1) = D ^ 2 := by
      omega
    rw [hLength] at hAssembly
    change wordSpan (oneStepAugment K X) (D ^ 2) = ⊤ at hAssembly
    rw [wordSpan_oneStepAugment_eq K hX] at hAssembly
    exact hAssembly

/-! ## Bounds on Wolf's minimal threshold -/

/-- Wolf, Theorem 6.9(2): the presence of an invertible element in `K₁`
gives `q ≤ D²-k+1`. -/
theorem wielandtIndex_le_of_mem_wordSpan_one_of_isUnit
    [Fintype ι] [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : IsTP K)
    (hIrr : IsIrreducibleMap (mapLM K))
    (hPrim : IsPrimitive (mapLM K))
    {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X ∈ wordSpan K 1) (hInv : IsUnit X) :
    wielandtIndex K ≤ D ^ 2 - krausRank K + 1 := by
  have hFull :=
    isNormal_of_isIrreducibleMap_of_isPrimitive K hTP hIrr hPrim
  exact wielandtIndex_le_of_wordSpan_eq_top_of_isTP K hTP
    (wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit K hFull hX hInv)

/-- Wolf, Theorem 6.9(3): the presence of an element in `K₁` with a
nonzero eigenvalue gives `q ≤ D²`. -/
theorem wielandtIndex_le_of_mem_wordSpan_one_of_nonzero_eigenvalue
    [Fintype ι] [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : IsTP K)
    (hIrr : IsIrreducibleMap (mapLM K))
    (hPrim : IsPrimitive (mapLM K))
    {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X ∈ wordSpan K 1)
    {μ : ℂ} {φ : Fin D → ℂ}
    (hμ : μ ≠ 0) (hφ : φ ≠ 0) (heig : X *ᵥ φ = μ • φ) :
    wielandtIndex K ≤ D ^ 2 := by
  have hFull :=
    isNormal_of_isIrreducibleMap_of_isPrimitive K hTP hIrr hPrim
  exact wielandtIndex_le_of_wordSpan_eq_top_of_isTP K hTP
    (wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue
      K hFull hX hμ hφ heig)

/-- Wolf, Theorem 6.9(1): every primitive quantum channel satisfies
`q ≤ (D²-k+1)D²`. -/
theorem wielandtIndex_le_general [Fintype ι] [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : IsTP K)
    (hIrr : IsIrreducibleMap (mapLM K))
    (hPrim : IsPrimitive (mapLM K)) :
    wielandtIndex K ≤ (D ^ 2 - krausRank K + 1) * D ^ 2 := by
  have hFull :=
    isNormal_of_isIrreducibleMap_of_isPrimitive K hTP hIrr hPrim
  obtain ⟨w, hwpos, hwlen, hwtr⟩ := wolf_lemma_6_2 K hTP hIrr hPrim
  obtain ⟨μ, φ, hμ, hφ, heig⟩ :=
    exists_eigenvector_of_trace_ne_zero (evalWord K w) hwtr
  let B := block K w.length
  have hFullB : IsNormal B := hFull.block hwpos
  let i₀ : Fin w.length → ι := w.get
  have hBi : B i₀ = evalWord K w := by
    simp only [B, i₀, block_apply, List.ofFn_get]
  have heigB : B i₀ *ᵥ φ = μ • φ := by
    rw [hBi]
    exact heig
  have hBtop : wordSpan B (D ^ 2) = ⊤ :=
    wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue
      B hFullB (apply_mem_wordSpan_one B i₀) hμ hφ heigB
  have hKtop : wordSpan K (D ^ 2 * w.length) = ⊤ := by
    rw [wordSpan_block] at hBtop
    exact hBtop
  have hIndex : wielandtIndex K ≤ D ^ 2 * w.length :=
    wielandtIndex_le_of_wordSpan_eq_top_of_isTP K hTP hKtop
  calc
    wielandtIndex K ≤ D ^ 2 * w.length := hIndex
    _ ≤ D ^ 2 * (D ^ 2 - krausRank K + 1) :=
      Nat.mul_le_mul_left _ hwlen
    _ = (D ^ 2 - krausRank K + 1) * D ^ 2 := by
      rw [Nat.mul_comm]

/-- **Wolf, Theorem 6.9 (quantum Wielandt inequality).** For the minimal
threshold `q` in Theorem 6.8(3), the general bound is
`q ≤ (D²-k+1)D²`; an invertible element of `K₁` improves this to
`q ≤ D²-k+1`; and an element of `K₁` with a nonzero eigenvalue gives
`q ≤ D²`.

Source: `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines
1069--1108; arXiv:0909.5347, Theorem 1. -/
theorem wolf_theorem_6_9 [Fintype ι] [NeZero D]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : IsTP K)
    (hIrr : IsIrreducibleMap (mapLM K))
    (hPrim : IsPrimitive (mapLM K)) :
    wielandtIndex K ≤ (D ^ 2 - krausRank K + 1) * D ^ 2 ∧
      ((∃ X, X ∈ wordSpan K 1 ∧ IsUnit X) →
        wielandtIndex K ≤ D ^ 2 - krausRank K + 1) ∧
      ((∃ (X : Matrix (Fin D) (Fin D) ℂ) (μ : ℂ) (φ : Fin D → ℂ),
          X ∈ wordSpan K 1 ∧ μ ≠ 0 ∧ φ ≠ 0 ∧ X *ᵥ φ = μ • φ) →
        wielandtIndex K ≤ D ^ 2) := by
  refine ⟨wielandtIndex_le_general K hTP hIrr hPrim, ?_, ?_⟩
  · rintro ⟨X, hX, hInv⟩
    exact wielandtIndex_le_of_mem_wordSpan_one_of_isUnit
      K hTP hIrr hPrim hX hInv
  · rintro ⟨X, μ, φ, hX, hμ, hφ, heig⟩
    exact wielandtIndex_le_of_mem_wordSpan_one_of_nonzero_eigenvalue
      K hTP hIrr hPrim hX hμ hφ heig

end Kraus
