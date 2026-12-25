/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceNorm.OffDiagonalHermitianDouble
public import QICLean.Analysis.TraceNorm.UnitDyadTesting
public import QICLean.Channel.Basic
public import QICLean.Channel.Positive.TraceMemoryReplacement

/-!
# The induced trace norm of super-operators

For a complex-linear map `T` between full matrix algebras on arbitrary finite index types,
the induced trace norm is
$$\lVert T\rVert_{1\to1}=\sup_{X\ne0}\frac{\lVert T(X)\rVert_1}{\lVert X\rVert_1}.$$
On `Fin`-indexed algebras it is the norm `Matrix.inducedTraceNorm` of
`QICLean/Channel/Positive/TraceMemoryReplacement.lean`; the definition here allows the
product index types that appear when a map is tensored with an identity.

## Main definitions

* `Matrix.superopTraceNorm` — the induced trace norm $\lVert T\rVert_{1\to1}$.

## Main results

* `Matrix.superopTraceNorm_eq_inducedTraceNorm` — agreement with `Matrix.inducedTraceNorm`.
* `Matrix.rectangularTraceNorm_map_le_superopTraceNorm` — $\lVert T(X)\rVert_1\le
  \lVert T\rVert_{1\to1}\lVert X\rVert_1$.
* `Matrix.superopTraceNorm_le_iff_unit_dyads` — the supremum may be taken over the
  rank-one inputs $|\psi\rangle\langle\phi|$ with unit vectors (Eq. (2.3)).
* `Matrix.superopTraceNorm_add_le`, `Matrix.superopTraceNorm_comp_le` — the triangle
  inequality and submultiplicativity (Properties 1 and 2).
* `Matrix.rectangularTraceNorm_map_le_of_isKrausCP` — a completely positive
  trace-preserving map does not increase the trace norm of any matrix, Hermitian or not.
* `Matrix.superopTraceNorm_le_one_of_isKrausCP`,
  `Matrix.superopTraceNorm_eq_one_of_isKrausCP` — Property 3 and its equality form.

## References

* R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
  Preliminaries: Quantum Information, Section 2.2, Definition 2.3, Eq. (2.3) and the
  Properties of the induced trace norm.
* J. Watrous, *The Theory of Quantum Information*, Section 3.3.2 and Lemma 3.50, for the
  Hermitian double used in the contraction argument.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p]

/-- The quotients $\lVert T(X)\rVert_1/\lVert X\rVert_1$, `X ≠ 0`, whose supremum is the
induced trace norm. -/
def superopTraceNormRatios (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Set ℝ :=
  {v | ∃ X : Matrix m m ℂ, X ≠ 0 ∧
    v = rectangularTraceNorm (T X) / rectangularTraceNorm X}

/-- **Induced trace norm** of a super-operator,
$\lVert T\rVert_{1\to1}=\sup_{X\ne0}\lVert T(X)\rVert_1/\lVert X\rVert_1$, on matrix
algebras indexed by arbitrary finite types. The supremum of the empty set (a
zero-dimensional input algebra) is `0`.

Source: Trivedi, NAT3045 (2026), Preliminaries, Definition 2.3, Eq. (2.2). -/
def superopTraceNorm (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : ℝ :=
  sSup (superopTraceNormRatios T)

/-- On `Fin`-indexed algebras the induced trace norm is `Matrix.inducedTraceNorm`. -/
theorem superopTraceNorm_eq_inducedTraceNorm {a b : ℕ}
    (T : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ) :
    superopTraceNorm T = inducedTraceNorm T := rfl

/-- Some constant bounds every trace-norm quotient of a linear map. -/
private theorem exists_rectangularTraceNorm_map_le (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    ∃ c : ℝ, ∀ X, rectangularTraceNorm (T X) ≤ c * rectangularTraceNorm X := by
  let e := Fintype.equivFin m
  let f := Fintype.equivFin n
  let T' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) ℂ →ₗ[ℂ]
      Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
    (reindexLinearEquiv ℂ ℂ f f).toLinearMap ∘ₗ T ∘ₗ
      (reindexLinearEquiv ℂ ℂ e e).symm.toLinearMap
  refine ⟨inducedTraceNorm T', fun X ↦ ?_⟩
  have h := traceNorm_map_le_inducedTraceNorm T' (reindex e e X)
  have hT' : T' (reindex e e X) = reindex f f (T X) := by
    simp [T']
  rw [hT', ← rectangularTraceNorm_square, ← rectangularTraceNorm_square,
    rectangularTraceNorm_reindex, rectangularTraceNorm_reindex] at h
  exact h

private theorem superopTraceNormRatios_bddAbove (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    BddAbove (superopTraceNormRatios T) := by
  obtain ⟨c, hc⟩ := exists_rectangularTraceNorm_map_le T
  refine ⟨c, ?_⟩
  rintro v ⟨X, hX, rfl⟩
  have hpos : 0 < rectangularTraceNorm X :=
    lt_of_le_of_ne (rectangularTraceNorm_nonneg X)
      (fun h ↦ hX ((rectangularTraceNorm_eq_zero_iff X).1 h.symm))
  exact (div_le_iff₀ hpos).2 (hc X)

/-- The induced trace norm is nonnegative. -/
theorem superopTraceNorm_nonneg (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    0 ≤ superopTraceNorm T := by
  by_cases h : (superopTraceNormRatios T).Nonempty
  · obtain ⟨v, hv⟩ := h
    apply le_trans _ (le_csSup (superopTraceNormRatios_bddAbove T) hv)
    obtain ⟨X, _, rfl⟩ := hv
    exact div_nonneg (rectangularTraceNorm_nonneg _) (rectangularTraceNorm_nonneg _)
  · rw [superopTraceNorm, Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]

/-- Every input obeys $\lVert T(X)\rVert_1\le\lVert T\rVert_{1\to1}\lVert X\rVert_1$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Remark after Definition 2.3. -/
theorem rectangularTraceNorm_map_le_superopTraceNorm (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix m m ℂ) :
    rectangularTraceNorm (T X) ≤ superopTraceNorm T * rectangularTraceNorm X := by
  by_cases hX : X = 0
  · simp [hX, rectangularTraceNorm_zero]
  · have hpos : 0 < rectangularTraceNorm X :=
      lt_of_le_of_ne (rectangularTraceNorm_nonneg X)
        (fun h ↦ hX ((rectangularTraceNorm_eq_zero_iff X).1 h.symm))
    exact (div_le_iff₀ hpos).1 (le_csSup (superopTraceNormRatios_bddAbove T) ⟨X, hX, rfl⟩)

/-- A nonnegative uniform bound on the trace-norm quotients bounds the induced norm. -/
theorem superopTraceNorm_le (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ X, rectangularTraceNorm (T X) ≤ k * rectangularTraceNorm X) :
    superopTraceNorm T ≤ k := by
  by_cases hT : (superopTraceNormRatios T).Nonempty
  · apply csSup_le hT
    rintro v ⟨X, hX, rfl⟩
    have hpos : 0 < rectangularTraceNorm X :=
      lt_of_le_of_ne (rectangularTraceNorm_nonneg X)
        (fun h ↦ hX ((rectangularTraceNorm_eq_zero_iff X).1 h.symm))
    exact (div_le_iff₀ hpos).2 (h X)
  · rwa [superopTraceNorm, Set.not_nonempty_iff_eq_empty.mp hT, Real.sSup_empty]

/-- **Rank-one inputs suffice** (Eq. (2.3)): for `c ≥ 0`, $\lVert T\rVert_{1\to1}\le c$
if and only if $\lVert T(|\psi\rangle\langle\phi|)\rVert_1\le c$ for all unit vectors
$\psi,\phi$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Eq. (2.3). -/
theorem superopTraceNorm_le_iff_unit_dyads (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {c : ℝ}
    (hc : 0 ≤ c) :
    superopTraceNorm T ≤ c ↔
      ∀ u v : EuclideanSpace ℂ m, ‖u‖ = 1 → ‖v‖ = 1 →
        rectangularTraceNorm (T (euclideanOuterProduct u v)) ≤ c := by
  rw [← rectangularTraceNorm_map_le_mul_iff_unit_dyads]
  refine ⟨fun h X ↦ ?_, superopTraceNorm_le T hc⟩
  exact (rectangularTraceNorm_map_le_superopTraceNorm T X).trans
    (mul_le_mul_of_nonneg_right h (rectangularTraceNorm_nonneg X))

/-- **Triangle inequality** for the induced trace norm (Property 1).

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Properties of the induced
trace norm, item 1. -/
theorem superopTraceNorm_add_le (S T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superopTraceNorm (S + T) ≤ superopTraceNorm S + superopTraceNorm T := by
  apply superopTraceNorm_le _ (add_nonneg (superopTraceNorm_nonneg S)
    (superopTraceNorm_nonneg T))
  intro X
  rw [LinearMap.add_apply, add_mul]
  exact (rectangularTraceNorm_add_le (S X) (T X)).trans
    (add_le_add (rectangularTraceNorm_map_le_superopTraceNorm S X)
      (rectangularTraceNorm_map_le_superopTraceNorm T X))

/-- The induced trace norm is absolutely homogeneous. -/
theorem superopTraceNorm_smul (c : ℂ) (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superopTraceNorm (c • T) = ‖c‖ * superopTraceNorm T := by
  apply le_antisymm
  · apply superopTraceNorm_le _ (mul_nonneg (norm_nonneg c) (superopTraceNorm_nonneg T))
    intro X
    rw [LinearMap.smul_apply, rectangularTraceNorm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rectangularTraceNorm_map_le_superopTraceNorm T X)
      (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, superopTraceNorm_nonneg]
    · have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
      rw [← le_div_iff₀' hc']
      apply superopTraceNorm_le _ (div_nonneg (superopTraceNorm_nonneg _) hc'.le)
      intro X
      have h := rectangularTraceNorm_map_le_superopTraceNorm (c • T) X
      rw [LinearMap.smul_apply, rectangularTraceNorm_smul] at h
      rw [div_mul_eq_mul_div, le_div_iff₀' hc']
      exact h

/-- Exchanging the two maps does not change the induced norm of their difference. -/
theorem superopTraceNorm_sub_comm (S T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superopTraceNorm (S - T) = superopTraceNorm (T - S) := by
  rw [← neg_sub, ← neg_one_smul ℂ (T - S), superopTraceNorm_smul, norm_neg, norm_one, one_mul]

/-- **Submultiplicativity** of the induced trace norm (Property 2):
$\lVert S\circ T\rVert_{1\to1}\le\lVert S\rVert_{1\to1}\lVert T\rVert_{1\to1}$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Properties of the induced
trace norm, item 2. -/
theorem superopTraceNorm_comp_le (S : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    superopTraceNorm (S ∘ₗ T) ≤ superopTraceNorm S * superopTraceNorm T := by
  apply superopTraceNorm_le _ (mul_nonneg (superopTraceNorm_nonneg S)
    (superopTraceNorm_nonneg T))
  intro X
  rw [LinearMap.comp_apply, mul_assoc]
  exact (rectangularTraceNorm_map_le_superopTraceNorm S (T X)).trans
    (mul_le_mul_of_nonneg_left (rectangularTraceNorm_map_le_superopTraceNorm T X)
      (superopTraceNorm_nonneg S))

/-! ### Completely positive trace-preserving maps contract the trace norm -/

/-- The block-diagonal amplification `Y ↦ ∑ᵢ (Aᵢ ⊕ Aᵢ) Y (Aᵢ ⊕ Aᵢ)†` of a Kraus family,
acting on matrices with two diagonal blocks. -/
private def blockKrausLM {r : ℕ} (A : Fin r → Matrix n m ℂ) :
    Matrix (m ⊕ m) (m ⊕ m) ℂ →ₗ[ℂ] Matrix (n ⊕ n) (n ⊕ n) ℂ where
  toFun Y := ∑ i, fromBlocks (A i) 0 0 (A i) * Y * (fromBlocks (A i) 0 0 (A i))ᴴ
  map_add' Y Z := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c Y := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
private theorem blockKrausLM_apply {r : ℕ} (A : Fin r → Matrix n m ℂ)
    (Y : Matrix (m ⊕ m) (m ⊕ m) ℂ) :
    blockKrausLM A Y =
      ∑ i, fromBlocks (A i) 0 0 (A i) * Y * (fromBlocks (A i) 0 0 (A i))ᴴ := rfl

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
private theorem blockKrausLM_fromBlocks {r : ℕ} (A : Fin r → Matrix n m ℂ)
    (P Q R S : Matrix m m ℂ) :
    blockKrausLM A (fromBlocks P Q R S) =
      fromBlocks (∑ i, A i * P * (A i)ᴴ) (∑ i, A i * Q * (A i)ᴴ)
        (∑ i, A i * R * (A i)ᴴ) (∑ i, A i * S * (A i)ᴴ) := by
  rw [blockKrausLM_apply]
  ext (x | x) (y | y) <;>
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.sum_apply]

omit [DecidableEq m] in
private theorem trace_fromBlocks' (P Q R S : Matrix m m ℂ) :
    (fromBlocks P Q R S).trace = P.trace + S.trace := by
  simp [trace, Fintype.sum_sum_type]

/-- **Completely positive trace-preserving maps contract the trace norm** of every matrix:
$\lVert T(X)\rVert_1\le\lVert X\rVert_1$, with no Hermiticity hypothesis on `X`. The
Hermitian double $\bigl(\begin{smallmatrix}0&X\\X^\dagger&0\end{smallmatrix}\bigr)$ has
twice the trace norm of `X` and is mapped by the block amplification of `T` (again
completely positive and trace preserving) to the Hermitian double of `T(X)`.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Properties of the induced
trace norm, item 3; the argument is that of Watrous, Lemma 3.50. -/
theorem rectangularTraceNorm_map_le_of_isKrausCP {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hcp : IsKrausCP T) (htp : ∀ X, (T X).trace = X.trace) (X : Matrix m m ℂ) :
    rectangularTraceNorm (T X) ≤ rectangularTraceNorm X := by
  obtain ⟨r, A, hA⟩ := hcp
  set T₂ := blockKrausLM A
  have hdouble : T₂ (hermitianDouble X) = hermitianDouble (T X) := by
    rw [hermitianDouble, blockKrausLM_fromBlocks, hermitianDouble, hA X]
    congr 1
    · simp
    · rw [conjTranspose_sum]
      simp [conjTranspose_mul, Matrix.mul_assoc]
    · simp
  have hdens : ∀ Y : Matrix (m ⊕ m) (m ⊕ m) ℂ, Y.PosSemidef → Y.trace = 1 →
      rectangularTraceNorm (T₂ Y) ≤ 1 := by
    intro Y hY htr
    have hpsd : (T₂ Y).PosSemidef := by
      rw [blockKrausLM_apply]
      exact posSemidef_sum _ fun i _ ↦ hY.mul_mul_conjTranspose_same _
    have htr₂ : (T₂ Y).trace = Y.trace := by
      rw [← fromBlocks_toBlocks Y, blockKrausLM_fromBlocks, trace_fromBlocks',
        trace_fromBlocks', ← hA, ← hA, htp, htp]
    rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hpsd, htr₂, htr, Complex.one_re]
  have h := rectangularTraceNorm_map_le_mul_of_density_bound_isHermitian T₂ hdens
    (isHermitian_hermitianDouble X)
  rw [hdouble, rectangularTraceNorm_hermitianDouble, rectangularTraceNorm_hermitianDouble,
    one_mul] at h
  linarith

/-- **Property 3**: a completely positive trace-preserving map has induced trace norm at
most one.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Properties of the induced
trace norm, item 3. -/
theorem superopTraceNorm_le_one_of_isKrausCP {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hcp : IsKrausCP T) (htp : ∀ X, (T X).trace = X.trace) :
    superopTraceNorm T ≤ 1 :=
  superopTraceNorm_le T zero_le_one fun X ↦ by
    rw [one_mul]; exact rectangularTraceNorm_map_le_of_isKrausCP hcp htp X

/-- A completely positive trace-preserving map on a nonzero input algebra has induced trace
norm exactly one: every density matrix keeps unit trace norm.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Remark before the Properties
of the induced trace norm ($\lVert S\rVert_{1\to1}=1$); stated here for completely positive
maps, see `superopTraceNorm_le_one_of_isKrausCP`. -/
theorem superopTraceNorm_eq_one_of_isKrausCP [Nonempty m]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hcp : IsKrausCP T) (htp : ∀ X, (T X).trace = X.trace) :
    superopTraceNorm T = 1 := by
  refine le_antisymm (superopTraceNorm_le_one_of_isKrausCP hcp htp) ?_
  obtain ⟨i⟩ := ‹Nonempty m›
  set v : m → ℂ := Pi.single i 1
  set ρ : Matrix m m ℂ := vecMulVec v (star v)
  have hρ : ρ.PosSemidef := posSemidef_vecMulVec_self_star v
  have hρtr : ρ.trace = 1 := by simp [ρ, v, trace_vecMulVec]
  have h := rectangularTraceNorm_map_le_superopTraceNorm T ρ
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (hcp.map_posSemidef hρ), htp,
    rectangularTraceNorm_eq_re_trace_of_posSemidef hρ, hρtr, Complex.one_re, mul_one] at h
  exact h

end Matrix
