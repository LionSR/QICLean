/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.Algebra

/-!
# Retained coefficients of ordered affine products

An ordered list of affine tensor-product factors has an expansion over
words in its interior alphabet. The retained coefficient of each word is
defined without the interior matrices. The expansion includes every word
length through the number of factors, with all matrix products in their
original order.

The empty factor list, the empty alphabet, and empty matrix index types are
included. The coefficient matrices need not commute.

## References

Supporting algebra for ALVV, arXiv:1602.08828v2, Proposition 5.7,
lines 1324–1333, and AKLV, arXiv:1301.1162v1, Lemma 4.2,
lines 646–653.

Moved from TNLean, `TNLean/Algebra/CoreWordCoefficients.lean` at commit `49b78ed821` (Apache-2.0).

Also includes the merged declarations for: Ordered gap sums for a polynomial coefficient.
-/

@[expose] public section

section OrderedPolynomialGapsSection

section PolynomialLinearFactor

/-!
# Coefficients after multiplication by a linear polynomial

Left multiplication by a polynomial with constant coefficient D and linear
coefficient T gives the two-term coefficient recurrence. The coefficient
semiring need not be commutative, and all products retain their order.

This is the elementary recurrence used in the ordered-gap argument of AKLV,
arXiv:1301.1162v1, Lemma l:agsp, lines 646–653.
-/

namespace Polynomial

/-- The successor coefficient after left multiplication by a polynomial of
degree at most one. This is the coefficient recurrence used in AKLV,
arXiv:1301.1162v1, Lemma l:agsp, lines 646–653. -/
theorem coeff_C_add_C_mul_X_mul_succ
    {R : Type*} [Semiring R] (D T : R) (P : Polynomial R) (n : ℕ) :
    ((C D + C T * X) * P).coeff (n + 1) =
      D * P.coeff (n + 1) + T * P.coeff n := by
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul]

end Polynomial

end PolynomialLinearFactor

open scoped BigOperators

private def gapWord {R : Type*} [Semiring R] (D T : R) (k : ℕ) (n : Fin (k + 1) → ℕ) : R :=
  (List.ofFn (fun j : Fin k ↦ D ^ n j.castSucc * T)).prod * D ^ n (Fin.last k)

private theorem gapWord_cons {R : Type*} [Semiring R] (D T : R) (k a : ℕ)
    (n : Fin (k + 1) → ℕ) :
    gapWord D T (k + 1) (Fin.cons a n) = D ^ a * T * gapWord D T k n := by
  simp only [gapWord, List.ofFn_succ, Fin.castSucc_zero, Fin.cons_zero,
    Fin.castSucc_succ, Fin.cons_succ, Fin.cons_last, List.prod_cons, mul_assoc]

private def gapSum {R : Type*} [Semiring R] (D T : R) (k m : ℕ) : R :=
  ((List.Nat.antidiagonalTuple (k + 1) m).map (gapWord D T k)).sum

private theorem sum_map_flatMap {α β R : Type*} [AddCommMonoid R]
    (l : List α) (f : α → List β) (g : β → R) :
    ((l.flatMap f).map g).sum = (l.map (fun a ↦ ((f a).map g).sum)).sum := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

private theorem gapSum_head {R : Type*} [Semiring R] (D T : R) (k m : ℕ) :
    gapSum D T (k + 1) m =
      ((List.Nat.antidiagonal m).map (fun p ↦ D ^ p.1 * T * gapSum D T k p.2)).sum := by
  change ((List.Nat.antidiagonalTuple (k + 2) m).map (gapWord D T (k + 1))).sum = _
  rw [List.Nat.antidiagonalTuple, sum_map_flatMap]
  simp only [List.map_map, Function.comp_def, gapWord_cons, List.sum_map_mul_left, gapSum]

private theorem gapSum_succ_succ {R : Type*} [Semiring R] (D T : R) (k m : ℕ) :
    gapSum D T (k + 1) (m + 1) = D * gapSum D T (k + 1) m + T * gapSum D T k (m + 1) := by
  rw [gapSum_head, List.Nat.antidiagonal_succ]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
    Prod.map_fst, Prod.map_snd, id_eq, pow_zero, one_mul, pow_succ', mul_assoc,
    List.sum_map_mul_left]
  simpa only [gapSum_head, mul_assoc] using
    (add_comm (T * gapSum D T k (m + 1)) (D * gapSum D T (k + 1) m))

private theorem gapSum_zero_left {R : Type*} [Semiring R] (D T : R) (m : ℕ) :
    gapSum D T 0 m = D ^ m := by
  simp [gapSum, gapWord]

private theorem gapSum_zero_right {R : Type*} [Semiring R] (D T : R) (k : ℕ) :
    gapSum D T k 0 = T ^ k := by
  induction k with
  | zero => simp [gapSum_zero_left]
  | succ k ih => simp [gapSum_head, ih, pow_succ']

private theorem gapCoeff_succ_succ {R : Type*} [Semiring R] (D T : R) (m k : ℕ) :
    ((Polynomial.C D + Polynomial.C T * Polynomial.X) ^ ((m + 1) + (k + 1))).coeff (k + 1) =
      D * ((Polynomial.C D + Polynomial.C T * Polynomial.X) ^ (m + (k + 1))).coeff (k + 1) +
      T * ((Polynomial.C D + Polynomial.C T * Polynomial.X) ^ ((m + 1) + k)).coeff k := by
  rw [Nat.add_right_comm m 1 (k + 1), pow_succ',
    Polynomial.coeff_C_add_C_mul_X_mul_succ]
  simp only [Nat.add_assoc, Nat.add_comm 1 k]

private theorem gapCoeff_zero_left {R : Type*} [Semiring R] (D T : R) (k : ℕ) :
    ((Polynomial.C D + Polynomial.C T * Polynomial.X) ^ k).coeff k = T ^ k := by
  have hn : (Polynomial.C D + Polynomial.C T * Polynomial.X).natDegree ≤ 1 := by
    simpa only [Polynomial.natDegree_C_add] using
      (Polynomial.natDegree_C_mul_le T Polynomial.X).trans Polynomial.natDegree_X_le
  simpa using (Polynomial.coeff_pow_of_natDegree_le (m := k) hn)

private theorem gapCoeff_zero_right {R : Type*} [Semiring R] (D T : R) (m : ℕ) :
    ((Polynomial.C D + Polynomial.C T * Polynomial.X) ^ m).coeff 0 = D ^ m := by
  induction m with
  | zero => simp
  | succ m ih => simp [pow_succ, ih]

private theorem gapCoeff_eq_gapSum {R : Type*} [Semiring R] (D T : R) (m k : ℕ) :
    ((Polynomial.C D + Polynomial.C T * Polynomial.X) ^ (m + k)).coeff k = gapSum D T k m := by
  induction m generalizing k with
  | zero => simpa only [Nat.zero_add, gapSum_zero_right] using gapCoeff_zero_left D T k
  | succ m ih =>
    induction k with
    | zero => simp [gapCoeff_zero_right, gapSum_zero_left]
    | succ k ikh =>
      rw [gapCoeff_succ_succ, ih, ikh, gapSum_succ_succ]

/-- Ordered gap collection for the fixed distinguished-letter coefficient.
Supporting algebra for AKLV, arXiv:1301.1162v1, Lemma l:agsp,
lines 646–653, with coefficients defined at lines 604–617. -/
theorem Polynomial.coeff_pow_C_add_C_mul_X_eq_sum_gaps
    {R : Type*} [Semiring R] (D T : R) (m k : ℕ) :
    ((Polynomial.C D + Polynomial.C T * Polynomial.X) ^ (m + k)).coeff k =
      ∑ n ∈ Finset.Nat.antidiagonalTuple (k + 1) m,
        (List.ofFn (fun j : Fin k ↦ D ^ n j.castSucc * T)).prod *
          D ^ n (Fin.last k) := by
  have hsets : Finset.Nat.antidiagonalTuple (k + 1) m =
      (List.Nat.antidiagonalTuple (k + 1) m).toFinset := by
    ext n
    simp only [Finset.Nat.mem_antidiagonalTuple, List.mem_toFinset,
      List.Nat.mem_antidiagonalTuple]
  rw [hsets, List.sum_toFinset _ (List.Nat.nodup_antidiagonalTuple (k + 1) m)]
  exact gapCoeff_eq_gapSum D T m k

section PolynomialTwoMarkerPower

/-!
# Exchanging the order of two coefficient markers

Two central polynomial variables mark two designated summands of a generating
polynomial. The same pair of marked counts is obtained in either nesting order,
even when the elements D, U, and V coincide or satisfy algebraic relations.
No commutation assumption on the coefficient semiring is needed.

This identity supports the simultaneous two-cut coefficient family in ALVV,
arXiv:1602.08828v2, Proposition prop:Cheby-AGSP-eff, lines 1324 and 1332.
The ordered-word interpretation is AKLV, arXiv:1301.1162v1, Lemma l:agsp,
lines 604–617 and 626–635. No locality, rank, spectral, or viability claim is
part of this statement.
-/

namespace Polynomial

/-- Exchanging which distinguished letter is counted by the outer variable
preserves the same ordered-word coefficient. ALVV, arXiv:1602.08828v2,
prop:Cheby-AGSP-eff, lines 1324 and 1332; AKLV, arXiv:1301.1162v1,
l:agsp, lines 604–617 and 626–635. -/
theorem coeff_coeff_pow_two_markers_swap
    {R : Type*} [Semiring R] (D U V : R) (k i j : ℕ) :
    let F : Polynomial (Polynomial R) :=
      C (C D + C V * X) + C (C U) * X
    let G : Polynomial (Polynomial R) :=
      C (C D + C U * X) + C (C V) * X
    ((F ^ k).coeff i).coeff j = ((G ^ k).coeff j).coeff i := by
  dsimp only
  induction k generalizing i j with
  | zero =>
    cases i <;> cases j <;> simp [coeff_one]
  | succ k ih =>
    cases i <;> cases j <;>
      simp only [pow_succ', coeff_C_add_C_mul_X_mul_succ, mul_coeff_zero,
        coeff_C_mul, coeff_add, coeff_C_zero, coeff_X_zero, mul_zero, add_zero, ih]
    ac_rfl

end Polynomial

end PolynomialTwoMarkerPower

section CommutingPolynomialGaps

/-!
## The span of commuting-gap forms

A distinguished-letter coefficient belongs to the span of ordered products whose
intervening gaps are powers of two commuting elements. Multiplicities are retained
by an additive-closure recurrence; no commutation with the distinguished element
is assumed.

Supporting algebra for AKLV, arXiv:1301.1162v1, Lemma l:agsp, lines 604–617 and
646–653. The number of indexed forms is computed by stars and bars.
-/

private def commutingGapForm {R : Type*} [Semiring R] (A B T : R) :
    (k : ℕ) → (Fin (k + 1) → ℕ × ℕ) → R
  | 0, d => A ^ (d 0).1 * B ^ (d 0).2
  | k + 1, d => A ^ (d 0).1 * B ^ (d 0).2 * T *
      commutingGapForm A B T k (fun j ↦ d j.succ)

private def bumpFirst (b : Bool) {k : ℕ} (d : Fin (k + 1) → ℕ × ℕ) :
    Fin (k + 1) → ℕ × ℕ :=
  Fin.cons (if b then ((d 0).1, (d 0).2 + 1) else ((d 0).1 + 1, (d 0).2))
    (fun j ↦ d j.succ)

private theorem commutingGapForm_mul_left_B {R : Type*} [Semiring R]
    (A B T : R) (hAB : Commute A B) (k : ℕ) (d : Fin (k + 1) → ℕ × ℕ) :
    B * commutingGapForm A B T k d = commutingGapForm A B T k (bumpFirst true d) := by
  cases k <;> simp only [commutingGapForm, bumpFirst, ↓reduceIte,
    Fin.cons_zero, Fin.cons_succ, pow_succ', mul_assoc]
  all_goals exact (hAB.symm.pow_right (d 0).1).left_comm _

private theorem sum_bumpFirst (b : Bool) (k : ℕ) (d : Fin (k + 1) → ℕ × ℕ) :
    (Finset.univ.sum (fun j : Fin (k + 1) ↦ ((bumpFirst b d) j).1 + ((bumpFirst b d) j).2)) =
      (Finset.univ.sum (fun j : Fin (k + 1) ↦ (d j).1 + (d j).2)) + 1 := by
  simp only [Fin.sum_univ_succ, bumpFirst, Fin.cons_zero, Fin.cons_succ]
  cases b <;> simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem commutingGapForm_mul_left_A {R : Type*} [Semiring R]
    (A B T : R) (k : ℕ) (d : Fin (k + 1) → ℕ × ℕ) :
    A * commutingGapForm A B T k d = commutingGapForm A B T k (bumpFirst false d) := by
  cases k <;> simp [commutingGapForm, bumpFirst, pow_succ', mul_assoc]

private def gapTotal {k : ℕ} (d : Fin (k + 1) → ℕ × ℕ) : ℕ :=
  Finset.univ.sum (fun j ↦ (d j).1 + (d j).2)

private def commutingGapClosure {R : Type*} [Semiring R] (A B T : R) (m k : ℕ) :
    AddSubmonoid R :=
  AddSubmonoid.closure {x | ∃ d : Fin (k + 1) → ℕ × ℕ,
    gapTotal d = m ∧ commutingGapForm A B T k d = x}

private theorem mul_mem_addClosure {R : Type*} [Semiring R] {s t : Set R} (r : R)
    (hf : ∀ x ∈ s, r * x ∈ AddSubmonoid.closure t) {x : R}
    (hx : x ∈ AddSubmonoid.closure s) : r * x ∈ AddSubmonoid.closure t := by
  exact (AddSubmonoid.closure_le.mpr hf :
    AddSubmonoid.closure s ≤ (AddSubmonoid.closure t).comap (AddMonoidHom.mulLeft r)) hx

private theorem commutingGapClosure_bump {R : Type*} [Semiring R]
    (A B T r : R) (b : Bool) (m k : ℕ)
    (hr : ∀ d : Fin (k + 1) → ℕ × ℕ,
      r * commutingGapForm A B T k d = commutingGapForm A B T k (bumpFirst b d))
    {x : R} (hx : x ∈ commutingGapClosure A B T m k) :
    r * x ∈ commutingGapClosure A B T (m + 1) k := by
  refine mul_mem_addClosure r ?_ hx
  exact fun _ ⟨d, hd, he⟩ ↦ AddSubmonoid.subset_closure
    ⟨bumpFirst b d, (sum_bumpFirst b k d).trans (congrArg (· + 1) hd),
      (hr d).symm.trans (congrArg (r * ·) he)⟩

private theorem commutingGapClosure_prepend {R : Type*} [Semiring R]
    (A B T : R) (m k : ℕ) {x : R} (hx : x ∈ commutingGapClosure A B T m k) :
    T * x ∈ commutingGapClosure A B T m (k + 1) := by
  refine mul_mem_addClosure T ?_ hx
  exact fun _ ⟨d, hd, he⟩ ↦ AddSubmonoid.subset_closure
    ⟨Fin.cons (0, 0) d, by simpa [gapTotal, Fin.sum_univ_succ] using hd,
      by simpa [commutingGapForm] using congrArg (T * ·) he⟩

private theorem commutingGapForm_zero {R : Type*} [Semiring R] (A B T : R) (k : ℕ) :
    commutingGapForm A B T k (fun _ ↦ (0, 0)) = T ^ k := by
  induction k with
  | zero => simp [commutingGapForm]
  | succ k ih => simpa [commutingGapForm, pow_succ'] using congrArg (T * ·) ih

private theorem coeff_mem_commutingGapClosure {R : Type*} [Semiring R]
    (A B T : R) (hAB : Commute A B) (m k : ℕ) :
    ((Polynomial.C (A + B) + Polynomial.C T * Polynomial.X) ^ (m + k)).coeff k ∈
      commutingGapClosure A B T m k := by
  induction m generalizing k with
  | zero =>
    simpa only [Nat.zero_add, gapCoeff_zero_left] using
      (show T ^ k ∈ commutingGapClosure A B T 0 k from
        AddSubmonoid.subset_closure ⟨(fun _ ↦ (0, 0)), by simp [gapTotal],
          commutingGapForm_zero A B T k⟩)
  | succ m ih =>
    induction k with
    | zero =>
      rw [Nat.add_zero, gapCoeff_zero_right, pow_succ', add_mul]
      simpa only [Nat.add_zero, gapCoeff_zero_right] using
        (add_mem
          (commutingGapClosure_bump A B T A false m 0
            (commutingGapForm_mul_left_A A B T 0) (ih 0))
          (commutingGapClosure_bump A B T B true m 0
            (commutingGapForm_mul_left_B A B T hAB 0) (ih 0)))
    | succ k ikh =>
      rw [gapCoeff_succ_succ, add_mul]
      exact add_mem (add_mem
        (commutingGapClosure_bump A B T A false m (k + 1)
          (commutingGapForm_mul_left_A A B T (k + 1)) (ih (k + 1)))
        (commutingGapClosure_bump A B T B true m (k + 1)
          (commutingGapForm_mul_left_B A B T hAB (k + 1)) (ih (k + 1))))
        (commutingGapClosure_prepend A B T (m + 1) k ikh)

private theorem commutingGapForm_eq_list {R : Type*} [Semiring R]
    (A B T : R) (k : ℕ) (d : Fin (k + 1) → ℕ × ℕ) :
    commutingGapForm A B T k d =
      (List.ofFn (fun j : Fin k ↦ A ^ (d j.castSucc).1 * B ^ (d j.castSucc).2 * T)).prod *
        (A ^ (d (Fin.last k)).1 * B ^ (d (Fin.last k)).2) := by
  induction k <;> simp_all [commutingGapForm, List.ofFn_succ, mul_assoc]

/-- The distinguished-letter coefficient lies in the span of ordered commuting-gap forms.
Supporting algebra for AKLV, arXiv:1301.1162v1, Lemma l:agsp, lines 604–617 and 646–653.
This assertion does not identify the selected interpolation sum Q or bound Schmidt rank. -/
theorem Polynomial.coeff_pow_C_add_C_mul_X_mem_span_commuting_gaps
    {𝕜 R : Type*} [Semiring 𝕜] [Semiring R] [Module 𝕜 R]
    (A B T : R) (hAB : Commute A B) (m k : ℕ) :
    let E := Finset.piAntidiag
      (Finset.univ : Finset (Fin (k + 1) × Bool)) m
    ((Polynomial.C (A + B) + Polynomial.C T * Polynomial.X) ^ (m + k)).coeff k ∈
      Submodule.span 𝕜 (Set.range (fun d : E ↦
        (List.ofFn (fun j : Fin k ↦
          A ^ d.val (j.castSucc, false) * B ^ d.val (j.castSucc, true) * T)).prod *
          (A ^ d.val (Fin.last k, false) * B ^ d.val (Fin.last k, true)))) := by
  intro E
  refine Submodule.closure_subset_span
    (AddSubmonoid.closure_mono ?_ (coeff_mem_commutingGapClosure A B T hAB m k))
  rintro _ ⟨d, hd, rfl⟩
  let f : Fin (k + 1) × Bool → ℕ := fun jb ↦
    if jb.2 then (d jb.1).2 else (d jb.1).1
  have hf : f ∈ E := by
    simpa [E, Finset.mem_piAntidiag, Fintype.sum_prod_type, Fintype.sum_bool, f,
      gapTotal, Nat.add_comm] using hd
  refine ⟨⟨f, hf⟩, ?_⟩
  simpa [f] using (commutingGapForm_eq_list A B T k d).symm

/-- Stars and bars for the indexed commuting-gap forms in AKLV,
arXiv:1301.1162v1, Lemma l:agsp, lines 646–657.
**Local fix (count):** The source omits the additional `+1`. The corrected count
is recorded in `docs/paper-gaps/aklv13_interpolation_and_word_count.tex`:
https://sirui-lu.com/QICLean/paper-gaps/aklv13_interpolation_and_word_count.pdf. -/
theorem Finset.card_piAntidiag_univ_fin_prod_bool (m k : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1) × Bool)) m).card =
      (m + 2 * k + 1).choose (2 * k + 1) := by
  rw [← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ,
    Finset.card_univ, Sym.card_sym_eq_choose]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h : (k + 1) * 2 + m - 1 = m + (2 * k + 1) := by omega
  simpa only [h, Nat.add_assoc] using (Nat.choose_symm_add (a := m) (b := 2 * k + 1))

end CommutingPolynomialGaps

end OrderedPolynomialGapsSection

section CoreWordCoefficientsSection

open scoped BigOperators Kronecker

noncomputable section

namespace Matrix

/-- The retained coefficient of a word. Interior operators do not enter this
recursion. Supporting algebra for ALVV, Proposition 5.7, lines 1324–1333. -/
def coreWordCoeff {ι m : Type*} [Fintype m] [DecidableEq m]
    (R : ι → Matrix m m ℂ) : List (Matrix m m ℂ × ℂ) → List ι → Matrix m m ℂ
  | [], [] => 1
  | [], _ :: _ => 0
  | (K, _) :: s, [] => K * coreWordCoeff R s []
  | (K, c) :: s, a :: w =>
      K * coreWordCoeff R s (a :: w) + (c • R a) * coreWordCoeff R s w

/-- A step whose constant part acts only on the retained space.
Supporting algebra for AKLV, arXiv:1301.1162v1, Lemma 4.2, lines 646–653. -/
private noncomputable def coreStepPolynomial {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (R : ι → Matrix m m ℂ) (N : ι → Matrix n n ℂ) (z : Matrix m m ℂ × ℂ) :
    Polynomial (Matrix (m × n) (m × n) ℂ) :=
  Polynomial.C (z.1 ⊗ₖ (1 : Matrix n n ℂ)) +
    Polynomial.C (∑ a, (z.2 • R a) ⊗ₖ N a) * Polynomial.X

/-- Every degree coefficient is an exact ordered-word sum with retained
coefficients fixed before the interior family is supplied. Empty lists and
empty alphabets are included. Supporting algebra for ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333, and AKLV, Lemma 4.2, lines 646–653. -/
private theorem coeff_prod_coreStepPolynomial
    {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (R : ι → Matrix m m ℂ) (N : ι → Matrix n n ℂ)
    (steps : List (Matrix m m ℂ × ℂ)) (t : ℕ) :
    ((steps.map (coreStepPolynomial R N)).prod).coeff t =
      ∑ w : Fin t → ι,
        (coreWordCoeff R steps (List.ofFn w)) ⊗ₖ
          ((List.ofFn (fun j ↦ N (w j))).prod) := by
  induction steps generalizing t with
  | nil =>
    cases t with
    | zero => simp [coreWordCoeff]
    | succ t => simp [coreWordCoeff, List.ofFn_succ, Polynomial.coeff_one]
  | cons z s ih =>
    obtain ⟨K, c⟩ := z
    rw [List.map_cons, List.prod_cons, coreStepPolynomial]
    cases t with
    | zero =>
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
        mul_zero, add_zero, ih 0]
      simp only [List.ofFn_zero, List.prod_nil, Fintype.sum_unique,
        coreWordCoeff, ← mul_kronecker_mul, one_mul]
    | succ t =>
      rw [Polynomial.coeff_C_add_C_mul_X_mul_succ, ih (t + 1), ih t]
      have hhead (F : (Fin (t + 1) → ι) → Matrix (m × n) (m × n) ℂ) :
          (∑ w, F w) = ∑ a : ι, ∑ w : Fin t → ι, F (Fin.cons a w) := by
        simpa only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk] using
          ((Fin.consEquiv (fun _ : Fin (t + 1) ↦ ι)).sum_comp F).symm
      rw [Finset.mul_sum, Finset.sum_mul_sum]
      simp_rw [← mul_kronecker_mul, one_mul]
      simp_rw [hhead, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        List.prod_cons, coreWordCoeff]
      simp_rw [add_kronecker, Finset.sum_add_distrib]

/-- A word longer than the step list has zero retained coefficient.
Supporting ordered-word algebra for ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333. The interior family is not involved. -/
private theorem coreWordCoeff_eq_zero_of_length_lt
    {ι m : Type*} [Fintype m] [DecidableEq m]
    (R : ι → Matrix m m ℂ) (s : List (Matrix m m ℂ × ℂ)) (w : List ι)
    (h : s.length < w.length) : coreWordCoeff R s w = 0 := by
  induction s generalizing w with
  | nil =>
    cases w with
    | nil => exact (Nat.not_lt_zero _ h).elim
    | cons a w => rfl
  | cons z s ih =>
    obtain ⟨K, c⟩ := z
    cases w with
    | nil => exact (Nat.not_lt_zero _ h).elim
    | cons a w =>
      have htail : s.length < w.length := Nat.lt_of_succ_lt_succ h
      have hfull : s.length < (a :: w).length := htail.trans (Nat.lt_succ_self _)
      simp only [coreWordCoeff, ih (a :: w) hfull, ih w htail, mul_zero, add_zero]

/-- The ordered polynomial product has degree at most the number of steps.
Supporting algebra for ALVV, arXiv:1602.08828v2, Proposition 5.7,
lines 1324–1333. No nonzero coefficient or nontrivial matrix space is assumed. -/
private theorem natDegree_prod_coreStepPolynomial_le
    {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (R : ι → Matrix m m ℂ) (N : ι → Matrix n n ℂ)
    (steps : List (Matrix m m ℂ × ℂ)) :
    ((steps.map (coreStepPolynomial R N)).prod).natDegree ≤ steps.length := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro t ht
  rw [coeff_prod_coreStepPolynomial R N steps t]
  apply Finset.sum_eq_zero
  intro w _
  have hlen : steps.length < (List.ofFn w).length := by
    simpa only [List.length_ofFn] using ht
  have hzero := coreWordCoeff_eq_zero_of_length_lt R steps (List.ofFn w) hlen
  simp only [hzero, zero_kronecker]

/-- An ordered product is recovered from the retained word coefficients of
all degrees through the number of steps. Supporting algebra for ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. Evaluation at one requires
no commutation between the matrix coefficients. -/
theorem prod_coreStep_eq_sum
    {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (R : ι → Matrix m m ℂ) (N : ι → Matrix n n ℂ)
    (steps : List (Matrix m m ℂ × ℂ)) :
    (steps.map (fun z ↦
      (z.1 ⊗ₖ (1 : Matrix n n ℂ)) + ∑ a, (z.2 • R a) ⊗ₖ N a)).prod =
      ∑ t ∈ Finset.range (steps.length + 1),
        ∑ w : Fin t → ι,
          (coreWordCoeff R steps (List.ofFn w)) ⊗ₖ
            ((List.ofFn (fun j ↦ N (w j))).prod) := by
  have heval : ((steps.map (coreStepPolynomial R N)).prod).eval
      (1 : Matrix (m × n) (m × n) ℂ) =
      (steps.map (fun z ↦
        (z.1 ⊗ₖ (1 : Matrix n n ℂ)) + ∑ a, (z.2 • R a) ⊗ₖ N a)).prod := by
    rw [← Polynomial.eval₂_id]
    simpa only [List.map_map, Function.comp_def, coreStepPolynomial,
      Polynomial.eval₂_add, Polynomial.eval₂_mul_X, Polynomial.eval₂_C,
      RingHom.id_apply, mul_one] using
      (Polynomial.eval₂_list_prod_noncomm (RingHom.id _) (1 : Matrix (m × n) (m × n) ℂ)
        (steps.map (coreStepPolynomial R N)) (fun _ _ _ ↦ Commute.one_right _))
  calc
    _ = ((steps.map (coreStepPolynomial R N)).prod).eval 1 := heval.symm
    _ = ∑ t ∈ Finset.range (steps.length + 1),
        ((steps.map (coreStepPolynomial R N)).prod).coeff t := by
      simpa only [one_pow, mul_one] using
        (Polynomial.eval_eq_sum_range'
          (Nat.lt_succ_of_le (natDegree_prod_coreStepPolynomial_le R N steps))
          (1 : Matrix (m × n) (m × n) ℂ))
    _ = _ := by simp_rw [coeff_prod_coreStepPolynomial]

end Matrix

end

end CoreWordCoefficientsSection
