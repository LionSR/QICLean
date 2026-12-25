/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Polynomial.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Decorated crossing words, two-marker coefficients, and cardinality bounds

Two crossing families and an ordinary middle element determine a finite
family of ordered products indexed by `WordMultiplicity.TwoMarkerMiddleIndex`.
A crossing word with fixed left and right frequencies is specified by the
positions of its left letters and by the two families of labels; appending
the unused degree to its ordinary run lengths gives a weak composition.
This yields both a direct product bound for equal square crossing cardinalities
and a two-binomial bound with no positivity assumption on the degree,
frequencies, or label cardinalities.

## References

Supporting algebra and finite counts for ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333.

Moved from TNLean, `TNLean/Algebra/TwoMarkerMiddleFactors.lean` (word definitions
and square-rank count) and `TNLean/Algebra/TwoMarkerMiddleIndexCardinality.lean`
at commit `3929edf5ee` (Apache-2.0). Changes: merged into `QICLean.Algebra.Word`
and placed in `namespace WordMultiplicity`.
-/

@[expose] public section

open scoped BigOperators

namespace WordMultiplicity

/-- A decorated crossing word with its ordinary middle run lengths.
The sum constraint retains the degree bound in ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333. The two crossing frequencies are fixed. -/
abbrev TwoMarkerMiddleIndex (r i j rU rV : ℕ) :=
  {p : (Fin (i + j) → Fin rU ⊕ Fin rV) ×
      (Fin (i + j + 1) → Fin (r + 1)) //
    (Finset.univ.filter (fun h ↦ (p.1 h).isLeft)).card = i ∧
    (Finset.univ.filter (fun h ↦ (p.1 h).isRight)).card = j ∧
    (∑ h, (p.2 h).val) + i + j ≤ r}

/-- The ordered middle factor indexed by its crossing letters and ordinary runs.
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333.
The ordinary middle operator is supplied explicitly; it has not been
identified with the independently given physical bulk operator. -/
def twoMarkerMiddleFactor {R : Type*} [Monoid R]
    {r i j rU rV : ℕ} (A : R) (U : Fin rU → R) (V : Fin rV → R)
    (p : TwoMarkerMiddleIndex r i j rU rV) : R :=
  (List.ofFn (fun h : Fin (i + j) ↦
    A ^ (p.val.2 h.castSucc).val * Sum.elim U V (p.val.1 h))).prod *
      A ^ (p.val.2 (Fin.last (i + j))).val

/-- The ordered coefficient with `i` occurrences of `U` and `j` occurrences of `V`.
The outer variable marks `U`; the inner variable marks `V`.
Supporting algebra for ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
noncomputable def twoMarkerCoefficient {R : Type*} [Semiring R]
    (D U V : R) (r i j : ℕ) : R :=
  let F : Polynomial (Polynomial R) :=
    Polynomial.C (Polynomial.C D + Polynomial.C V * Polynomial.X) +
      Polynomial.C (Polynomial.C U) * Polynomial.X
  ((F ^ r).coeff i).coeff j

/-- A ring homomorphism commutes with extracting the two marked coefficients; no commutativity of
the coefficients is assumed. -/
theorem map_twoMarkerCoefficient {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (D U V : R) (k i j : ℕ) :
    f (twoMarkerCoefficient D U V k i j) = twoMarkerCoefficient (f D) (f U) (f V) k i j := by
  unfold twoMarkerCoefficient
  dsimp only
  have hP :
      (Polynomial.C (Polynomial.C (f D) + Polynomial.C (f V) * Polynomial.X) +
          Polynomial.C (Polynomial.C (f U)) * Polynomial.X) =
        (Polynomial.C (Polynomial.C D + Polynomial.C V * Polynomial.X) +
          Polynomial.C (Polynomial.C U) * Polynomial.X).map
            (Polynomial.mapRingHom f) := by
    simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.coe_mapRingHom]
  rw [hP, ← Polynomial.map_pow]
  simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom]

/-- The prescribed middle family is contained in the full finite set of
crossing decorations and bounded run lengths. Supporting count for ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private theorem card_twoMarkerMiddleIndex_le (r i j rU rV : ℕ) :
    Fintype.card (TwoMarkerMiddleIndex r i j rU rV) ≤
      (rU + rV) ^ (i + j) * (r + 1) ^ (i + j + 1) := by
  classical
  calc
    Fintype.card (TwoMarkerMiddleIndex r i j rU rV) ≤
        Fintype.card ((Fin (i + j) → Fin rU ⊕ Fin rV) ×
          (Fin (i + j + 1) → Fin (r + 1))) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = _ := by simp

/-- Equal crossing ranks give the explicit local-dimension factor in ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
theorem card_twoMarkerMiddleIndex_square_le (r i j q : ℕ) :
    Fintype.card (TwoMarkerMiddleIndex r i j (q ^ 2) (q ^ 2)) ≤
      2 ^ (i + j) * q ^ (2 * (i + j)) * (r + 1) ^ (i + j + 1) := by
  convert card_twoMarkerMiddleIndex_le r i j (q ^ 2) (q ^ 2) using 1
  rw [show q ^ 2 + q ^ 2 = 2 * q ^ 2 by omega, Nat.mul_pow, ← pow_mul]

/-- Pascal's identity increases both binomial arguments.
Supporting ALVV, Proposition 5.7, lines 1324–1333. -/
private theorem choose_le_diagonal_succ (n a : ℕ) :
    n.choose a ≤ (n + 1).choose (a + 1) := by
  rw [Nat.choose_succ_succ']
  exact Nat.le_add_right _ _

/-- Separating the two marker frequencies gives a product of two binomials.
Supporting ALVV, Proposition 5.7, lines 1324–1333. -/
private theorem choose_marker_run_le_separated (k i j : ℕ) (h : i + j ≤ k) :
    (k + 1).choose (i + j + 1) * (i + j).choose i ≤
      (k + 1).choose (i + 1) * (k + 1).choose (j + 1) := by
  have hs : k + 1 - (i + 1) = k - i := by omega
  have ht : i + j + 1 - (i + 1) = j := by omega
  calc
    _ ≤ (k + 1).choose (i + j + 1) * (i + j + 1).choose (i + 1) :=
      Nat.mul_le_mul_left _ (choose_le_diagonal_succ (i + j) i)
    _ = (k + 1).choose (i + 1) * (k - i).choose j := by
      simpa only [hs, ht] using
        (Nat.choose_mul (n := k + 1) (k := i + j + 1) (s := i + 1) (by omega))
    _ ≤ (k + 1).choose (i + 1) * (k + 1).choose (j + 1) := by
      apply Nat.mul_le_mul_left
      exact (choose_le_diagonal_succ (k - i) j).trans
        (Nat.choose_le_choose (j + 1) (by omega))

/-- Each separated binomial is bounded by its source composition factor.
Supporting ALVV, Proposition 5.7, lines 1324–1333. -/
private theorem choose_le_two_gap_factor (k i : ℕ) (hi : i ≤ k) :
    (k + 1).choose (i + 1) ≤ (k + i + 1).choose (2 * i + 1) := by
  calc
    _ = (k + 1).choose (k - i) :=
      Nat.choose_symm_of_eq_add (by omega)
    _ ≤ (k + i + 1).choose (k - i) :=
      Nat.choose_le_choose (k - i) (by omega)
    _ = (k + i + 1).choose (2 * i + 1) :=
      Nat.choose_symm_of_eq_add (by omega)

/-- The direct numerical inequality behind the two-binomial outer count.
No restriction on the two label cardinalities is needed.
Supporting ALVV, Proposition 5.7, lines 1324–1333. -/
private theorem marker_run_two_binomial_bound (k i j rU rV : ℕ) :
    (i + j).choose i * rU ^ i * rV ^ j * (k + 1).choose (i + j + 1) ≤
      rU ^ i * rV ^ j * (k + i + 1).choose (2 * i + 1) *
        (k + j + 1).choose (2 * j + 1) := by
  by_cases h : i + j ≤ k
  · have hsep := choose_marker_run_le_separated k i j h
    have hgap := Nat.mul_le_mul (choose_le_two_gap_factor k i (by omega))
      (choose_le_two_gap_factor k j (by omega))
    have hmul := Nat.mul_le_mul_left (rU ^ i * rV ^ j) (hsep.trans hgap)
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul
  · have hz : (k + 1).choose (i + j + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp only [hz, Nat.mul_zero, Nat.zero_le]

/-- A marker word is determined by its left positions and its two label families.
Only an injection is needed, so no reconstruction predicate is imposed on the
right frequency. Supporting ALVV, Proposition 5.7, lines 1324–1333. -/
private theorem card_colored_marker_words_le (i j rU rV : ℕ) :
    Fintype.card {w : Fin (i + j) → Fin rU ⊕ Fin rV //
      (Finset.univ.filter (fun h ↦ (w h).isLeft)).card = i ∧
      (Finset.univ.filter (fun h ↦ (w h).isRight)).card = j} ≤
      (i + j).choose i * rU ^ i * rV ^ j := by
  classical
  let W := {w : Fin (i + j) → Fin rU ⊕ Fin rV //
    (Finset.univ.filter (fun h ↦ (w h).isLeft)).card = i ∧
    (Finset.univ.filter (fun h ↦ (w h).isRight)).card = j}
  let S := {s : Finset (Fin (i + j)) // s.card = i}
  let Y := Σ s : S, (↥s.val → Fin rU) × (↥(s.valᶜ) → Fin rV)
  let encode (w : W) : Y :=
    ⟨⟨Finset.univ.filter (fun h ↦ (w.val h).isLeft), w.property.1⟩,
      (fun x ↦ (w.val x.val).getLeft (Finset.mem_filter.mp x.property).2),
      fun x ↦ (w.val x.val).getRight (Sum.not_isLeft.mp (by
        simpa only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
          using x.property))⟩
  let decode (y : Y) : Fin (i + j) → Fin rU ⊕ Fin rV := fun h ↦
    if hh : h ∈ y.1.val then Sum.inl (y.2.1 ⟨h, hh⟩)
    else Sum.inr (y.2.2 ⟨h, by simpa only [Finset.mem_compl] using hh⟩)
  have hdecode (w : W) : decode (encode w) = w.val := by
    funext h
    dsimp only [decode, encode]
    split_ifs <;> simp only [Sum.inl_getLeft, Sum.inr_getRight]
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    rw [← hdecode a, ← hdecode b, hab]
  have hcard (s : S) :
      Fintype.card ((↥s.val → Fin rU) × (↥(s.valᶜ) → Fin rV)) = rU ^ i * rV ^ j := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Finset.card_compl, s.property, Nat.add_sub_cancel_left]
  calc
    Fintype.card W ≤ Fintype.card Y := Fintype.card_le_of_injective encode hinj
    _ = (i + j).choose i * rU ^ i * rV ^ j := by
      change Fintype.card (Σ s : S, (↥s.val → Fin rU) × (↥(s.valᶜ) → Fin rV)) = _
      simp only [Fintype.card_sigma, hcard]
      simp [S, Nat.mul_assoc]

/-- Appending the unused degree as one extra coordinate injects bounded run
lengths into a weak composition. Supporting ALVV, Proposition 5.7,
lines 1324–1333. -/
private theorem card_bounded_marker_runs_le (k m : ℕ) (hm : m ≤ k) :
    Fintype.card {a : Fin (m + 1) → Fin (k + 1) //
      (∑ h, (a h).val) + m ≤ k} ≤ (k + 1).choose (m + 1) := by
  classical
  let R := {a : Fin (m + 1) → Fin (k + 1) // (∑ h, (a h).val) + m ≤ k}
  let C := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin (m + 2))) (k - m))
  have hsum (a : R) : (∑ h, (a.val h).val) ≤ k - m := by
    omega
  let encode (a : R) : C :=
    ⟨Fin.cons (k - m - ∑ h, (a.val h).val) (fun h ↦ (a.val h).val), by
      apply Finset.mem_piAntidiag.mpr
      constructor
      · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using
          (Nat.sub_add_cancel (hsum a))
      · intro h _
        exact Finset.mem_univ h⟩
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    funext h
    apply Fin.ext
    have hv := congrArg (fun c : C ↦ c.val h.succ) hab
    simpa only [encode, Fin.cons_succ] using hv
  calc
    Fintype.card R ≤ Fintype.card C := Fintype.card_le_of_injective encode hinj
    _ = (k + 1).choose (m + 1) := by
      change Fintype.card
        ↥(Finset.piAntidiag (Finset.univ : Finset (Fin (m + 2))) (k - m)) = _
      rw [Fintype.card_coe, ← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ,
        Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
      have ht : m + 2 + (k - m) - 1 = k + 1 := by omega
      rw [ht]
      exact Nat.choose_symm_of_eq_add (by omega)

/-- The actual index separates into its marker word and its bounded run tuple.
Their independent counts give the usual marker-and-run upper bound.
Supporting ALVV, Proposition 5.7, lines 1324–1333. -/
private theorem card_twoMarkerMiddleIndex_marker_run_le (k i j rU rV : ℕ)
    (h : i + j ≤ k) :
    Fintype.card (TwoMarkerMiddleIndex k i j rU rV) ≤
      (i + j).choose i * rU ^ i * rV ^ j * (k + 1).choose (i + j + 1) := by
  classical
  let W := {w : Fin (i + j) → Fin rU ⊕ Fin rV //
    (Finset.univ.filter (fun h ↦ (w h).isLeft)).card = i ∧
    (Finset.univ.filter (fun h ↦ (w h).isRight)).card = j}
  let R := {a : Fin (i + j + 1) → Fin (k + 1) //
    (∑ h, (a h).val) + i + j ≤ k}
  let e : TwoMarkerMiddleIndex k i j rU rV ≃ W × R :=
    { toFun := fun p ↦ ⟨⟨p.val.1, p.property.1, p.property.2.1⟩, ⟨p.val.2, p.property.2.2⟩⟩
      invFun := fun p ↦ ⟨(p.1.val, p.2.val), p.1.property.1, p.1.property.2, p.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]
  apply Nat.mul_le_mul (card_colored_marker_words_le i j rU rV)
  simpa only [R, Nat.add_assoc] using card_bounded_marker_runs_le k (i + j) h

/-- Decorated crossing words with fixed left and right frequencies satisfy the
two-binomial count for ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333.
The degree, frequencies and label cardinalities may vanish; frequencies whose
sum exceeds the degree give an empty set. -/
theorem card_twoMarkerMiddleIndex_two_binomial_le (k i j rU rV : ℕ) :
    Fintype.card (TwoMarkerMiddleIndex k i j rU rV) ≤
      rU ^ i * rV ^ j * (k + i + 1).choose (2 * i + 1) *
        (k + j + 1).choose (2 * j + 1) := by
  classical
  by_cases h : i + j ≤ k
  · exact (card_twoMarkerMiddleIndex_marker_run_le k i j rU rV h).trans
      (marker_run_two_binomial_bound k i j rU rV)
  · let : IsEmpty (TwoMarkerMiddleIndex k i j rU rV) := ⟨fun p ↦ by
      omega⟩
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

end WordMultiplicity
