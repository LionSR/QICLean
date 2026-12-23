/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Cohomology.KleinCocycleTable
public import QICLean.Algebra.Cohomology.ScalarThreeCocycleCyclicInvariant
import Mathlib.Analysis.Complex.Polynomial.Basic
import QICLean.Algebra.Combinatorics.BinaryCharacterSum

/-!
# The eight three-cocycle classes of the Klein four-group

Every complex-unit-valued three-cocycle on the Klein four-group has the same class in Mathlib's
`H³(ℤ₂ × ℤ₂, ℂˣ)` as exactly one of the eight representatives of `kleinCocycleFamily`.
Their parameters add under multiplication, giving an additive equivalence
between Mathlib's degree-three cohomology and three copies of `ZMod 2`.
This proves the classification asserted in arXiv:2203.12563, Section 6,
`Papers/2203.12563/REsubmission.tex`, lines 1845–1852, with `ℂˣ` coefficients.

The source classifies `H³(ℤ₂ × ℤ₂, U(1))`. This module establishes the `ℂˣ`-valued
classification; the degree-three comparison `H³(G, U(1)) ≃+ H³(G, ℂˣ)` for finite groups
and the transported `U(1)`-valued Klein four-group classification are formalized in
`QICLean.Algebra.Cohomology.KleinCocycleCircle` (resolving
`docs/paper-gaps/glm23_klein_h3_circle_coefficients.tex`).

The three order-two cyclic invariants detect cohomology classes without any
normalization assumption. For normalized cocycles these are the three diagonal
values in the source's table. The proof first normalizes an arbitrary cocycle,
then uses one complex square root to fix six entries by a two-cochain gauge.
The cocycle equation determines all remaining entries from the three signs.

## Main results

* `ScalarCohomology.H3π_eq_zero_of_klein_diagonal_eq_one`: a normalized Klein cocycle with
  trivial diagonal values has zero class in `H³(ℤ₂ × ℤ₂, ℂˣ)`.
* `ScalarCohomology.H3π_eq_of_klein_diagonal_eq`: normalized Klein cocycles with the same three
  diagonal values have the same `H³` class.
* `ScalarCohomology.H3π_eq_iff_klein_cyclicInvariant_eq`,
  `ScalarCohomology.H3π_eq_iff_klein_three_cyclicInvariants`: the order-two cyclic invariants
  detect `H³` classes.
* `ScalarCohomology.exists_H3π_eq_kleinCocycleFamily`,
  `ScalarCohomology.existsUnique_H3π_eq_kleinCocycleFamily`: every cocycle has the same `H³`
  class as a unique representative.
* `ScalarCohomology.kleinCocycleFamily_add`: the parameters add under multiplication.
* `ScalarCohomology.kleinAnomalyClass`, `ScalarCohomology.kleinAnomalyClass_bijective`,
  `ScalarCohomology.kleinH3Equiv`: the additive equivalence between degree-three cohomology and
  `ZMod 2 × ZMod 2 × ZMod 2`.
-/

@[expose] public section

namespace ScalarCohomology

open CategoryTheory groupCohomology

local notation "ka" => (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 2 × ZMod 2))
local notation "kb" => (Multiplicative.ofAdd (0, 1) : Multiplicative (ZMod 2 × ZMod 2))
local notation "kc" => (Multiplicative.ofAdd (1, 1) : Multiplicative (ZMod 2 × ZMod 2))

local notation "K4" => Multiplicative (ZMod 2 × ZMod 2)

/-- The four elements of the Klein four-group. -/
private theorem klein_cases (g : K4) : g = 1 ∨ g = ka ∨ g = kb ∨ g = kc := by
  revert g
  decide

/-- A normalized Klein cocycle with trivial diagonal values is determined by six entries.
This is the finite cocycle-equation calculation behind arXiv:2203.12563, lines 1845–1852. -/
private theorem eq_one_of_klein_entries {ω : K4 × K4 × K4 → ℂˣ}
    (hw : IsMulCocycle₃ ω) (hn : IsNormalized₃ ω)
    (h112 : ω (ka, ka, kb) = 1)
    (h121 : ω (ka, kb, ka) = 1)
    (h122 : ω (ka, kb, kb) = 1)
    (h123 : ω (ka, kb, kc) = 1)
    (h211 : ω (kb, ka, ka) = 1)
    (h212 : ω (kb, ka, kb) = 1)
    (h111 : ω (ka, ka, ka) = 1)
    (h222 : ω (kb, kb, kb) = 1)
    (h333 : ω (kc, kc, kc) = 1) : ω = 1 := by
  have hw' := (isMulCocycle₃_iff ω).1 hw
  have h113 : ω (ka, ka, kc) = 1 := by
    have h := hw' ka ka ka kb
    change ω (1, ka, kb) * ω (ka, ka, kc) =
      ω (ka, ka, ka) * ω (ka, 1, kb) * ω (ka, ka, kb) at h
    simpa only [hn.1, h111, hn.2.1, h112, one_mul, mul_one] using h
  have h131 : ω (ka, kc, ka) = 1 := by
    have h := hw' ka ka kb ka
    change ω (1, kb, ka) * ω (ka, ka, kc) =
      ω (ka, ka, kb) * ω (ka, kc, ka) * ω (ka, kb, ka) at h
    simpa only [hn.1, h113, h112, h121, one_mul, mul_one] using h.symm
  have h132 : ω (ka, kc, kb) = 1 := by
    have h := hw' ka ka kb kb
    change ω (1, kb, kb) * ω (ka, ka, 1) =
      ω (ka, ka, kb) * ω (ka, kc, kb) * ω (ka, kb, kb) at h
    simpa only [hn.1, hn.2.2, h112, h122, one_mul, mul_one] using h.symm
  have h133 : ω (ka, kc, kc) = 1 := by
    have h := hw' ka ka kb kc
    change ω (1, kb, kc) * ω (ka, ka, ka) =
      ω (ka, ka, kb) * ω (ka, kc, kc) * ω (ka, kb, kc) at h
    simpa only [hn.1, h111, h112, h123, one_mul, mul_one] using h.symm
  have h311 : ω (kc, ka, ka) = 1 := by
    have h := hw' ka kb ka ka
    change ω (kc, ka, ka) * ω (ka, kb, 1) =
      ω (ka, kb, ka) * ω (ka, kc, ka) * ω (kb, ka, ka) at h
    simpa only [hn.2.2, h121, h131, h211, one_mul, mul_one] using h
  have h312 : ω (kc, ka, kb) = 1 := by
    have h := hw' ka kb ka kb
    change ω (kc, ka, kb) * ω (ka, kb, kc) =
      ω (ka, kb, ka) * ω (ka, kc, kb) * ω (kb, ka, kb) at h
    simpa only [h123, h121, h132, h212, one_mul, mul_one] using h
  have h322 : ω (kc, kb, kb) = 1 := by
    have h := hw' ka kb kb kb
    change ω (kc, kb, kb) * ω (ka, kb, 1) =
      ω (ka, kb, kb) * ω (ka, 1, kb) * ω (kb, kb, kb) at h
    simpa only [hn.2.2, h122, hn.2.1, h222, one_mul, mul_one] using h
  have h233 : ω (kb, kc, kc) = 1 := by
    have h := hw' ka kb kc kc
    change ω (kc, kc, kc) * ω (ka, kb, 1) =
      ω (ka, kb, kc) * ω (ka, ka, kc) * ω (kb, kc, kc) at h
    simpa only [h333, hn.2.2, h123, h113, one_mul, mul_one] using h.symm
  have h213 : ω (kb, ka, kc) = 1 := by
    have h := hw' kb ka ka kb
    change ω (kc, ka, kb) * ω (kb, ka, kc) =
      ω (kb, ka, ka) * ω (kb, 1, kb) * ω (ka, ka, kb) at h
    simpa only [h312, h211, hn.2.1, h112, one_mul, mul_one] using h
  have h313 : ω (kc, ka, kc) = 1 := by
    have h := hw' ka kb ka kc
    change ω (kc, ka, kc) * ω (ka, kb, kb) =
      ω (ka, kb, ka) * ω (ka, kc, kc) * ω (kb, ka, kc) at h
    simpa only [h122, h121, h133, h213, one_mul, mul_one] using h
  have h232 : ω (kb, kc, kb) = 1 := by
    have h := hw' kb ka kb kb
    change ω (kc, kb, kb) * ω (kb, ka, 1) =
      ω (kb, ka, kb) * ω (kb, kc, kb) * ω (ka, kb, kb) at h
    simpa only [h322, hn.2.2, h212, h122, one_mul, mul_one] using h.symm
  have h332 : ω (kc, kc, kb) = 1 := by
    have h := hw' ka kb kc kb
    change ω (kc, kc, kb) * ω (ka, kb, ka) =
      ω (ka, kb, kc) * ω (ka, ka, kb) * ω (kb, kc, kb) at h
    simpa only [h121, h123, h112, h232, one_mul, mul_one] using h
  have h323 : ω (kc, kb, kc) = 1 := by
    have h := hw' kb ka kb kc
    change ω (kc, kb, kc) * ω (kb, ka, ka) =
      ω (kb, ka, kb) * ω (kb, kc, kc) * ω (ka, kb, kc) at h
    simpa only [h211, h212, h233, h123, one_mul, mul_one] using h
  have h223 : ω (kb, kb, kc) = 1 := by
    have h := hw' ka kb kb kc
    change ω (kc, kb, kc) * ω (ka, kb, ka) =
      ω (ka, kb, kb) * ω (ka, 1, kc) * ω (kb, kb, kc) at h
    simpa only [h323, h121, h122, hn.2.1, one_mul, mul_one] using h.symm
  have h221 : ω (kb, kb, ka) = 1 := by
    have h := hw' kb kb ka kb
    change ω (1, ka, kb) * ω (kb, kb, kc) =
      ω (kb, kb, ka) * ω (kb, kc, kb) * ω (kb, ka, kb) at h
    simpa only [hn.1, h223, h232, h212, one_mul, mul_one] using h.symm
  have h321 : ω (kc, kb, ka) = 1 := by
    have h := hw' ka kb kb ka
    change ω (kc, kb, ka) * ω (ka, kb, kc) =
      ω (ka, kb, kb) * ω (ka, 1, ka) * ω (kb, kb, ka) at h
    simpa only [h123, h122, hn.2.1, h221, one_mul, mul_one] using h
  have h231 : ω (kb, kc, ka) = 1 := by
    have h := hw' kb ka kb ka
    change ω (kc, kb, ka) * ω (kb, ka, kc) =
      ω (kb, ka, kb) * ω (kb, kc, ka) * ω (ka, kb, ka) at h
    simpa only [h321, h213, h212, h121, one_mul, mul_one] using h.symm
  have h331 : ω (kc, kc, ka) = 1 := by
    have h := hw' ka kb kc ka
    change ω (kc, kc, ka) * ω (ka, kb, kb) =
      ω (ka, kb, kc) * ω (ka, ka, ka) * ω (kb, kc, ka) at h
    simpa only [h122, h123, h111, h231, one_mul, mul_one] using h
  funext ⟨g, h, k⟩
  rcases klein_cases g with rfl | rfl | rfl | rfl <;>
    rcases klein_cases h with rfl | rfl | rfl | rfl <;>
    rcases klein_cases k with rfl | rfl | rfl | rfl <;>
    simp only [Pi.one_apply, hn.1, hn.2.1, hn.2.2,
      h111, h112, h113, h121, h122, h123, h131, h132, h133, h211, h212, h213, h221, h222,
      h223, h231, h232, h233, h311, h312, h313, h321, h322, h323, h331, h332, h333]

/-- A normalized Klein cocycle with all diagonal signs equal to one has zero class in
`H³(ℤ₂ × ℤ₂, ℂˣ)`. This is the trivial-class case of arXiv:2203.12563, lines 1845–1852. -/
theorem H3π_eq_zero_of_klein_diagonal_eq_one {ω : K4 × K4 × K4 → ℂˣ}
    (hw : IsMulCocycle₃ ω) (hn : IsNormalized₃ ω) (hd : ∀ g, ω (g, g, g) = 1) :
    H3π (Rep.ofMulDistribMulAction K4 ℂˣ) (cocyclesOfIsMulCocycle₃ hw) = 0 := by
  let a := ω (ka, ka, kb)
  let b := ω (ka, kb, ka)
  let c := ω (ka, kb, kb)
  let d := ω (ka, kb, kc)
  let e := ω (kb, ka, ka)
  let f := ω (kb, ka, kb)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (↑(a * e / b) : ℂ) (by decide : 0 < 2)
  have hz0 : z ≠ 0 := by
    intro h
    exact (a * e / b).ne_zero (by simpa [h] using hz.symm)
  let x := Units.mk0 z hz0
  have hx : x ^ 2 = a * e / b := Units.ext hz
  let β : K4 × K4 → ℂˣ := fun ⟨g, h⟩ ↦
    if g = ka then
      if h = ka then x * d / (c * f) else if h = kb then 1 / c
      else if h = kc then x * a * d / f else 1
    else if g = kb then
      if h = ka then 1 / (x * c) else if h = kc then f / x else 1
    else if g = kc ∧ h = ka then a * d / (b * f) else 1
  have hβ : IsNormalized₂ β := by
    constructor <;> intro g <;>
      simp [β, show (1 : K4) ≠ ka from by decide,
        show (1 : K4) ≠ kb from by decide,
        show (1 : K4) ≠ kc from by decide]
  let dβ : K4 × K4 × K4 → ℂˣ :=
    fun p ↦ ((scalarRepresentationEquiv K4).symm
      (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction K4 ℂˣ)
        (fun q ↦ scalarRepresentationEquiv K4 (Additive.ofMul (β q))) p)).toMul
  have hdβ (g h k : K4) :
      dβ (g, h, k) = (β (g, h * k) * β (h, k)) / (β (g, h) * β (g * h, k)) :=
    d₂₃_toMul_apply β g h k
  have hb112 : dβ (ka, ka, kb) = a := by
    rw [hdβ]
    change (x * a * d / f) * (1 / c) / ((x * d / (c * f)) * 1) = a
    apply Units.ext; push_cast; field_simp
  have hb121 : dβ (ka, kb, ka) = b := by
    rw [hdβ]
    change (x * a * d / f) * (1 / (x * c)) / ((1 / c) * (a * d / (b * f))) = b
    apply Units.ext; push_cast; field_simp
  have hb122 : dβ (ka, kb, kb) = c := by
    rw [hdβ]
    change 1 * 1 / ((1 / c) * 1) = c
    simp
  have hb123 : dβ (ka, kb, kc) = d := by
    rw [hdβ]
    change (x * d / (c * f)) * (f / x) / ((1 / c) * 1) = d
    apply Units.ext; push_cast; field_simp
  have hb211 : dβ (kb, ka, ka) = e := by
    rw [hdβ]
    change 1 * (x * d / (c * f)) / ((1 / (x * c)) * (a * d / (b * f))) = e
    calc
      _ = x ^ 2 * b / a := by apply Units.ext; push_cast; field_simp
      _ = e := by rw [hx]; simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have hb212 : dβ (kb, ka, kb) = f := by
    rw [hdβ]
    change (f / x) * (1 / c) / ((1 / (x * c)) * 1) = f
    apply Units.ext; push_cast; field_simp
  let η : K4 × K4 × K4 → ℂˣ := dβ⁻¹ * ω
  have hη (g h k : K4) : η (g, h, k) = ω (g, h, k) / dβ (g, h, k) := by
    simp only [η, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv, mul_comm]
  have hηw : IsMulCocycle₃ η := isMulCocycle₃_mul (isMulCocycle₃_inv (isMulCocycle₃_d₂₃ β)) hw
  have hηn : IsNormalized₃ η := (isNormalized₃_d₂₃ hβ).inv.mul hn
  have hηdiag (g : K4) : η (g, g, g) = 1 := by
    have hg : g * g = (1 : K4) := by revert g; decide
    rw [hη, hd, hdβ, hg, hβ.1, hβ.2]
    simp
  have hηone : η = 1 := by
    apply eq_one_of_klein_entries hηw hηn
    · rw [hη, hb112]; exact div_self' a
    · rw [hη, hb121]; exact div_self' b
    · rw [hη, hb122]; exact div_self' c
    · rw [hη, hb123]; exact div_self' d
    · rw [hη, hb211]; exact div_self' e
    · rw [hη, hb212]; exact div_self' f
    · exact hηdiag ka
    · exact hηdiag kb
    · exact hηdiag kc
  rw [H3π_eq_zero_iff_isMulCoboundary₃]
  have hωeq : ω = dβ := by
    funext p
    have hpt := congrFun hηone p
    simp only [η, Pi.mul_apply, Pi.inv_apply, Pi.one_apply] at hpt
    exact (inv_mul_eq_one.mp hpt).symm
  rw [hωeq]
  refine ⟨β, fun g h k ↦ ?_⟩
  change dβ (g, h, k) = dβ (g, h, k)
  rfl

/-- The diagonal values determine a normalized Klein cocycle up to equality in `H³(ℤ₂ × ℤ₂, ℂˣ)`
(arXiv:2203.12563, lines 1850–1852). -/
theorem H3π_eq_of_klein_diagonal_eq {ω ν : K4 × K4 × K4 → ℂˣ}
    (hw : IsMulCocycle₃ ω) (hn : IsNormalized₃ ω)
    (hv : IsMulCocycle₃ ν) (hvn : IsNormalized₃ ν)
    (hd : ∀ g, ω (g, g, g) = ν (g, g, g)) :
    H3π (Rep.ofMulDistribMulAction K4 ℂˣ) (cocyclesOfIsMulCocycle₃ hw) =
      H3π (Rep.ofMulDistribMulAction K4 ℂˣ) (cocyclesOfIsMulCocycle₃ hv) := by
  have hq : IsMulCocycle₃ (ω * ν⁻¹) := isMulCocycle₃_mul hw (isMulCocycle₃_inv hv)
  have hqn : IsNormalized₃ (ω * ν⁻¹) := hn.mul hvn.inv
  have hqd (g) : (ω * ν⁻¹) (g, g, g) = 1 := by
    simp only [Pi.mul_apply, Pi.inv_apply, hd, mul_inv_cancel]
  have h0 := (H3π_eq_zero_iff_isMulCoboundary₃ hq).1
    (H3π_eq_zero_of_klein_diagonal_eq_one hq hqn hqd)
  rw [H3π_eq_iff_isMulCoboundary₃_div]
  simpa only [div_eq_mul_inv] using h0

/-- Order-two cyclic invariants determine arbitrary Klein cocycles up to equality in
`H³(ℤ₂ × ℤ₂, ℂˣ)`. This is the normalization-independent form of arXiv:2203.12563,
lines 1850–1852. -/
theorem H3π_eq_iff_klein_cyclicInvariant_eq {ω ν : K4 × K4 × K4 → ℂˣ}
    (hw : IsMulCocycle₃ ω) (hv : IsMulCocycle₃ ν) :
    H3π (Rep.ofMulDistribMulAction K4 ℂˣ) (cocyclesOfIsMulCocycle₃ hw) =
        H3π (Rep.ofMulDistribMulAction K4 ℂˣ) (cocyclesOfIsMulCocycle₃ hv) ↔
      ∀ g, cyclicInvariant ω g 2 = cyclicInvariant ν g 2 := by
  have hg (g : K4) : g ^ 2 = 1 := by revert g; decide
  constructor
  · intro h g
    exact cyclicInvariant_eq_of_H3π_eq hw hv h (hg g)
  · intro h
    obtain ⟨ω', hw', hn', hc'⟩ := exists_isNormalized₃_H3π_eq hw
    obtain ⟨ν', hv', hvn', hcv'⟩ := exists_isNormalized₃_H3π_eq hv
    rw [← hc', ← hcv']
    apply H3π_eq_of_klein_diagonal_eq hw' hn' hv' hvn'
    intro g
    have he := (cyclicInvariant_eq_of_H3π_eq hw' hw hc' (hg g)).trans
      ((h g).trans (cyclicInvariant_eq_of_H3π_eq hv' hv hcv' (hg g)).symm)
    simpa [cyclicInvariant, Finset.prod_range_succ, hn'.2.1, hvn'.2.1] using he

/-- Each diagonal value of a normalized Klein cocycle is a sign
(arXiv:2203.12563, lines 1850–1852). -/
private theorem exists_klein_diagonal_sign {ω : K4 × K4 × K4 → ℂˣ}
    (hw : IsMulCocycle₃ ω) (hn : IsNormalized₃ ω) (g : K4) :
    ∃ p : ZMod 2, ω (g, g, g) = (-1) ^ p.val := by
  have hg : g * g = (1 : K4) := by revert g; decide
  have he := (isMulCocycle₃_iff ω).1 hw g g g g
  simp only [hg, hn.1, hn.2.1, hn.2.2, mul_one] at he
  have hi : (ω (g, g, g))⁻¹ = ω (g, g, g) := by
    calc
      _ = (ω (g, g, g))⁻¹ * 1 := (mul_one _).symm
      _ = (ω (g, g, g))⁻¹ * (ω (g, g, g) * ω (g, g, g)) := by rw [← he]
      _ = ω (g, g, g) := by simp
  rcases (Units.inv_eq_self_iff _).mp hi with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa [ZMod.val_one] using h⟩

/-- Every normalized Klein cocycle belongs to one of the eight classes
(arXiv:2203.12563, lines 1845–1852). -/
private theorem exists_H3π_eq_kleinCocycleFamily_of_isNormalized₃ {ω : K4 × K4 × K4 → ℂˣ}
    (hw : IsMulCocycle₃ ω) (hn : IsNormalized₃ ω) :
    ∃ p q r : ZMod 2,
      H3π (Rep.ofMulDistribMulAction K4 ℂˣ) (cocyclesOfIsMulCocycle₃ hw) =
        H3π (Rep.ofMulDistribMulAction K4 ℂˣ)
          (cocyclesOfIsMulCocycle₃ (kleinCocycleFamily_isMulCocycle₃ p q r)) := by
  obtain ⟨p, hp⟩ := exists_klein_diagonal_sign hw hn ka
  obtain ⟨q, hq⟩ := exists_klein_diagonal_sign hw hn kb
  obtain ⟨t, ht⟩ := exists_klein_diagonal_sign hw hn kc
  refine ⟨p, q, p + q + t, H3π_eq_of_klein_diagonal_eq hw hn
    (kleinCocycleFamily_isMulCocycle₃ _ _ _)
    (kleinCocycleFamily_isNormalized₃ _ _ _) ?_⟩
  intro g
  rcases klein_cases g with rfl | rfl | rfl | rfl
  · rw [hn.1]
    exact ((kleinCocycleFamily_isNormalized₃ _ _ _).1 _ _).symm
  · simpa [kleinCocycleFamily] using hp
  · simpa [kleinCocycleFamily] using hq
  · rw [ht]
    fin_cases p <;> fin_cases q <;> fin_cases t <;> rfl

/-- The eight displayed cocycles exhaust all Klein three-cocycle classes, with no
normalization assumption (arXiv:2203.12563, lines 1845–1852). -/
theorem exists_H3π_eq_kleinCocycleFamily {ω : K4 × K4 × K4 → ℂˣ} (hw : IsMulCocycle₃ ω) :
    ∃ p q r : ZMod 2,
      H3π (Rep.ofMulDistribMulAction K4 ℂˣ) (cocyclesOfIsMulCocycle₃ hw) =
        H3π (Rep.ofMulDistribMulAction K4 ℂˣ)
          (cocyclesOfIsMulCocycle₃ (kleinCocycleFamily_isMulCocycle₃ p q r)) := by
  obtain ⟨ν, hv, hvn, hc⟩ := exists_isNormalized₃_H3π_eq hw
  obtain ⟨p, q, r, he⟩ := exists_H3π_eq_kleinCocycleFamily_of_isNormalized₃ hv hvn
  exact ⟨p, q, r, hc.symm.trans he⟩

/-- Every Klein three-cocycle has a unique parameter triple in the source table
(arXiv:2203.12563, lines 1845–1882). -/
theorem existsUnique_H3π_eq_kleinCocycleFamily {ω : K4 × K4 × K4 → ℂˣ} (hw : IsMulCocycle₃ ω) :
    ∃! p : ZMod 2 × ZMod 2 × ZMod 2,
      H3π (Rep.ofMulDistribMulAction K4 ℂˣ) (cocyclesOfIsMulCocycle₃ hw) =
        H3π (Rep.ofMulDistribMulAction K4 ℂˣ)
          (cocyclesOfIsMulCocycle₃ (kleinCocycleFamily_isMulCocycle₃ p.1 p.2.1 p.2.2)) := by
  obtain ⟨p, q, r, he⟩ := exists_H3π_eq_kleinCocycleFamily hw
  refine ⟨(p, q, r), he, ?_⟩
  rintro ⟨p', q', r'⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := (H3π_kleinCocycleFamily_eq_iff p' q' r' p q r).mp (h.symm.trans he)
  rfl

/-- The parameter triples add under multiplication of cocycles
(arXiv:2203.12563, lines 1845–1848). -/
theorem kleinCocycleFamily_add (p q r p' q' r' : ZMod 2) :
    kleinCocycleFamily (p + p') (q + q') (r + r') =
      kleinCocycleFamily p q r * kleinCocycleFamily p' q' r' := by
  funext ⟨g, h, k⟩
  simp only [Pi.mul_apply, kleinCocycleFamily, ← ZMod.neg_one_pow_val_add]
  congr 2
  ring

/-- The order-two cyclic invariant at the identity is always trivial. -/
private theorem cyclicInvariant_one_of_isMulCocycle₃ {G : Type} [Group G]
    {ω : G × G × G → ℂˣ} (hw : IsMulCocycle₃ ω) : cyclicInvariant ω 1 2 = 1 := by
  have he := (isMulCocycle₃_iff ω).1 hw 1 1 1 1
  simp only [one_mul] at he
  have he' : (ω (1, 1, 1) * ω (1, 1, 1)) * 1 = (ω (1, 1, 1) * ω (1, 1, 1)) * ω (1, 1, 1) := by
    simpa only [mul_one] using he
  have h0 : ω (1, 1, 1) = 1 := (mul_left_cancel he').symm
  simp [cyclicInvariant, h0]

/-- The three nonidentity cyclic invariants detect every Klein cohomology class
(arXiv:2203.12563, lines 1850–1852), without a normalization assumption. -/
theorem H3π_eq_iff_klein_three_cyclicInvariants {ω ν : K4 × K4 × K4 → ℂˣ}
    (hw : IsMulCocycle₃ ω) (hv : IsMulCocycle₃ ν) :
    H3π (Rep.ofMulDistribMulAction K4 ℂˣ) (cocyclesOfIsMulCocycle₃ hw) =
        H3π (Rep.ofMulDistribMulAction K4 ℂˣ) (cocyclesOfIsMulCocycle₃ hv) ↔
      cyclicInvariant ω ka 2 = cyclicInvariant ν ka 2 ∧
      cyclicInvariant ω kb 2 = cyclicInvariant ν kb 2 ∧
      cyclicInvariant ω kc 2 = cyclicInvariant ν kc 2 := by
  rw [H3π_eq_iff_klein_cyclicInvariant_eq hw hv]
  constructor
  · intro h
    exact ⟨h ka, h kb, h kc⟩
  · rintro ⟨ha, hb, hc⟩ g
    rcases klein_cases g with rfl | rfl | rfl | rfl
    · rw [cyclicInvariant_one_of_isMulCocycle₃ hw, cyclicInvariant_one_of_isMulCocycle₃ hv]
    · exact ha
    · exact hb
    · exact hc

/-- The homomorphism from the three binary parameters to their degree-three cohomology
class (arXiv:2203.12563, lines 1845–1848). -/
noncomputable def kleinAnomalyClass : (ZMod 2 × ZMod 2 × ZMod 2) →+
    H3 (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ) :=
  AddMonoidHom.mk' (fun p ↦
    H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
      (cocyclesOfIsMulCocycle₃ (kleinCocycleFamily_isMulCocycle₃ p.1 p.2.1 p.2.2))) (by
    intro p q
    have hmul := H3π_mul
      (kleinCocycleFamily_isMulCocycle₃ p.1 p.2.1 p.2.2)
      (kleinCocycleFamily_isMulCocycle₃ q.1 q.2.1 q.2.2)
    rw [← hmul]
    congr 1
    apply Subtype.ext
    funext x
    change Additive.ofMul (kleinCocycleFamily (p.1 + q.1) (p.2.1 + q.2.1) (p.2.2 + q.2.2) x) =
      Additive.ofMul
        ((kleinCocycleFamily p.1 p.2.1 p.2.2 * kleinCocycleFamily q.1 q.2.1 q.2.2) x)
    rw [kleinCocycleFamily_add])

/-- The eight binary triples give every degree-three cohomology class exactly once
(arXiv:2203.12563, lines 1845–1852). -/
theorem kleinAnomalyClass_bijective : Function.Bijective kleinAnomalyClass := by
  constructor
  · rintro ⟨p, q, r⟩ ⟨p', q', r'⟩ h
    obtain ⟨rfl, rfl, rfl⟩ := (H3π_kleinCocycleFamily_eq_iff p q r p' q' r').1 h
    rfl
  · intro c
    obtain ⟨ω, hω, rfl⟩ := exists_H3π_eq c
    obtain ⟨p, q, r, he⟩ := exists_H3π_eq_kleinCocycleFamily hω
    exact ⟨(p, q, r), he.symm⟩

/-- The isomorphism `H³(ℤ₂ × ℤ₂, ℂˣ) ≃ ℤ₂³`, on Mathlib's cohomology type; the source
states it with `U(1)` coefficients (arXiv:2203.12563, lines 1845–1852). -/
noncomputable def kleinH3Equiv :
    H3 (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ) ≃+
      (ZMod 2 × ZMod 2 × ZMod 2) :=
  (AddEquiv.ofBijective kleinAnomalyClass kleinAnomalyClass_bijective).symm

end ScalarCohomology
