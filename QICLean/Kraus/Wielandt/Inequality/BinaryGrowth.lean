/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.Inequality.Binary
import QICLean.Algebra.MatrixAlgebra.ScalarCommutant

/-!
# Exact second-step growth in dimension two of the Kraus span

Suppose `S` is the span of `A, B` with `A` invertible. If a quadratic
relation `A U = B V` holds and `U,V` form a basis of `S`, then `V` is
invertible. This lets a nonscalar matrix pass through every word of a
given length with the same transformation, contradicting normality.

Thus a normal, two-dimensional span with a unit either has independent
quadratic products or contains two nonzero elements with zero product.
-/

@[expose] public section

open Matrix Module
open scoped Matrix

namespace Kraus

variable {ι : Type*} {D : ℕ}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
variable {K : ι → Matrix (Fin D) (Fin D) ℂ} {P : Matrix (Fin D) (Fin D) ℂ}

/-- A matrix that can pass through every sufficiently long word,
with the result on the other side depending only on the length, is
necessarily scalar. It suffices to test one spanning length. -/
theorem eq_smul_one_of_intertwines_wordSpan_eq_top {n : ℕ}
    (ht : wordSpan K n = ⊤) {L R : Mat}
    (h : ∀ M ∈ wordSpan K n, M * L = R * M) :
    ∃ c : ℂ, L = c • 1 := by
  rw [ht] at h
  have hLR : L = R := by simpa using h 1 Submodule.mem_top
  subst R
  obtain ⟨c, hc⟩ := Matrix.isScalar_of_commute_span_eq_top L
    (Submodule.span_univ : Submodule.span ℂ (Set.univ : Set Mat) = ⊤)
    (fun M _ ↦ (h M Submodule.mem_top).symm)
  exact ⟨c, by rw [hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

private theorem scalar_of_intertwiner_step (hK : IsNormal K)
    (hstep : ∀ L R : Mat, (∀ M ∈ wordSpan K 1, M * L = R * M) →
      ∃ T, ∀ M ∈ wordSpan K 1, M * R = T * M) {L R : Mat}
    (h : ∀ M ∈ wordSpan K 1, M * L = R * M) : ∃ c : ℂ, L = c • 1 := by
  obtain ⟨n, hn, htop⟩ := hK
  suffices ∃ T, ∀ M ∈ wordSpan K n, M * L = T * M by
    obtain ⟨T, hT⟩ := this
    exact eq_smul_one_of_intertwines_wordSpan_eq_top htop hT
  clear hn htop
  induction n generalizing L R with
  | zero =>
    refine ⟨L, ?_⟩
    intro M hM
    rw [wordSpan_zero] at hM
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hM
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
  | succ n ih =>
    obtain ⟨S, hS⟩ := hstep L R h
    obtain ⟨T, hT⟩ := ih hS
    refine ⟨T, ?_⟩
    intro M hM
    rw [wordSpan_succ] at hM
    refine Submodule.mul_induction_on hM ?_ ?_
    · intro U hU V hV
      rw [Matrix.mul_assoc, h V hV, ← Matrix.mul_assoc, hT U hU, Matrix.mul_assoc]
    · intro U V hu hv
      rw [Matrix.add_mul, Matrix.mul_add, hu, hv]

private theorem exists_relation_of_finrank_lt {A B : Mat}
    (hA : A ∈ wordSpan K 1) (hB : B ∈ wordSpan K 1)
    (hd : krausRank K = 2) (hlt : finrank ℂ (wordSpan K 2) < 4) :
    ∃ U ∈ wordSpan K 1, ∃ V ∈ wordSpan K 1, A * U = B * V ∧ (U ≠ 0 ∨ V ≠ 0) := by
  let S := wordSpan K 1
  let f : (S × S) →ₗ[ℂ] Mat :=
    ((LinearMap.mulLeft ℂ A).comp S.subtype).coprod
      (-((LinearMap.mulLeft ℂ B).comp S.subtype))
  have hm (x : S × S) : f x ∈ wordSpan K 2 := by
    change A * (x.1 : Mat) + -(B * (x.2 : Mat)) ∈ wordSpan K (1 + 1)
    rw [wordSpan_add]
    exact Submodule.add_mem _ (Submodule.mul_mem_mul hA x.1.property)
      (Submodule.neg_mem _ (Submodule.mul_mem_mul hB x.2.property))
  let g := f.codRestrict _ hm
  have hker : LinearMap.ker g ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    change finrank ℂ S = 2 at hd
    rw [finrank_prod, hd]
    exact hlt
  obtain ⟨⟨U, V⟩, he, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨U, U.property, V, V.property, ?_, ?_⟩
  · have h := congrArg Subtype.val (LinearMap.mem_ker.mp he)
    change A * (U : Mat) + -(B * (V : Mat)) = 0 at h
    exact sub_eq_zero.mp h
  · by_contra! h
    exact hn (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))

private theorem intertwines_pair {A B L R : Mat}
    (he : wordSpan K 1 = Submodule.span ℂ {B, A})
    (hA : A * L = R * A) (hB : B * L = R * B) :
    ∀ M ∈ wordSpan K 1, M * L = R * M := by
  intro M hM
  rw [he] at hM
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hM
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hA, hB, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul]

private theorem not_basis_relation (hK : IsNormal K) {A B U V : Mat}
    (he : wordSpan K 1 = Submodule.span ℂ {B, A}) (hu : IsUnit A)
    (hA : A ∈ wordSpan K 1) (hb : B ∉ ℂ ∙ A)
    (hU : U ∈ wordSpan K 1) (hV : V ∈ wordSpan K 1)
    (he' : wordSpan K 1 = Submodule.span ℂ {U, V}) (hr : A * U = B * V) : False := by
  have h₁ := A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp hu)
  have h₂ := A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hu)
  have hv : IsUnit V := by
    rw [he'] at hA
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hA
    have heq : (a • B + b • A) * V = A * A := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, ← hr,
        ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add, hab]
    have h' : IsUnit ((a • B + b • A) * V) := heq.symm ▸ hu.mul hu
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, isUnit_iff_ne_zero, mul_ne_zero_iff] at h'
    exact V.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h'.2)
  have hstep (L R : Mat) (h : ∀ M ∈ wordSpan K 1, M * L = R * M) :
      ∃ T, ∀ M ∈ wordSpan K 1, M * R = T * M := by
    let T := A * R * A⁻¹
    have hTA : T * A = A * R := by
      rw [show T = A * R * A⁻¹ from rfl, Matrix.mul_assoc, h₁, Matrix.mul_one]
    refine ⟨T, intertwines_pair he hTA.symm ?_⟩
    apply hv.mul_right_cancel
    rw [Matrix.mul_assoc B, ← h V hV, ← Matrix.mul_assoc B, ← hr,
      Matrix.mul_assoc T, ← hr, ← Matrix.mul_assoc T, hTA, Matrix.mul_assoc,
      Matrix.mul_assoc, h U hU]
  have hbase : ∀ M ∈ wordSpan K 1, M * (A⁻¹ * B) = B * A⁻¹ * M := by
    apply intertwines_pair he
    · rw [← Matrix.mul_assoc, h₂, Matrix.one_mul, Matrix.mul_assoc, h₁, Matrix.mul_one]
    · rw [Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := scalar_of_intertwiner_step hK hstep hbase
  exact hb (Submodule.mem_span_singleton.mpr ⟨c, by
    rw [← Matrix.mul_one A, ← Matrix.mul_smul, ← hc, ← Matrix.mul_assoc, h₂, Matrix.one_mul]⟩)

/-- **Quadratic growth or zero divisors.** The four length-two
products of any basis are independent if a normal two-dimensional
Kraus span contains a unit and has no nontrivial zero products. -/
theorem finrank_wordSpan_two_of_krausRank_two [NeZero D] (hK : IsNormal K)
    (hd : krausRank K = 2) {A : Mat} (hA : A ∈ wordSpan K 1) (hu : IsUnit A)
    (hprod : ∀ U ∈ wordSpan K 1, ∀ V ∈ wordSpan K 1, U ≠ 0 → V ≠ 0 → U * V ≠ 0) :
    finrank ℂ (wordSpan K 2) = 4 := by
  apply le_antisymm
  · have h := wordSpan_finrank_le_krausRank_pow K 2
    rw [hd] at h
    exact h
  by_contra! hlt
  obtain ⟨B, hB, hb, he⟩ := exists_wordSpan_one_eq_span_pair hd hA hu.ne_zero
  obtain ⟨U, hU, V, hV, hr, hn⟩ := exists_relation_of_finrank_lt hA hB hd hlt
  have hv : V ≠ 0 := by
    rintro rfl
    rw [Matrix.mul_zero] at hr
    exact hn.elim (fun h ↦ h (hu.mul_left_cancel (hr.trans (Matrix.mul_zero _).symm)))
      (fun h ↦ h rfl)
  have hu' : U ∉ ℂ ∙ V := by
    intro h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    have hc : c • A - B ≠ 0 := fun h ↦ hb (Submodule.mem_span_singleton.mpr ⟨c, sub_eq_zero.mp h⟩)
    apply hprod _ (Submodule.sub_mem _ (Submodule.smul_mem _ c hA) hB) V hV hc hv
    rw [Matrix.sub_mul, Matrix.smul_mul, ← Matrix.mul_smul, hr, sub_self]
  exact not_basis_relation hK he hu hA hb hU hV (wordSpan_one_eq_span_pair hd hV hv hU hu') hr

/-- In the absence of zero products the second step improves the
rank-two invertible-element upper bound by one. -/
theorem wielandtIndex_le_sq_sub_two_of_no_zero_products [NeZero D] (hK : IsNormal K)
    (hD : 2 ≤ D) (hd : krausRank K = 2) {A : Mat} (hA : A ∈ wordSpan K 1) (hu : IsUnit A)
    (hprod : ∀ U ∈ wordSpan K 1, ∀ V ∈ wordSpan K 1, U ≠ 0 → V ≠ 0 → U * V ≠ 0) :
    wielandtIndex K ≤ D ^ 2 - 2 := by
  have h := wielandtIndex_le_of_isUnit_at K hK hA hu (show 0 < 2 by decide)
  rw [finrank_wordSpan_two_of_krausRank_two hK hd hA hu hprod] at h
  have : 4 ≤ D ^ 2 := by nlinarith
  omega

end Kraus
