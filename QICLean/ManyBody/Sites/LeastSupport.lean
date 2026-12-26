/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Placement.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Least support and weight of an operator

An operator on a system of sites is supported on a region when it acts as the identity outside
it (`ManyBody.IsSupportedOn`). Supports are closed under intersection
(`ManyBody.IsSupportedOn.inter`), so every operator has a least support `Matrix.opSupport A`.
The *weight* `Matrix.opWeight A` is the number of sites of the least support, equivalently the
least size of a region on which `A` is supported. The operators of weight at most `t` span the
subspace `ManyBody.weightAtMostOperators X t`; it is the sum of the subalgebras of operators
supported on regions of at most `t` sites.

## Main definitions

* `Matrix.opSupport A` — the least region on which `A` is supported.
* `Matrix.opWeight A` — the number of sites of the least support.
* `ManyBody.weightAtMostOperators X t` — the span of the operators of weight at most `t`.

## Main results

* `Matrix.opSupport_subset_iff` — `A` is supported on `S` exactly when `S` contains the least
  support of `A`.
* `Matrix.opWeight_le_iff` — weight at most `t` means supported on some region of at most `t`
  sites.
* `Matrix.opWeight_mul_le` — the weight of a product is at most the sum of the weights.
* `Matrix.opSupport_eq_empty_iff` — the operators of weight `0` are the scalars.
* `ManyBody.mul_mem_weightAtMostOperators`, `ManyBody.weightAtMostOperators_add_le_span_mul` —
  products of operators of weight at most `s` and at most `t` have weight at most `s + t`, and
  the products `Eᴴ F` span the operators of weight at most `s + t`.

## References

* D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 1.9 (the
  weight of an operator on a register).

Moved from FTQCLean, `FTQCLean/Quantum/Register/Support.lean` at commit `951350f2a7`
(Apache-2.0). Changes: the subspace `siteErrors X t` is renamed `weightAtMostOperators X t` and
moved to the namespace `ManyBody`; `Matrix.opWeight_one` and `Matrix.opSupport_eq_empty_iff`
assume finite basis types (`Finite`).
-/

@[expose] public section

open Matrix ManyBody

variable {ι : Type*} {X : ι → Type*}

namespace Matrix

section Weight

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- The least region on which the operator `A` is supported: the intersection of all its
supports. -/
noncomputable def opSupport (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) : Finset ι :=
  (Finset.univ.filter fun S : Finset ι ↦ IsSupportedOn A S).inf id

/-- Every operator is supported on its least support. -/
theorem isSupportedOn_opSupport (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    IsSupportedOn A A.opSupport := by
  classical
  unfold opSupport
  refine Finset.inf_induction ?_ (fun S hS T hT ↦ hS.inter hT) fun S hS ↦ ?_
  · exact isSupportedOn_univ A
  · exact (Finset.mem_filter.mp hS).2

/-- `A` is supported on `S` exactly when `S` contains the least support of `A`. -/
theorem opSupport_subset_iff {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} {S : Finset ι} :
    A.opSupport ⊆ S ↔ IsSupportedOn A S := by
  classical
  refine ⟨fun h ↦ (isSupportedOn_opSupport A).mono h, fun h ↦ ?_⟩
  exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)

/-- The weight of an operator: the number of sites of its least support, that is, the least
size of a region on which it is supported (Gottesman, Definition 1.9). Scalar multiples of the
identity have weight `0`. -/
noncomputable def opWeight (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) : ℕ :=
  A.opSupport.card

/-- Weight at most `t` means supported on some region of at most `t` sites. -/
theorem opWeight_le_iff {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} {t : ℕ} :
    A.opWeight ≤ t ↔ ∃ S : Finset ι, S.card ≤ t ∧ IsSupportedOn A S :=
  ⟨fun h ↦ ⟨A.opSupport, h, isSupportedOn_opSupport A⟩,
    fun ⟨_, hS, hA⟩ ↦ (Finset.card_le_card (opSupport_subset_iff.mpr hA)).trans hS⟩

/-- The weight of an operator supported on `S` is at most the number of sites of `S`. -/
theorem _root_.ManyBody.IsSupportedOn.opWeight_le {A : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {S : Finset ι} (hA : IsSupportedOn A S) : A.opWeight ≤ S.card :=
  Finset.card_le_card (opSupport_subset_iff.mpr hA)

theorem opWeight_le_card (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    A.opWeight ≤ Fintype.card ι :=
  (isSupportedOn_univ A).opWeight_le

@[simp]
theorem opSupport_conjTranspose (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    Aᴴ.opSupport = A.opSupport := by
  refine Finset.Subset.antisymm ?_ ?_
  · exact opSupport_subset_iff.mpr (isSupportedOn_opSupport A).conjTranspose
  · have h := (isSupportedOn_opSupport Aᴴ).conjTranspose
    rw [conjTranspose_conjTranspose] at h
    exact opSupport_subset_iff.mpr h

@[simp]
theorem opWeight_conjTranspose (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    Aᴴ.opWeight = A.opWeight := by
  rw [opWeight, opWeight, opSupport_conjTranspose]

variable [∀ i, Fintype (X i)]

/-- The least support of a product is contained in the union of the least supports. -/
theorem opSupport_mul_subset (A B : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (A * B).opSupport ⊆ A.opSupport ∪ B.opSupport :=
  opSupport_subset_iff.mpr
    (((isSupportedOn_opSupport A).mono Finset.subset_union_left).mul
      ((isSupportedOn_opSupport B).mono Finset.subset_union_right))

/-- The weight of a product is at most the sum of the weights. -/
theorem opWeight_mul_le (A B : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (A * B).opWeight ≤ A.opWeight + B.opWeight :=
  (Finset.card_le_card (opSupport_mul_subset A B)).trans (Finset.card_union_le _ _)

omit [∀ i, Fintype (X i)] in
@[simp]
theorem opWeight_one [∀ i, Finite (X i)] [∀ i, DecidableEq (X i)] :
    (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ).opWeight = 0 :=
  have := fun i ↦ Fintype.ofFinite (X i)
  Nat.le_zero.mp
    (IsSupportedOn.opWeight_le (one_mem (supportedOperators X (∅ : Finset ι)))
      |>.trans (by simp))

omit [∀ i, Fintype (X i)] in
/-- An operator has empty least support exactly when it is a scalar multiple of the
identity. -/
theorem opSupport_eq_empty_iff [∀ i, Finite (X i)] [∀ i, DecidableEq (X i)]
    {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} : A.opSupport = ∅ ↔ ∃ c : ℂ, A = c • 1 := by
  have := fun i ↦ Fintype.ofFinite (X i)
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hA := isSupportedOn_opSupport A
    rw [h] at hA
    exact hA.exists_eq_smul_one_of_empty
  · rw [hc]
    exact Finset.subset_empty.mp
      (opSupport_subset_iff.mpr (SMulMemClass.smul_mem c (one_mem (supportedOperators X ∅))))

end Weight

end Matrix

namespace ManyBody

section WeightAtMost

variable [Fintype ι] [DecidableEq ι]

/-- The operators of weight at most `t`: the sums of operators each of which is supported on
some region of at most `t` sites, the regions being allowed to differ from term to term. -/
def weightAtMostOperators (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (t : ℕ) : Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
  ⨆ S : {S : Finset ι // S.card ≤ t},
    Subalgebra.toSubmodule (supportedOperators X S).toSubalgebra

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem IsSupportedOn.mem_weightAtMostOperators {A : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {S : Finset ι} {t : ℕ} (hA : IsSupportedOn A S) (hS : S.card ≤ t) :
    A ∈ weightAtMostOperators X t :=
  Submodule.mem_iSup_of_mem (⟨S, hS⟩ : {S : Finset ι // S.card ≤ t}) hA

/-- An operator of weight at most `t` lies in `weightAtMostOperators X t`. -/
theorem mem_weightAtMostOperators_of_opWeight_le {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} {t : ℕ}
    (hA : A.opWeight ≤ t) : A ∈ weightAtMostOperators X t :=
  (isSupportedOn_opSupport A).mem_weightAtMostOperators hA

/-- `weightAtMostOperators X t` is the span of the operators of weight at most `t`. -/
theorem weightAtMostOperators_eq_span (t : ℕ) :
    weightAtMostOperators X t =
      Submodule.span ℂ {A : Matrix (∀ i, X i) (∀ i, X i) ℂ | A.opWeight ≤ t} := by
  refine le_antisymm (iSup_le fun S A hA ↦ ?_) (Submodule.span_le.mpr fun A hA ↦ ?_)
  · exact Submodule.subset_span (IsSupportedOn.opWeight_le hA |>.trans S.property)
  · exact mem_weightAtMostOperators_of_opWeight_le hA

theorem weightAtMostOperators_mono {s t : ℕ} (h : s ≤ t) :
    weightAtMostOperators X s ≤ weightAtMostOperators X t :=
  iSup_le fun S _ hA ↦ IsSupportedOn.mem_weightAtMostOperators hA (S.property.trans h)

theorem one_mem_weightAtMostOperators (t : ℕ) :
    (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ) ∈ weightAtMostOperators X t :=
  IsSupportedOn.mem_weightAtMostOperators (one_mem (supportedOperators X (∅ : Finset ι)))
    (by simp)

/-- The adjoint of an operator of weight at most `t` has weight at most `t`. -/
theorem conjTranspose_mem_weightAtMostOperators {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} {t : ℕ}
    (hA : A ∈ weightAtMostOperators X t) : Aᴴ ∈ weightAtMostOperators X t := by
  rw [weightAtMostOperators_eq_span] at hA ⊢
  induction hA using Submodule.span_induction with
  | mem A hA => exact Submodule.subset_span (by simpa using hA)
  | zero => simp
  | add A B _ _ hA hB => rw [conjTranspose_add]; exact add_mem hA hB
  | smul c A _ hA => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ hA

/-- If the system has at most `t` sites, every operator has weight at most `t`. -/
theorem weightAtMostOperators_eq_top {t : ℕ} (h : Fintype.card ι ≤ t) :
    weightAtMostOperators X t = ⊤ :=
  eq_top_iff.mpr fun A _ ↦
    (isSupportedOn_univ A).mem_weightAtMostOperators (by rwa [Finset.card_univ])

/-- The product of operators of weight at most `s` and at most `t` has weight at most
`s + t`. -/
theorem mul_mem_weightAtMostOperators {A B : Matrix (∀ i, X i) (∀ i, X i) ℂ} {s t : ℕ}
    (hA : A ∈ weightAtMostOperators X s) (hB : B ∈ weightAtMostOperators X t) :
    A * B ∈ weightAtMostOperators X (s + t) := by
  rw [weightAtMostOperators_eq_span] at *
  have h := Submodule.mul_mem_mul hA hB
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨A, hA, B, hB, rfl⟩
  exact (Matrix.opWeight_mul_le A B).trans (add_le_add hA hB)

/-- Every operator of weight at most `s + t` is a sum of products `Eᴴ * F` of an operator `E` of
weight at most `s` and an operator `F` of weight at most `t`. -/
theorem weightAtMostOperators_add_le_span_mul (s t : ℕ) :
    weightAtMostOperators X (s + t) ≤ Submodule.span ℂ
      {G | ∃ E ∈ weightAtMostOperators X s, ∃ F ∈ weightAtMostOperators X t, G = Eᴴ * F} := by
  refine iSup_le fun S ↦ ?_
  rw [supportedOperators_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨S₁, hS₁, hcard⟩ := Finset.exists_subset_card_eq (min_le_right s S.val.card)
  have hS := S.property
  refine Submodule.subset_span ⟨(piKronecker fun i ↦ if i ∈ S₁ then B i else 1)ᴴ,
    IsSupportedOn.conjTranspose (piKronecker_mem_supportedOperators fun i hi ↦ ite_eq_right hi)
      |>.mem_weightAtMostOperators (hcard ▸ min_le_left _ _),
    piKronecker fun i ↦ if i ∈ S.val \ S₁ then B i else 1,
    IsSupportedOn.mem_weightAtMostOperators
      (piKronecker_mem_supportedOperators fun i hi ↦ ite_eq_right hi)
      (by rw [Finset.card_sdiff_of_subset hS₁]; omega), ?_⟩
  rw [conjTranspose_conjTranspose, piKronecker_mul]
  refine congrArg piKronecker (funext fun i ↦ ?_)
  by_cases h₁ : i ∈ S₁
  · simp [h₁, hS₁ h₁]
  · by_cases h : i ∈ S.val
    · simp [h₁, h]
    · simp [h₁, h, hB i h]

end WeightAtMost

end ManyBody
