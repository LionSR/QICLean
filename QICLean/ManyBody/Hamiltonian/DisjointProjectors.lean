/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundPatch
public import QICLean.ManyBody.Hamiltonian.SquareGap
public import QICLean.ManyBody.Sites.Support
import QICLean.ManyBody.Sites.Product.ProductOperatorTrace
import QICLean.Analysis.Support.InverseSandwich
import QICLean.Spectral.Projection.KernelProjection

/-!
# Simultaneous constraints on disjoint supports

The fraction of the Hilbert space satisfying a collection of disjoint
projector constraints is exactly the product of the individual fractions.
This includes unused sites, empty supports and inconsistent constraints.
-/

@[expose] public section

open Matrix Module Finset
open scoped ComplexOrder MatrixOrder

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
  {ι : Type*} [Fintype ι]

/-- Every positive local contribution annihilates the zero-energy subspace. -/
theorem mul_kernelProjection_sum_eq_zero {A : ι → Matrix n n ℂ}
    (h : ∀ i, (A i).PosSemidef) (j : ι) :
    A j * kernelProjection (∑ i, A i) = 0 := by
  have hH := (posSemidef_sum univ fun i _ ↦ h i).isHermitian
  have hle : A j ≤ ∑ i, A i :=
    single_le_sum (f := A) (fun i _ ↦ (h i).nonneg) (mem_univ j)
  refine ext_of_mulVec_single fun i ↦ ?_
  rw [zero_mulVec, ← mulVec_mulVec]
  exact (h j).mulVec_eq_zero_of_le hle _ (by
    rw [mulVec_mulVec, mul_kernelProjection_self hH, zero_mulVec])

/-- A unit vector spanning a nondegenerate eigenspace. -/
theorem exists_unit_ground_of_finrank_one {E : ℝ} (h : finrank ℂ (groundSpace H E) = 1) :
    ∃ Ω : EuclideanSpace ℂ n, ‖Ω‖ = 1 ∧ groundSpace H E = Submodule.span ℂ {Ω} := by
  let b := stdOrthonormalBasis ℂ (groundSpace H E)
  let i : Fin (finrank ℂ (groundSpace H E)) := ⟨0, by rw [h]; decide⟩
  refine ⟨b i, b.orthonormal.norm_eq_one i, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem]; exact (b i).property
  · rw [finrank_span_singleton (show (b i).val ≠ 0 from
      fun he ↦ b.orthonormal.ne_zero i (Subtype.ext he)), h]

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
  {P : ι → Matrix (Config X) (Config X) ℂ} {S : ι → Finset V}

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable (hp : ∀ i, IsStarProjection (P i))
  (hs : ∀ i, P i ∈ supportedOperators X (S i))
  (hd : Pairwise fun i j ↦ Disjoint (S i) (S j))

include hp hs hd

omit [Fintype ι] in
/-- The simultaneous projector, characterized by its action on arbitrary
families of columns. Its normalized trace factors over the constraints. -/
theorem exists_joint_projector_of_disjoint (s : Finset ι) :
    ∃ K ∈ supportedOperators X (s.biUnion S), IsStarProjection K ∧
      K.trace / (1 : Op).trace = ∏ i ∈ s, ((P i).trace / (1 : Op).trace) ∧
      ∀ Y : Op, K * Y = Y ↔ ∀ i ∈ s, P i * Y = Y := by
  classical
  have h₁ : (1 : Op).trace ≠ 0 := by
    rw [trace_one]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, .one _, by rw [prod_empty, div_self h₁], by simp⟩
  | @insert i t hi ih =>
    obtain ⟨K, hK, hk, htr, hker⟩ := ih
    have hdis : Disjoint (S i) (t.biUnion S) :=
      (disjoint_biUnion_right _ _ _).mpr fun j hj ↦ hd (fun he ↦ hi (he ▸ hj))
    have hc := commute_of_mem_supportedOperators_of_disjoint (hs i) hK hdis
    refine ⟨P i * K, ?_, (hp i).mul hk hc, ?_, fun Y ↦ ?_⟩
    · rw [biUnion_insert]
      exact mul_mem (supportedOperators_mono subset_union_left (hs i))
        (supportedOperators_mono subset_union_right hK)
    · rw [prod_insert hi, ← htr, div_mul_div_comm]
      exact (div_eq_div_iff h₁ (mul_ne_zero h₁ h₁)).mpr (by
        rw [← mul_assoc, trace_mul_mul_trace_one_of_disjoint hdis (hs i) hK])
    rw [forall_mem_insert, ← hker]
    constructor
    · intro hy
      constructor
      · rw [← hy, ← mul_assoc, ← mul_assoc, (hp i).isIdempotentElem.eq]
      · rw [← hy, ← mul_assoc, ← mul_assoc, hc.eq.symm, mul_assoc (P i) K K,
          hk.isIdempotentElem.eq]
    · rintro ⟨ha, hb⟩
      rw [mul_assoc, hb, ha]

/-- **Exact degeneracy and gap for disjoint projector constraints.**
The product formula for the degeneracy also holds when one constraint
projects onto the zero subspace. -/
theorem disjoint_projector_ground :
    let H := ∑ i, (1 - P i)
    let d := (1 : Op).trace
    (finrank ℂ (groundSpace H 0) : ℂ) = d * ∏ i, ((P i).trace / d) ∧
    ((∀ i, (P i).trace ≠ 0) → IsGapped H 0 1) := by
  intro H d
  have hA (i : ι) : (1 - P i).PosSemidef :=
    nonneg_iff_posSemidef.mp (hp i).one_sub.nonneg
  have hH : H.IsHermitian := (posSemidef_sum univ fun i _ ↦ hA i).isHermitian
  have hd₀ : d ≠ 0 := by
    unfold d; rw [trace_one]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨K, -, hK, ht, he⟩ := exists_joint_projector_of_disjoint hp hs hd univ
  have hl : kernelProjection H * K = K := by
    rw [kernelProjection_mul_eq_self_iff hH]
    unfold H
    rw [sum_mul]
    exact sum_eq_zero fun i hi ↦ by
      rw [sub_mul, one_mul, (he K).mp hK.isIdempotentElem.eq i hi, sub_self]
  have hr : K * kernelProjection H = kernelProjection H := by
    apply (he _).mpr
    intro i _
    have h := mul_kernelProjection_sum_eq_zero hA i
    rw [sub_mul, one_mul] at h
    exact (sub_eq_zero.mp h).symm
  have heq := congrArg star hl
  rw [star_mul, hK.isSelfAdjoint, (isStarProjection_kernelProjection H).isSelfAdjoint, hr] at heq
  have htrace := trace_groundProjection (E := 0) hH
  rw [Complex.ofReal_zero, zero_smul, sub_zero, heq] at htrace
  have hdim : (finrank ℂ (groundSpace H 0) : ℂ) = d * ∏ i, ((P i).trace / d) := by
    rw [← htrace, mul_comm, ← div_eq_iff hd₀]
    exact ht
  refine ⟨hdim, fun hn ↦ ?_⟩
  refine isGapped_zero_sum_of_commute (fun i ↦ (hp i).one_sub) (fun i j ↦ ?_) univ ?_
  · by_cases hij : i = j
    · subst j; exact Commute.refl _
    exact commute_of_mem_supportedOperators_of_disjoint (sub_mem (one_mem _) (hs i))
      (sub_mem (one_mem _) (hs j)) (hd hij)
  · intro hz
    change groundSpace H 0 = ⊥ at hz
    rw [hz, finrank_bot, Nat.cast_zero] at hdim
    exact mul_ne_zero hd₀ (prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (hn i) hd₀) hdim.symm

end ManyBody
