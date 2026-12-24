/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.CommutingPauli
import Mathlib.Algebra.CharP.Two
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.Spectral.Projection.KernelProjection

/-!
# Hamiltonians of generators of type `X` and type `Z`

Let `xᵢ` and `zⱼ` be subsets of a finite set of qubits, given by their indicator functions in
`V → ZMod 2`, such that every `xᵢ` meets every `zⱼ` in an even number of qubits. The products
`X^{xᵢ}` of flips and `Z^{zⱼ}` of signs commute, and the Hamiltonian
`∑ᵢ (1 - X^{xᵢ}) / 2 + ∑ⱼ (1 - Z^{zⱼ}) / 2` is a sum of commuting projections. The dimension of its
ground space is `2^{|V|}` times the numbers of linear relations among the `xᵢ` and among the `zⱼ`,
divided by the number of all subsets of generators.

## Main definitions

* `ManyBody.bitSupport` — the set of sites where a function `V → ZMod 2` is nonzero.
* `ManyBody.cssInteraction` — the interaction of the generators.

## Main results

* `ManyBody.isStarProjection_cssInteraction_term`, `ManyBody.commute_cssInteraction_term`
* `ManyBody.trace_regionGroundProjection_cssInteraction` — the dimension of the ground space.
* `ManyBody.exists_compression_cssInteraction` — compressions of local operators.

## References

* Bravyi, Hastings and Michalakis, arXiv:1001.0344, Section `subs:stabilizer`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] {ι κ : Type*}

/-- The set of sites at which `a : V → ZMod 2` is nonzero. -/
def bitSupport (a : V → ZMod 2) : Finset V := {v | a v ≠ 0}

@[simp] theorem mem_bitSupport {a : V → ZMod 2} {v : V} : v ∈ bitSupport a ↔ a v ≠ 0 := by
  simp [bitSupport]

variable [DecidableEq V]

/-- **The Hamiltonian of generators of type `X` and type `Z`**: the interaction with the terms
`(1 - X^{xᵢ}) / 2` and `(1 - Z^{zⱼ}) / 2`, supported on the qubits on which the generators act. -/
noncomputable def cssInteraction (x : ι → V → ZMod 2) (z : κ → V → ZMod 2) :
    Interaction (fun _ : V ↦ ZMod 2)
      (Sum.elim (fun i ↦ bitSupport (x i)) fun j ↦ bitSupport (z j)) where
  term := Sum.elim (fun i ↦ (1 / 2 : ℂ) • (1 - pauliString (x i) 0))
    fun j ↦ (1 / 2 : ℂ) • (1 - pauliString 0 (z j))
  mem
    | .inl i => (supportedOperators _ _).smul_mem (sub_mem (one_mem _)
        (pauliString_mem_supportedOperators (by simp) (by simp))) _
    | .inr j => (supportedOperators _ _).smul_mem (sub_mem (one_mem _)
        (pauliString_mem_supportedOperators (by simp) (by simp))) _

variable {x : ι → V → ZMod 2} {z : κ → V → ZMod 2}

@[simp] theorem cssInteraction_term_inl (i : ι) :
    (cssInteraction x z).term (.inl i) = (1 / 2 : ℂ) • (1 - pauliString (x i) 0) := rfl

@[simp] theorem cssInteraction_term_inr (j : κ) :
    (cssInteraction x z).term (.inr j) = (1 / 2 : ℂ) • (1 - pauliString 0 (z j)) := rfl

/-- A Pauli string `S = X^a Z^b` with `a · b = 0` gives a projection `(1 - S) / 2`. -/
theorem isStarProjection_half_one_sub_pauliString {a b : V → ZMod 2} (h : a ⬝ᵥ b = 0) :
    IsStarProjection ((1 / 2 : ℂ) • (1 - pauliString a b)) := by
  have h1 : pauliString a b * pauliString a b = 1 := by
    have h2 (c : V → ZMod 2) : c + c = 0 := funext fun v ↦ CharTwo.add_self_eq_zero (c v)
    rw [pauliString_mul, dotProduct_comm, h, h2, h2, pauliString_zero, bitSign_zero, one_smul]
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, h1, Matrix.mul_one, Matrix.one_mul]
    module
  · change (_)ᴴ = _
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, conjTranspose_pauliString, h,
      bitSign_zero, one_smul]
    norm_num

/-- The terms are projections. -/
theorem isStarProjection_cssInteraction_term (i : ι ⊕ κ) :
    IsStarProjection ((cssInteraction x z).term i) := by
  obtain i | j := i
  · exact isStarProjection_half_one_sub_pauliString (by simp)
  · exact isStarProjection_half_one_sub_pauliString (by simp)

/-- The terms commute if every generator of type `X` meets every generator of type `Z` in an even
number of qubits. -/
theorem commute_cssInteraction_term (h : ∀ i j, x i ⬝ᵥ z j = 0) (i j : ι ⊕ κ) :
    Commute ((cssInteraction x z).term i) ((cssInteraction x z).term j) := by
  have h1 {a b a' b' : V → ZMod 2} (h : a ⬝ᵥ b' + b ⬝ᵥ a' = 0) :
      Commute ((1 / 2 : ℂ) • (1 - pauliString a b)) ((1 / 2 : ℂ) • (1 - pauliString a' b')) :=
    (((Commute.one_left _).sub_left
      ((Commute.one_right _).sub_right (commute_pauliString h))).smul_left _).smul_right _
  obtain i | i := i <;> obtain j | j := j <;> refine h1 ?_
  · simp
  · simp [h]
  · simp [dotProduct_comm (z i), h]
  · simp

section Compression

variable [Fintype ι] [Fintype κ]

/-- **Compressions of local operators.** Suppose that every `a` that vanishes outside `B` and meets
the `zⱼ` inside `B'` evenly is a sum of `xᵢ` inside `B'`, and conversely. Then the compression of
every operator on `B` to the ground space of `B'` is a multiple of the identity. -/
theorem exists_compression_cssInteraction {B B' : Finset V}
    (hx : ∀ a : V → ZMod 2, (∀ v ∉ B, a v = 0) →
      (∀ j, bitSupport (z j) ⊆ B' → a ⬝ᵥ z j = 0) →
      a ∈ Submodule.span (ZMod 2) (x '' {i | bitSupport (x i) ⊆ B'}))
    (hz : ∀ b : V → ZMod 2, (∀ v ∉ B, b v = 0) →
      (∀ i, bitSupport (x i) ⊆ B' → b ⬝ᵥ x i = 0) →
      b ∈ Submodule.span (ZMod 2) (z '' {j | bitSupport (z j) ⊆ B'}))
    {O : Matrix (V → ZMod 2) (V → ZMod 2) ℂ}
    (hO : O ∈ supportedOperators (fun _ : V ↦ ZMod 2) B) :
    ∃ w : ℂ, (cssInteraction x z).regionGroundProjection B' * O *
      (cssInteraction x z).regionGroundProjection B' =
        w • (cssInteraction x z).regionGroundProjection B' := by
  refine Interaction.exists_compression_eq_smul_of_pauli (x := Sum.elim x fun _ ↦ 0)
    (z := Sum.elim (fun _ ↦ 0) z) (c := fun _ ↦ 1) (fun i ↦ ?_)
    isStarProjection_cssInteraction_term (fun a b ha hb h ↦ ?_) hO
  · obtain i | j := i <;> simp
  · have ha' := Submodule.mem_map_of_mem (f := LinearMap.inl (ZMod 2) _ (V → ZMod 2))
      (hx a ha fun j hj ↦ by simpa using h (.inr j) hj)
    have hb' := Submodule.mem_map_of_mem (f := LinearMap.inr (ZMod 2) (V → ZMod 2) _)
      (hz b hb fun i hi ↦ by simpa using h (.inl i) hi)
    rw [Submodule.map_span] at ha' hb'
    have hab : (a, b) = LinearMap.inl (ZMod 2) _ (V → ZMod 2) a +
        LinearMap.inr (ZMod 2) (V → ZMod 2) _ b := by simp
    rw [hab]
    refine add_mem (Submodule.span_mono ?_ ha') (Submodule.span_mono ?_ hb')
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨.inl i, hi, by simp⟩
    · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨.inr j, hj, by simp⟩

/-- **The dimension of the ground space.** The trace of the ground projection times the number
`2^{|ι| + |κ|}` of sets of generators is `2^{|V|}` times the numbers of relations among the
generators of each type. -/
theorem trace_regionGroundProjection_cssInteraction (h : ∀ i j, x i ⬝ᵥ z j = 0) :
    (2 : ℂ) ^ (Fintype.card ι + Fintype.card κ) *
        ((cssInteraction x z).regionGroundProjection Finset.univ).trace =
      2 ^ Fintype.card V * Nat.card {c : ι → ZMod 2 // ∑ i, c i • x i = 0} *
        Nat.card {d : κ → ZMod 2 // ∑ j, d j • z j = 0} := by
  classical
  have hpos (i : ι ⊕ κ) : ((cssInteraction x z).term i).PosSemidef := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    exact nonneg_iff_posSemidef.mp (isStarProjection_cssInteraction_term i).nonneg
  have hH : (cssInteraction x z).hamiltonian.IsHermitian :=
    Interaction.isHermitian_hamiltonian fun i ↦ (hpos i).isHermitian
  rw [Interaction.regionGroundProjection_univ]
  set H := (cssInteraction x z).hamiltonian with hHdef
  set K := kernelProjection H with hKdef
  have h2 {W : Type _} (a : W → ZMod 2) : a + a = 0 := funext fun v ↦ CharTwo.add_self_eq_zero (a v)
  set E := ∑ c : ι → ZMod 2, ∑ d : κ → ZMod 2,
    pauliString (∑ i, c i • x i) (∑ j, d j • z j) with hE
  -- the generators fix `E`
  have hx (i : ι) : pauliString (x i) 0 * E = E := by
    rw [hE, Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (Pi.single i 1))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [pauliString_mul, zero_dotProduct, bitSign_zero, one_smul, zero_add]
    congr 1
    simp only [Equiv.coe_addRight, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single_of_mem (f := fun k ↦ (Pi.single i 1 : ι → ZMod 2) k • x k) i
      (Finset.mem_univ i) fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk, zero_smul]]
    rw [Pi.single_eq_same, one_smul, add_left_comm, h2, add_zero]
  have hz (j : κ) : pauliString 0 (z j) * E = E := by
    rw [hE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (Pi.single j 1))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have h3 : z j ⬝ᵥ ∑ i, c i • x i = 0 := by
      rw [dotProduct_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [dotProduct_smul, dotProduct_comm, h, smul_zero]
    rw [pauliString_mul, h3, bitSign_zero, one_smul, zero_add]
    congr 1
    simp only [Equiv.coe_addRight, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single_of_mem (f := fun k ↦ (Pi.single j 1 : κ → ZMod 2) k • z k) j
      (Finset.mem_univ j) fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk, zero_smul]]
    rw [Pi.single_eq_same, one_smul, add_left_comm, h2, add_zero]
  have hKE : K * E = E := by
    rw [hKdef, kernelProjection_mul_eq_self_iff hH, hHdef, LocalInteraction.hamiltonian,
      Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain i | j := i
    · rw [cssInteraction_term_inl, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hx, sub_self,
        smul_zero]
    · rw [cssInteraction_term_inr, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hz, sub_self,
        smul_zero]
  -- the generators fix `K`
  have hterm (i : ι ⊕ κ) : (cssInteraction x z).term i * K = 0 := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← mulVec_mulVec, zero_mulVec]
    refine (Interaction.regionGroundProjection_mulVec_eq_self_iff hpos (B := Finset.univ)).mp ?_ i
      (Finset.subset_univ _)
    rw [Interaction.regionGroundProjection_univ, mulVec_mulVec,
      (isStarProjection_kernelProjection H).isIdempotentElem.eq]
  have hxK (i : ι) : pauliString (x i) 0 * K = K := by
    have h3 := hterm (.inl i)
    rw [cssInteraction_term_inl, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, smul_eq_zero,
      sub_eq_zero] at h3
    exact (h3.resolve_left (by norm_num)).symm
  have hzK (j : κ) : pauliString 0 (z j) * K = K := by
    have h3 := hterm (.inr j)
    rw [cssInteraction_term_inr, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, smul_eq_zero,
      sub_eq_zero] at h3
    exact (h3.resolve_left (by norm_num)).symm
  have hbit (y : ZMod 2) : y = 0 ∨ y = 1 := by revert y; decide
  have hxK' (c : ι → ZMod 2) (s : Finset ι) : pauliString (∑ i ∈ s, c i • x i) 0 * K = K := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      obtain h0 | h1 := hbit (c i)
      · rwa [h0, zero_smul, zero_add]
      · have h4 := pauliString_mul (x i) 0 (∑ i ∈ s, c i • x i) 0
        rw [zero_dotProduct, bitSign_zero, one_smul, add_zero] at h4
        rw [h1, one_smul, ← h4, Matrix.mul_assoc, ih, hxK]
  have hzK' (d : κ → ZMod 2) (s : Finset κ) : pauliString 0 (∑ j ∈ s, d j • z j) * K = K := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      obtain h0 | h1 := hbit (d j)
      · rwa [h0, zero_smul, zero_add]
      · have h4 := pauliString_mul 0 (z j) 0 (∑ j ∈ s, d j • z j)
        rw [dotProduct_zero, bitSign_zero, one_smul, add_zero] at h4
        rw [h1, one_smul, ← h4, Matrix.mul_assoc, ih, hzK]
  have hEK : E * K = (2 : ℂ) ^ (Fintype.card ι + Fintype.card κ) • K := by
    have h3 (c : ι → ZMod 2) (d : κ → ZMod 2) :
        pauliString (∑ i, c i • x i) (∑ j, d j • z j) * K = K := by
      have h4 := pauliString_mul (∑ i, c i • x i) 0 0 (∑ j, d j • z j)
      rw [dotProduct_zero, bitSign_zero, one_smul, add_zero, zero_add] at h4
      rw [← h4, Matrix.mul_assoc, hzK', hxK']
    rw [hE, Finset.sum_mul]
    simp only [Finset.sum_mul, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  calc _ = (E * K).trace := by rw [hEK, trace_smul, smul_eq_mul]
    _ = E.trace := by rw [trace_mul_comm, hKE]
    _ = _ := by
      simp only [hE, trace_sum, trace_pauliString, ite_and]
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Fintype.card_subtype]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      ring

end Compression

end ManyBody
