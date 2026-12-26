/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.CommutingPauli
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
  set K := kernelProjection (cssInteraction x z).hamiltonian
  -- the products of the generators form a group
  let S (p : (ι → ZMod 2) × (κ → ZMod 2)) : Matrix (V → ZMod 2) (V → ZMod 2) ℂ :=
    pauliString (∑ i, p.1 i • x i) (∑ j, p.2 j • z j)
  have hS (p p') : S p * S p' = S (p + p') := by
    have h0 : (∑ j, p.2 j • z j) ⬝ᵥ ∑ i, p'.1 i • x i = 0 := by
      simp [dotProduct_sum, sum_dotProduct, dotProduct_comm (z _), h]
    simp only [S, pauliString_mul, h0, bitSign_zero, one_smul, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hS0 : S 0 = 1 := by simp [S]
  have hxS (i : ι) : S (Pi.single i 1, 0) = pauliString (x i) 0 := by
    simp [S, Pi.single_apply, ite_smul]
  have hzS (j : κ) : S (0, Pi.single j 1) = pauliString 0 (z j) := by
    simp [S, Pi.single_apply, ite_smul]
  have hterm (A : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) :
      (∀ i, (cssInteraction x z).term i * A = 0) ↔
        (∀ i, S (Pi.single i 1, 0) * A = A) ∧ ∀ j, S (0, Pi.single j 1) * A = A := by
    simp [Sum.forall, hxS, hzS, Matrix.sub_mul, sub_eq_zero, eq_comm]
  -- the ground projection is fixed by the group, and the sum of the group by the projection
  set E := ∑ p, S p with hE
  have hKE : K * E = E := by
    rw [kernelProjection_mul_eq_self_iff hH, LocalInteraction.hamiltonian, Finset.sum_mul]
    have hSE (p) : S p * E = E := by
      simp only [hE, Finset.mul_sum, hS]
      exact Equiv.sum_comp (Equiv.addLeft p) S
    exact Finset.sum_eq_zero fun i _ ↦ (hterm E).mpr ⟨fun _ ↦ hSE _, fun _ ↦ hSE _⟩ i
  have hK := (hterm K).mp fun i ↦ by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← mulVec_mulVec, zero_mulVec]
    refine (Interaction.regionGroundProjection_mulVec_eq_self_iff hpos (B := Finset.univ)).mp ?_ i
      (Finset.subset_univ _)
    rw [Interaction.regionGroundProjection_univ, mulVec_mulVec,
      (isStarProjection_kernelProjection _).isIdempotentElem.eq]
  have hSK (p) : S p * K = K := by
    let M : AddSubmonoid ((ι → ZMod 2) × (κ → ZMod 2)) :=
      { carrier := {p | S p * K = K}
        zero_mem' := by simp [hS0]
        add_mem' := fun {p p'} hp hp' ↦ by
          rw [Set.mem_ofPred_eq] at hp hp' ⊢
          rw [← hS, Matrix.mul_assoc, hp', hp] }
    have hbit (y : ZMod 2) : y = 0 ∨ y = 1 := by revert y; decide
    have hp : p = ∑ i, (Pi.single i (p.1 i), 0) + ∑ j, (0, Pi.single j (p.2 j)) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single]
    change p ∈ M
    rw [hp]
    refine add_mem (sum_mem fun i _ ↦ ?_) (sum_mem fun j _ ↦ ?_)
    · obtain h0 | h1 := hbit (p.1 i)
      · rw [h0, Pi.single_zero]; exact M.zero_mem
      · rw [h1]; exact hK.1 i
    · obtain h0 | h1 := hbit (p.2 j)
      · rw [h0, Pi.single_zero]; exact M.zero_mem
      · rw [h1]; exact hK.2 j
  have hEK : E * K = (2 : ℂ) ^ (Fintype.card ι + Fintype.card κ) • K := by
    simp [hE, Finset.sum_mul, hSK, ← Nat.cast_smul_eq_nsmul ℂ, pow_add]
  calc _ = (E * K).trace := by rw [hEK, trace_smul, smul_eq_mul]
    _ = E.trace := by rw [trace_mul_comm, hKE]
    _ = _ := by
      simp only [hE, S, Fintype.sum_prod_type, trace_sum, trace_pauliString, ite_and]
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Fintype.card_subtype]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      ring

end Compression

end ManyBody
