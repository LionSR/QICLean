/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
public import Mathlib.Tactic.Abel

/-!
# Weight vectors of distinct weights are independent

For a family of operators `T θ` on a vector space, a weight vector of weight `χ` is a vector `m`
with `T θ m = χ(θ) m` for every `θ`. Weight vectors of pairwise distinct weights that sum to zero
all vanish: the argument of Dedekind's independence of characters.

## Main results

* `Module.End.eq_zero_of_sum_eq_zero_of_weight`: weight vectors of pairwise distinct weights summing
  to zero vanish.
* `Module.End.noncommProd_apply_eq_smul`: a product of commuting operators with a common eigenvector
  multiplies it by the product of the eigenvalues.

Adapted from LGTLean (Apache-2.0), `LGTLean/Net/WeightVectors.lean`, commit
`6286afcbd224f29a6415cef997bf71cc654ee273`. Changes: the product of commuting operators is stated
over any commutative semiring.
-/

@[expose] public section

namespace Module.End

/-- **Weight vectors of distinct weights summing to zero vanish.** If `T θ (m i) = χ i θ • m i`
for every `θ` and the weights `χ i` are pairwise distinct on `s`, then `Σ_{i ∈ s} m i = 0` forces
`m i = 0` for every `i ∈ s`. -/
theorem eq_zero_of_sum_eq_zero_of_weight {K M Θ ι : Type*} [Field K] [AddCommGroup M]
    [Module K M] (T : Θ → Module.End K M) (χ : ι → Θ → K) {s : Finset ι}
    (hχ : Set.InjOn χ s) {m : ι → M} (hm : ∀ i θ, T θ (m i) = χ i θ • m i)
    (hs : ∑ i ∈ s, m i = 0) : ∀ i ∈ s, m i = 0 := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simp
  | insert a s ha ih =>
    have hχs : Set.InjOn χ s := hχ.mono (Finset.coe_subset.2 (Finset.subset_insert a s))
    rw [Finset.sum_insert ha] at hs
    have hb : ∀ b ∈ s, m b = 0 := by
      intro b hb
      have hne : χ a ≠ χ b := fun h ↦ ha (by
        rw [hχ (Finset.mem_coe.2 (Finset.mem_insert_self a s))
          (Finset.mem_coe.2 (Finset.mem_insert_of_mem hb)) h]
        exact hb)
      obtain ⟨θ, hθ⟩ := Function.ne_iff.1 hne
      have hm' : ∀ i θ', T θ' ((χ i θ - χ a θ) • m i) = χ i θ' • ((χ i θ - χ a θ) • m i) := by
        intro i θ'
        rw [map_smul, hm, smul_comm]
      have hs' : ∑ i ∈ s, (χ i θ - χ a θ) • m i = 0 := by
        have h1 := congrArg (fun x ↦ T θ x - χ a θ • x) hs
        simp only [map_add, map_sum, hm, map_zero, smul_zero, sub_zero, smul_add,
          Finset.smul_sum] at h1
        rw [← h1]
        simp only [sub_smul, Finset.sum_sub_distrib]
        abel
      have h := ih hχs hm' hs' b hb
      rw [← inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm hθ)) (m b), h, smul_zero]
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rwa [Finset.sum_eq_zero hb, add_zero] at hs
    · exact hb i hi

/-- A product of commuting operators each of which multiplies a vector `x` by a scalar multiplies
`x` by the product of the scalars. -/
theorem noncommProd_apply_eq_smul {ι K N : Type*} [CommSemiring K] [AddCommMonoid N]
    [Module K N] (s : Finset ι)
    (f : ι → Module.End K N) (comm) (x : N) (c : ι → K) (h : ∀ i ∈ s, f i x = c i • x) :
    s.noncommProd f comm x = (∏ i ∈ s, c i) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply_eq_comp,
      ih (comm.mono (Finset.coe_subset.2 (Finset.subset_insert a s)))
        fun i hi ↦ h i (Finset.mem_insert_of_mem hi),
      map_smul, h a (Finset.mem_insert_self a s), smul_smul, Finset.prod_insert ha, mul_comm]

end Module.End
