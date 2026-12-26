/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.Replica
public import QICLean.Algebra.Kronecker.PiKronecker

/-!
# Invariance of the replica contraction under local unitaries

The multi-entropies are invariant under local unitaries (arXiv:2607.06050, Appendix A: the
multi-invariants are invariant under `U_1 ⊗ ⋯ ⊗ U_q`). We prove the finer statement for a product
`⊗_v U_v` of unitaries on the single sites, and for a phase. Applying `U_v` to every copy of a
site commutes with the permutation of the copies; in the sum over configurations this is the
identity `Σ_t conj U(t, a) U(t, b) = δ_{ab}` at every site and copy.

## Main results

* `MultiEntropy.replicaContraction_piKronecker_mulVec` — invariance under `⊗_v U_v`.
* `MultiEntropy.replicaContraction_smul` — invariance under a phase.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace MultiEntropy

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
/-- Invariance under a phase. -/
theorem replicaContraction_smul {m : ℕ} (n : ℕ) [NeZero n] (ψ : (V → β) → ℂ)
    (p : V → Fin (m + 1)) {κ : ℂ} (hκ : ‖κ‖ = 1) :
    replicaContraction n (κ • ψ) p = replicaContraction n ψ p := by
  have h1 : star κ * κ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hκ]; simp
  simp only [replicaContraction, Pi.smul_apply, smul_eq_mul, star_mul']
  refine Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
  linear_combination (star (ψ (x r)) * ψ fun v ↦ x (r + partyShift n (p v)) v) * h1

/-- The kernel of a single site:
`Σ_y ∏_r conj U(y_r, a_r) U(y_{r+e}, b_r) = ∏_r δ_{a_r, b_{r-e}}`. -/
theorem sum_prod_unitary {R : Type*} [Fintype R] [AddCommGroup R] [DecidableEq R]
    {U : Matrix β β ℂ} (hU : Uᴴ * U = 1) (e : R) (a b : R → β) :
    ∑ y : R → β, ∏ r, star (U (y r) (a r)) * U (y (r + e)) (b r) =
      ∏ r, if a r = b (r - e) then 1 else 0 := by
  have h (y : R → β) : ∏ r, star (U (y r) (a r)) * U (y (r + e)) (b r) =
      ∏ r, star (U (y r) (a r)) * U (y r) (b (r - e)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    exact (Equiv.prod_comp (Equiv.subRight e) fun r ↦ U (y (r + e)) (b r)).symm.trans
      (Finset.prod_congr rfl fun r _ ↦ by simp)
  simp only [h]
  rw [← Fintype.prod_sum (fun r t ↦ star (U t (a r)) * U t (b (r - e)))]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have := congrFun (congrFun hU (a r)) (b (r - e))
  rw [Matrix.mul_apply] at this
  simp only [conjTranspose_apply] at this
  exact this

/-- **Invariance under local unitaries.** The replica contraction does not change when a unitary
`U_v` is applied to every site `v`. -/
theorem replicaContraction_piKronecker_mulVec {m : ℕ} (n : ℕ) [NeZero n] (ψ : (V → β) → ℂ)
    (p : V → Fin (m + 1)) {U : V → Matrix β β ℂ} (hU : ∀ v, (U v)ᴴ * U v = 1) :
    replicaContraction n (piKronecker U *ᵥ ψ) p = replicaContraction n ψ p := by
  classical
  simp only [replicaContraction]
  set e : V → Fin m → ZMod n := fun v ↦ partyShift n (p v) with he
  -- expand both factors of every copy
  have hexp (x : (Fin m → ZMod n) → V → β) :
      ∏ r, star ((piKronecker U *ᵥ ψ) (x r)) *
          (piKronecker U *ᵥ ψ) (fun v ↦ x (r + e v) v) =
        ∑ zz : (Fin m → ZMod n) → (V → β) × (V → β),
          (∏ r, star (ψ (zz r).fst) * ψ (zz r).snd) *
            ∏ r, ∏ v, star (U v (x r v) ((zz r).fst v)) * U v (x (r + e v) v) ((zz r).snd v) := by
    have h1 (r : Fin m → ZMod n) : star ((piKronecker U *ᵥ ψ) (x r)) *
        (piKronecker U *ᵥ ψ) (fun v ↦ x (r + e v) v) =
        ∑ z : (V → β) × (V → β), (star (ψ z.fst) * ψ z.snd) *
          ∏ v, star (U v (x r v) (z.fst v)) * U v (x (r + e v) v) (z.snd v) := by
      simp only [mulVec, dotProduct, piKronecker_apply, star_sum, star_mul', star_prod,
        Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      ring
    simp only [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun zz _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  -- the kernel
  have hker (zz : (Fin m → ZMod n) → (V → β) × (V → β)) :
      ∑ x : (Fin m → ZMod n) → V → β,
          ∏ r, ∏ v, star (U v (x r v) ((zz r).fst v)) * U v (x (r + e v) v) ((zz r).snd v) =
        if ∀ r v, (zz r).snd v = (zz (r + e v)).fst v then 1 else 0 := by
    have hswap (x : (Fin m → ZMod n) → V → β) :
        ∏ r, ∏ v, star (U v (x r v) ((zz r).fst v)) * U v (x (r + e v) v) ((zz r).snd v) =
          ∏ v, ∏ r, star (U v (x r v) ((zz r).fst v)) * U v (x (r + e v) v) ((zz r).snd v) :=
      Finset.prod_comm
    simp only [hswap]
    let sw : (V → (Fin m → ZMod n) → β) ≃ ((Fin m → ZMod n) → V → β) :=
      ⟨fun y r v ↦ y v r, fun x v r ↦ x r v, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← sw.sum_comp]
    simp only [sw, Equiv.coe_fn_mk]
    rw [← Fintype.prod_sum (fun v (y : (Fin m → ZMod n) → β) ↦
      ∏ r, star (U v (y r) ((zz r).fst v)) * U v (y (r + e v)) ((zz r).snd v))]
    simp only [sum_prod_unitary (hU _)]
    simp only [Fintype.prod_boole]
    have hiff : (∀ r v, (zz r).fst v = (zz (r - e v)).snd v) ↔
        (∀ r v, (zz r).snd v = (zz (r + e v)).fst v) := by
      refine ⟨fun h r v ↦ ?_, fun h r v ↦ ?_⟩
      · have := h (r + e v) v
        simpa [eq_comm] using this
      · have := h (r - e v) v
        simpa [eq_comm] using this
    by_cases h : ∀ r v, (zz r).snd v = (zz (r + e v)).fst v
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', ite_eq_left_iff.mpr fun h' ↦ absurd
        (fun v r ↦ hiff.mpr h r v) h']
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, ite_eq_right_iff.mpr fun h' ↦ absurd
        (hiff.mp fun r v ↦ h' v r) h]
  rw [Finset.sum_congr rfl fun x _ ↦ hexp x]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hker, mul_ite, mul_one, mul_zero]
  -- collapse the sum over pairs of configurations
  let pr : ((Fin m → ZMod n) → V → β) × ((Fin m → ZMod n) → V → β) ≃
      ((Fin m → ZMod n) → (V → β) × (V → β)) :=
    ⟨fun q r ↦ (q.fst r, q.snd r), fun f ↦ (fun r ↦ (f r).fst, fun r ↦ (f r).snd),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← pr.sum_comp, Fintype.sum_prod_type]
  simp only [pr, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_eq_single (fun r v ↦ z (r + e v) v)]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun r v ↦ rfl) h]
  · intro z' _ hz'
    refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hz'
    exact funext fun r ↦ funext fun v ↦ h r v
  · simp

end MultiEntropy
