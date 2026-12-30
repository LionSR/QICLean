/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CommutatorRecursion
import QICLean.Analysis.Calculus.Volterra

/-!
# Weighted propagation of commutators

The weights may vanish and the graph of sites need not be finite. Only the
interaction family is finite. The estimate keeps the initial commutator
separate, giving zero cost at time zero for commuting observables.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V n κ : Type*} [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype κ]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsLocalNet 𝓡] {T : κ → Finset V}

/-- The commutator of an evolved operator is that of the other operator evolved backwards. -/
theorem norm_commutator_heisenbergEvolution_neg {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (t : ℝ) (A B : Matrix n n ℂ) :
    ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ =
      ‖heisenbergEvolution H (-t) B * A - A * heisenbergEvolution H (-t) B‖ := by
  rw [norm_sub_rev (_ * A)]
  simpa only [heisenbergEvolution_def, neg_neg] using norm_exp_commutator_eq (Complex.I • H)
    (hH.isSelfAdjoint.I_smul_mem_skewAdjoint (K := ℂ)) A B t

private theorem weighted_commutator_nonneg
    (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
    (B : Matrix n n ℂ) (w : Finset V → ℝ) {c v : ℝ} (hc : 0 ≤ c)
    (h0 : ∀ Z, heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B Z 0 ≤ c * w Z)
    (hrow : ∀ Z, ∑ j, (if Disjoint Z (T j) then 0 else ‖Φ.term j‖ * w (T j)) ≤ v * w Z)
    (S : Finset V) (t : ℝ) (ht : 0 ≤ t) :
    heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S t ≤
      heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S 0 +
        c * w S * (Real.exp (2 * v * t) - 1) := by
  let f (s : ℝ) (Z : Finset V) := heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B Z s
  let a (Z : Finset V) (j : κ) : ℝ := if Disjoint Z (T j) then 0 else 2 * ‖Φ.term j‖
  have ha (Z : Finset V) (j : κ) : 0 ≤ a Z j := by unfold a; split <;> simp
  have hsum (Z : Finset V) (g : κ → ℝ) :
      ∑ j, a Z j * g j =
        2 * ∑ j, (if Disjoint Z (T j) then 0 else ‖Φ.term j‖ * g j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold a
    split <;> simp [mul_assoc]
  have hf : Continuous f := continuous_pi fun _ ↦ continuous_heisenbergCommutatorNorm _ _ _
  refine rectangular_volterra_le_add_weight_mul_exp_sub_one f hf T a ha w (f 0) c (2 * v) t
    hc h0 ?_ ?_ t ⟨ht, le_rfl⟩ S
  · intro Z
    rw [hsum Z (fun j ↦ w (T j)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrow Z) (by norm_num)
  · intro s hs Z
    rw [hsum Z (fun j ↦ ∫ u in (0 : ℝ)..s, f u (T j))]
    exact heisenbergCommutatorNorm_le_integral Φ hHerm B Z s hs.1

/-- **Propagation in a weighted commutator norm.** A row bound on the total
weighted strength of the terms meeting each region controls the growth of all
commutators. The test operator `B` may have arbitrarily large norm. No metric
or finiteness hypothesis on the sites is needed. -/
theorem heisenbergCommutatorNorm_le_of_weight
    (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
    (B : Matrix n n ℂ) (w : Finset V → ℝ) {c v : ℝ} (hc : 0 ≤ c)
    (h0 : ∀ Z, heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B Z 0 ≤ c * w Z)
    (hrow : ∀ Z, ∑ j, (if Disjoint Z (T j) then 0 else ‖Φ.term j‖ * w (T j)) ≤ v * w Z)
    (S : Finset V) (t : ℝ) :
    heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S t ≤
      heisenbergCommutatorNorm 𝓡 Φ.hamiltonian B S 0 +
        c * w S * (Real.exp (2 * v * |t|) - 1) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact weighted_commutator_nonneg Φ hHerm B w hc h0 hrow S t ht
  · have h := weighted_commutator_nonneg (-Φ) (fun j ↦ (hHerm j).neg) B w (v := v) hc
      (by simpa only [LocalInteraction.hamiltonian_neg, ← heisenbergCommutatorNorm_neg_time,
        neg_zero] using h0)
      (by simpa only [LocalInteraction.neg_term, norm_neg] using hrow) S (-t) (neg_nonneg.mpr ht)
    simpa only [LocalInteraction.hamiltonian_neg, ← heisenbergCommutatorNorm_neg_time, neg_neg,
      neg_zero, abs_of_nonpos ht] using h

end ManyBody
