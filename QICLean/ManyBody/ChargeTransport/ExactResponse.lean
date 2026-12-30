/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.HypergraphResponse
public import QICLean.ManyBody.Sites.Lattice.PairClosure
public import QICLean.ManyBody.ChargeTransport.MatchingResponse

/-!
# When collective and pair response agree

At first order replacing an interaction family by its graph of
available pairs cannot decrease the sharp response. If those pairs are
already available individually, the two optima agree. For supports of
size at most three this remains true at every positive order.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset Incidence
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}
variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {w : ι → ℝ} {b c : V → ℝ} {k : ℕ}
variable {B : ℝ} {I : Finset ι} {Φ : Interaction (fun _ : V ↦ Bool) T}

/-- Uniform matching bound for arbitrary many-site interactions.
Scalar shifts and the zero budget are allowed. -/
theorem norm_hyperResponse_le_pairMatching
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    {r : ℕ} (ht : ∀ i, (T i).card ≤ 2 * r + 1) (hb : 0 ≤ B)
    (z : ι → ℂ) (hw : Packing T (fun _ ↦ B) (fun i ↦ ‖Φ.term i - z i • 1‖))
    (f : V → ℝ) (hk : 0 < k) :
    ‖(commutatorCLM (field f) ^ k) Φ.hamiltonian‖ ≤
      B * (r : ℝ) ^ (k - 1) * pairMatching T f k := by
  classical
  exact norm_hyperResponse_le hc (R := fun p : availablePairs T ↦ p.val)
    (exists_availablePair (T := T)) ht hb z hw f hk

/-- Arity-free first-order bound. Only the graph of accessible pairs
enters the right hand side. -/
theorem norm_hyperCurrent_le_pairMatching
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (hb : 0 ≤ B) (z : ι → ℂ) (hw : Packing T (fun _ ↦ B) (fun i ↦ ‖Φ.term i - z i • 1‖))
    (f : V → ℝ) :
    ‖field f * Φ.hamiltonian - Φ.hamiltonian * field f‖ ≤ B * pairMatching T f 1 := by
  classical
  simpa only [pairMatching, pow_one] using
    norm_hyperCurrent_le hc (R := fun p : availablePairs T ↦ p.val)
      (exists_availablePair (T := T)) hb z hw f

/-- **Equality after pair closure.** At order one the result holds for
arbitrary support sizes. Through arity three it holds at all orders. -/
theorem isGreatest_hyper_response
    (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → ∃ a, T a = {x, y})
    (hb : 0 ≤ B) (f : V → ℝ) (hk : 0 < k)
    (ht : k = 1 ∨ ∀ i, (T i).card ≤ 3) :
    let r := B * pairMatching T f k
    IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian) r ∧
    IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k PosSemidef) (r / 2) := by
  classical
  intro r
  have hg : IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian) r := by
    refine ⟨response_of_matching_lift (S := fun p : availablePairs T ↦ p.val)
      (availablePairs_represented hr) hb f hk, ?_⟩
    rintro _ ⟨Ψ, _, hc, hw, rfl⟩
    have hw' : Packing T (fun _ ↦ B) (fun i ↦ ‖Ψ.term i - (0 : ℂ) • 1‖) := by
      simpa only [zero_smul, sub_zero] using hw
    unfold r
    rcases ht with rfl | ht
    · rw [pow_one, commutatorCLM_apply]
      exact norm_hyperCurrent_le_pairMatching hc hb (fun _ ↦ 0) hw' f
    simpa only [Nat.cast_one, one_pow, mul_one] using
      norm_hyperResponse_le_pairMatching hc (r := 1) ht hb (fun _ ↦ 0) hw' f hk
  exact ⟨hg, isGreatest_positive_response hk hg⟩

/-- The first derivative is bounded just by total absolute deviation
on the union of the supports, independently of arity. -/
theorem norm_hyperCurrent_le_median
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (hs : ∀ i, T i ⊆ S) (hb : 0 ≤ B)
    (z : ι → ℂ) (hw : Packing T (fun _ ↦ B) (fun i ↦ ‖Φ.term i - z i • 1‖)) (f : V → ℝ) :
    ‖field f * Φ.hamiltonian - Φ.hamiltonian * field f‖ ≤ B * S.medianCost f :=
  (norm_hyperCurrent_le_pairMatching hc hb z hw f).trans
    (mul_le_mul_of_nonneg_left (pairMatching_le_medianCost hs f) hb)

end ManyBody.Wire
