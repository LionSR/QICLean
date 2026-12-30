/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CompleteResponse
public import QICLean.ManyBody.Sites.Lattice.CutProfile

/-!
# Sharp arity dependence of collective response

On a balanced cut with `2r` sites, a single collective exchange
gives `r^k` at unit budget. The graph of accessible pairs gives only
`r` even if all pairs are available separately.
-/

@[expose] public section

open Matrix Finset Incidence
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {V ι : Type*} [DecidableEq V] {k : ℕ} {B : ℝ}

/-- On a cut each edge reward is zero or one at every positive order. -/
theorem pairMatching_cut_profile (T : ι → Finset V) (Γ : Finset V) (hk : 0 < k) :
    pairMatching T (cutProfile Γ) k = pairMatching T (cutProfile Γ) 1 := by
  unfold pairMatching
  refine congrArg (matchingValue (fun p : availablePairs T ↦ p.val)) (funext fun p ↦ ?_)
  have h := two_mul_cutMultiplicity_le Γ p.val
  rw [p.property.1] at h
  rw [medianCost_cutProfile, pow_one]
  rcases Nat.eq_zero_or_pos (cutMultiplicity Γ p.val) with hz | hz
  · rw [hz, Nat.cast_zero, zero_pow hk.ne']
  rw [show cutMultiplicity Γ p.val = 1 by omega, Nat.cast_one, one_pow]

/-- **Optimality of the arity exponent.** On `2r` sites choose a
balanced cut and one term. Its full response is exactly `r^(k-1)`
times the corresponding graph bound, at every positive order. -/
theorem collective_response_sharp (r : ℕ) :
    ∃ Γ : Finset (Fin (2 * r)), Γ.card = r ∧
      ∀ B : ℝ, 0 ≤ B → ∀ k : ℕ, 0 < k →
      let T := fun _ : Unit ↦ (univ : Finset (Fin (2 * r)))
      let f := cutProfile Γ
      let m := pairMatching T f k
      m = (r : ℝ) ∧
      IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k IsHermitian)
        (B * (r : ℝ) ^ (k - 1) * m) ∧
      IsGreatest (hamiltonianResponses T (fun _ ↦ B) f k PosSemidef)
        (B * (r : ℝ) ^ (k - 1) * m / 2) := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin (2 * r)))) (n := r) (by simp; omega)
  refine ⟨Γ, hcard, fun B hb k hk ↦ ?_⟩
  intro T f m
  have he : univ.medianCost f = (r : ℝ) := by
    have hs : (univ \ Γ).card = r := by
      rw [card_sdiff_of_subset hΓ, card_univ, Fintype.card_fin, hcard]
      omega
    rw [show f = cutProfile Γ from rfl, medianCost_cutProfile, cutMultiplicity,
      univ_inter, hs, hcard, min_self]
  have hm : m = (r : ℝ) := by
    rw [show m = pairMatching T (cutProfile Γ) k from rfl, pairMatching_cut_profile T Γ hk]
    exact (pairMatching_complete (T := T) (S := univ) (fun _ ↦ Subset.rfl)
      (fun _ hx _ hy _ ↦ ⟨(), hx, hy⟩) f).trans he
  refine ⟨hm, ?_⟩
  rw [hm, mul_assoc, pow_sub_one_mul hk.ne', ← he]
  exact isGreatest_region_response (T := T) (fun _ ↦ Subset.rfl) ⟨(), rfl⟩ hb f hk

end ManyBody.Wire
