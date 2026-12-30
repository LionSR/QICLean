/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.DimensionFlow.Saturation
public import QICLean.Algebra.DimensionFlow.TensorCut
import Mathlib.Order.Filter.Finite

/-!
# The terminal cut at every sufficiently large common multiplier

At a large enough multiplier a single cut attains the minimum for
all subsequent multipliers. Its dimension is a monomial. Apply the
profile theorem with that dimension on the two terminal legs to
obtain an exact nonsingular contraction, with a matching cut bound.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace DimensionFlow

/-- Once the base exceeds the coefficient on the right, a monomial
inequality valid at that base persists at every higher base. -/
theorem monomial_persist {m n k K : ℕ+} {a b : ℕ} (hk : n < k)
    (h : m * k ^ a ≤ n * k ^ b) (hK : k ≤ K) : m * K ^ a ≤ n * K ^ b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (degree_le hk h)
  rw [add_comm a, pow_add, ← mul_assoc] at h ⊢
  exact mul_le_mul_left (((mul_le_mul_iff_right _).mp h).trans
    (mul_le_mul_right (pow_le_pow_left hK _) _)) _

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {s t : V} {G : E → V × V} {d : E → ℕ+}

/-- A cut minimizing at any multiplier above the product of the base
dimensions stays minimizing at every larger multiplier. -/
theorem persists_minCut (hst : s ≠ t) {k K : ℕ+} (hk : (∏ i, d i) < k) (hK : k ≤ K)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S)
    (hm : cut G (scale d k) S = minCut G (scale d k) hst) :
    cut G (scale d K) S = minCut G (scale d K) hst := by
  obtain ⟨T, h₁, h₂, he⟩ := (minCut_spec G (scale d K) hst).1
  have hc : cut G d T ≤ ∏ i, d i := by
    apply Finset.prod_le_prod
    intro i _
    split
    · exact one_le
    exact le_rfl
  have hh := hm.le.trans ((minCut_spec G (scale d k) hst).2 ⟨T, h₁, h₂, rfl⟩)
  apply le_antisymm _ ((minCut_spec G (scale d K) hst).2 ⟨S, hs, ht, rfl⟩)
  rw [← he]
  simp only [cut_scale] at hh ⊢
  exact monomial_persist (hc.trans_lt hk) hh hK

/-- The minimum is eventually one monomial in the multiplier. -/
theorem minCut_monomial (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∃ m : ℕ+, ∃ c : ℕ, ∀ᶠ k : ℕ+ in atTop, minCut G (scale d k) hst = m * k ^ c := by
  obtain ⟨k, hk⟩ := (eventually_above (∏ i, d i)).exists
  obtain ⟨S, hs, ht, hm⟩ := (minCut_spec G (scale d k) hst).1
  refine ⟨cut G d S, crossCount G S, ?_⟩
  filter_upwards [eventually_ge_atTop k] with K hK
  exact (persists_minCut hst hk hK hs ht hm).symm.trans (cut_scale G d K S)

omit [Fintype V] in
theorem profile_single (s : V) (m k : ℕ+) (c : ℕ) :
    profile (Pi.mulSingle s m) (Pi.single s c) k = Pi.mulSingle s (m * k ^ c) := by
  funext v
  by_cases h : v = s <;> simp [profile, h]

/-- Zero-one local predicates realize the full terminal cut, using
an input at `s` and output at `t` of exactly the cut dimension. -/
theorem eventually_permutes_minCut (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ k : ℕ+ in atTop, Permutes G (scale d k)
      (Pi.mulSingle s (minCut G (scale d k) hst)) (Pi.mulSingle t (minCut G (scale d k) hst)) := by
  obtain ⟨m, c, h⟩ := minCut_monomial G d hst
  have hf : ∀ᶠ k : ℕ+ in atTop, Feasible G (scale d k)
      (profile (Pi.mulSingle s m) (Pi.single s c) k)
      (profile (Pi.mulSingle t m) (Pi.single t c) k) := by
    filter_upwards [h] with k hk
    rw [profile_single, profile_single, feasible_single_iff _ _ hst, hk]
  filter_upwards [h, eventually_permutes hf] with k hk hh
  simpa only [hk, profile_single] using hh

/-- For independent vertex tensors the greatest dimension of square
nonsingular transmission equals the entire cut for all large multipliers. -/
theorem eventually_fullRank_minCut (R : Type) [Field R] [CharZero R] [DecidableEq E]
    (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ k : ℕ+ in atTop, IsGreatest
      {n : ℕ+ | FullRank R G (scale d k) (Pi.mulSingle s n) (Pi.mulSingle t n)}
      (minCut G (scale d k) hst) := by
  filter_upwards [eventually_permutes_minCut G d hst] with k hk
  refine ⟨hk.fullRank R, ?_⟩
  intro n (hn : FullRank R G (scale d k) (Pi.mulSingle s n) (Pi.mulSingle t n))
  exact (feasible_single_iff _ _ hst n).mp hn.feasible

end DimensionFlow
