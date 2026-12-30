/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LinearCone
import QICLean.ManyBody.Sites.Twirl
import Mathlib.Tactic.Ring

/-!
# Two useful criteria for linear cones

A regional commutator estimate implies the localization estimate with
the same numerical prefactor. A pointwise change of the profile then
transfers both estimates in one step.
-/

@[expose] public section

open Finset Real.LinearCone
open scoped Matrix.Norms.L2Operator

namespace ManyBody.HasLinearCone

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {G : SimpleGraph V}
  {Ψ : Matrix (Config X) (Config X) ℂ → Matrix (Config X) (Config X) ℂ}
  {a α v C L : ℝ}

/-- It suffices to test arbitrary observables in a disjoint region. -/
theorem of_commutator (hL : 0 ≤ L) (hC : 0 ≤ C)
    (h : ∀ {S D : Finset V}, Disjoint S D → ∀ A ∈ supportedOperators X S,
      ∀ B ∈ supportedOperators X D, ∀ l : ℕ, (∀ x ∈ S, ∀ y ∈ D, (l : ℕ∞) ≤ G.edist x y) →
      ‖Ψ A * B - B * Ψ A‖ ≤
        C * ‖A‖ * ‖B‖ * (min S.card D.card : ℕ) * min 1 L * profile a α (v * L) l) :
    HasLinearCone G X Ψ a α v C L := by
  have hp (l : ℕ) := profile_pos a α (v * L) l
  constructor
  · intro S D hSD A hA l hd
    apply norm_sub_regionExpectation_le_of_compl
    intro U hU hu
    refine (h (disjoint_compl_right.mono_left hSD) _ hA _ hU _ hd).trans ?_
    have hm : ‖U‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hu
    have := hp l
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hm) (by positivity))
      (by positivity)) (by positivity)
  intro S D hSD A hA B hB l hd
  refine (h hSD _ hA _ hB _ hd).trans ?_
  have := hp l
  gcongr
  exact le_mul_of_one_le_left hC one_le_two

/-- Change rate, exponent, speed and prefactor via a scalar comparison. -/
theorem of_profile {b β w K : ℝ} (h : HasLinearCone G X Ψ a α v C L) (hL : 0 ≤ L)
    (hle : ∀ l : ℕ, C * profile a α (v * L) l ≤ K * profile b β (w * L) l) :
    HasLinearCone G X Ψ b β w K L := by
  constructor
  · intro S D hSD A hA l hd
    refine (h.localization hSD A hA l hd).trans ?_
    convert mul_le_mul_of_nonneg_left (hle l)
      (show 0 ≤ ‖A‖ * (min S.card Dᶜ.card : ℕ) * min 1 L by positivity) using 1 <;> ring
  intro S D hSD A hA B hB l hd
  refine (h.commutator hSD A hA B hB l hd).trans ?_
  convert mul_le_mul_of_nonneg_left (hle l)
    (show 0 ≤ 2 * ‖A‖ * ‖B‖ * (min S.card D.card : ℕ) * min 1 L by positivity) using 1 <;> ring

end ManyBody.HasLinearCone
