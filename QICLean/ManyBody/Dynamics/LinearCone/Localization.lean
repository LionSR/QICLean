/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LinearCone.AllTimes
public import QICLean.ManyBody.Dynamics.LinearCone.Regions
import QICLean.ManyBody.Dynamics.SiteWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear cones for regions

For localization the prefactor counts the smaller of the initial
support and the omitted set. For a commutator it counts the smaller
of its two supports. Neither estimate contains a time-dependent volume.
-/

@[expose] public section

open Matrix Finset Real.LinearCone
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {G : SimpleGraph V} {F : ℕ∞ → ℝ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {a α m v K N : ℝ}

omit [DecidableEq V] in
private theorem row_estimate (h : ∀ x, ∑ z, stretchedDecayFunction 0 1 m (G.edist x z) ≤ N)
    (S D : Finset V) :
    ∑ x ∈ S, ∑ y ∈ D, stretchedDecayFunction 0 1 m (G.edist x y) ≤ S.card * N := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x _ ↦ le_trans ?_ (h x)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
    stretchedDecayFunction_nonneg _ _ _ _

omit [DecidableEq V] in
private theorem row_estimate_min (h : ∀ x, ∑ z, stretchedDecayFunction 0 1 m (G.edist x z) ≤ N)
    (S D : Finset V) :
    ∑ x ∈ S, ∑ y ∈ D, stretchedDecayFunction 0 1 m (G.edist x y) ≤
      (↑(min S.card D.card) : ℝ) * N := by
  rcases le_total S.card D.card with hle | hle
  · rw [min_eq_left hle]
    exact row_estimate h S D
  rw [min_eq_right hle, sum_comm]
  simpa only [SimpleGraph.edist_comm] using row_estimate h D S

namespace DrivenInteraction.HasCone

variable {P : DrivenInteraction G X T F} {S D : Finset V}
  {A B : Matrix (Config X) (Config X) ℂ}

/-- Localization on any region containing the initial support. The radius
is any lower bound on the distance to the omitted sites. -/
theorem norm_sub_le (h : P.HasCone a α m v K) (hα : 0 < α) (hK : 0 < K)
    (hs : ∀ x, ∑ z, stretchedDecayFunction 0 1 m (G.edist x z) ≤ N)
    (hSD : S ⊆ D) (hA : A ∈ supportedOperators X S) (l : ℕ)
    (hd : ∀ x ∈ S, ∀ y ∈ Dᶜ, (l : ℕ∞) ≤ G.edist x y) :
    ‖P.evolve A - regionExpectation D (P.evolve A)‖ ≤
      max 2 (4 * K * N) * ‖A‖ * (min S.card Dᶜ.card : ℕ) * min 1 P.length *
        profile a α (v * P.length) l := by
  have ht := P.length_nonneg
  have hp := profile_pos a α (v * P.length) l
  by_cases hfar : P.length ≤ 1 ∨ v * P.length ≤ l ∨ min S.card Dᶜ.card = 0
  · let c := 2 * (K * min 1 P.length * profile a α (v * P.length) l)
    have hc : 0 ≤ c := by unfold c; positivity
    have h₁ := P.norm_sub_regionExpectation_le_sum_sites D hA
      (g := fun x y ↦ c * stretchedDecayFunction 0 1 m (G.edist x y))
    have h₂ : ‖P.evolve A - regionExpectation D (P.evolve A)‖ ≤
        2 * ‖A‖ * ∑ x ∈ S, ∑ y ∈ Dᶜ, c * stretchedDecayFunction 0 1 m (G.edist x y) := by
      apply h₁
      intro x hx y hy U hU W hW hu hw
      have hm : 0 < min S.card Dᶜ.card :=
        lt_min (card_pos.mpr ⟨x, hx⟩) (card_pos.mpr ⟨y, hy⟩)
      have hlen : P.length ≤ 1 ∨ v * P.length ≤ l :=
        hfar.imp_right fun hl ↦ hl.resolve_right hm.ne'
      have hxy : x ≠ y := by rintro rfl; exact mem_compl.mp hy (hSD hx)
      simpa only [c, mul_assoc] using
        h l hlen x y hxy (hd x hx y hy) U hU W hW hu hw
    simp_rw [← mul_sum] at h₂
    refine h₂.trans ?_
    calc
      _ ≤ 2 * ‖A‖ * (c * ((↑(min S.card Dᶜ.card) : ℝ) * N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (row_estimate_min hs S Dᶜ) hc) (by positivity)
      _ = 4 * K * N * ‖A‖ * (min S.card Dᶜ.card : ℕ) * min 1 P.length *
          profile a α (v * P.length) l := by unfold c; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · push Not at hfar
    obtain ⟨h₁, h₂, h₃⟩ := hfar
    rw [min_eq_left h₁.le, profile_of_le _ hα h₂.le, mul_one, mul_one]
    have hm : (1 : ℝ) ≤ (min S.card Dᶜ.card : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h₃
    calc
      _ ≤ ‖P.evolve A‖ + ‖regionExpectation D (P.evolve A)‖ := _root_.norm_sub_le _ _
      _ ≤ ‖A‖ + ‖A‖ := add_le_add (P.norm_evolve _).le
        ((norm_regionExpectation_le _).trans_eq (P.norm_evolve _))
      _ ≤ _ := by
        rw [← two_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (le_mul_of_one_le_right (by positivity) hm)

/-- Lieb–Robinson commutator estimate with a linear propagation radius. -/
theorem norm_commutator_le (h : P.HasCone a α m v K) (hα : 0 < α) (hK : 0 < K)
    (hs : ∀ x, ∑ z, stretchedDecayFunction 0 1 m (G.edist x z) ≤ N)
    (hSD : Disjoint S D) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X D) (l : ℕ)
    (hd : ∀ x ∈ S, ∀ y ∈ D, (l : ℕ∞) ≤ G.edist x y) :
    ‖P.evolve A * B - B * P.evolve A‖ ≤
      2 * max 2 (4 * K * N) * ‖A‖ * ‖B‖ * (min S.card D.card : ℕ) * min 1 P.length *
        profile a α (v * P.length) l := by
  have h₁ := norm_sub_le h hα hK hs (D := Dᶜ) (fun _ hx ↦
    mem_compl.mpr (disjoint_left.mp hSD hx)) hA l (by rwa [compl_compl])
  rw [compl_compl] at h₁
  exact (norm_commutator_le_norm_sub_regionExpectation_compl hB _).trans
    ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * ‖B‖)).trans_eq (by ring))

end DrivenInteraction.HasCone

end ManyBody
