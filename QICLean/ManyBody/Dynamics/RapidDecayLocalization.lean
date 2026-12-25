/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.ManyBody.Sites.RegionExpectation
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Dynamics.InteractionOperations
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.DecayFunction.Perturbation
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.ManyBody.Dynamics.DecayPropagation
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.ManyBody.Dynamics.GraphGrowth
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Dynamics.TruncatedEvolution

/-!
# Locality of the evolution by an interaction that decays faster than every power

Let the norms of the terms that contain two sites `x` and `y` sum to at most
`B q (d(x, y) + 1)^{-q}` for every `q`. A propagation bound with one of these powers has a velocity
that depends on the power, which does not give rapid decay of an average of the evolution over all
times. This file removes the terms of diameter larger than `2 √l`.
The truncated interaction satisfies the propagation bound for the decay function
`e^{-d / (2 √l + 1)} (d + 1)^{-(kg + 2)}` with constants independent of `l`, so that its evolution
is localized at the distance `l` up to `e^{v|t| - √l / 3}`. The norms of the terms that were removed
decay in `√l` faster than every power.

## Main results

* `ManyBody.HasDecayBound.sum_long_le`: the terms of large diameter that contain one site.
* `ManyBody.HasDecayBound.restrict_edist_le`: the decay bound of the truncated interaction.
* `ManyBody.exists_norm_heisenbergEvolution_sub_graphNeighborhood_le_of_forall_pow`: locality of
  the Heisenberg evolution at all times.
* `ManyBody.exists_norm_propagator_graphBall_sub_le`: locality of the propagator of a time-dependent
  interaction on balls at the times `t ∈ [0, 1]`.

## References

* Matsuta, Koma and Nakamura, arXiv:1604.05809, for the truncation of an interaction at a length
  that grows with the distance.
* Michalakis and Zwolak, arXiv:1109.1588, Lemma `lemma:local`, for perturbations of rapid decay.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section Tail

variable {V : Type*} [Fintype V] [DecidableEq V] {κ : Type*} [Fintype κ] {T : κ → Finset V}
  {G : SimpleGraph V} {β : κ → ℝ}

/-- **The terms of large diameter that contain one site.** If the weights satisfy the decay bound
`B (d + 1)^{-(kg + 2 + m)}`, the terms of diameter larger than `2 ρ` that contain a given site have
total weight at most `2 |B| |Kg| (ρ + 1)^{-m}`. -/
theorem HasDecayBound.sum_long_le {Kg B : ℝ} {kg m : ℕ}
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (hβ : ∀ k, 0 ≤ β k)
    (h : HasDecayBound G T β (stretchedDecayFunction 0 1 (kg + 2 + m)) B) (ρ : ℕ) (z : V) :
    ∑ k with z ∈ T k, (if ∀ x ∈ T k, ∀ y ∈ T k, G.edist x y ≤ (2 * ρ : ℕ) then 0 else β k) ≤
      |B| * (2 * |Kg|) / ((ρ : ℝ) + 1) ^ m := by
  classical
  set D := Finset.univ.filter fun y ↦ (ρ : ℕ∞) ≤ G.edist z y with hD
  have hF (y : V) := stretchedDecayFunction_nonneg 0 1 (kg + 2 + m) (G.edist z y)
  calc _ ≤ ∑ k with z ∈ T k, ∑ y ∈ D, if y ∈ T k then β k else 0 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have h0 : ∀ y ∈ D, 0 ≤ if y ∈ T k then β k else 0 := fun y _ ↦ by
          split_ifs
          exacts [hβ k, le_rfl]
        split_ifs with hp
        · exact Finset.sum_nonneg h0
        · obtain ⟨y, hy, hzy⟩ : ∃ y ∈ T k, (ρ : ℕ∞) ≤ G.edist z y := by
            by_contra hcon
            push Not at hcon
            refine hp fun x hx y hy ↦ ?_
            calc G.edist x y ≤ G.edist x z + G.edist z y := G.edist_triangle
              _ ≤ ρ + ρ := add_le_add (by rw [G.edist_comm]; exact (hcon x hx).le) (hcon y hy).le
              _ = _ := by push_cast; ring
          refine le_of_eq_of_le ?_ (Finset.single_le_sum h0
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hzy⟩))
          exact (ite_eq_left hy).symm
    _ = ∑ y ∈ D, ∑ k with z ∈ T k ∧ y ∈ T k, β k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.filter_filter, ← Finset.sum_filter]
    _ ≤ ∑ y ∈ D, |B| * stretchedDecayFunction 0 1 (kg + 2 + m) (G.edist z y) :=
        Finset.sum_le_sum fun y _ ↦ (h z y).trans
          (mul_le_mul_of_nonneg_right (le_abs_self B) (hF y))
    _ ≤ |B| * (2 * |Kg| / ((ρ : ℝ) + 1) ^ m) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_stretchedDecayFunction_zero_add_le 1 hG m z
          fun y hy ↦ (Finset.mem_filter.mp hy).2) (abs_nonneg B)
    _ = _ := (mul_div_assoc _ _ _).symm

/-- **Truncation at the diameter `2 ρ`.** If the interaction satisfies the decay bound
`B (d + 1)^{-k}`, its terms of diameter at most `2 ρ` satisfy the decay bound with the function
`e^{-d / (2 ρ + 1)} (d + 1)^{-k}` and the strength `e |B|`, for every `ρ`. -/
theorem HasDecayBound.restrict_edist_le {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {Φ : Interaction X T} {k : ℕ} {B : ℝ}
    (h : HasDecayBound G T (fun i ↦ ‖Φ.term i‖) (stretchedDecayFunction 0 1 k) B) (ρ : ℕ)
    [DecidablePred fun i ↦ ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (2 * ρ : ℕ)] :
    HasDecayBound G T
      (fun i ↦ ‖(Φ.restrict fun i ↦ ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (2 * ρ : ℕ)).term i‖)
      (stretchedDecayFunction (1 / (2 * (ρ : ℝ) + 1)) 1 k) (Real.exp 1 * |B|) := fun y z ↦ by
  by_cases hyz : G.edist y z ≤ (2 * ρ : ℕ)
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hyz)
    have hd2 : (d : ℝ) ≤ 2 * ρ := by rw [← hd] at hyz; exact_mod_cast hyz
    refine (h.restrict (fun i ↦ ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (2 * ρ : ℕ)) y z).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self _)
        (stretchedDecayFunction_nonneg _ _ _ _)).trans ?_)
    rw [← hd, stretchedDecayFunction_natCast, stretchedDecayFunction_natCast, zero_mul,
      neg_zero, Real.exp_zero, mul_comm (Real.exp 1), mul_assoc, ← mul_div_assoc (Real.exp 1),
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    gcongr
    refine Real.one_le_exp ?_
    rw [Real.rpow_one, one_div_mul_eq_div, ← sub_eq_add_neg, sub_nonneg, div_le_one (by positivity)]
    linarith
  · rw [Finset.sum_eq_zero fun i hi ↦ ?_]
    · exact mul_nonneg (by positivity) (stretchedDecayFunction_nonneg _ _ _ _)
    · have hi' := (Finset.mem_filter.mp hi).2
      rw [Interaction.restrict_term_of_neg fun h ↦ hyz (h y hi'.1 z hi'.2), norm_zero]

end Tail

universe uV uX uk

/-- `ρ / 3 ≤ l / (2 ρ + 1)` for `ρ = ⌊√l⌋`. -/
private theorem sqrt_div_three_le (l : ℕ) :
    (l.sqrt : ℝ) / 3 ≤ 1 / (2 * (l.sqrt : ℝ) + 1) * (l : ℝ) ^ (1 : ℝ) := by
  have h : (l.sqrt : ℝ) * l.sqrt ≤ l := by exact_mod_cast l.sqrt_le
  rw [Real.rpow_one, one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  rcases Nat.eq_zero_or_pos l.sqrt with h0 | h0
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ l.sqrt := by exact_mod_cast h0
    nlinarith

/-- **Locality of the Heisenberg evolution** for an interaction that decays faster than every power.
The evolution of an operator on `S` is localized on the neighbourhood of radius `l` of `S` up to
`‖A‖ |S| (E l + K e^{v|t| - √l / 3})`, where `E` decays rapidly. The function `E` and the constants
`K` and `v` depend on the growth of the spheres and on the constants `B q` of the decay bounds, and
not on the system. -/
theorem exists_norm_heisenbergEvolution_sub_graphNeighborhood_le_of_forall_pow (Kg : ℝ) (kg : ℕ)
    (B : ℕ → ℝ) :
    ∃ E : ℕ → ℝ, HasRapidDecay E ∧ (∀ l, 0 ≤ E l) ∧ ∃ K v : ℝ, 0 < K ∧ 0 < v ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ Φ : Interaction X T, (∀ k, (Φ.term k).IsHermitian) →
      (∀ q, HasDecayBound G T (fun k ↦ ‖Φ.term k‖) (stretchedDecayFunction 0 1 q) (B q)) →
      ∀ S : Finset V, ∀ A ∈ supportedOperators X S, ∀ (l : ℕ) (t : ℝ),
        ‖heisenbergEvolution Φ.hamiltonian t A -
            regionExpectation (graphNeighborhood G S l)
              (heisenbergEvolution Φ.hamiltonian t A)‖ ≤
          ‖A‖ * (S.card + 1) * (E l + K * Real.exp (v * |t| - l.sqrt / 3)) := by
  obtain ⟨N, C, -, hC, hF⟩ := exists_isDecayFunction_stretchedDecayFunction.{uV} Kg kg
  set b : ℝ := Real.exp 1 * |B (kg + 2)|
  have hb0 : 0 ≤ b := by positivity
  obtain ⟨C₁, v₁, hC₁, hv₁, hloc⟩ :=
    exists_norm_heisenbergEvolution_sub_graphNeighborhood_le.{uV, uX, uk} Kg kg b
  obtain ⟨θ, hθ, hθ0, hθle⟩ := exists_hasRapidDecay_of_forall_pow
    (C := fun m ↦ |B (kg + 2 + m)| * (2 * |Kg|)) fun m ↦ by positivity
  obtain ⟨Θ, hΘ0, hΘ⟩ := hθ.exists_nonneg_bound 0
  replace hΘ (r : ℕ) : θ r ≤ Θ := by simpa using (le_abs_self _).trans (hΘ r)
  refine ⟨fun l ↦ 4 * |Kg| * (((l : ℝ) + 1) ^ (kg + 2) * θ l.sqrt),
    (hθ.comp_sqrt.pow_mul (kg + 2)).const_mul _,
    fun l ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity) (hθ0 _)),
    8 * |Kg| / C * Θ + 2 * C₁ + 2, 2 * b * C + v₁ + 1, by positivity, by positivity, ?_⟩
  intro V _ _ X _ _ κ _ T G hG Φ hHerm hB S A hA l t
  classical
  set ρ := l.sqrt with hρ
  set x : ℝ := 1 / (2 * (ρ : ℝ) + 1) * (l : ℝ) ^ (1 : ℝ) with hx
  have hx0 : (ρ : ℝ) / 3 ≤ x := sqrt_div_three_le l
  have hc : (0 : ℝ) < 1 / (2 * (ρ : ℝ) + 1) := by positivity
  set p : κ → Prop := fun k ↦ ∀ x ∈ T k, ∀ y ∈ T k, G.edist x y ≤ (2 * ρ : ℕ) with hp
  set Λ : Interaction X T := Φ.restrict p with hΛ
  -- the truncated interaction has a decay bound with a strength independent of the length `ρ`
  have hdec : HasDecayBound G T (fun k ↦ ‖Λ.term k‖)
      (stretchedDecayFunction (1 / (2 * (ρ : ℝ) + 1)) 1 (kg + 2)) b := (hB _).restrict_edist_le ρ
  have hΛH (k : κ) : (Λ.term k).IsHermitian := Interaction.isHermitian_restrict_term (hHerm k)
  have hτ₁ := hloc G hG _ 1 hc one_pos le_rfl Λ b hb0 le_rfl hΛH hdec S A hA l t
  rw [← hx] at hτ₁
  -- the terms that were removed
  set β : κ → ℝ := fun k ↦ if p k then 0 else ‖Φ.term k‖ with hβ
  have hβ0 (k : κ) : 0 ≤ β k := by rw [hβ]; beta_reduce; split_ifs <;> positivity
  have hβn (k : κ) : ‖Λ.term k - Φ.term k‖ = β k := by
    by_cases h : p k
    · simp [hβ, hΛ, h]
    · simp [hβ, hΛ, h]
  have hβθ (z : V) : ∑ k with z ∈ T k, β k ≤ θ ρ := by
    have h := hθle ρ 1 (∑ k with z ∈ T k, β k) zero_le_one fun m ↦ by
      rw [one_mul]
      exact (hB (kg + 2 + m)).sum_long_le hG (fun _ ↦ norm_nonneg _) ρ z
    rwa [one_mul] at h
  set Nl := graphNeighborhood G S l with hNl
  set F := stretchedDecayFunction (1 / (2 * (ρ : ℝ) + 1)) 1 (kg + 2) with hFdef
  have hF0 (d : ℕ∞) : 0 ≤ F d := stretchedDecayFunction_nonneg _ _ _ _
  set M : ℝ := Real.exp (2 * b * C * |t|) / C with hM
  have hM0 : 0 ≤ M := by positivity
  have hcomm (k : κ) (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
      ‖heisenbergEvolution Λ.hamiltonian s A * (Λ.term k - Φ.term k) -
          (Λ.term k - Φ.term k) * heisenbergEvolution Λ.hamiltonian s A‖ ≤
        (if Disjoint Nl (T k) then 0 else 2 * ‖A‖ * β k) +
          2 * ‖A‖ * M * (β k * ∑ y ∈ T k, if y ∈ Nl then 0 else ∑ x ∈ S, F (G.edist x y)) := by
    have hst : |s| ≤ |t| := by simpa using Set.abs_sub_left_of_mem_uIcc hs
    have hfar0 : 0 ≤ ∑ y ∈ T k, if y ∈ Nl then 0 else ∑ x ∈ S, F (G.edist x y) :=
      Finset.sum_nonneg fun y _ ↦ by
        split_ifs
        exacts [le_rfl, Finset.sum_nonneg fun x _ ↦ hF0 _]
    split_ifs with hd
    · have h := norm_commutator_heisenbergEvolution_le G
        (hF G hG _ 1 hc.le one_pos le_rfl) hC Λ hΛH hdec
        (Finset.disjoint_of_subset_left subset_graphNeighborhood hd) hA
        (sub_mem (Λ.mem k) (Φ.mem k)) s
      refine h.trans ?_
      rw [hβn, zero_add, Finset.sum_comm]
      have h2 : (Real.exp (2 * b * C * |s|) - 1) / C ≤ M := by
        rw [hM]
        gcongr
        exact (sub_le_self _ zero_le_one).trans (by gcongr)
      have h3 : ∑ y ∈ T k, ∑ x ∈ S, F (G.edist x y) =
          ∑ y ∈ T k, if y ∈ Nl then 0 else ∑ x ∈ S, F (G.edist x y) :=
        Finset.sum_congr rfl fun y hy ↦ (ite_eq_right (Finset.disjoint_right.mp hd hy)).symm
      rw [h3]
      calc _ ≤ 2 * ‖A‖ * β k * M *
            ∑ y ∈ T k, (if y ∈ Nl then 0 else ∑ x ∈ S, F (G.edist x y)) := by
            gcongr
        _ = _ := by ring
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (mul_nonneg (hβ0 k) hfar0))
      have h := norm_heisenbergEvolution (Interaction.isHermitian_hamiltonian hΛH) s A
      calc _ ≤ ‖heisenbergEvolution Λ.hamiltonian s A‖ * β k +
            β k * ‖heisenbergEvolution Λ.hamiltonian s A‖ := by
            rw [← hβn]
            exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ = _ := by rw [h]; ring
  have hsumFar : ∑ k, β k * ∑ y ∈ T k, (if y ∈ Nl then 0 else ∑ x ∈ S, F (G.edist x y)) ≤
      θ ρ * (S.card * (2 * |Kg| * Real.exp (-x))) := by
    calc _ = ∑ y ∈ Nlᶜ, (∑ k with y ∈ T k, β k) * ∑ x ∈ S, F (G.edist x y) := by
          have h (k : κ) : β k * ∑ y ∈ T k, (if y ∈ Nl then 0 else ∑ x ∈ S, F (G.edist x y)) =
              ∑ y ∈ Nlᶜ, if y ∈ T k then β k * ∑ x ∈ S, F (G.edist x y) else 0 := by
            rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm,
              ← Finset.filter_mem_eq_inter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases h : y ∈ Nl <;> simp [h]
          simp only [h, Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
          exact Finset.sum_comm
      _ ≤ ∑ y ∈ Nlᶜ, θ ρ * ∑ x ∈ S, F (G.edist x y) :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hβθ y)
            (Finset.sum_nonneg fun x _ ↦ hF0 _)
      _ = θ ρ * ∑ x ∈ S, ∑ y ∈ Nlᶜ, F (G.edist x y) := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (sum_stretchedDecayFunction_neighborhood_le hc.le zero_le_one hG S l) (hθ0 ρ)
  set τ := heisenbergEvolution Φ.hamiltonian t A with hτ
  set τ' := heisenbergEvolution Λ.hamiltonian t A with hτ'
  have hθρ := hθ0 ρ
  have hv : 0 ≤ 2 * b * C + v₁ := by positivity
  rcases le_or_gt |t| ((l : ℝ) + 1) with ht | ht
  swap
  · -- at large times the bound is weaker than `2 ‖A‖`
    have hρl : (ρ : ℝ) ≤ l := by exact_mod_cast Nat.sqrt_le_self l
    have h1 : 1 ≤ Real.exp ((2 * b * C + v₁ + 1) * |t| - ρ / 3) := by
      refine Real.one_le_exp ?_
      have := mul_nonneg hv (abs_nonneg t)
      have : (0 : ℝ) ≤ ρ := by positivity
      linarith
    have h2 : ‖τ‖ = ‖A‖ := norm_heisenbergEvolution (Interaction.isHermitian_hamiltonian hHerm) t A
    calc _ ≤ 2 * ‖τ - 0‖ := norm_sub_regionExpectation_le_two_mul_norm_sub _ _ _ (zero_mem _)
      _ = ‖A‖ * 1 * (0 + 2 * 1) := by rw [sub_zero, h2]; ring
      _ ≤ _ := by
          gcongr
          · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
          · positivity
          · exact le_add_of_nonneg_left (by positivity)
  have hdiff : ‖τ' - τ‖ ≤ (2 * ‖A‖ * (Nl.card * θ ρ) +
      2 * ‖A‖ * M * (θ ρ * (S.card * (2 * |Kg| * Real.exp (-x))))) * |t| := by
    refine (norm_heisenbergEvolution_sub_le_of_sum_commutator_bound Finset.univ
      (fun k ↦ Λ.term k - Φ.term k) (Interaction.isHermitian_hamiltonian hHerm) ?_ A t _
      fun k _ s hs ↦ hcomm k s hs).trans ?_
    · rw [Finset.sum_sub_distrib]
      rfl
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsumFar (by positivity))
      have h := sum_weight_meeting_le_card_mul_budget T β hβ0 (θ ρ) hβθ Nl
        (Finset.univ.filter fun k ↦ ¬Disjoint Nl (T k))
        fun k hk ↦ fun h ↦ (Finset.mem_filter.mp hk).2 h.symm
      calc _ = 2 * ‖A‖ * ∑ k with ¬Disjoint Nl (T k), β k := by
            rw [Finset.mul_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl fun k _ ↦ by simp only [ite_not]
        _ ≤ _ := by gcongr
  have hcard : (Nl.card : ℝ) ≤ S.card * (|Kg| * ((l : ℝ) + 1) ^ (kg + 1)) :=
    card_graphNeighborhood_le_of_card_sphere_le hG S l
  have hMt : M * |t| ≤ Real.exp ((2 * b * C + 1) * |t|) / C := by
    rw [hM, div_mul_eq_mul_div, add_mul, one_mul, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp |t|]
  have hexp (w : ℝ) (hw : w ≤ 2 * b * C + v₁ + 1) : Real.exp (w * |t|) * Real.exp (-x) ≤
      Real.exp ((2 * b * C + v₁ + 1) * |t| - ρ / 3) := by
    rw [← Real.exp_add]
    gcongr
    have := mul_le_mul_of_nonneg_right hw (abs_nonneg t)
    linarith
  set W := Real.exp ((2 * b * C + v₁ + 1) * |t| - ρ / 3) with hW
  have hMx : M * |t| * Real.exp (-x) ≤ 1 / C * W :=
    calc _ ≤ Real.exp ((2 * b * C + 1) * |t|) / C * Real.exp (-x) := by gcongr
      _ = 1 / C * (Real.exp ((2 * b * C + 1) * |t|) * Real.exp (-x)) := by ring
      _ ≤ _ := by
          gcongr
          exact hexp _ (by linarith)
  calc ‖τ - regionExpectation Nl τ‖ ≤ 2 * ‖τ - regionExpectation Nl τ'‖ :=
        norm_sub_regionExpectation_le_two_mul_norm_sub _ _ _
          (regionExpectation_mem_supportedOperators _ _)
    _ ≤ 2 * (‖τ' - τ‖ + ‖τ' - regionExpectation Nl τ'‖) := by
        rw [norm_sub_rev τ' τ]
        gcongr
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ((2 * ‖A‖ * (Nl.card * θ ρ) +
          2 * ‖A‖ * M * (θ ρ * (S.card * (2 * |Kg| * Real.exp (-x))))) * |t| +
          ‖A‖ * S.card * C₁ * Real.exp (v₁ * |t| - x)) := by gcongr
    _ = 4 * ‖A‖ * (Nl.card * θ ρ * |t|) +
          ‖A‖ * S.card * (8 * |Kg| * θ ρ * (M * |t| * Real.exp (-x)) +
            2 * C₁ * (Real.exp (v₁ * |t|) * Real.exp (-x))) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ 4 * ‖A‖ * (S.card * (|Kg| * ((l : ℝ) + 1) ^ (kg + 1)) * θ ρ * ((l : ℝ) + 1)) +
          ‖A‖ * S.card * (8 * |Kg| * Θ * (1 / C * W) + 2 * C₁ * W) := by
        gcongr
        · exact hΘ ρ
        · exact hexp _ (by linarith [mul_nonneg (mul_nonneg zero_le_two hb0) hC.le])
    _ = ‖A‖ * S.card * (4 * |Kg| * (((l : ℝ) + 1) ^ (kg + 2) * θ ρ) +
          (8 * |Kg| / C * Θ + 2 * C₁) * W) := by ring
    _ ≤ _ := by
        have hW0 : 0 ≤ W := (Real.exp_pos _).le
        have h0 : 0 ≤ 4 * |Kg| * (((l : ℝ) + 1) ^ (kg + 2) * θ ρ) := by positivity
        have h1 : 0 ≤ (8 * |Kg| / C * Θ + 2 * C₁) * W := by positivity
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg A))
          (add_le_add_right ?_ _) (add_nonneg h0 h1) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hW0

/-- **Locality of the flow of an interaction on balls.** Let `Ω(t)`, `t ∈ [0, 1]`, be an interaction
on balls with terms of norm at most `J f r`, where `J ≤ 1` and `f` decays with the rate
`α ∈ [0, 1]`. Its propagator moves an operator on `S` into the neighbourhood of radius `l` of `S`,
up to `‖A‖ |S| E l` with a function `E` of the rate `α`, which depends on `f` and on the growth of
the graph only. Michalakis and Zwolak, arXiv:1109.1588, Lemma `lemma:local`. -/
theorem exists_norm_propagator_graphBall_sub_le (Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hf : HasDecayRate f α) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ E : ℕ → ℝ, HasDecayRate E α ∧ (∀ l, 0 ≤ E l) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (N : ℕ) (Ω : ℝ → Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
      0 ≤ J → J ≤ 1 → (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Ω t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Ω t).term k) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Ω t).term k‖ ≤ J * f k.2) →
      ∀ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Ω t).hamiltonian * U t)) (Set.Icc 0 1) t) →
      ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ (l : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(U t)ᴴ * A * U t -
            regionExpectation (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
          ‖A‖ * S.card * E l := by
  rcases hα.eq_or_lt with rfl | hα
  · -- a bound for every power of the distance
    choose C hC hdec using fun m ↦
      exists_hasDecayBound_graphBall_of_hasRapidDecay.{uV} Kg kg (kg + 2 + m) hf.1 hf0
    choose N₀ C₀ _ hC₀ hF using fun m ↦
      exists_isDecayFunction_stretchedDecayFunction.{uV} |Kg| (kg + m)
    obtain ⟨E, hE, hE0, hle⟩ := exists_hasRapidDecay_of_forall_pow
      (C := fun m ↦ 8 * |Kg| * C m * Real.exp (2 * C m * C₀ m)) fun m ↦ by
        have := (hC m).le
        positivity
    refine ⟨E, hE.hasDecayRate, hE0, ?_⟩
    intro V _ _ X _ _ G hG N Ω J hJ hJ1 hΩh hΩc hΩ U hU0 hU S A hA l t ht
    refine hle l _ _ (by positivity) fun m ↦ ?_
    have hG' (x : V) (d : ℕ) : ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        |Kg| * ((d : ℝ) + 1) ^ (kg + m) := by
      refine (hG x d).trans ?_
      gcongr
      · exact le_abs_self Kg
      · simp
      · exact Nat.le_add_right _ _
    have hF' := hF m G hG' 0 1 le_rfl one_pos le_rfl
    rw [show kg + m + 2 = kg + 2 + m by omega] at hF'
    have hb0 : 0 ≤ C m * J := mul_nonneg (hC m).le hJ
    have hsum : ∑ x ∈ S, ∑ y ∈ (graphNeighborhood G S l)ᶜ,
        stretchedDecayFunction 0 1 (kg + 2 + m) (G.edist x y) ≤
          S.card * (2 * |Kg| / ((l : ℝ) + 1) ^ m) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun x hx ↦
        sum_stretchedDecayFunction_zero_add_le 1 hG m x fun y hy ↦
          (lt_edist_of_notMem_graphNeighborhood (Finset.mem_compl.mp hy) hx).le
    have hexp := exp_sub_one_div_le hb0 (mul_le_of_le_one_right (hC m).le hJ1) (hC₀ m) ht
    have hexp0 : 0 ≤ (Real.exp (2 * (C m * J) * C₀ m * t) - 1) / C₀ m :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg (by positivity)
        (hC₀ m).le) ht.1))) (hC₀ m).le
    calc _ ≤ 2 * ‖A‖ * ((Real.exp (2 * (C m * J) * C₀ m * t) - 1) / C₀ m) *
          ∑ x ∈ S, ∑ y ∈ (graphNeighborhood G S l)ᶜ,
            stretchedDecayFunction 0 1 (kg + 2 + m) (G.edist x y) :=
          norm_propagator_sub_regionExpectation_le G hF' (hC₀ m) Ω (fun k ↦ J * f k.2) hb0 hΩh
            hΩc hΩ (hdec m G hG J hJ N _ fun k ↦ le_rfl) U hU0 hU subset_graphNeighborhood hA ht
      _ ≤ 2 * ‖A‖ * (2 * (C m * J) * Real.exp (2 * C m * C₀ m)) *
          (S.card * (2 * |Kg| / ((l : ℝ) + 1) ^ m)) := by
          gcongr
          exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
            stretchedDecayFunction_nonneg _ _ _ _
      _ = J * (‖A‖ * S.card * (8 * |Kg| * C m * Real.exp (2 * C m * C₀ m) /
          ((l : ℝ) + 1) ^ m)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by have := (hC m).le; positivity) hJ1
  · obtain ⟨Cf, cf, hCf, hcf, hf⟩ := hf.2 hα
    have hc4 : 0 < cf / 4 := by positivity
    obtain ⟨C, hC, hdec⟩ := exists_hasDecayBound_graphBall.{uV} Kg kg hCf hα hα1 hc4.le
      (two_rpow_mul_quarter_lt hcf hα1)
    obtain ⟨C', hC', hprop⟩ :=
      exists_norm_propagator_sub_regionExpectation_le.{uV, uX, uV} Kg kg C hc4 hα hα1
    refine ⟨fun l ↦ C * C' * Real.exp (-(cf / 4 * (l : ℝ) ^ α)),
      (hasDecayRate_exp_rpow hc4 hα).const_mul _, fun l ↦ by positivity, ?_⟩
    intro V _ _ X _ _ G hG N Ω J hJ hJ1 hΩh hΩc hΩ U hU0 hU S A hA l t ht
    refine (hprop G hG Ω (fun k ↦ J * f k.2) (C * J) (by positivity)
      (mul_le_of_le_one_right hC.le hJ1) hΩh hΩc hΩ
      (hdec G hG J hJ N _ fun k ↦ ?_) U hU0 hU S A hA l t ht).trans ?_
    · gcongr
      exact (le_abs_self _).trans (hf k.2)
    · calc _ ≤ C * 1 * ‖A‖ * S.card * (C' * Real.exp (-(cf / 4 * (l : ℝ) ^ α))) := by gcongr
        _ = _ := by ring

end ManyBody
