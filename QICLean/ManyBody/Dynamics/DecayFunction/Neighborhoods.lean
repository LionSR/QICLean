/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Dynamics.GraphGrowth
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.Analysis.Real.StretchedExponential
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Decay bounds for terms on neighbourhoods and balls

A quasi-local operator is often given as a sum over the radius `k` of terms on the neighbourhoods
`N_k(S i)` of supports `S i` of bounded diameter, with norms at most `w i C₀ e^{-c k^α}`. When the
weights `w i` of the supports containing one site sum to at most `J`, the family has the
stretched-exponential decay bound `C' J` with every rate `c' < c / 2^α`. Two sites of `N_k(S i)` may
have distance `2k`, which is the reason for the factor `2^α`.

## Main results

* `ManyBody.card_graphBall_le_of_card_sphere_le`: the size of balls from the size of spheres.
* `ManyBody.exists_hasDecayBound_graphNeighborhood`: terms on neighbourhoods.
* `ManyBody.exists_hasDecayBound_graphBall`: terms on balls.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, the interaction `Ψ_Λ` of Section
  `sec:proof`.
-/

@[expose] public section

namespace ManyBody

section Ball

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Kg : ℝ} {kg : ℕ}

/-- On a graph whose spheres have at most `Kg (d + 1) ^ kg` sites, a ball of radius `r` has at most
`|Kg| (r + 1) ^ (kg + 1)` sites. -/
theorem card_graphBall_le_of_card_sphere_le
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (x : V) (r : ℕ) :
    ((graphBall G x r).card : ℝ) ≤ |Kg| * ((r : ℝ) + 1) ^ (kg + 1) := by
  classical
  have h := sum_edist_le_of_card_sphere_le (G := G) (f := fun d ↦ if d ≤ r then 1 else 0)
    (g := fun d ↦ if d ≤ r then |Kg| * ((r : ℝ) + 1) ^ kg else 0)
    (S := |Kg| * ((r : ℝ) + 1) ^ (kg + 1)) x (hG x)
    (fun d ↦ by split_ifs <;> norm_num) (by simp) (fun d ↦ ?_) fun n ↦ ?_
  · refine le_of_eq_of_le ?_ h
    rw [Finset.sum_boole]
    congr 2
    ext y
    simp [mem_graphBall]
  · by_cases hd : d ≤ r
    · simp only [Nat.cast_le, hd, ite_true, mul_one]
      gcongr
      · exact le_abs_self Kg
    · simp [hd]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.range n).filter fun d ↦ d ≤ r).card : ℝ) ≤ (r : ℝ) + 1 := by
      have hsub : (Finset.range n).filter (fun d ↦ d ≤ r) ⊆ Finset.range (r + 1) := fun d hd ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hd).2)
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    calc _ ≤ ((r : ℝ) + 1) * (|Kg| * ((r : ℝ) + 1) ^ kg) := by gcongr
      _ = _ := by ring

/-- The number of vertices in a graph neighbourhood of a finite set is at most the size of the set
times the volume bound for the balls. -/
theorem card_graphNeighborhood_le_of_card_sphere_le [DecidableEq V]
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (S : Finset V) (l : ℕ) :
    ((graphNeighborhood G S l).card : ℝ) ≤ S.card * (|Kg| * ((l : ℝ) + 1) ^ (kg + 1)) :=
  calc ((graphNeighborhood G S l).card : ℝ) ≤ ∑ x ∈ S, ((graphBall G x l).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ S.card * (|Kg| * ((l : ℝ) + 1) ^ (kg + 1)) := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun x _ ↦ card_graphBall_le_of_card_sphere_le hG x l

end Ball

universe uV uk

/-- **Decay of terms on neighbourhoods.** Let `S i` be supports of graph diameter at most `R`, with
weights `w i ≥ 0` that sum to at most `J` over the supports containing one site. If the weight of
the term `(i, k)`, supported on the neighbourhood of radius `k` of `S i`, is at most
`w i C₀ e^{-c k^α}`, the family has the decay bound `C' J` for the function with rate `c'`, where
`2^α c' < c`. The constant is independent of the system and of the number of radii. This is the form
of the generator of the spectral flow in Bachmann, Michalakis, Nachtergaele and Sims,
arXiv:1102.0842, Section `sec:proof`. -/
theorem exists_hasDecayBound_graphNeighborhood (Kg : ℝ) (kg R : ℕ) {C₀ c c' α : ℝ} (hC₀ : 0 ≤ C₀)
    (hα : 0 < α) (hα1 : α ≤ 1) (hc' : 0 ≤ c') (hc : 2 ^ α * c' < c) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {ι : Type uk} [Fintype ι]
      {S : ι → Finset V} (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, G.edist x y ≤ R) →
      ∀ (w : ι → ℝ) (J : ℝ), (∀ i, 0 ≤ w i) → (∀ x, ∑ i with x ∈ S i, w i ≤ J) →
      ∀ (N : ℕ) (β : ι × Fin N → ℝ),
      (∀ k, β k ≤ w k.1 * (C₀ * Real.exp (-(c * ((k.2 : ℕ) : ℝ) ^ α)))) →
      HasDecayBound G (fun k : ι × Fin N ↦ graphNeighborhood G (S k.1) (k.2 : ℕ)) β
        (stretchedDecayFunction c' α (kg + 2)) (C' * J) := by
  obtain ⟨M, hM, hsum⟩ := Real.exists_sum_range_pow_mul_exp_neg_rpow_le (sub_pos.mpr hc) hα hα1
    (kg + 1 + (kg + 2))
  refine ⟨C₀ * |Kg| * ((R : ℝ) + 2) ^ (kg + 2) * Real.exp (c' * (R : ℝ) ^ α) * M + 1,
    by positivity, ?_⟩
  intro V _ _ ι _ S G hG hR w J hw hJ N β hβ x y
  have hJ0 : 0 ≤ J := (Finset.sum_nonneg fun i _ ↦ hw i).trans (hJ x)
  have hF0 : 0 ≤ stretchedDecayFunction c' α (kg + 2) (G.edist x y) :=
    stretchedDecayFunction_nonneg _ _ _ _
  -- the distance of two sites of a neighbourhood
  have hdist (k : ι × Fin N) (hx : x ∈ graphNeighborhood G (S k.1) (k.2 : ℕ))
      (hy : y ∈ graphNeighborhood G (S k.1) (k.2 : ℕ)) :
      G.edist x y ≤ ((2 * (k.2 : ℕ) + R : ℕ) : ℕ∞) := by
    obtain ⟨u, hu, hux⟩ := mem_graphNeighborhood.mp hx
    obtain ⟨v, hv, hvy⟩ := mem_graphNeighborhood.mp hy
    calc G.edist x y ≤ G.edist x u + (G.edist u v + G.edist v y) :=
          G.edist_triangle.trans (add_le_add le_rfl G.edist_triangle)
      _ ≤ (k.2 : ℕ) + (R + (k.2 : ℕ)) :=
          add_le_add (by rwa [G.edist_comm]) (add_le_add (hR _ u hu v hv) hvy)
      _ = _ := by push_cast; ring
  -- the weights of the neighbourhoods of radius `k` containing `x`
  have hweight (k : ℕ) : ∑ i with x ∈ graphNeighborhood G (S i) k, w i ≤
      |Kg| * ((k : ℝ) + 1) ^ (kg + 1) * J := by
    refine (sum_weight_meeting_le_card_mul_budget S w hw J hJ (graphBall G x k) _
      fun i hi ↦ ?_).trans
      (mul_le_mul_of_nonneg_right (card_graphBall_le_of_card_sphere_le hG x k) hJ0)
    obtain ⟨z, hz, hzx⟩ := mem_graphNeighborhood.mp (Finset.mem_filter.mp hi).2
    exact Finset.not_disjoint_iff.mpr ⟨z, hz, mem_graphBall.mpr (by rwa [G.edist_comm])⟩
  set F := stretchedDecayFunction c' α (kg + 2) (G.edist x y) with hF
  set A : ℝ := ((R : ℝ) + 2) ^ (kg + 2) * Real.exp (c' * (R : ℝ) ^ α) with hA
  -- the exponential at the radius `k` against the decay function
  have hpoint (k : ℕ) (hk : G.edist x y ≤ ((2 * k + R : ℕ) : ℕ∞)) :
      Real.exp (-(c * (k : ℝ) ^ α)) ≤
        A * F * (((k : ℝ) + 1) ^ (kg + 2) * Real.exp (-((c - 2 ^ α * c') * (k : ℝ) ^ α))) := by
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hk)
    rw [← hd] at hk
    have hdk : (d : ℝ) ≤ 2 * k + R := by exact_mod_cast hk
    have h1 : (d : ℝ) ^ α ≤ 2 ^ α * (k : ℝ) ^ α + (R : ℝ) ^ α := by
      rw [← Real.mul_rpow zero_le_two (Nat.cast_nonneg k)]
      exact (Real.rpow_le_rpow (Nat.cast_nonneg d) hdk hα.le).trans
        (Real.rpow_add_le_add_rpow (by positivity) (Nat.cast_nonneg R) hα.le hα1)
    have h2 : ((d : ℝ) + 1) ^ (kg + 2) ≤ ((R : ℝ) + 2) ^ (kg + 2) * ((k : ℝ) + 1) ^ (kg + 2) := by
      rw [← mul_pow]
      gcongr
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    have h3 : Real.exp (-(c * (k : ℝ) ^ α)) ≤ Real.exp (c' * (R : ℝ) ^ α) *
        Real.exp (-(c' * (d : ℝ) ^ α)) * Real.exp (-((c - 2 ^ α * c') * (k : ℝ) ^ α)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_left h1 hc']
    rw [hF, ← hd, stretchedDecayFunction_add_two_natCast, hA]
    have h4 : (1 : ℝ) ≤ ((R : ℝ) + 2) ^ (kg + 2) * ((k : ℝ) + 1) ^ (kg + 2) /
        ((d : ℝ) + 1) ^ (kg + 2) := (one_le_div (by positivity)).mpr h2
    refine h3.trans ((le_mul_of_one_le_right (by positivity) h4).trans_eq ?_)
    ring
  calc ∑ k : ι × Fin N with x ∈ graphNeighborhood G (S k.1) (k.2 : ℕ) ∧
          y ∈ graphNeighborhood G (S k.1) (k.2 : ℕ), β k
      ≤ ∑ k : ι × Fin N with x ∈ graphNeighborhood G (S k.1) (k.2 : ℕ),
          w k.1 * (C₀ * (A * F * (((k.2 : ℕ) : ℝ) + 1) ^ (kg + 2) *
            Real.exp (-((c - 2 ^ α * c') * ((k.2 : ℕ) : ℝ) ^ α)))) := by
        rw [← Finset.filter_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        split_ifs with h
        · refine (hβ k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((hpoint _ (hdist k (Finset.mem_filter.mp hk).2 h)).trans_eq (by ring)) hC₀) (hw _))
        · have := hw k.1
          positivity
    _ = ∑ k : Fin N, (∑ i with x ∈ graphNeighborhood G (S i) (k : ℕ), w i) *
          (C₀ * (A * F * (((k : ℕ) : ℝ) + 1) ^ (kg + 2) *
            Real.exp (-((c - 2 ^ α * c') * ((k : ℕ) : ℝ) ^ α)))) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ∑ k : Fin N, C₀ * |Kg| * A * J * F * ((((k : ℕ) : ℝ) + 1) ^ (kg + 1 + (kg + 2)) *
          Real.exp (-((c - 2 ^ α * c') * ((k : ℕ) : ℝ) ^ α))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        refine (mul_le_mul_of_nonneg_right (hweight k) (by positivity)).trans_eq ?_
        rw [pow_add _ (kg + 1)]
        ring
    _ ≤ C₀ * |Kg| * A * J * F * M := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          ((k : ℝ) + 1) ^ (kg + 1 + (kg + 2)) * Real.exp (-((c - 2 ^ α * c') * (k : ℝ) ^ α)))]
        exact mul_le_mul_of_nonneg_left (hsum N) (by positivity)
    _ ≤ _ := by
        have h : 0 ≤ J * F := mul_nonneg hJ0 hF0
        rw [hA]
        nlinarith

/-- **Decay of terms on balls.** A family of terms on the balls of radius `r` about the sites `u`,
with weights at most `J C₀ e^{-c r^α}`, has the decay bound `C' J` for the function with rate `c'`,
where `2^α c' < c`. -/
theorem exists_hasDecayBound_graphBall (Kg : ℝ) (kg : ℕ) {C₀ c c' α : ℝ} (hC₀ : 0 ≤ C₀)
    (hα : 0 < α) (hα1 : α ≤ 1) (hc' : 0 ≤ c') (hc : 2 ^ α * c' < c) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ J : ℝ, 0 ≤ J → ∀ (N : ℕ) (β : V × Fin N → ℝ),
      (∀ k, β k ≤ J * (C₀ * Real.exp (-(c * ((k.2 : ℕ) : ℝ) ^ α)))) →
      HasDecayBound G (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ)) β
        (stretchedDecayFunction c' α (kg + 2)) (C' * J) := by
  obtain ⟨C', hC', h⟩ :=
    exists_hasDecayBound_graphNeighborhood.{uV, uV} Kg kg 0 hC₀ hα hα1 hc' hc
  refine ⟨C', hC', fun {V} _ _ G hG J hJ N β hβ ↦ ?_⟩
  have := h (S := fun u : V ↦ {u}) G hG (by simp) (fun _ ↦ J) J (fun _ ↦ hJ)
    (fun x ↦ by simp [Finset.filter_eq]) N β hβ
  simpa only [graphNeighborhood_singleton] using this

end ManyBody
