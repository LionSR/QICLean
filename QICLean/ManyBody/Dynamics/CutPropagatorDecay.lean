/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CutPropagator
public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.ManyBody.Dynamics.DecayPropagationInverse
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.ManyBody.Dynamics.CutPropagatorBoundary
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.Analysis.Real.StretchedExponential
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# The error of cutting an evolution along a region

Let the terms of a time-dependent interaction decay stretched-exponentially, and let the boundary of
a region `I` have two parts `D₁` and `D₂` whose neighbourhoods of radius `l` lie in disjoint regions
`Z₁` and `Z₂`. The evolution differs from `U_I U_{Iᶜ} K₁ K₂` by at most
`b (|D₁| + |D₂|) C e^{-c' l^α}`, with a constant `C` independent of the system.

Two errors enter. The crossing terms contained in neither neighbourhood of radius `m = l / 2` have
total weight at most `b (|D₁| + |D₂|) M e^{-c'' m^α}`. The other crossing terms are evolved by
`U_I U_{Iᶜ}`, which moves them from `N_m(D_j)` out of `Z_j` only up to `e^{-c'' m^α}`.

## Main results

* `ManyBody.norm_partialHamiltonian_sub_regionExpectation_le`: the localization of the evolved
  terms supported in a region, for a general decay function.
* `ManyBody.exists_norm_propagator_sub_cut_le`: the error of the factorization.
* `ManyBody.exists_norm_cut_conj_sub_regionExpectation_le`: conjugation by the factor
  `U_I U_{Iᶜ}` is quasi-local.
* `ManyBody.exists_cut_factorization`: the factorization with the properties of its factors.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Theorems `thm:lrbtdints` and
  `thm:lrbpe`; Nachtergaele, Sims and Young, arXiv:1810.02428, Section 3.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V}

/-- **Localization of the evolved terms of a region.** Let `U` be the propagator of an interaction
with an `F`-decay bound `b`, and let the terms of `Ψ` with index in `P` be supported in `N ⊆ Z`. The
evolved sum of these terms differs from its region expectation on `Z` by at most
`2 C⁻¹ (e^{2bCt} - 1) b F(0) ∑_{x ∈ N} ∑_{y ∉ Z} F(d(x, y))`. -/
theorem norm_partialHamiltonian_sub_regionExpectation_le (G : SimpleGraph V) {F : ℕ∞ → ℝ}
    {N₀ C : ℝ} (hF : IsDecayFunction G F N₀ C) (hC : 0 < C) (Φ : ℝ → Interaction X T) (β : κ → ℝ)
    {b : ℝ} (hb0 : 0 ≤ b) (hHerm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1))
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) (hb : HasDecayBound G T β F b)
    (U : ℝ → Matrix (Config X) (Config X) ℂ) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t)
    {P : Finset κ} {N Z : Finset V} (hP : ∀ k ∈ P, T k ⊆ N) (hNZ : N ⊆ Z) (Ψ : Interaction X T)
    (hΨ : ∀ k, ‖Ψ.term k‖ ≤ β k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * Ψ.partialHamiltonian P * U t -
        regionExpectation Z ((U t)ᴴ * Ψ.partialHamiltonian P * U t)‖ ≤
      2 * ((Real.exp (2 * b * C * t) - 1) / C) *
        (b * F 0 * ∑ x ∈ N, ∑ y ∈ Zᶜ, F (G.edist x y)) := by
  set E := (Real.exp (2 * b * C * t) - 1) / C with hE
  have hE0 : 0 ≤ E := by
    have := ht.1
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hC.le
  have hβ0 (k : κ) : 0 ≤ β k := (norm_nonneg _).trans (hΨ k)
  set g : V → ℝ := fun x ↦ ∑ y ∈ Zᶜ, F (G.edist x y) with hg
  have hg0 (x : V) : 0 ≤ g x := Finset.sum_nonneg fun y _ ↦ hF.nonneg _
  have hsplit : (U t)ᴴ * Ψ.partialHamiltonian P * U t -
      regionExpectation Z ((U t)ᴴ * Ψ.partialHamiltonian P * U t) =
        ∑ k ∈ P, ((U t)ᴴ * Ψ.term k * U t - regionExpectation Z ((U t)ᴴ * Ψ.term k * U t)) := by
    simp only [Interaction.partialHamiltonian, Matrix.mul_sum, Matrix.sum_mul,
      ← regionExpectationCLM_apply, map_sum, Finset.sum_sub_distrib]
  rw [hsplit]
  calc _ ≤ ∑ k ∈ P, 2 * β k * E * ∑ x ∈ T k, g x := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        refine (norm_propagator_sub_regionExpectation_le G hF hC Φ β hb0 hHerm hcont hβ hb U hU0 hU
          ((hP k hk).trans hNZ) (Ψ.mem k) ht).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hΨ k) zero_le_two) hE0) (Finset.sum_nonneg fun x _ ↦ hg0 x)
    _ = 2 * E * ∑ k ∈ P, ∑ x ∈ N, if x ∈ T k then β k * g x else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hP k hk),
          ← Finset.mul_sum]
        ring
    _ ≤ 2 * E * ∑ x ∈ N, b * F 0 * g x := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hg0 x)
        have h := hb x x
        rw [SimpleGraph.edist_self] at h
        refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ hβ0 k).trans h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2,
          (Finset.mem_filter.mp hk).2⟩
    _ = _ := by rw [← Finset.mul_sum]

end General

/-- `e^{-2^α c' m^α} ≤ e^{c'} e^{-c' l^α}` for `m = l / 2`, rounded down. -/
theorem exp_neg_half_rpow_le {c' α : ℝ} (hc' : 0 ≤ c') (hα : 0 < α) (hα1 : α ≤ 1) (l : ℕ) :
    Real.exp (-(2 ^ α * c' * ((l / 2 : ℕ) : ℝ) ^ α)) ≤
      Real.exp c' * Real.exp (-(c' * (l : ℝ) ^ α)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (l : ℝ) ≤ 2 * ((l / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : l ≤ 2 * (l / 2) + 1)
  have h2 : (l : ℝ) ^ α ≤ 2 ^ α * ((l / 2 : ℕ) : ℝ) ^ α + 1 := by
    calc (l : ℝ) ^ α ≤ (2 * ((l / 2 : ℕ) : ℝ) + 1) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg l) h1 hα.le
      _ ≤ (2 * ((l / 2 : ℕ) : ℝ)) ^ α + 1 ^ α :=
          Real.rpow_add_le_add_rpow (by positivity) zero_le_one hα.le hα1
      _ = _ := by rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg _), Real.one_rpow]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc']

universe uV uX uk

/-- **Cutting an evolution along a region.** Let `Φ(t)` have a stretched-exponential decay bound
`b ≤ b₁` with rate `c` on a finite graph whose spheres grow polynomially, let `D₁ ∪ D₂` contain an
endpoint of every edge between `I` and its complement, and let the neighbourhoods of radius `l` of
`D₁` and `D₂` lie in disjoint regions `Z₁` and `Z₂`. The propagator `U` differs from
`U_I U_{Iᶜ} K₁ K₂` by at most `b (|D₁| + |D₂|) C e^{-c' l^α}` for every rate `c'` with `2^α c' < c`.
The generator of `K_j` comes from the crossing terms supported within distance `l / 2` of `D_j`. The
constant `C` depends on the growth of the spheres, on `b₁` and on the rates, and not on the
system. -/
theorem exists_norm_propagator_sub_cut_le (Kg : ℝ) (kg : ℕ) (b₁ : ℝ) {c c' α : ℝ} (hc' : 0 ≤ c')
    (hc : 2 ^ α * c' < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : ℝ → Interaction X T) (β : κ → ℝ) (b : ℝ), 0 ≤ b → b ≤ b₁ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) →
      HasDecayBound G T β (stretchedDecayFunction c α (kg + 2)) b →
      ∀ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t) →
      ∀ (I D₁ D₂ Z₁ Z₂ : Finset V) (l : ℕ),
      (∀ u ∈ I, ∀ v ∉ I, G.Adj u v → u ∈ D₁ ∪ D₂ ∨ v ∈ D₁ ∪ D₂) →
      graphNeighborhood G D₁ l ⊆ Z₁ → graphNeighborhood G D₂ l ⊆ Z₂ → Disjoint Z₁ Z₂ →
      ∀ UI UC K₁ K₂ : ℝ → Matrix (Config X) (Config X) ℂ,
      IsCutPropagator Φ I (nearCrossingTerms G T I D₁ (l / 2)) (nearCrossingTerms G T I D₂ (l / 2))
        Z₁ Z₂ UI UC K₁ K₂ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖U t - UI t * UC t * (K₁ t * K₂ t)‖ ≤
          b * (D₁.card + D₂.card) * (C * Real.exp (-(c' * (l : ℝ) ^ α))) := by
  have hr0 : 0 ≤ 2 ^ α * c' := by positivity
  have hc0 : 0 ≤ c := hr0.trans hc.le
  obtain ⟨N₀, C₀, -, hC₀, hF⟩ := exists_isDecayFunction_stretchedDecayFunction.{uV} Kg kg
  obtain ⟨M, hM, hS⟩ := exists_sum_sum_stretchedDecayFunction_le.{uV} Kg kg hr0 hc hα hα1
  obtain ⟨M', hM', hpow⟩ := Real.exists_pow_mul_exp_neg_rpow_le_exp hc hα hα1 (kg + 1)
  -- the constant of the localization error
  set L : ℝ := 2 * (2 * Real.exp (2 * b₁ * C₀)) * (|b₁| * (|Kg| * (2 * |Kg| * M'))) with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨(M + L) * Real.exp c', by positivity, ?_⟩
  intro V _ _ X _ _ κ _ T G hG Φ β b hb0 hb₁ hHerm hcont hβ hb U hU0 hU I D₁ D₂ Z₁ Z₂ l hD hZ₁ hZ₂
    hZ UI UC K₁ K₂ hK t ht
  classical
  set m := l / 2 with hm
  have hml : m + m ≤ l := by omega
  set P₁ := nearCrossingTerms G T I D₁ m with hP₁
  set P₂ := nearCrossingTerms G T I D₂ m with hP₂
  set F := stretchedDecayFunction c α (kg + 2) with hFdef
  have hβ0 (k : κ) : 0 ≤ β k := (norm_nonneg _).trans (hβ t ht k)
  have hdisj : Disjoint (graphNeighborhood G D₁ l) (graphNeighborhood G D₂ l) :=
    hZ.mono hZ₁ hZ₂
  have hmem₁ (k : κ) : k ∈ P₁ ↔ k ∈ crossingTerms T I ∧ T k ⊆ graphNeighborhood G D₁ m :=
    Finset.mem_filter
  have hmem₂ (k : κ) : k ∈ P₂ ↔ k ∈ crossingTerms T I ∧ T k ⊆ graphNeighborhood G D₂ m :=
    Finset.mem_filter
  have hPdisj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun k h₁ h₂ ↦ by
    obtain ⟨hk, h₁⟩ := (hmem₁ k).mp h₁
    obtain ⟨⟨v, hv, -⟩, -⟩ := mem_crossingTerms.mp hk
    exact Finset.disjoint_left.mp hdisj (graphNeighborhood_mono G D₁ (by omega) (h₁ hv))
      (graphNeighborhood_mono G D₂ (by omega) (((hmem₂ k).mp h₂).2 hv))
  set R := crossingTerms T I \ (P₁ ∪ P₂) with hR
  have hPsub : P₁ ∪ P₂ ⊆ crossingTerms T I := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsplit (Ψ : Interaction X T) : Ψ.partialHamiltonian (crossingTerms T I) =
      Ψ.partialHamiltonian P₁ + Ψ.partialHamiltonian P₂ + Ψ.partialHamiltonian R := by
    unfold Interaction.partialHamiltonian
    rw [← Finset.sum_union hPdisj, add_comm, Finset.sum_sdiff hPsub]
  -- the crossing terms near neither part of the boundary
  have hRest : ∑ k ∈ R, β k ≤
      b * ((D₁.card + D₂.card) * (M * Real.exp (-(2 ^ α * c' * (m : ℝ) ^ α)))) := by
    refine (hb.sum_le_of_boundary (D := D₁ ∪ D₂) hβ0 hb0 (m := m) (fun z ↦ hS G hG z m)
      fun k hk h0 ↦ ?_).trans ?_
    · obtain ⟨hk, hkP⟩ := Finset.mem_sdiff.mp hk
      rw [Finset.mem_union, not_or, hmem₁, hmem₂] at hkP
      obtain ⟨hk₁, hk₂⟩ := mem_crossingTerms_iff_not.mp hk
      exact exists_boundary_pair_of_not_subset hD hml hdisj
        (fun x hx y hy ↦ hb.edist_ne_top hβ0 (stretchedDecayFunction_top ..) h0 hx hy) hk₁ hk₂
        (fun h ↦ hkP.1 ⟨hk, h⟩) fun h ↦ hkP.2 ⟨hk, h⟩
    · gcongr
      exact_mod_cast Finset.card_union_le D₁ D₂
  -- the propagator of the terms that do not cross
  set Φ₀ : ℝ → Interaction X T := fun s ↦ (Φ s).restrict (· ∉ crossingTerms T I) with hΦ₀
  have hU₀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt (fun s ↦ UI s * UC s)
      (Complex.I • ((Φ₀ s).hamiltonian * (UI s * UC s))) (Set.Icc 0 1) s :=
    hK.hasDerivWithinAt_mul_restrict hcont hs
  -- the localization of the terms near one part of the boundary
  have hloc (D Z : Finset V) (hDZ : graphNeighborhood G D l ⊆ Z) (s : ℝ)
      (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖(UI s * UC s)ᴴ * (Φ s).partialHamiltonian (nearCrossingTerms G T I D m) * (UI s * UC s) -
        regionExpectation Z ((UI s * UC s)ᴴ *
          (Φ s).partialHamiltonian (nearCrossingTerms G T I D m) * (UI s * UC s))‖ ≤
        b * (D.card * (L * Real.exp (-(2 ^ α * c' * (m : ℝ) ^ α)))) := by
    refine (norm_partialHamiltonian_sub_regionExpectation_le G (hF G hG c α hc0 hα hα1) hC₀ Φ₀ β
      hb0 (fun r hr k ↦ Interaction.isHermitian_restrict_term (hHerm r hr k))
      (fun k ↦ ?_) (fun r hr k ↦ (Interaction.norm_restrict_term_le _ _ k).trans (hβ r hr k)) hb
      (fun s ↦ UI s * UC s) (by simp [hK.inside_zero, hK.outside_zero]) hU₀
      (N := graphNeighborhood G D m) (fun k hk ↦ (Finset.mem_filter.mp hk).2)
      ((graphNeighborhood_mono G D (by omega)).trans hDZ) (Φ s) (hβ s hs) hs).trans ?_
    · by_cases hk : k ∈ crossingTerms T I
      · simpa [hΦ₀, hk] using continuousOn_const
      · simpa [hΦ₀, hk] using hcont k
    have hF0 : F 0 ≤ 1 := by
      simpa using stretchedDecayFunction_le_inv_pow (α := α) (k := kg + 2) hc0 0
    have hFnn (d : ℕ∞) : 0 ≤ F d := stretchedDecayFunction_nonneg _ _ _ d
    have hsum : ∑ x ∈ graphNeighborhood G D m, ∑ y ∈ Zᶜ, F (G.edist x y) ≤
        D.card * (|Kg| * ((m : ℝ) + 1) ^ (kg + 1)) *
          (2 * |Kg| * Real.exp (-(c * (m : ℝ) ^ α))) := by
      refine (Finset.sum_le_card_nsmul _ _ (2 * |Kg| * Real.exp (-(c * (m : ℝ) ^ α)))
        fun x hx ↦ sum_stretchedDecayFunction_le_exp hc0 hα.le hG x fun y hy ↦ ?_).trans ?_
      · by_contra hlt
        refine Finset.mem_compl.mp hy (hDZ (graphNeighborhood_mono G D hml ?_))
        exact graphBall_subset_graphNeighborhood_add hx m (mem_graphBall.mpr (not_le.mp hlt).le)
      · rw [nsmul_eq_mul]
        gcongr
        calc ((graphNeighborhood G D m).card : ℝ) ≤ ∑ x ∈ D, ((graphBall G x m).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ D.card • (|Kg| * ((m : ℝ) + 1) ^ (kg + 1)) := Finset.sum_le_card_nsmul _ _ _
              fun x _ ↦ card_graphBall_le_of_card_sphere_le hG x m
          _ = _ := nsmul_eq_mul _ _
    calc _ ≤ 2 * (2 * b * Real.exp (2 * b₁ * C₀)) * (|b₁| * 1 *
          (D.card * (|Kg| * ((m : ℝ) + 1) ^ (kg + 1)) *
            (2 * |Kg| * Real.exp (-(c * (m : ℝ) ^ α))))) := by
          gcongr
          · exact mul_nonneg (mul_nonneg hb0 (hFnn 0))
              (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hFnn _)
          · exact exp_sub_one_div_le hb0 hb₁ hC₀ hs
          · exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hFnn _
          · exact hFnn 0
          · exact hb₁.trans (le_abs_self b₁)
      _ = 2 * (2 * b * Real.exp (2 * b₁ * C₀)) * (|b₁| * (D.card * (|Kg| * (2 * |Kg| *
          (((m : ℝ) + 1) ^ (kg + 1) * Real.exp (-(c * (m : ℝ) ^ α))))))) := by ring
      _ ≤ 2 * (2 * b * Real.exp (2 * b₁ * C₀)) * (|b₁| * (D.card * (|Kg| * (2 * |Kg| *
          (M' * Real.exp (-(2 ^ α * c' * (m : ℝ) ^ α))))))) := by
          have := hpow m
          gcongr ?_ * (_ * (_ * (_ * (_ * ?_))))
      _ = _ := by rw [hL]; ring
  set e := Real.exp (-(2 ^ α * c' * (m : ℝ) ^ α)) with he
  have hmain := hK.norm_sub_le hZ hHerm hcont hU0 hU
    (ε := b * (D₁.card + D₂.card) * ((M + L) * e)) (fun s hs ↦ ?_) ht
  · have he' : e ≤ Real.exp c' * Real.exp (-(c' * (l : ℝ) ^ α)) :=
      exp_neg_half_rpow_le hc' hα hα1 l
    calc _ ≤ b * (D₁.card + D₂.card) * ((M + L) * e) * t := hmain
      _ ≤ b * (D₁.card + D₂.card) * ((M + L) * e) :=
          mul_le_of_le_one_right (by positivity) ht.2
      _ ≤ b * (D₁.card + D₂.card) * ((M + L) *
          (Real.exp c' * Real.exp (-(c' * (l : ℝ) ^ α)))) := by gcongr
      _ = _ := by ring
  · have hu := hK.mem_unitaryGroup hHerm hs
    have hUu : UI s * UC s ∈ unitaryGroup (Config X) ℂ := mul_mem hu.1 hu.2.1
    have hR' : ‖(UI s * UC s)ᴴ * (Φ s).partialHamiltonian R * (UI s * UC s)‖ ≤ ∑ k ∈ R, β k := by
      rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq hUu hUu]
      exact norm_sum_le_of_le _ fun k _ ↦ hβ s hs k
    rw [hsplit, mul_add, mul_add, add_mul, add_mul]
    calc _ = ‖((UI s * UC s)ᴴ * (Φ s).partialHamiltonian P₁ * (UI s * UC s) -
            regionExpectation Z₁ ((UI s * UC s)ᴴ * (Φ s).partialHamiltonian P₁ * (UI s * UC s))) +
          ((UI s * UC s)ᴴ * (Φ s).partialHamiltonian P₂ * (UI s * UC s) -
            regionExpectation Z₂ ((UI s * UC s)ᴴ * (Φ s).partialHamiltonian P₂ * (UI s * UC s))) +
          (UI s * UC s)ᴴ * (Φ s).partialHamiltonian R * (UI s * UC s)‖ := by
          congr 1
          abel
      _ ≤ b * (D₁.card * (L * e)) + b * (D₂.card * (L * e)) +
          b * ((D₁.card + D₂.card) * (M * e)) :=
          norm_add₃_le.trans (add_le_add (add_le_add (hloc D₁ Z₁ hZ₁ s hs) (hloc D₂ Z₂ hZ₂ s hs))
            (hR'.trans hRest))
      _ = _ := by ring

/-- **Factorization of an evolution across a cut.** In the setting of
`ManyBody.exists_norm_propagator_sub_cut_le` there are unitaries `U_I`, `U_{Iᶜ}`, `K₁`, `K₂` with
supports `I`, `Iᶜ`, `Z₁`, `Z₂`, solving the equations of `ManyBody.IsCutPropagator`, such that
`U` differs from `U_I U_{Iᶜ} K₁ K₂` by at most `b (|D₁| + |D₂|) C e^{-c' l^α}`. The four factors
commute with every product of on-site unitaries that commutes with all terms. -/
theorem exists_cut_factorization (Kg : ℝ) (kg : ℕ) (b₁ : ℝ) {c c' α : ℝ} (hc' : 0 ≤ c')
    (hc : 2 ^ α * c' < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : ℝ → Interaction X T) (β : κ → ℝ) (b : ℝ), 0 ≤ b → b ≤ b₁ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) →
      HasDecayBound G T β (stretchedDecayFunction c α (kg + 2)) b →
      ∀ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t) →
      ∀ (I D₁ D₂ Z₁ Z₂ : Finset V) (l : ℕ),
      (∀ u ∈ I, ∀ v ∉ I, G.Adj u v → u ∈ D₁ ∪ D₂ ∨ v ∈ D₁ ∪ D₂) →
      graphNeighborhood G D₁ l ⊆ Z₁ → graphNeighborhood G D₂ l ⊆ Z₂ → Disjoint Z₁ Z₂ →
      ∃ UI UC K₁ K₂ : ℝ → Matrix (Config X) (Config X) ℂ,
        IsCutPropagator Φ I (nearCrossingTerms G T I D₁ (l / 2))
          (nearCrossingTerms G T I D₂ (l / 2)) Z₁ Z₂ UI UC K₁ K₂ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          (UI t ∈ unitaryGroup (Config X) ℂ ∧ UC t ∈ unitaryGroup (Config X) ℂ ∧
            K₁ t ∈ unitaryGroup (Config X) ℂ ∧ K₂ t ∈ unitaryGroup (Config X) ℂ) ∧
          (UI t ∈ supportedOperators X I ∧ UC t ∈ supportedOperators X Iᶜ ∧
            K₁ t ∈ supportedOperators X Z₁ ∧ K₂ t ∈ supportedOperators X Z₂) ∧
          ‖U t - UI t * UC t * (K₁ t * K₂ t)‖ ≤
            b * (D₁.card + D₂.card) * (C * Real.exp (-(c' * (l : ℝ) ^ α)))) ∧
        ∀ w : (v : _) → Matrix (X v) (X v) ℂ, (∀ v, w v ∈ unitaryGroup (X v) ℂ) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, Commute (piKronecker w) ((Φ t).term k)) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, Commute (piKronecker w) (UI t) ∧
            Commute (piKronecker w) (UC t) ∧ Commute (piKronecker w) (K₁ t) ∧
            Commute (piKronecker w) (K₂ t) := by
  obtain ⟨C, hC, h⟩ := exists_norm_propagator_sub_cut_le.{uV, uX, uk} Kg kg b₁ hc' hc hα hα1
  refine ⟨C, hC, ?_⟩
  intro V _ _ X _ _ κ _ T G hG Φ β b hb0 hb₁ hHerm hcont hβ hb U hU0 hU I D₁ D₂ Z₁ Z₂ l hD hZ₁
    hZ₂ hZ
  obtain ⟨UI, UC, K₁, K₂, hK⟩ := exists_isCutPropagator hHerm hcont I
    (nearCrossingTerms G T I D₁ (l / 2)) (nearCrossingTerms G T I D₂ (l / 2)) Z₁ Z₂
  exact ⟨UI, UC, K₁, K₂, hK, fun t ht ↦ ⟨hK.mem_unitaryGroup hHerm ht,
    hK.mem_supportedOperators hcont ht, h G hG Φ β b hb0 hb₁ hHerm hcont hβ hb U hU0 hU I D₁ D₂ Z₁
      Z₂ l hD hZ₁ hZ₂ hZ UI UC K₁ K₂ hK t ht⟩,
    fun w hw hΦ t ht ↦ hK.commute_piKronecker hcont hw hΦ ht⟩

/-- **Conjugation by the uncut factor is quasi-local.** The product `U₀ = U_I U_{Iᶜ}` of the
propagators of the terms on the two sides of a cut is the propagator of an interaction with the same
decay. Hence `A ↦ U₀ A U₀ᴴ` maps an operator on `S` to an operator approximated on the
neighbourhoods of `S`, with an error independent of the cut. -/
theorem exists_norm_cut_conj_sub_regionExpectation_le (Kg : ℝ) (kg : ℕ) (b₁ : ℝ) {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : ℝ → Interaction X T) (β : κ → ℝ) (b : ℝ), 0 ≤ b → b ≤ b₁ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) →
      HasDecayBound G T β (stretchedDecayFunction c α (kg + 2)) b →
      ∀ (I : Finset V) (P₁ P₂ : Finset κ) (Z₁ Z₂ : Finset V)
        (UI UC K₁ K₂ : ℝ → Matrix (Config X) (Config X) ℂ),
      IsCutPropagator Φ I P₁ P₂ Z₁ Z₂ UI UC K₁ K₂ →
      ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ (l : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖UI t * UC t * A * (UI t * UC t)ᴴ -
            regionExpectation (graphNeighborhood G S l) (UI t * UC t * A * (UI t * UC t)ᴴ)‖ ≤
          b * ‖A‖ * S.card * (C * Real.exp (-(c * (l : ℝ) ^ α))) := by
  obtain ⟨C, hC, h⟩ := exists_norm_inverse_propagator_sub_regionExpectation_le.{uV, uX, uk} Kg kg
    b₁ hc hα hα1
  refine ⟨C, hC, ?_⟩
  intro V _ _ X _ _ κ _ T G hG Φ β b hb0 hb₁ hHerm hcont hβ hb I P₁ P₂ Z₁ Z₂ UI UC K₁ K₂ hK S A hA
    l t ht
  classical
  refine h G hG (fun s ↦ (Φ s).restrict (· ∉ crossingTerms T I)) β b hb0 hb₁
    (fun r hr k ↦ Interaction.isHermitian_restrict_term (hHerm r hr k)) (fun k ↦ ?_)
    (fun r hr k ↦ (Interaction.norm_restrict_term_le _ _ k).trans (hβ r hr k)) hb
    (fun s ↦ UI s * UC s) (by simp [hK.inside_zero, hK.outside_zero])
    (fun s hs ↦ hK.hasDerivWithinAt_mul_restrict hcont hs) S A hA l t ht
  by_cases hk : k ∈ crossingTerms T I
  · simpa [hk] using continuousOn_const
  · simpa [hk] using hcont k

end ManyBody
