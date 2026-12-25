/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import QICLean.ManyBody.Sites.CutMatrix
public import QICLean.ManyBody.Sites.RegionState
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Entropy.Conditional.ControlledContinuity
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Entropy.RegionEntropyInequalities
import QICLean.ManyBody.Hamiltonian.Stability.Indistinguishability
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection

/-!
# Local topological order implies an area law

Let the ground states of a ball `B` have nearly the same reduced state on a smaller ball `A`. One of
these ground states has no entanglement between `B` and the rest of the system, so its entropy on
`A` is at most the logarithm of the dimension of `B \ A`. Continuity of the entropy carries this
bound over to every ground state. No spectral gap is used.

## Main results

* `ManyBody.exists_cutRank_le_one_of_mem_supportedOperators` — the range of an operator supported on
  `B` that fixes a nonzero vector contains a fixed vector that is a product across `B`.
* `ManyBody.regionEntropy_le_of_compression` — the bound for two regions `A ⊆ B`.
* `ManyBody.Interaction.HasLocalTQO.regionEntropy_le` — the area law for balls.
* `ManyBody.Interaction.HasLocalTQO.regionEntropy_le_log` — the area law up to a logarithm for
  exponential local topological order.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Corollary `cor:area_law`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- An operator supported on `B` that fixes a nonzero vector fixes a unit vector without
entanglement between `B` and the other sites: the part of the given vector at one configuration of
the other sites. -/
theorem exists_cutRank_le_one_of_mem_supportedOperators {B : Finset V}
    {P : Matrix (Config X) (Config X) ℂ} (hP : P ∈ supportedOperators X B)
    {ψ : EuclideanSpace ℂ (Config X)} (hψ : ψ ≠ 0) (hPψ : toEuclideanLin P ψ = ψ) :
    ∃ φ : EuclideanSpace ℂ (Config X), ‖φ‖ = 1 ∧ toEuclideanLin P φ = φ ∧ cutRank B φ ≤ 1 := by
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, ψ σ₀ ≠ 0 := by
    by_contra! h
    exact hψ (PiLp.ext h)
  let f : Config X → ℂ := fun σ ↦ if ∀ v ∉ B, σ v = σ₀ v then 1 else 0
  have hf : diagonal f ∈ supportedOperators X Bᶜ := diagonal_mem_supportedOperators fun σ τ h ↦ by
    have : (∀ v ∉ B, σ v = σ₀ v) ↔ ∀ v ∉ B, τ v = σ₀ v :=
      forall₂_congr fun v hv ↦ by rw [h v (Finset.mem_compl.mpr hv)]
    simp only [f, this]
  set η := toEuclideanLin (diagonal f) ψ with hη
  have hηa (σ : Config X) : η σ = f σ * ψ σ := by
    simp [hη, toLpLin_apply, mulVec_diagonal]
  have hPη : toEuclideanLin P η = η := by
    have hc : P * diagonal f = diagonal f * P :=
      (commute_of_mem_supportedOperators_of_disjoint hP hf disjoint_compl_right).eq
    rw [hη, ← toEuclideanLin_mul_apply, hc, toEuclideanLin_mul_apply, hPψ]
  have hη0 : η ≠ 0 := fun h ↦ hσ₀ (by simpa [f, h] using (hηa σ₀).symm)
  have hrank : cutRank B η ≤ 1 := by
    have : cutMatrix B η = vecMulVec (fun σ ↦ cutMatrix B ψ σ (cutEquiv X B σ₀).2)
        (Pi.single (cutEquiv X B σ₀).2 1) := by
      ext σ τ
      rw [cutMatrix_apply, hηa, vecMulVec_apply]
      by_cases hτ : τ = (cutEquiv X B σ₀).2
      · subst hτ
        have : f ((cutEquiv X B).symm (σ, (cutEquiv X B σ₀).2)) = 1 := by
          refine ite_eq_left fun v hv ↦ ?_
          have h1 := congrArg Prod.snd ((cutEquiv X B).apply_symm_apply (σ, (cutEquiv X B σ₀).2))
          exact congrFun h1 ⟨v, hv⟩
        rw [this, one_mul, Pi.single_eq_same, mul_one, cutMatrix_apply]
      · have : f ((cutEquiv X B).symm (σ, τ)) = 0 := by
          refine ite_eq_right fun h ↦ hτ ?_
          have h1 := congrArg Prod.snd ((cutEquiv X B).apply_symm_apply (σ, τ))
          exact h1.symm.trans (funext fun v ↦ h v.val v.property)
        rw [this, zero_mul, Pi.single_eq_of_ne hτ, mul_zero]
    rw [cutRank, this]
    exact rank_vecMulVec_le _ _
  refine ⟨(‖η‖⁻¹ : ℂ) • η, by simp [norm_smul, norm_ne_zero_iff.mpr hη0], by rw [map_smul, hPη], ?_⟩
  rw [cutRank, WithLp.ofLp_smul, cutMatrix_smul, ← Matrix.one_mul (cutMatrix B _), ← smul_mul]
  exact (rank_mul_le_right _ _).trans hrank

/-- **The entropy of a region from local indistinguishability.** Let `A ⊆ B` and let `P` be an
orthogonal projection supported on `B` such that every operator `O` on `A` has a compression
`P O P` within `‖O‖ δ` of a multiple of `P`. A unit vector in the range of `P` has entropy at most
`log dim(B \ A) + 2 δ log dim A + 2 log 2` on `A`. Michalakis and Zwolak, arXiv:1109.1588, proof of
Corollary `cor:area_law`. -/
theorem regionEntropy_le_of_compression {A B : Finset V} (hAB : A ⊆ B)
    {P : Matrix (Config X) (Config X) ℂ} (hP : IsStarProjection P)
    (hPB : P ∈ supportedOperators X B) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ O ∈ supportedOperators X A, ∃ c : ℂ, ‖P * O * P - c • P‖ ≤ ‖O‖ * δ)
    {ψ : EuclideanSpace ℂ (Config X)} (hψ : ‖ψ‖ = 1) (hPψ : toEuclideanLin P ψ = ψ) :
    regionEntropy ψ A ≤ Real.log (Fintype.card (RegionConfig X (B \ A))) +
      2 * δ * Real.log (Fintype.card (RegionConfig X A)) + 2 * Real.log 2 := by
  obtain ⟨φ, hφ, hPφ, hrank⟩ := exists_cutRank_le_one_of_mem_supportedOperators hPB
    (norm_ne_zero_iff.mp (by rw [hψ]; exact one_ne_zero)) hPψ
  have hB : regionEntropy φ B = 0 :=
    vonNeumannEntropy_eq_zero_of_rank_le_one (regionState_posSemidef B φ)
      (trace_regionState_eq_one hφ) (by rwa [rank_regionState_eq_cutRank])
  have hφA := regionEntropy_le_union_add X hφ (Finset.disjoint_sdiff (s := A) (t := B))
  rw [Finset.union_sdiff_of_subset hAB, hB, zero_add] at hφA
  have hcont := (abs_le.mp (Entropy.abs_vonNeumannEntropy_sub_le (regionState_posSemidef A ψ)
    (regionState_posSemidef A φ) (trace_regionState_eq_one hψ) (trace_regionState_eq_one hφ))).2
  set t := traceDistance (regionState ψ A) (regionState φ A) with ht
  have ht0 : 0 ≤ t := traceDistance_nonneg _ _
  have ht1 : t ≤ 1 := traceDistance_le_one (regionState_posSemidef A ψ)
    (regionState_posSemidef A φ) (trace_regionState_eq_one hψ) (trace_regionState_eq_one hφ)
  have htδ : t ≤ δ := by
    have := traceNorm_regionState_sub_le_of_compression hP hδ h hψ hφ hPψ hPφ
    rw [ht, traceDistance]; linarith
  have hlog : 0 ≤ Real.log (Fintype.card (RegionConfig X A)) := Real.log_natCast_nonneg _
  have h1 : 2 * t * Real.log (Fintype.card (RegionConfig X A)) ≤
      2 * δ * Real.log (Fintype.card (RegionConfig X A)) := by gcongr
  have h2 : (1 + t) * Real.binEntropy (t / (1 + t)) ≤ 2 * Real.log 2 :=
    mul_le_mul (by linarith) Real.binEntropy_le_log_two
      (Real.binEntropy_nonneg (by positivity) (div_le_one_of_le₀ (by linarith) (by linarith)))
      (by norm_num)
  have h3 := regionEntropy_le_log_card X hφ (B \ A)
  change regionEntropy ψ A - regionEntropy φ A ≤ _ at hcont
  linarith

omit [Fintype V] [∀ v, DecidableEq (X v)] in
/-- The dimension of a region whose sites have dimension at most `D`. -/
private theorem log_card_regionConfig_le [Nonempty (Config X)] {D : ℕ}
    (hD : ∀ v, Fintype.card (X v) ≤ D) (S : Finset V) :
    Real.log (Fintype.card (RegionConfig X S)) ≤ S.card * Real.log D := by
  have (v : V) : Nonempty (X v) := ⟨(Classical.arbitrary (Config X)) v⟩
  rw [← Real.log_pow, card_regionConfig]
  refine Real.log_le_log (by exact_mod_cast Finset.prod_pos fun v _ ↦ Fintype.card_pos) ?_
  exact_mod_cast Finset.prod_le_pow_card _ _ _ fun v _ ↦ hD v

namespace Interaction

variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T} {G : SimpleGraph V}
  {Δ : ℕ → ℝ} {M : ℕ}

/-- **Local topological order implies an area law.** On a graph whose spheres of radius `d` have at
most `Kg (d + 1) ^ kg` sites, with at most `D` states at every site, let `Δ l ≤ l / (r + 1)`. A
state annihilated by the terms in the ball of radius `r + l`, in particular a common ground state of
all terms, has entropy at most `(2 ^ kg + 4) Kg l (r + 1) ^ kg log D` on the ball of radius `r`.
Michalakis and Zwolak, arXiv:1109.1588, Corollary `cor:area_law`, where `kg = d - 1` and `l` is the
smallest number with `Δ l ≤ l / (r + 1)`. -/
theorem HasLocalTQO.regionEntropy_le (h : Φ.HasLocalTQO G Δ M) (hΔ : ∀ l, 0 ≤ Δ l) {Kg : ℝ}
    {kg : ℕ} (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) {D : ℕ} (hD : ∀ v, Fintype.card (X v) ≤ D) (u : V) {r l : ℕ}
    (hr : r ≤ M) (hl : 1 ≤ l) (hlM : l ≤ M) (hlr : Δ l ≤ l / (r + 1))
    {ψ : EuclideanSpace ℂ (Config X)} (hψ : ‖ψ‖ = 1)
    (hPψ : toEuclideanLin (Φ.regionGroundProjection (graphBall G u (r + l))) ψ = ψ) :
    regionEntropy ψ (graphBall G u r) ≤
      (2 ^ kg + 4) * Kg * l * ((r : ℝ) + 1) ^ kg * Real.log D := by
  have : Nonempty (Config X) := nonempty_config_of_norm_eq_one hψ
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hr1 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ kg := one_le_pow₀ (by linarith [r.cast_nonneg (α := ℝ)])
  have hKg : 1 ≤ Kg := by
    have h1 := hG u 0
    have h2 : 1 ≤ (Finset.univ.filter fun y ↦ G.edist u y = (0 : ℕ)).card :=
      Finset.card_pos.mpr ⟨u, by simp⟩
    have h3 : (1 : ℝ) ≤ (Finset.univ.filter fun y ↦ G.edist u y = (0 : ℕ)).card := by
      exact_mod_cast h2
    simpa using h3.trans h1
  have hD0 : 0 ≤ Real.log D := Real.log_natCast_nonneg _
  have hA : ((graphBall G u r).card : ℝ) ≤ Kg * ((r : ℝ) + 1) ^ (kg + 1) := by
    simpa [abs_of_pos (zero_lt_one.trans_le hKg)] using card_graphBall_le_of_card_sphere_le hG u r
  have hSA : regionEntropy ψ (graphBall G u r) ≤ (graphBall G u r).card * Real.log D :=
    (regionEntropy_le_log_card X hψ _).trans (log_card_regionConfig_le hD _)
  -- A long distance `l` makes the bound weaker than the bound by the volume.
  rcases le_or_gt l (r + 1) with hlr1 | hlr1
  swap
  · have h1 : ((r : ℝ) + 1) ≤ l := by exact_mod_cast hlr1.le
    refine hSA.trans (mul_le_mul_of_nonneg_right (hA.trans ?_) hD0)
    calc Kg * ((r : ℝ) + 1) ^ (kg + 1) = 1 * Kg * (r + 1) * (r + 1) ^ kg := by ring
      _ ≤ (2 ^ kg + 4) * Kg * l * (r + 1) ^ kg := by
        gcongr
        linarith [pow_pos (two_pos (α := ℝ)) kg]
  -- With one state per site there is no entropy.
  rcases le_or_gt D 1 with hD1 | hD1
  · have h0 : Real.log D = 0 := by interval_cases D <;> simp
    rw [h0, mul_zero] at hSA ⊢
    exact hSA
  have hlog2 : Real.log 2 ≤ Real.log D := Real.log_le_log (by norm_num) (by exact_mod_cast hD1)
  have hshell : ((graphBall G u (r + l) \ graphBall G u r).card : ℝ) ≤
      l * (Kg * (2 ^ kg * ((r : ℝ) + 1) ^ kg)) := by
    have hsub : graphBall G u (r + l) \ graphBall G u r ⊆
        (Finset.Ioc r (r + l)).biUnion fun d ↦ Finset.univ.filter fun y ↦ G.edist u y = d := by
      intro y hy
      rw [Finset.mem_sdiff, mem_graphBall, mem_graphBall, not_le] at hy
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy.1)
      rw [← hd] at hy
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨d, Finset.mem_Ioc.mpr ⟨by exact_mod_cast hy.2, by exact_mod_cast hy.1⟩, hd.symm⟩
    calc ((graphBall G u (r + l) \ graphBall G u r).card : ℝ)
        ≤ ∑ d ∈ Finset.Ioc r (r + l), ((Finset.univ.filter fun y ↦ G.edist u y = d).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Finset.Ioc r (r + l), Kg * (2 ^ kg * ((r : ℝ) + 1) ^ kg) := by
          refine Finset.sum_le_sum fun d hd ↦ (hG u d).trans ?_
          have hd2 : (d : ℝ) + 1 ≤ 2 * (r + 1) := by
            have := (Finset.mem_Ioc.mp hd).2
            exact_mod_cast (by omega : d + 1 ≤ 2 * (r + 1))
          rw [← mul_pow]
          gcongr
      _ = _ := by simp
  have key := regionEntropy_le_of_compression (graphBall_mono G u (Nat.le_add_right r l))
    (Φ.isStarProjection_regionGroundProjection _)
    (Φ.regionGroundProjection_mem_supportedOperators _) (hΔ l)
    (fun O hO ↦ ⟨_, h u r l hr hl hlM O hO⟩) hψ hPψ
  have hA' : 2 * Δ l * ((graphBall G u r).card : ℝ) ≤ 2 * (Kg * l * ((r : ℝ) + 1) ^ kg) := by
    have hr0 : (0 : ℝ) < r + 1 := by positivity
    calc 2 * Δ l * ((graphBall G u r).card : ℝ)
        ≤ 2 * (l / (r + 1)) * (Kg * ((r : ℝ) + 1) ^ (kg + 1)) := by
          have := hΔ l
          gcongr
      _ = _ := by field_simp; ring
  have h1 : (1 : ℝ) ≤ Kg * l * ((r : ℝ) + 1) ^ kg :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hKg hl') hr1
  calc regionEntropy ψ (graphBall G u r)
      ≤ (graphBall G u (r + l) \ graphBall G u r).card * Real.log D +
          2 * Δ l * ((graphBall G u r).card * Real.log D) + 2 * Real.log D := by
        have := hΔ l
        refine key.trans ?_
        gcongr
        · exact log_card_regionConfig_le hD _
        · exact log_card_regionConfig_le hD _
    _ = ((graphBall G u (r + l) \ graphBall G u r).card +
          2 * Δ l * (graphBall G u r).card + 2) * Real.log D := by ring
    _ ≤ (2 ^ kg + 4) * Kg * l * ((r : ℝ) + 1) ^ kg * Real.log D := by
        refine mul_le_mul_of_nonneg_right ?_ hD0
        linarith

/-- **Local topological order implies an area law for the ground states** of a frustration-free
Hamiltonian. Michalakis and Zwolak, arXiv:1109.1588, Corollary `cor:area_law`. -/
theorem HasLocalTQO.regionEntropy_le_of_mem_zeroSpace (h : Φ.HasLocalTQO G Δ M)
    (hΦ : ∀ i, (Φ.term i).PosSemidef) (hΔ : ∀ l, 0 ≤ Δ l) {Kg : ℝ}
    {kg : ℕ} (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) {D : ℕ} (hD : ∀ v, Fintype.card (X v) ≤ D) (u : V) {r l : ℕ}
    (hr : r ≤ M) (hl : 1 ≤ l) (hlM : l ≤ M) (hlr : Δ l ≤ l / (r + 1))
    {ψ : EuclideanSpace ℂ (Config X)} (hψ : ‖ψ‖ = 1) (hψ0 : ψ ∈ Φ.zeroSpace) :
    regionEntropy ψ (graphBall G u r) ≤
      (2 ^ kg + 4) * Kg * l * ((r : ℝ) + 1) ^ kg * Real.log D :=
  h.regionEntropy_le hΔ hG hD u hr hl hlM hlr hψ <| WithLp.ofLp_injective 2 <|
    (regionGroundProjection_mulVec_eq_self_iff hΦ).mpr fun i _ ↦ mem_zeroSpace_iff.mp hψ0 i

/-- **Exponential local topological order gives an area law up to a logarithm.** Let
`Δ l ≤ C e^{-c l}` with `C ≥ 1` and `c > 0`, and let the scale `M` be at least
`(log C + log (r + 1)) / c + 1`. Then every common ground state of the terms has entropy at most
`(2 ^ kg + 4) Kg ((log C + log (r + 1)) / c + 1) (r + 1) ^ kg log D` on a ball of radius `r`.
Michalakis and Zwolak, arXiv:1109.1588, the remark after Corollary `cor:area_law`. -/
theorem HasLocalTQO.regionEntropy_le_log (h : Φ.HasLocalTQO G Δ M)
    (hΦ : ∀ i, (Φ.term i).PosSemidef) (hΔ : ∀ l, 0 ≤ Δ l) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hΔC : ∀ l, Δ l ≤ C * Real.exp (-(c * l))) {Kg : ℝ}
    {kg : ℕ} (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) {D : ℕ} (hD : ∀ v, Fintype.card (X v) ≤ D) (u : V) {r : ℕ}
    (hr : r ≤ M) (hM : (Real.log C + Real.log (r + 1)) / c + 1 ≤ M)
    {ψ : EuclideanSpace ℂ (Config X)} (hψ : ‖ψ‖ = 1) (hψ0 : ψ ∈ Φ.zeroSpace) :
    regionEntropy ψ (graphBall G u r) ≤
      (2 ^ kg + 4) * Kg * ((Real.log C + Real.log (r + 1)) / c + 1) * ((r : ℝ) + 1) ^ kg *
        Real.log D := by
  set y := (Real.log C + Real.log (r + 1)) / c with hy
  have hr1 : (1 : ℝ) ≤ r + 1 := by linarith [r.cast_nonneg (α := ℝ)]
  have hy0 : 0 ≤ y := div_nonneg (add_nonneg (Real.log_nonneg hC) (Real.log_nonneg hr1)) hc.le
  -- the distance `l = ⌊y⌋ + 1` lies between `y` and `y + 1`
  have hl1 : y ≤ (⌊y⌋₊ + 1 : ℕ) := by push_cast; exact (Nat.lt_floor_add_one y).le
  have hl2 : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ y + 1 := by push_cast; linarith [Nat.floor_le hy0]
  have hsmall : Δ (⌊y⌋₊ + 1) ≤ ((⌊y⌋₊ + 1 : ℕ) : ℝ) / (r + 1) := by
    have h1 : Real.log C + Real.log (r + 1) ≤ c * (⌊y⌋₊ + 1 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hl1 hc.le
      rwa [hy, mul_div_cancel₀ _ hc.ne'] at this
    calc Δ (⌊y⌋₊ + 1) ≤ C * Real.exp (-(c * (⌊y⌋₊ + 1 : ℕ))) := hΔC _
      _ ≤ C * Real.exp (-(Real.log C + Real.log (r + 1))) := by gcongr
      _ = 1 / (r + 1) := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by linarith)]
        have : C ≠ 0 := by linarith
        field_simp
      _ ≤ _ := by
        gcongr
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) ⌊y⌋₊]
  refine (h.regionEntropy_le_of_mem_zeroSpace hΦ hΔ hG hD u hr (Nat.le_add_left 1 _)
    (by exact_mod_cast hl2.trans hM) hsmall hψ hψ0).trans ?_
  have hKg : 0 ≤ Kg := by simpa using (Nat.cast_nonneg _).trans (hG u 0)
  have := Real.log_natCast_nonneg D
  gcongr

end Interaction

end ManyBody
