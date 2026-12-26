/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.ManyBody.Dynamics.Multiscale.Step
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.PropagatorDifference
import QICLean.ManyBody.Dynamics.RemovedTerms
import QICLean.ManyBody.Dynamics.RegionShell
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import QICLean.Analysis.Real.PowerExponential
import Mathlib.Analysis.Complex.ExponentialBounds
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Real.StretchedExponential

/-!
# Propagation of interactions with power decay, by induction on the radius

Let the terms of a Hermitian interaction act on balls of radius `r k` about sites `a k`, in a graph
whose balls of radius `d` have at most `K (d + 1)^D` sites, `D = kg + 1`. Let the terms about each
site of radius at least `R` have total norm at most `J (R + 1)^{-p}`. A bound in terms of the
distance of two sites needs that the total norm of the terms containing both is summable, that is
`p > 2 D`. Here `p > D` suffices. The largest radius `R` is reached by an induction: the terms of
radius above `ρ = (R + 1)^γ`, with `D / p < γ < 1`, are treated in the interaction picture of the
others. Their weight `(ρ + 1)^{-p}` is small compared with `(R + 1)^{-D}`. The length of the
resulting bound is proportional to `R + 1`, and its prefactor is a power of `R + 1`.

For a strength `J` that is not small the time is divided. The errors are powers of
`(R + 1)^{1 + ε} / (l + 1)` of any given order, with `ε > 0` arbitrary, and the dependence on `J`
and on the time is polynomial.

For stretched-exponential decay the bounds of
`QICLean.ManyBody.Dynamics.DecayPropagationLocalization` have stretched-exponential errors, which
these do not give. The step at one length uses the comparison with a supersolution from
`QICLean.ManyBody.Dynamics.DecayPropagation`.

## Main results

* `ManyBody.exists_norm_heisenbergEvolution_sub_le_of_radius_le`: the Heisenberg evolution of an
  interaction of bounded radius.
* `ManyBody.exists_norm_propagator_sub_le_of_radius`: the propagator of a time-dependent
  interaction, with the terms of radius above `R` removed.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator Nat

namespace ManyBody

universe uV uX uk

/-! ### All radii, for a small interaction -/

/-- The choice of the smaller radius: a power `(R + 1)^γ` with `D / p < γ < 1`. -/
private theorem exists_scales {D : ℕ} {p : ℝ} (hp : (D : ℝ) < p) (C₁ C₂ : ℝ) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∃ ρ : ℕ, 128 * ((ρ : ℝ) + 1) ≤ R + 1 ∧
      C₁ * ((R : ℝ) + 1) ^ (3 * D) * Real.exp (-(R / (8 * ((ρ : ℝ) + 1)))) ≤ 1 ∧
      C₂ * ((R : ℝ) + 1) ^ D / ((ρ : ℝ) + 1) ^ p ≤ 1 := by
  have hp0 : 0 < p := (Nat.cast_nonneg D).trans_lt hp
  obtain ⟨γ, hγ, hγ1⟩ := exists_between ((div_lt_one hp0).mpr hp)
  rw [div_lt_iff₀ hp0] at hγ
  have hγ0 : 0 < γ := pos_of_mul_pos_left ((Nat.cast_nonneg D).trans_lt hγ) hp0.le
  set δ := 1 - γ with hδ
  have hδ0 : 0 < δ := sub_pos.mpr hγ1
  have h1 := (tendsto_rpow_atTop hδ0).eventually_ge_atTop 256
  have h2 : Filter.Tendsto (fun x : ℝ ↦ |C₁| * ((x ^ δ) ^ (3 * D / δ) *
      Real.exp (-(1 / 32) * x ^ δ))) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * D / δ) (1 / 32)
      (by norm_num)).comp (tendsto_rpow_atTop hδ0)).const_mul |C₁|
  have h3 : Filter.Tendsto (fun x : ℝ ↦ |C₂| * x ^ (-(γ * p - D))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).const_mul |C₂|
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp (h1.and ((h2.eventually_le_const one_pos).and
    ((h3.eventually_le_const one_pos).and (Filter.eventually_ge_atTop 2))))
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge x₀
  refine ⟨R₀, fun R hR ↦ ?_⟩
  have hxR : x₀ ≤ (R : ℝ) + 1 := by
    have : (R₀ : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  obtain ⟨h1, h2, h3, hx2⟩ := hx₀ _ hxR
  set x := (R : ℝ) + 1 with hx
  have hx0 : 0 < x := by positivity
  have hxγ : x ^ γ * x ^ δ = x := by rw [← Real.rpow_add hx0, hδ]; simp
  have hxγ1 : 1 ≤ x ^ γ := Real.one_le_rpow (by linarith) hγ0.le
  have hρ1 : x ^ γ ≤ (⌊x ^ γ⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hρ2 : (⌊x ^ γ⌋₊ : ℝ) + 1 ≤ 2 * x ^ γ := by
    linarith [Nat.floor_le (a := x ^ γ) (by positivity)]
  refine ⟨⌊x ^ γ⌋₊, ?_, ?_, ?_⟩
  · calc _ ≤ x ^ γ * 256 := by linarith
      _ ≤ x ^ γ * x ^ δ := by gcongr
      _ = x := hxγ
  · refine le_trans ?_ h2
    have h4 : (x ^ δ) ^ (3 * D / δ) = x ^ (3 * D) := by
      rw [← Real.rpow_mul hx0.le, mul_div_cancel₀ _ hδ0.ne', ← Real.rpow_natCast]
      push_cast
      rfl
    rw [h4, ← mul_assoc]
    gcongr
    · exact le_abs_self _
    · have h5 : x ^ δ / 32 ≤ R / (8 * ((⌊x ^ γ⌋₊ : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        calc _ ≤ x ^ δ * (8 * (2 * x ^ γ)) := by gcongr
          _ = 16 * (x ^ γ * x ^ δ) := by ring
          _ = 16 * x := by rw [hxγ]
          _ ≤ _ := by linarith
      linarith
  · refine le_trans ?_ h3
    rw [Real.rpow_neg hx0.le, Real.rpow_sub hx0, Real.rpow_mul hx0.le, Real.rpow_natCast, inv_div,
      ← mul_div_assoc]
    gcongr
    exact le_abs_self _

/-- **Locality for a small interaction, at every radius.** Let the terms about each site of radius
at least `R'` have total norm at most `η (R' + 1)^{-p}` with `p > kg + 1` and a small `η`. If all
radii are at most `R`, the propagator is localizing at the length `8 (R + 1)`, with a power of
`R + 1` as prefactor. The constants do not depend on `R`. -/
private theorem exists_isLocalizing_of_small (Kg : ℝ) (kg : ℕ) {p : ℝ} (hp : (kg : ℝ) + 1 < p) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V), (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (a : κ → V) (r : κ → ℕ) (R : ℕ) (Φ : ℝ → Interaction X T) (β : κ → ℝ)
        (U : ℝ → Matrix (Config X) (Config X) ℂ), IsBallPropagator G a r Φ β U →
      (∀ u (R' : ℕ), ∑ k with a k = u ∧ R' ≤ r k, β k ≤ η / ((R' : ℝ) + 1) ^ p) →
      (∀ k, R < r k → β k = 0) → ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLocalizing G (U t) fun l ↦
        K * ((R : ℝ) + 1) ^ (2 * (kg + 1)) * Real.exp (-(l / (8 * ((R : ℝ) + 1)))) := by
  obtain ⟨C, hC, hM⟩ := exists_sum_lengthDecay_le.{uV} Kg kg
  have hC0 : 0 < C := one_pos.trans_le hC
  have hp0 : 0 < p := lt_trans (by positivity) hp
  set C₁ := 24 * |Kg| * C * 8 ^ (kg + 1) * (kg + 1) ! with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set K := 2 * C₁ + 4 * C * 2 ^ (kg + 1) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨R₀, hR₀⟩ := exists_scales (D := kg + 1) (p := p) (by push_cast; linarith) (|Kg| * K)
    (16 * Real.exp 48 * C)
  set M₀ := 2 * Real.exp 4 * C * ((R₀ : ℝ) + 1) ^ (kg + 1) with hM₀
  have hM₀0 : 0 < M₀ := by positivity
  set η := min 1 (1 / M₀) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨η, K, hη0, hK0, ?_⟩
  intro V _ _ X _ _ κ _ T G hG a r R
  have hM := hM G hG
  induction R using Nat.strong_induction_on with
  | _ R ih =>
  intro Φ β U h htail hR t ht
  have hx1 : 1 ≤ (R : ℝ) + 1 := by simp
  have hx0 : 0 < (R : ℝ) + 1 := by positivity
  rcases lt_or_ge R R₀ with hRR | hRR
  · -- small radii: the bound at the length `R + 1`
    have hb (u : V) : ∑ k with a k = u, β k * Real.exp (4 * r k / ((R : ℝ) + 1)) ≤
        Real.exp 4 * η := by
      calc _ ≤ ∑ k with a k = u, β k * Real.exp 4 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rcases lt_or_ge R (r k) with hk | hk
            · simp [hR k hk]
            · have h4 : (r k : ℝ) ≤ R := by exact_mod_cast hk
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (h.nonneg k)
              rw [div_le_iff₀ hx0]
              linarith
        _ ≤ η * Real.exp 4 := by
            rw [← Finset.sum_mul]
            have := htail u 0
            simp only [Nat.zero_le, and_true, Nat.cast_zero, zero_add, Real.one_rpow,
              div_one] at this
            gcongr
        _ = _ := mul_comm _ _
    have hbM : 2 * (Real.exp 4 * η * (C * ((R : ℝ) + 1) ^ (kg + 1))) ≤ 1 := by
      have hRR' : (R : ℝ) ≤ R₀ := by exact_mod_cast hRR.le
      calc _ ≤ 2 * (Real.exp 4 * (1 / M₀) * (C * ((R₀ : ℝ) + 1) ^ (kg + 1))) := by
            gcongr
            exact min_le_right _ _
        _ = 1 / M₀ * M₀ := by rw [hM₀]; ring
        _ = 1 := by field_simp
    intro S A hA l
    refine (norm_propagator_sub_regionExpectation_le_of_length h.subset hx0 (hM _ hx1)
      (hM _ (by linarith)) (by positivity) hbM h.isHermitian h.continuousOn h.norm_le hb h.zero
      h.hasDeriv hA l ht).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ = 4 * C * 2 ^ (kg + 1) * ((R : ℝ) + 1) ^ (kg + 1) *
          Real.exp (-(l / (2 * ((R : ℝ) + 1)))) := by rw [mul_pow]; ring
      _ ≤ _ := by
        have hq : ((R : ℝ) + 1) ^ (kg + 1) ≤ ((R : ℝ) + 1) ^ (2 * (kg + 1)) :=
          pow_le_pow_right₀ hx1 (by omega)
        have hCK : 4 * C * 2 ^ (kg + 1) ≤ K := by linarith
        dsimp only
        gcongr
        norm_num
  · -- the step from `ρ` to `R`
    obtain ⟨ρ, h1, h2, h3⟩ := hR₀ R hRR
    have hρ1 : 1 ≤ (ρ : ℝ) + 1 := by simp
    have hρ0 : 0 < (ρ : ℝ) + 1 := by positivity
    have hρR : ρ < R := by
      have : (ρ : ℝ) < R := by linarith
      exact_mod_cast this
    obtain ⟨W, hW⟩ := h.exists_restrict fun k ↦ r k ≤ ρ
    have hWloc := ih ρ hρR _ _ W hW (fun u R' ↦ (Finset.sum_le_sum fun k _ ↦ by
        split_ifs; exacts [le_rfl, h.nonneg k]).trans (htail u R'))
      (fun k hk ↦ ite_eq_right (not_le.mpr hk))
    have hg (u : V) : ∑ k with a k = u ∧ ρ < r k, β k ≤ 1 / ((ρ : ℝ) + 1) ^ p := by
      refine (htail u (ρ + 1)).trans ?_
      gcongr
      · exact min_le_left _ _
      · simp
    set F₀ := K * ((ρ : ℝ) + 1) ^ (2 * (kg + 1)) with hF₀
    have hF₀0 : 0 ≤ F₀ := by positivity
    have hpow : ((ρ : ℝ) + 1) ^ (2 * (kg + 1)) ≤ ((R : ℝ) + 1) ^ (2 * (kg + 1)) / 128 := by
      have h4 : (ρ : ℝ) + 1 ≤ ((R : ℝ) + 1) / 128 := by linarith
      calc _ ≤ (((R : ℝ) + 1) / 128) ^ (2 * (kg + 1)) := by gcongr
        _ = ((R : ℝ) + 1) ^ (2 * (kg + 1)) / 128 ^ (2 * (kg + 1)) := div_pow _ _ _
        _ ≤ _ := by
          gcongr
          exact le_self_pow₀ (by norm_num) (by omega)
    have h4 := h.isLocalizing_step hW hF₀0 hWloc hR (by positivity) hC0.le hg hG hM h1 (by
        refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans h2
        calc _ ≤ |Kg| * ((R : ℝ) + 1) ^ (kg + 1) * (K * ((R : ℝ) + 1) ^ (2 * (kg + 1))) := by
              rw [hF₀]
              gcongr
          _ = _ := by rw [show 3 * (kg + 1) = (kg + 1) + 2 * (kg + 1) by ring, pow_add]; ring)
      (by
        refine le_trans (le_of_eq ?_) h3
        ring) ht
    intro S A hA l
    refine (h4 S A hA l).trans ?_
    dsimp only
    gcongr
    rw [← hC₁]
    calc _ ≤ 6 * (K * (((R : ℝ) + 1) ^ (2 * (kg + 1)) / 128)) +
          C₁ * ((R : ℝ) + 1) ^ (2 * (kg + 1)) := by rw [hF₀]; gcongr
      _ = (6 / 128 * K + C₁) * ((R : ℝ) + 1) ^ (2 * (kg + 1)) := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ 4 * C * 2 ^ (kg + 1) := by positivity
        linarith

/-! ### All radii and all strengths -/

section Pieces

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The propagator between two times of distance at most `c`, for terms that are smaller by the
factor `c`. -/
private theorem IsBallPropagator.between {κ : Type*} [Fintype κ] {T : κ → Finset V}
    {G : SimpleGraph V} {a : κ → V} {r : κ → ℕ} {Φ : ℝ → Interaction X T} {β : κ → ℝ}
    {U : ℝ → Matrix (Config X) (Config X) ℂ} (h : IsBallPropagator G a r Φ β U) {s t c : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hc : |t - s| ≤ c) :
    IsBallPropagator G a r (fun x ↦ (t - s) • Φ (s + x * (t - s))) (fun k ↦ c * β k)
      (fun x ↦ U (s + x * (t - s)) * (U s)ᴴ) := by
  have hmaps : Set.MapsTo (fun x : ℝ ↦ s + x * (t - s)) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun x hx ↦ by
      have h1 := mul_nonneg hx.1 ht.1
      have h2 := mul_nonneg (sub_nonneg.mpr hx.2) hs.1
      have h3 := mul_le_mul_of_nonneg_left ht.2 hx.1
      have h4 := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hx.2)
      constructor <;> linarith
  refine ⟨h.subset,
    fun x hx k ↦ LocalInteraction.isHermitian_smul_term _ (h.isHermitian _ (hmaps hx) k),
    fun k ↦ ((h.continuousOn k).comp (by fun_prop) hmaps).const_smul (t - s), fun x hx k ↦ ?_, ?_,
    fun x hx ↦ ?_⟩
  · rw [LocalInteraction.norm_smul_term]
    exact mul_le_mul hc (h.norm_le _ (hmaps hx) k) (norm_nonneg _) ((abs_nonneg _).trans hc)
  · simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem (h.mem_unitaryGroup hs)
  · rw [LocalInteraction.hamiltonian_smul]
    exact hasDerivWithinAt_propagator_between _ hmaps h.hasDeriv hx

/-- **Composition of `n` conjugations.** If `Q (j + 1) = Q j P j` and the unitaries `P j` are
localizing with the same function `F`, the conjugation by `Q n` is localizing at the radius `l` with
the function `2 n |Kg| (l + 1)^{kg + 1} F(l / n)`. -/
private theorem isLocalizing_iterate {G : SimpleGraph V} {Kg : ℝ} {kg : ℕ}
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) {n : ℕ} {Q P : ℕ → Matrix (Config X) (Config X) ℂ}
    (hQ0 : Q 0 = 1) (hQ : ∀ j < n, Q (j + 1) = Q j * P j)
    (hPu : ∀ j < n, P j ∈ unitaryGroup (Config X) ℂ) {F : ℕ → ℝ} (hF0 : ∀ l, 0 ≤ F l)
    (hP : ∀ j < n, IsLocalizing G (P j) F) :
    IsLocalizing G (Q n) fun l ↦ 2 * n * |Kg| * ((l : ℝ) + 1) ^ (kg + 1) * F (l / n) := by
  intro S A hA l
  set m := l / n
  have hnm : n * m ≤ l := Nat.mul_div_le l n
  have key (j : ℕ) (hj : j ≤ n) : ∃ A' ∈ supportedOperators X (graphNeighborhood G S (j * m)),
      ‖A'‖ ≤ ‖A‖ ∧ ‖(Q j)ᴴ * A * Q j - A'‖ ≤
        j * (‖A‖ * (S.card * (|Kg| * ((l : ℝ) + 1) ^ (kg + 1))) * F m) := by
    induction j with
    | zero => exact ⟨A, by simpa using hA, le_rfl, by simp [hQ0]⟩
    | succ j ih =>
      obtain ⟨A₁, hA₁, hA₁n, hA₁e⟩ := ih (by omega)
      obtain ⟨A₂, hA₂, hA₂n, hA₂e⟩ := (hP j hj).exists_approx (hPu j hj) (l := m) hA₁ hA₁n hA₁e
        (hF0 m)
      refine ⟨A₂, by rwa [Nat.succ_mul], hA₂n, ?_⟩
      have h1 : (Q (j + 1))ᴴ * A * Q (j + 1) = (P j)ᴴ * ((Q j)ᴴ * A * Q j) * P j := by
        rw [hQ j hj, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [h1]
      refine hA₂e.trans ?_
      have h2 : ((graphNeighborhood G S (j * m)).card : ℝ) ≤
          S.card * (|Kg| * ((l : ℝ) + 1) ^ (kg + 1)) := by
        refine (card_graphNeighborhood_le_of_card_sphere_le hG S (j * m)).trans ?_
        gcongr
        exact (Nat.mul_le_mul_right m (by omega : j ≤ n)).trans hnm
      have h3 := hF0 m
      push_cast
      rw [add_mul, one_mul]
      gcongr
  obtain ⟨A', hA', -, hA'e⟩ := key n le_rfl
  refine (norm_sub_regionExpectation_le_two_mul_norm_sub _ _ _
    (supportedOperators_mono (graphNeighborhood_mono G S hnm) hA')).trans ?_
  calc _ ≤ 2 * _ := mul_le_mul_of_nonneg_left hA'e zero_le_two
    _ = _ := by ring

end Pieces

/-- **Locality between two times.** Let the terms about each site of radius at least `R'` have
total norm at most `J (R' + 1)^{-p}`, with `p > kg + 1`, and let all radii be at most `R`. For given
`P` and `ε > 0`, the evolution between two times is localizing with the function
`C (1 + J)^N ((R + 1)^{1 + ε} / (l + 1))^P`. The constants do not depend on `J` and `R`. -/
private theorem exists_isLocalizing_between (Kg : ℝ) (kg : ℕ) {p ε P : ℝ} (hp : (kg : ℝ) + 1 < p)
    (hε : 0 < ε) (hP : 0 ≤ P) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V), (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (a : κ → V) (r : κ → ℕ) (R : ℕ) (Φ : ℝ → Interaction X T) (β : κ → ℝ)
        (U : ℝ → Matrix (Config X) (Config X) ℂ), IsBallPropagator G a r Φ β U →
      ∀ J : ℝ, 0 ≤ J →
      (∀ u (R' : ℕ), ∑ k with a k = u ∧ R' ≤ r k, β k ≤ J / ((R' : ℝ) + 1) ^ p) →
      (∀ k, R < r k → β k = 0) → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsLocalizing G (U t * (U s)ᴴ) fun l ↦
          C * (1 + J) ^ N * (((R : ℝ) + 1) ^ (1 + ε) / ((l : ℝ) + 1)) ^ P := by
  obtain ⟨η, K, hη, hK, h⟩ := exists_isLocalizing_of_small.{uV, uX, uk} Kg kg hp
  -- a power that absorbs the powers of the radii
  obtain ⟨Q, hQ⟩ := exists_nat_ge (max P (3 * (kg + 1) / ε))
  have hPQ : P ≤ Q := (le_max_left _ _).trans hQ
  have hQε : 3 * ((kg : ℝ) + 1) ≤ ε * Q := by
    rw [← div_le_iff₀' hε]; exact (le_max_right _ _).trans hQ
  set D := kg + 1 with hD
  set C₁ := 2 * |Kg| * K * (3 * (D + Q)! * 8 ^ (D + Q)) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set c := 1 / η + 2 with hc
  have hc1 : 1 ≤ c := by rw [hc]; linarith [one_div_pos.mpr hη]
  refine ⟨C₁ * c ^ (D + Q + 1) + 2, D + Q + 1, by positivity, ?_⟩
  intro V _ _ X _ _ κ _ T G hG a r R Φ β U hU J hJ htail hR s hs t ht
  set n := ⌈J / η⌉₊ + 1 with hn
  have hn0 : (0 : ℝ) < n := by rw [hn]; positivity
  have hnJ : J / η ≤ n := by
    rw [hn]; push_cast; linarith [Nat.le_ceil (J / η)]
  have hnc : (n : ℝ) ≤ c * (1 + J) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ J / η)).le
    have h2 : J / η = 1 / η * J := by ring
    rw [hn, hc]
    push_cast
    nlinarith [one_div_pos.mpr hη]
  set x := (R : ℝ) + 1 with hx
  have hx1 : 1 ≤ x := by simp [hx]
  have hx0 : 0 < x := one_pos.trans_le hx1
  -- the division of the time
  let τ (j : ℕ) : ℝ := t + j / n * (s - t)
  have hτ (j : ℕ) (hj : j ≤ n) : τ j ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : (j : ℝ) / n ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast hj)
    have h0 : 0 ≤ (j : ℝ) / n := by positivity
    have h2 := mul_nonneg h0 hs.1
    have h3 := mul_nonneg (sub_nonneg.mpr h1) ht.1
    have h4 := mul_le_mul_of_nonneg_left hs.2 h0
    have h5 := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr h1)
    constructor <;> simp only [τ] <;> linarith
  have hτd (j : ℕ) : |τ j - τ (j + 1)| ≤ 1 / n := by
    have h1 : τ j - τ (j + 1) = 1 / n * (t - s) := by simp only [τ]; push_cast; ring
    rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
    exact mul_le_of_le_one_right (by positivity)
      (abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩)
  have hUU (j : ℕ) (hj : j ≤ n) : (U (τ j))ᴴ * U (τ j) = 1 := by
    simpa only [star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem (hU.mem_unitaryGroup (hτ j hj))
  set F : ℕ → ℝ := fun l ↦ K * x ^ (2 * D) * Real.exp (-(l / (8 * x))) with hF
  have hF0 (l) : 0 ≤ F l := by positivity
  have hloc : IsLocalizing G (U t * (U s)ᴴ) fun l ↦
      2 * n * |Kg| * ((l : ℝ) + 1) ^ D * F (l / n) := by
    have h1 := isLocalizing_iterate hG (n := n) (Q := fun j ↦ U t * (U (τ j))ᴴ)
      (P := fun j ↦ U (τ j) * (U (τ (j + 1)))ᴴ) (F := F)
      (by
        simpa only [τ, Nat.cast_zero, zero_div, zero_mul, add_zero, star_eq_conjTranspose] using
        Unitary.mul_star_self_of_mem (hU.mem_unitaryGroup ht))
      (fun j hj ↦ by
        calc _ = U t * 1 * (U (τ (j + 1)))ᴴ := by rw [Matrix.mul_one]
          _ = _ := by rw [← hUU j hj.le]; simp only [Matrix.mul_assoc])
      (fun j hj ↦ mul_mem (hU.mem_unitaryGroup (hτ j hj.le))
        (Unitary.star_mem (hU.mem_unitaryGroup (hτ (j + 1) hj)))) hF0 fun j hj ↦ by
      have h2 := h G hG a r R _ _ _
        (hU.between (hτ (j + 1) hj) (hτ j hj.le) (hτd j)) (fun u R' ↦ by
          rw [← Finset.mul_sum]
          calc _ ≤ 1 / n * (J / ((R' : ℝ) + 1) ^ p) := by gcongr; exact htail u R'
            _ = J / n / ((R' : ℝ) + 1) ^ p := by ring
            _ ≤ _ := by
              gcongr
              rwa [div_le_iff₀ hn0, mul_comm, ← div_le_iff₀ hη]) (fun k hk ↦ by simp [hR k hk]) 1
        ⟨zero_le_one, le_rfl⟩
      simpa only [one_mul, add_sub_cancel] using h2
    have h2 : τ n = s := by simp only [τ]; field_simp; ring
    simpa only [h2] using h1
  intro S A hA l
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact (hloc ∅ A hA l).trans_eq (by simp)
  have hS1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have hb0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hJ1 : 1 ≤ (1 + J) ^ (D + Q + 1) := one_le_pow₀ (by linarith)
  set y := (x ^ (1 + ε) / ((l : ℝ) + 1)) ^ P with hy
  have hy0 : 0 ≤ y := by positivity
  rcases Real.one_le_or_rpow_div_rpow_le (B := 3 * D + Q) (ε := ε) hx1 hb0 hP hPQ
    (by rw [hD]; push_cast; linarith) with h1 | h1
  · have hV : U t * (U s)ᴴ ∈ unitaryGroup (Config X) ℂ :=
      mul_mem (hU.mem_unitaryGroup ht) (Unitary.star_mem (hU.mem_unitaryGroup hs))
    have h2 := (MatrixEvolution.norm_conjTranspose_mul_mul_eq hV hV A).le
    have h3 : 2 ≤ C₁ * c ^ (D + Q + 1) + 2 := le_add_of_nonneg_left (by positivity)
    calc _ ≤ ‖A‖ + ‖A‖ := (norm_sub_le _ _).trans
          (add_le_add h2 ((norm_regionExpectation_le _).trans h2))
      _ = ‖A‖ * 1 * (2 * 1 * 1) := by ring
      _ ≤ _ := by dsimp only; gcongr
  · refine (hloc S A hA l).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- the exponential is smaller than every power
    have h2 : Real.exp (-(((l / n : ℕ) : ℝ) / (8 * x))) ≤
        3 * (D + Q)! * 8 ^ (D + Q) * (x ^ (D + Q) * n ^ (D + Q) / ((l : ℝ) + 1) ^ (D + Q)) := by
      have h3 := Real.pow_div_factorial_le_exp ((((l / n : ℕ) : ℝ) + 1) / (8 * x)) (by positivity)
        (D + Q)
      have h4 : ((l : ℝ) + 1) / (8 * x * n) ≤ (((l / n : ℕ) : ℝ) + 1) / (8 * x) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : (l : ℝ) + 1 ≤ (((l / n : ℕ) : ℝ) + 1) * n := by
          exact_mod_cast (by
            have := Nat.lt_div_mul_add (a := l) (b := n) (by omega)
            rw [add_mul, one_mul]; omega : l + 1 ≤ (l / n + 1) * n)
        calc _ ≤ (((l / n : ℕ) : ℝ) + 1) * n * (8 * x) := by gcongr
          _ = _ := by ring
      have h5 : (((l : ℝ) + 1) / (8 * x * n)) ^ (D + Q) / (D + Q)! ≤
          3 * Real.exp (((l / n : ℕ) : ℝ) / (8 * x)) := by
        calc _ ≤ ((((l / n : ℕ) : ℝ) + 1) / (8 * x)) ^ (D + Q) / (D + Q)! := by gcongr
          _ ≤ _ := h3
          _ = Real.exp (1 / (8 * x)) * Real.exp (((l / n : ℕ) : ℝ) / (8 * x)) := by
              rw [← Real.exp_add]; ring_nf
          _ ≤ _ := by
              gcongr
              refine (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
              rw [div_le_one (by positivity)]
              linarith
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      refine le_trans (le_of_eq ?_) ((div_le_iff₀' (by norm_num : (0 : ℝ) < 3)).mpr h5)
      simp only [div_pow, mul_pow]
      field_simp
    calc _ ≤ 2 * n * |Kg| * ((l : ℝ) + 1) ^ D * (K * x ^ (2 * D) *
          (3 * (D + Q)! * 8 ^ (D + Q) *
            (x ^ (D + Q) * n ^ (D + Q) / ((l : ℝ) + 1) ^ (D + Q)))) := by
          simp only [hF]; gcongr
      _ = C₁ * (n : ℝ) ^ (D + Q + 1) * (x ^ (3 * D + Q) / ((l : ℝ) + 1) ^ Q) := by
          rw [hC₁, pow_add ((l : ℝ) + 1)]
          field_simp
          ring
      _ ≤ C₁ * (c * (1 + J)) ^ (D + Q + 1) * y := by
          gcongr
          refine le_of_eq_of_le ?_ h1
          rw [← Real.rpow_natCast, ← Real.rpow_natCast]
          push_cast
          rfl
      _ = C₁ * c ^ (D + Q + 1) * (1 + J) ^ (D + Q + 1) * y := by rw [mul_pow]; ring
      _ ≤ _ := by dsimp only; gcongr; linarith

/-! ### The results -/

/-- **Locality of the evolution, for a bounded radius.** Let the terms `h_k` of a Hermitian
interaction act on the balls `B_{r k}(a k)`, and let the terms about each site of radius at least
`R'` have total norm at most `J (R' + 1)^{-p}`, where `p > kg + 1`. If all radii are at most `R`,
the evolution at the time `t` moves an operator `A` on `S` into the neighbourhood of radius `l` of
`S` up to `‖A‖ |S| C (1 + J |t|)^N ((R + 1)^{1 + ε} / (l + 1))^P`, for given `P` and `ε > 0`. The
constants do not depend on `J`, `R` and `t`. -/
theorem exists_norm_heisenbergEvolution_sub_le_of_radius_le (Kg : ℝ) (kg : ℕ) {p ε P : ℝ}
    (hp : (kg : ℝ) + 1 < p) (hε : 0 < ε) (hP : 0 ≤ P) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V), (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : Interaction X T) (a : κ → V) (r : κ → ℕ) (R : ℕ),
      (∀ k, T k ⊆ graphBall G (a k) (r k)) → (∀ k, (Φ.term k).IsHermitian) → ∀ J : ℝ, 0 ≤ J →
      (∀ u (R' : ℕ), ∑ k with a k = u ∧ R' ≤ r k, ‖Φ.term k‖ ≤ J / ((R' : ℝ) + 1) ^ p) →
      (∀ k, R < r k → Φ.term k = 0) →
      ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ (l : ℕ) (t : ℝ),
        ‖heisenbergEvolution Φ.hamiltonian t A - regionExpectation (graphNeighborhood G S l)
            (heisenbergEvolution Φ.hamiltonian t A)‖ ≤
          ‖A‖ * S.card * (C * (1 + J * |t|) ^ N *
            (((R : ℝ) + 1) ^ (1 + ε) / ((l : ℝ) + 1)) ^ P) := by
  obtain ⟨C, N, hC, h⟩ := exists_isLocalizing_between.{uV, uX, uk} Kg kg hp hε hP
  refine ⟨C, N, hC, ?_⟩
  intro V _ _ X _ _ κ _ T G hG Φ a r R hT hΦ J hJ htail hR S A hA l t
  have hH : Φ.hamiltonian.IsHermitian := Interaction.isHermitian_hamiltonian hΦ
  have hd (s : ℝ) : HasDerivAt (hermitianUnitaryPath ((-t) • Φ).hamiltonian)
      (Complex.I • (((-t) • Φ).hamiltonian * hermitianUnitaryPath ((-t) • Φ).hamiltonian s)) s := by
    rw [← smul_mul_assoc]
    exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • ((-t) • Φ).hamiltonian) s
  have hpath : hermitianUnitaryPath ((-t) • Φ).hamiltonian 1 =
      hermitianUnitaryPath Φ.hamiltonian (-t) := by
    rw [LocalInteraction.hamiltonian_smul, hermitianUnitaryPath, hermitianUnitaryPath,
      smul_comm Complex.I, one_smul]
  have hadj : (hermitianUnitaryPath Φ.hamiltonian (-t))ᴴ =
      hermitianUnitaryPath Φ.hamiltonian t := by
    rw [SpectralFilter.hermitianUnitaryPath_conjTranspose hH, neg_neg]
  have h1 := h G hG a r R (fun _ ↦ (-t) • Φ) (fun k ↦ |t| * ‖Φ.term k‖)
    (hermitianUnitaryPath ((-t) • Φ).hamiltonian)
    ⟨hT, fun _ _ k ↦ LocalInteraction.isHermitian_smul_term _ (hΦ k), fun _ ↦ continuousOn_const,
      fun _ _ k ↦ by rw [LocalInteraction.norm_smul_term, abs_neg], by simp,
      fun s _ ↦ (hd s).hasDerivWithinAt⟩ (J * |t|) (by positivity)
    (fun u R' ↦ by
      rw [← Finset.mul_sum, mul_comm J, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (htail u R') (abs_nonneg t)) (fun k hk ↦ by simp [hR k hk])
    0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ S A hA l
  rw [hermitianUnitaryPath_zero, conjTranspose_one, Matrix.mul_one, hpath, hadj] at h1
  exact h1

/-- A local operator meets the terms about each site of its region only. -/
private theorem norm_commutator_sum_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type*} {T : κ → Finset V}
    {s : Finset κ} {h : κ → Matrix (Config X) (Config X) ℂ}
    (hh : ∀ k, h k ∈ supportedOperators X (T k)) {β : κ → ℝ} (hβ : ∀ k, ‖h k‖ ≤ β k) {θ : ℝ}
    (hθ : ∀ y, ∑ k ∈ s with y ∈ T k, β k ≤ θ) {Y : Finset V}
    {Z : Matrix (Config X) (Config X) ℂ} (hZ : Z ∈ supportedOperators X Y) :
    ‖Z * ∑ k ∈ s, h k - (∑ k ∈ s, h k) * Z‖ ≤ 2 * ‖Z‖ * (Y.card * θ) := by
  have hterm (k : κ) (_ : k ∈ s) : ‖Z * h k - h k * Z‖ ≤
      2 * ‖Z‖ * ∑ y ∈ Y, (if y ∈ T k then β k else 0) := by
    have hnn : ∀ y ∈ Y, 0 ≤ if y ∈ T k then β k else 0 := fun y _ ↦ by
      split_ifs
      exacts [(norm_nonneg _).trans (hβ k), le_rfl]
    by_cases hd : Disjoint Y (T k)
    · rw [(commute_of_mem_supportedOperators_of_disjoint hZ (hh k) hd).eq, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg hnn)
    · obtain ⟨y, hyY, hyT⟩ := Finset.not_disjoint_iff.mp hd
      have h1 := Finset.single_le_sum hnn hyY
      rw [ite_eq_left hyT] at h1
      calc _ ≤ 2 * ‖h k‖ * ‖Z‖ := norm_commutator_le _ _
        _ = 2 * ‖Z‖ * ‖h k‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((hβ k).trans h1) (by positivity)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun y _ ↦ ?_
  rw [← Finset.sum_filter]
  exact hθ y

/-- **The commutator with the terms of large radius.** -/
private theorem IsLocalizing.norm_commutator_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type*} {T : κ → Finset V}
    {G : SimpleGraph V} {Kg : ℝ} {kg : ℕ}
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) {U : Matrix (Config X) (Config X) ℂ}
    (hU : U ∈ unitaryGroup (Config X) ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hloc : IsLocalizing G U fun l ↦ B / ((l : ℝ) + 1) ^ (kg + 3)) {s : Finset κ}
    {h : κ → Matrix (Config X) (Config X) ℂ} (hh : ∀ k, h k ∈ supportedOperators X (T k))
    {β : κ → ℝ} (hβ : ∀ k, ‖h k‖ ≤ β k) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : ∀ y, ∑ k ∈ s with y ∈ T k, β k ≤ θ) {S : Finset V} {A : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X S) :
    ‖Uᴴ * A * U * ∑ k ∈ s, h k - (∑ k ∈ s, h k) * (Uᴴ * A * U)‖ ≤
      ‖A‖ * S.card ^ 2 * (2 * |Kg| * (1 + 2 ^ (kg + 3) * B) * θ) := by
  set M := Uᴴ * A * U with hM
  have hMn : ‖M‖ = ‖A‖ := MatrixEvolution.norm_conjTranspose_mul_mul_eq hU hU A
  have hS1 : (S.card : ℝ) ≤ S.card ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
  have hβ0 (k) : 0 ≤ β k := (norm_nonneg _).trans (hβ k)
  set σ := regionShell regionExpectation G S M with hσ
  have hsum : ∑ m ∈ Finset.range (Fintype.card V + 1), σ m = M := by
    rw [hσ, sum_regionShell]
    refine regionExpectation_graphNeighborhood_eq_self
      (ε := fun l ↦ ‖A‖ * S.card * (B / ((l : ℝ) + 1) ^ (kg + 3))) ?_ (hloc S A hA) le_rfl
    have h1 : Filter.Tendsto (fun l : ℕ ↦ ((l : ℝ) + 1) ^ (kg + 3)) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by omega)).comp
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using (h1.const_div_atTop B).const_mul (‖A‖ * S.card)
  have hcard (m : ℕ) := card_graphNeighborhood_le_of_card_sphere_le hG S m
  have h0 : ‖σ 0‖ ≤ ‖A‖ := (norm_regionExpectation_le _).trans hMn.le
  have h1 (m : ℕ) : ‖σ (m + 1)‖ ≤
      ‖A‖ * S.card * (2 * B / ((m : ℝ) + 1) ^ (kg + 3)) := by
    rw [hσ, regionShell, ← sub_sub_sub_cancel_left _ _ M]
    refine (norm_sub_le _ _).trans ((add_le_add (hloc S A hA m) (hloc S A hA (m + 1))).trans ?_)
    have h2 : B / (((m + 1 : ℕ) : ℝ) + 1) ^ (kg + 3) ≤ B / ((m : ℝ) + 1) ^ (kg + 3) := by
      gcongr
      simp
    calc _ ≤ ‖A‖ * S.card * (B / ((m : ℝ) + 1) ^ (kg + 3)) +
          ‖A‖ * S.card * (B / ((m : ℝ) + 1) ^ (kg + 3)) := by gcongr
      _ = _ := by ring
  calc _ = ‖∑ m ∈ Finset.range (Fintype.card V + 1), (σ m * ∑ k ∈ s, h k -
        (∑ k ∈ s, h k) * σ m)‖ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum]
    _ ≤ ∑ m ∈ Finset.range (Fintype.card V + 1), 2 * ‖σ m‖ *
          (S.card * (|Kg| * ((m : ℝ) + 1) ^ (kg + 1)) * θ) :=
        norm_sum_le_of_le _ fun m _ ↦ (norm_commutator_sum_le_card hh hβ hθ
          (regionShell_mem G S m)).trans
          (by gcongr; exact hcard m)
    _ ≤ 2 * ‖A‖ * (S.card * |Kg| * θ) + ∑ m ∈ Finset.range (Fintype.card V),
          ‖A‖ * S.card ^ 2 * (2 * |Kg| * (2 ^ (kg + 2) * B) * θ) * (1 / ((m : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_range_succ', add_comm]
        refine add_le_add ?_ (Finset.sum_le_sum fun m _ ↦ ?_)
        · simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
          gcongr
        · have h3 : (((m + 1 : ℕ) : ℝ) + 1) ^ (kg + 1) ≤
              2 ^ (kg + 1) * ((m : ℝ) + 1) ^ (kg + 1) := by
            rw [← mul_pow]
            gcongr
            push_cast
            linarith [Nat.cast_nonneg (α := ℝ) m]
          calc _ ≤ 2 * (‖A‖ * S.card * (2 * B / ((m : ℝ) + 1) ^ (kg + 3))) *
                (S.card * (|Kg| * (2 ^ (kg + 1) * ((m : ℝ) + 1) ^ (kg + 1))) * θ) := by
                gcongr
                exact h1 m
            _ = _ := by
                rw [show kg + 3 = (kg + 1) + 2 by ring, pow_add ((m : ℝ) + 1),
                  show kg + 2 = (kg + 1) + 1 by ring, pow_succ (2 : ℝ) (kg + 1)]
                field_simp
    _ ≤ ‖A‖ * S.card ^ 2 * (2 * |Kg| * θ) +
          ‖A‖ * S.card ^ 2 * (2 * |Kg| * (2 ^ (kg + 2) * B) * θ) * 2 := by
        rw [← Finset.mul_sum]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Real.sum_range_one_div_add_one_sq_le _)
          (by positivity))
        calc _ = ‖A‖ * S.card * (2 * |Kg| * θ) := by ring
          _ ≤ _ := by gcongr
    _ = _ := by rw [pow_succ (2 : ℝ) (kg + 2)]; ring

/-- **Locality of a propagator in terms of the tail of the interaction.** Let the terms of a
Hermitian interaction act on the balls `B_{r k}(a k)`, with norms at most `β k` at the times in
`[0, 1]`, and let the terms about each site of radius at least `R'` have total weight at most
`J (R' + 1)^{-p}`, where `p > kg + 1`. For every `R` for which the terms of radius above `R` have
total weight at most `θ` at each site, the propagator moves an operator `A` on `S` into the
neighbourhood of radius `l` of `S` up to
`‖A‖ |S| C (((R + 1)^{1 + ε} / (l + 1))^P + (R + 1)^{kg + 3} √θ)`. -/
theorem exists_norm_propagator_sub_le_of_radius (Kg : ℝ) (kg : ℕ) {p ε P J : ℝ}
    (hp : (kg : ℝ) + 1 < p) (hε : 0 < ε) (hP : 0 ≤ P) (hJ : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V), (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : ℝ → Interaction X T) (β : κ → ℝ) (a : κ → V) (r : κ → ℕ),
      (∀ k, T k ⊆ graphBall G (a k) (r k)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) →
      (∀ u (R' : ℕ), ∑ k with a k = u ∧ R' ≤ r k, β k ≤ J / ((R' : ℝ) + 1) ^ p) →
      ∀ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t) →
      ∀ (R : ℕ) (θ : ℝ), 0 ≤ θ → (∀ y, ∑ k with y ∈ T k ∧ ¬ r k ≤ R, β k ≤ θ) →
      ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ l : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(U t)ᴴ * A * U t - regionExpectation (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
          ‖A‖ * S.card * (C * ((((R : ℝ) + 1) ^ (1 + ε) / ((l : ℝ) + 1)) ^ P +
            ((R : ℝ) + 1) ^ (kg + 3) * √θ)) := by
  obtain ⟨C₁, N₁, hC₁, h₁⟩ := exists_isLocalizing_between.{uV, uX, uk} Kg kg hp hε hP
  obtain ⟨C₂, N₂, hC₂, h₂⟩ := exists_isLocalizing_between.{uV, uX, uk} Kg kg hp one_pos
    (P := (kg + 3 : ℕ)) (Nat.cast_nonneg _)
  set B := C₂ * (1 + J) ^ N₂ with hB
  have hB0 : 0 < B := by positivity
  set C₃ := 2 * |Kg| * (1 + 2 ^ (kg + 3) * B) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨2 * (C₁ * (1 + J) ^ N₁) + 4 * √C₃, by positivity, ?_⟩
  intro V _ _ X _ _ κ _ T G hG Φ β a r hT hΦ hΦc hβ htail U hU0 hU R θ hθ0 hθ S A hA l t ht
  have h : IsBallPropagator G a r Φ β U := ⟨hT, hΦ, hΦc, hβ, hU0, hU⟩
  obtain ⟨W, hW⟩ := h.exists_restrict fun k ↦ r k ≤ R
  have htail' (u) (R' : ℕ) : ∑ k with a k = u ∧ R' ≤ r k, (if r k ≤ R then β k else 0) ≤
      J / ((R' : ℝ) + 1) ^ p := (Finset.sum_le_sum fun k _ ↦ by
    split_ifs; exacts [le_rfl, h.nonneg k]).trans (htail u R')
  have hR (k) (hk : R < r k) : (if r k ≤ R then β k else 0) = 0 := ite_eq_right (not_le.mpr hk)
  have hWt := h₁ G hG a r R _ _ W hW J hJ htail' hR 0 ⟨le_rfl, zero_le_one⟩ t ht S A hA l
  rw [hW.zero, conjTranspose_one, Matrix.mul_one] at hWt
  set x := (R : ℝ) + 1 with hx
  have hx1 : 1 ≤ x := by simp [hx]
  have hx0 : 0 < x := one_pos.trans_le hx1
  -- the difference of the two evolutions
  have hd1 : ‖(U t)ᴴ * A * U t - (W t)ᴴ * A * W t‖ ≤
      ‖A‖ * S.card ^ 2 * (C₃ * x ^ (2 * (kg + 3)) * θ) := by
    refine norm_conj_propagator_sub_le
      (fun s hs ↦ Interaction.isHermitian_hamiltonian (hΦ s hs))
      (fun s hs ↦ Interaction.isHermitian_hamiltonian (hW.isHermitian s hs)) hU0 hW.zero hU
      hW.hasDeriv A ht fun s hs ↦ ?_
    have hdiff : (Φ s).hamiltonian - ((Φ s).restrict fun k ↦ r k ≤ R).hamiltonian =
        ∑ k with ¬ r k ≤ R, (Φ s).term k := by
      rw [LocalInteraction.hamiltonian_restrict, LocalInteraction.hamiltonian,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ fun k ↦ r k ≤ R]
      exact add_sub_cancel_left _ _
    have hloc : IsLocalizing G (W t * (W s)ᴴ)
        fun l ↦ B * x ^ (2 * (kg + 3)) / ((l : ℝ) + 1) ^ (kg + 3) := fun S A hA l ↦ by
      refine (h₂ G hG a r R _ _ W hW J hJ htail' hR s hs t ht S A hA l).trans_eq ?_
      dsimp only
      rw [Real.rpow_natCast, div_pow, one_add_one_eq_two, Real.rpow_two, ← pow_mul, mul_div_assoc]
    rw [hdiff]
    refine (hloc.norm_commutator_sum_le hG (mul_mem (hW.mem_unitaryGroup ht)
      (Unitary.star_mem (hW.mem_unitaryGroup hs))) (by positivity) (fun k ↦ (Φ s).mem k)
      (hβ s hs) hθ0 (fun y ↦ by
        rw [Finset.filter_filter]; simpa only [and_comm] using hθ y) hA).trans ?_
    have h3 : 1 ≤ x ^ (2 * (kg + 3)) := one_le_pow₀ hx1
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hθ0) (by positivity)
    calc _ ≤ 2 * |Kg| * (x ^ (2 * (kg + 3)) + 2 ^ (kg + 3) * (B * x ^ (2 * (kg + 3)))) := by gcongr
      _ = _ := by rw [hC₃]; ring
  have hd2 : ‖(U t)ᴴ * A * U t - (W t)ᴴ * A * W t‖ ≤ 2 * ‖A‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq (h.mem_unitaryGroup ht)
      (h.mem_unitaryGroup ht), MatrixEvolution.norm_conjTranspose_mul_mul_eq
      (hW.mem_unitaryGroup ht) (hW.mem_unitaryGroup ht)]
    ring
  have hd : ‖(U t)ᴴ * A * U t - (W t)ᴴ * A * W t‖ ≤
      2 * (‖A‖ * S.card * (√C₃ * (x ^ (kg + 3) * √θ))) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ = ‖(U t)ᴴ * A * U t - (W t)ᴴ * A * W t‖ * ‖(U t)ᴴ * A * U t - (W t)ᴴ * A * W t‖ :=
          sq _
      _ ≤ ‖A‖ * S.card ^ 2 * (C₃ * x ^ (2 * (kg + 3)) * θ) * (2 * ‖A‖) := by gcongr
      _ ≤ ‖A‖ * S.card ^ 2 * (C₃ * x ^ (2 * (kg + 3)) * θ) * (4 * ‖A‖) := by gcongr; norm_num
      _ = _ := by
        have h4 := Real.sq_sqrt hC₃0
        have h5 := Real.sq_sqrt hθ0
        calc _ = 4 * (‖A‖ ^ 2 * (S.card : ℝ) ^ 2 * (√C₃ ^ 2 * ((x ^ (kg + 3)) ^ 2 * √θ ^ 2))) := by
              rw [h4, h5]; ring
          _ = _ := by ring
  refine (norm_sub_regionExpectation_le_two_mul_norm_sub _ _ _
    (regionExpectation_mem_supportedOperators _ ((W t)ᴴ * A * W t))).trans ?_
  have hy : 0 ≤ (x ^ (1 + ε) / ((l : ℝ) + 1)) ^ P := by positivity
  calc _ ≤ 2 * (2 * (‖A‖ * S.card * (√C₃ * (x ^ (kg + 3) * √θ))) + ‖A‖ * S.card *
        (C₁ * (1 + J) ^ N₁ * (x ^ (1 + ε) / ((l : ℝ) + 1)) ^ P)) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ ((W t)ᴴ * A * W t) _).trans
          (add_le_add hd hWt)) zero_le_two
    _ = ‖A‖ * S.card * (2 * (C₁ * (1 + J) ^ N₁) * (x ^ (1 + ε) / ((l : ℝ) + 1)) ^ P +
          4 * √C₃ * (x ^ (kg + 3) * √θ)) := by ring
    _ ≤ _ := by
        rw [mul_add (2 * (C₁ * (1 + J) ^ N₁) + 4 * √C₃)]
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)

end ManyBody
