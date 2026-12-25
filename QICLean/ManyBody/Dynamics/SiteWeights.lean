/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.ManyBody.Dynamics.DecayPropagation
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.ManyBody.Dynamics.RemovedTerms
import QICLean.ManyBody.Sites.Twirl
import QICLean.Analysis.Real.StretchedExponential

/-!
# Commutators between single sites and between regions

The commutator of an evolved operator on a region `S` with an operator on a region `T` is at most a
sum over the pairs of sites of `S` and `T` of commutators of unitaries at these sites. Bounds
between single sites therefore suffice for removing terms of large radius from an interaction, and
the volume of the region on which an evolved operator is localized does not enter.

## Main results

* `ManyBody.norm_commutator_heisenbergEvolution_le_sum_sites`: from single sites to regions.
* `ManyBody.norm_commutator_heisenbergEvolution_le_of_truncation`: single sites at distance at
  least `j`, from an interaction whose terms of large radius are removed.
* `ManyBody.exists_norm_heisenbergEvolution_sub_restrict_le_of_tail`: the error of removing the
  terms of radius above `R`, without the volume of a region on which the operator is localized.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The commutator with an operator on `S` is bounded by the distance to the operators on the
complement of `S`. -/
theorem norm_commutator_le_norm_sub_regionExpectation_compl {S : Finset V}
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X S)
    (M : Matrix (Config X) (Config X) ℂ) :
    ‖M * A - A * M‖ ≤ 2 * ‖A‖ * ‖M - regionExpectation Sᶜ M‖ := by
  have h : Commute (regionExpectation Sᶜ M) A := commute_of_mem_supportedOperators_of_disjoint
    (regionExpectation_mem_supportedOperators _ _) hA disjoint_compl_left
  simpa only [Matrix.sub_mul, Matrix.mul_sub, h.eq, sub_sub_sub_cancel_right] using
    norm_commutator_le (M - regionExpectation Sᶜ M) A

/-- The commutator of an evolved operator is that of the other operator evolved backwards. -/
private theorem norm_commutator_heisenbergEvolution_neg {H : Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian) (t : ℝ) (A B : Matrix (Config X) (Config X) ℂ) :
    ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ =
      ‖heisenbergEvolution H (-t) B * A - A * heisenbergEvolution H (-t) B‖ := by
  rw [norm_sub_rev (_ * A)]
  simpa only [heisenbergEvolution_def, neg_neg] using norm_exp_commutator_eq (Complex.I • H)
    (hH.isSelfAdjoint.I_smul_mem_skewAdjoint (K := ℂ)) A B t

/-- **From single sites to regions.** If the commutators of the evolved unitaries at the sites `x`
of `S` with the unitaries at the sites `y` of `T` are at most `g x y`, then
`‖[τ_t(A), B]‖ ≤ 4 ‖A‖ ‖B‖ ∑_{x ∈ S} ∑_{y ∈ T} g x y` for `A` on `S` and `B` on `T`. -/
theorem norm_commutator_heisenbergEvolution_le_sum_sites {H : Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian) (t : ℝ) {S T : Finset V} {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X S) (hB : B ∈ supportedOperators X T) {g : V → V → ℝ}
    (hg : ∀ x ∈ S, ∀ y ∈ T, ∀ U ∈ supportedOperators X {x}, ∀ W ∈ supportedOperators X {y},
      ‖U‖ ≤ 1 → ‖W‖ ≤ 1 →
      ‖heisenbergEvolution H t U * W - W * heisenbergEvolution H t U‖ ≤ g x y) :
    ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      4 * ‖A‖ * ‖B‖ * ∑ x ∈ S, ∑ y ∈ T, g x y := by
  have h1 : ‖heisenbergEvolution H (-t) B - regionExpectation Sᶜ (heisenbergEvolution H (-t) B)‖ ≤
      ∑ x ∈ S, 2 * ‖B‖ * ∑ y ∈ T, g x y := by
    refine (norm_sub_regionExpectation_le Sᶜ _ (fun x ↦ 2 * ‖B‖ * ∑ y ∈ T, g x y)
      fun x hx U hU hUu ↦ ?_).trans_eq (by rw [compl_compl])
    rw [norm_commutator_heisenbergEvolution_neg hH, neg_neg]
    refine (norm_commutator_le_norm_sub_regionExpectation_compl hB _).trans ?_
    gcongr
    refine (norm_sub_regionExpectation_le Tᶜ _ (g x) fun y hy W hW hWu ↦ ?_).trans_eq
      (by rw [compl_compl])
    exact hg x (by simpa using hx) y (by simpa using hy) U hU W hW
      (CStarRing.norm_le_one_of_mem_unitary hUu) (CStarRing.norm_le_one_of_mem_unitary hWu)
  rw [norm_commutator_heisenbergEvolution_neg hH]
  refine (norm_commutator_le_norm_sub_regionExpectation_compl hA _).trans ?_
  calc _ ≤ 2 * ‖A‖ * ∑ x ∈ S, 2 * ‖B‖ * ∑ y ∈ T, g x y := by gcongr
    _ = _ := by rw [← Finset.mul_sum]; ring

variable {κ : Type*} [Fintype κ] {T : κ → Finset V}

/-- **Single sites, by removing terms.** Let the interaction of the terms with the property `p` have
a decay bound `b` with the function `e^{-c d} (d + 1)^{-q}`, and let the other terms have a total
norm at most `ε` at every site. For sites at distance at least `j ≥ 1` and times with
`4 b C |t| ≤ c j`, the commutator is at most
`2 C⁻¹ e^{-c j / 2} + 4 |t| ε (|B_j(x)| + N C⁻¹)`. -/
theorem norm_commutator_heisenbergEvolution_le_of_truncation (G : SimpleGraph V) {c q N C : ℝ}
    (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hF : IsDecayFunction G (stretchedDecayFunction c 1 q) N C) (hC : 0 < C)
    (hN : ∀ (x : V) (D : Finset V) (l : ℕ), (∀ y ∈ D, (l : ℕ∞) ≤ G.edist x y) →
      ∑ y ∈ D, stretchedDecayFunction c 1 q (G.edist x y) ≤ N * Real.exp (-(c * (l : ℝ) ^ (1 : ℝ))))
    (Φ : Interaction X T) (p : κ → Prop) [DecidablePred p] {b ε : ℝ} (hb0 : 0 ≤ b)
    (hN0 : 0 ≤ N) (hε0 : 0 ≤ ε) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (hb : HasDecayBound G T (fun k ↦ ‖(Φ.restrict p).term k‖) (stretchedDecayFunction c 1 q) b)
    (hε : ∀ y, ∑ k with y ∈ T k ∧ ¬ p k, ‖Φ.term k‖ ≤ ε) {x y : V} {j : ℕ} (hj : 1 ≤ j)
    (hxy : (j : ℕ∞) ≤ G.edist x y) {U W : Matrix (Config X) (Config X) ℂ}
    (hU : U ∈ supportedOperators X {x}) (hW : W ∈ supportedOperators X {y}) (hU1 : ‖U‖ ≤ 1)
    (hW1 : ‖W‖ ≤ 1) {t : ℝ} (ht : 4 * b * C * |t| ≤ c * j) :
    ‖heisenbergEvolution Φ.hamiltonian t U * W - W * heisenbergEvolution Φ.hamiltonian t U‖ ≤
      2 / C * Real.exp (-(c * j / 2)) + 4 * |t| * ε * ((graphBall G x j).card + N / C) := by
  set τ := heisenbergEvolution Φ.hamiltonian t U
  set τ' := heisenbergEvolution (Φ.restrict p).hamiltonian t U
  have hrH (k : κ) : ((Φ.restrict p).term k).IsHermitian :=
    Interaction.forall_restrict_term isHermitian_zero (hHerm k)
  set E := (Real.exp (2 * b * C * |t|) - 1) / C with hE
  have hE0 : 0 ≤ E := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hC.le
  have hE1 : E ≤ Real.exp (c * j / 2) / C := by
    refine div_le_div_of_nonneg_right ((sub_le_self _ zero_le_one).trans ?_) hC.le
    exact Real.exp_le_exp.mpr (by linarith)
  have hhalf : Real.exp (c * j / 2) * Real.exp (-(c * j)) = Real.exp (-(c * j / 2)) := by
    rw [← Real.exp_add]; ring_nf
  -- the commutator for the remaining interaction
  have hne : x ≠ y := by
    rintro rfl
    rw [G.edist_self] at hxy
    exact absurd hxy (by simpa using Nat.pos_iff_ne_zero.mp hj)
  have hFxy : stretchedDecayFunction c 1 q (G.edist x y) ≤ Real.exp (-(c * j)) := by
    refine (antitone_stretchedDecayFunction hc zero_le_one q hq hxy).trans ?_
    rw [stretchedDecayFunction_natCast, Real.rpow_one]
    exact div_le_self (Real.exp_pos _).le (Real.one_le_rpow (by simp) hq)
  have h1 : ‖τ' * W - W * τ'‖ ≤ 2 / C * Real.exp (-(c * j / 2)) := by
    refine (norm_commutator_heisenbergEvolution_le G hF hC (Φ.restrict p) hrH hb
      (Finset.disjoint_singleton.mpr hne) hU hW t).trans ?_
    rw [Finset.sum_singleton, Finset.sum_singleton]
    calc _ ≤ 2 * 1 * 1 * (Real.exp (c * j / 2) / C) * Real.exp (-(c * j)) := by
          gcongr
          exact hF.nonneg _
      _ = 2 / C * (Real.exp (c * j / 2) * Real.exp (-(c * j))) := by ring
      _ = _ := by rw [hhalf]
  -- the removed terms
  have h2 : ‖τ - τ'‖ ≤ 2 * ε * ((graphBall G x j).card + N / C) * |t| := by
    have hxD : ({x} : Finset V) ⊆ graphBall G x j :=
      Finset.singleton_subset_iff.mpr (mem_graphBall.mpr (by simp))
    refine (norm_heisenbergEvolution_sub_restrict_le G hF hC Φ p hb0 hHerm hb hε hxD hU t).trans ?_
    have h3 := hN x (graphBall G x j)ᶜ j fun z hz ↦
      (not_le.mp fun h ↦ Finset.mem_compl.mp hz (mem_graphBall.mpr h)).le
    rw [Real.rpow_one] at h3
    rw [Finset.sum_singleton]
    have h4 : E * ∑ z ∈ (graphBall G x j)ᶜ, stretchedDecayFunction c 1 q (G.edist x z) ≤ N / C := by
      calc _ ≤ Real.exp (c * j / 2) / C * (N * Real.exp (-(c * j))) :=
            mul_le_mul hE1 h3 (Finset.sum_nonneg fun _ _ ↦ hF.nonneg _) (by positivity)
        _ = N / C * (Real.exp (c * j / 2) * Real.exp (-(c * j))) := by ring
        _ ≤ N / C * 1 := by
            rw [hhalf]
            gcongr
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        _ = _ := mul_one _
    have h5 : 0 ≤ E * ∑ z ∈ (graphBall G x j)ᶜ, stretchedDecayFunction c 1 q (G.edist x z) :=
      mul_nonneg hE0 (Finset.sum_nonneg fun _ _ ↦ hF.nonneg _)
    calc _ ≤ 2 * 1 * ε * ((graphBall G x j).card + N / C) * |t| := by gcongr
      _ = _ := by ring
  calc _ = ‖(τ' * W - W * τ') + ((τ - τ') * W - W * (τ - τ'))‖ := by
        congr 1
        rw [Matrix.sub_mul, Matrix.mul_sub]
        abel
    _ ≤ 2 / C * Real.exp (-(c * j / 2)) + 2 * ‖W‖ * ‖τ - τ'‖ :=
        (norm_add_le _ _).trans (add_le_add h1 (norm_commutator_le _ _))
    _ ≤ 2 / C * Real.exp (-(c * j / 2)) +
          2 * 1 * (2 * ε * ((graphBall G x j).card + N / C) * |t|) := by gcongr
    _ = _ := by ring

/-! ### Weights that are summable uniformly in the interaction -/

/-- The distance `j` in units of the cutoff `j^{1-η}` is at least `j^η / 2`. -/
private theorem rpow_div_two_le_div_floor {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (j : ℕ) :
    (j : ℝ) ^ η / 2 ≤ 1 / ((⌊(j : ℝ) ^ (1 - η)⌋₊ : ℝ) + 1) * j := by
  obtain rfl | hj := Nat.eq_zero_or_pos j
  · simp [Real.zero_rpow hη.ne']
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by positivity
  have h1 : (⌊(j : ℝ) ^ (1 - η)⌋₊ : ℝ) + 1 ≤ 2 * (j : ℝ) ^ (1 - η) := by
    linarith [Nat.floor_le (Real.rpow_nonneg hj0.le (1 - η)),
      Real.one_le_rpow hj1 (sub_nonneg.mpr hη1)]
  rw [one_div_mul_eq_div, div_le_div_iff₀ two_pos (by positivity)]
  calc _ ≤ (j : ℝ) ^ η * (2 * (j : ℝ) ^ (1 - η)) := by gcongr
    _ = (j : ℝ) ^ (η + (1 - η)) * 2 := by rw [Real.rpow_add hj0]; ring
    _ = _ := by rw [add_sub_cancel, Real.rpow_one]

universe uV uX uk

/-- **Summable weights for the pairs of sites.** Let the terms of an interaction of radius at most
`R` have the decay bound `b` with the function `e^{-d / (R + 1)} (d + 1)^{-q}`, for every `R`, and
let the terms of radius above `R` have a total norm at most `ε R` at every site, where
`∑_j (j + 1)^{2 kg + 1} ε(j^{1-η})` is finite. Then for the times up to `τ` the commutators of the
unitaries at two sites are at most a function of the distance whose sum over the sites is at most
`C (1 + τ)^P`. -/
private theorem exists_siteWeight (Kg : ℝ) (kg : ℕ) {q η b M : ℝ} (hq : (kg : ℝ) + 1 < q)
    (hη : 0 < η) (hη1 : η ≤ 1) (hb0 : 0 ≤ b) {ε : ℕ → ℝ} (hε0 : ∀ R, 0 ≤ ε R)
    (hM : ∀ n, ∑ j ∈ Finset.range n,
      ((j : ℝ) + 1) ^ (2 * kg + 1) * ε ⌊(j : ℝ) ^ (1 - η)⌋₊ ≤ M) :
    ∃ (C : ℝ) (P : ℕ), 0 < C ∧ ∀ τ : ℝ, 0 ≤ τ → ∃ g : ℕ∞ → ℝ, (∀ d, 0 ≤ g d) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
          Kg * ((d : ℝ) + 1) ^ kg) →
        (∀ x, ∑ y, g (G.edist x y) ≤ C * (1 + τ) ^ P) ∧
        ∀ {X : V → Type uX} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ]
          {T : κ → Finset V} (Φ : Interaction X T) (rad : κ → ℕ),
          (∀ k, (Φ.term k).IsHermitian) →
          (∀ R : ℕ, HasDecayBound G T (fun k ↦ ‖(Φ.restrict fun k ↦ rad k ≤ R).term k‖)
            (stretchedDecayFunction (1 / ((R : ℝ) + 1)) 1 q) b) →
          (∀ (R : ℕ) (y : V), ∑ k with y ∈ T k ∧ ¬ rad k ≤ R, ‖Φ.term k‖ ≤ ε R) →
          ∀ s : ℝ, |s| ≤ τ → ∀ x y,
            ∀ U ∈ supportedOperators X {x}, ∀ W ∈ supportedOperators X {y},
            ‖U‖ ≤ 1 → ‖W‖ ≤ 1 →
            ‖heisenbergEvolution Φ.hamiltonian s U * W -
                W * heisenbergEvolution Φ.hamiltonian s U‖ ≤
              g (G.edist x y) := by
  have hq0 : 0 ≤ q := by linarith [Nat.cast_nonneg (α := ℝ) kg]
  obtain ⟨N, C₀, hN, hC₀, hF⟩ := exists_isDecayFunction_stretchedDecayFunction_of_lt.{uV} Kg hq
  obtain ⟨Ma, hMa, hMa'⟩ := Real.exists_sum_range_pow_mul_exp_neg_rpow_le
    (ε := 1 / 4) (by norm_num) hη hη1 kg
  set ρ : ℕ → ℕ := fun j ↦ ⌊(j : ℝ) ^ (1 - η)⌋₊
  set K₀ := |Kg| + N / C₀ with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hM0 : 0 ≤ M := by simpa using hM 0
  -- the bound at the distance `j`
  set a : ℕ → ℝ := fun j ↦ 2 / C₀ * Real.exp (-(1 / 4 * (j : ℝ) ^ η)) with ha
  set e : ℕ → ℝ := fun j ↦ 4 * ε (ρ j) * (K₀ * ((j : ℝ) + 1) ^ (kg + 1)) with he
  have ha0 (j : ℕ) : 0 ≤ a j := by positivity
  have he0 (j : ℕ) : 0 ≤ e j := by have := hε0 (ρ j); positivity
  have hsum (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) : ∑ j ∈ Finset.range n,
      ((j : ℝ) + 1) ^ kg * (a j + τ * e j) ≤ 2 / C₀ * Ma + τ * (4 * K₀ * M) := by
    calc _ = 2 / C₀ * ∑ j ∈ Finset.range n,
          ((j : ℝ) + 1) ^ kg * Real.exp (-(1 / 4 * (j : ℝ) ^ η)) + τ * (4 * K₀ *
            ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (2 * kg + 1) * ε (ρ j)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [ha, he]
          ring
      _ ≤ _ := by gcongr; exacts [hMa' n, hM n]
  -- the distances for which the bound is not yet valid
  set u := 8 * b * C₀ with hu
  have hu0 : 0 ≤ u := by positivity
  set P₀ := ⌈1 / η⌉₊
  set L : ℝ → ℕ := fun τ ↦ ⌈(1 + u * τ) ^ P₀⌉₊
  have hL (τ : ℝ) (hτ : 0 ≤ τ) (j : ℕ) (hj : L τ ≤ j) : 1 ≤ j ∧ u * τ ≤ (j : ℝ) ^ η := by
    have h1 : 1 ≤ 1 + u * τ := le_add_of_nonneg_right (by positivity)
    have h2 : (1 + u * τ) ^ P₀ ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
    refine ⟨by exact_mod_cast (one_le_pow₀ h1).trans h2, ?_⟩
    calc u * τ ≤ (1 + u * τ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      _ ≤ (1 + u * τ) ^ ((P₀ : ℝ) * η) := by
          refine Real.rpow_le_rpow_of_exponent_le h1 ?_
          rw [← div_le_iff₀ hη]
          exact Nat.le_ceil _
      _ = ((1 + u * τ) ^ P₀) ^ η := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ _ := by gcongr
  have hLle (τ : ℝ) (hτ : 0 ≤ τ) : (L τ : ℝ) ≤ 2 * (1 + u) ^ P₀ * (1 + τ) ^ P₀ := by
    have h1 : 1 ≤ (1 + u * τ) ^ P₀ := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have h2 : 1 + u * τ ≤ (1 + u) * (1 + τ) := by nlinarith
    calc (L τ : ℝ) ≤ 2 * (1 + u * τ) ^ P₀ := by
          linarith [Nat.ceil_lt_add_one (zero_le_one.trans h1)]
      _ ≤ 2 * ((1 + u) * (1 + τ)) ^ P₀ := by gcongr
      _ = _ := by rw [mul_pow]; ring
  set C₁ := 2 * (2 * (1 + u) ^ P₀) ^ (kg + 1) + 2 / C₀ * Ma + 4 * K₀ * M
  refine ⟨|Kg| * C₁ + 1, P₀ * (kg + 1) + 1, by positivity, fun τ hτ ↦ ?_⟩
  refine ⟨fun d ↦ if d = ⊤ then 0 else if d.toNat < L τ then 2 else a d.toNat + τ * e d.toNat,
    fun d ↦ ?_, fun {V} _ _ G hG ↦ ⟨fun x ↦ ?_, ?_⟩⟩
  · have := ha0 d.toNat; have := he0 d.toNat
    beta_reduce
    split_ifs <;> positivity
  · -- the sum over the sites
    refine sum_edist_le_of_card_sphere_le
      (f := fun d ↦ if d = ⊤ then 0 else if d.toNat < L τ then 2 else a d.toNat + τ * e d.toNat)
      (s := fun d ↦ |Kg| * ((d : ℝ) + 1) ^ kg)
      (g := fun j ↦ |Kg| * ((if j < L τ then 2 * (L τ : ℝ) ^ kg else 0) +
        ((j : ℝ) + 1) ^ kg * (a j + τ * e j))) x
      (fun d ↦ (hG x d).trans (by gcongr; exact le_abs_self _)) (fun d ↦ ?_) ?_
      (fun j ↦ ?_) fun n ↦ ?_
    · have := ha0 d.toNat; have := he0 d.toNat
      split_ifs <;> positivity
    · exact ite_eq_left rfl
    · have h1 : 0 ≤ ((j : ℝ) + 1) ^ kg * (a j + τ * e j) := by
        have := ha0 j; have := he0 j; positivity
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [ite_eq_right (ENat.natCast_ne_top j)]
      by_cases h : j < L τ
      · have h2 : ((j : ℝ) + 1) ^ kg ≤ (L τ : ℝ) ^ kg := by gcongr; exact_mod_cast h
        rw [ite_eq_left (by simpa using h), ite_eq_left h]
        linarith
      · rw [ite_eq_right (by simpa using h), ite_eq_right h, zero_add, ENat.toNat_natCast]
    · have h1 : ∑ j ∈ Finset.range n, (if j < L τ then 2 * (L τ : ℝ) ^ kg else 0) ≤
          2 * (L τ : ℝ) ^ (kg + 1) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h2 : (((Finset.range n).filter (· < L τ)).card : ℝ) ≤ L τ := by
          exact_mod_cast (Finset.card_le_card fun j hj ↦
            Finset.mem_range.mpr (Finset.mem_filter.mp hj).2).trans_eq (Finset.card_range _)
        calc _ ≤ (L τ : ℝ) * (2 * (L τ : ℝ) ^ kg) := by gcongr
          _ = _ := by ring
      have hp1 : 1 ≤ (1 + τ) ^ (P₀ * (kg + 1)) := one_le_pow₀ (by linarith)
      have h3 : 2 * (L τ : ℝ) ^ (kg + 1) ≤
          2 * (2 * (1 + u) ^ P₀) ^ (kg + 1) * (1 + τ) ^ (P₀ * (kg + 1)) := by
        rw [pow_mul (1 + τ), mul_assoc, ← mul_pow]
        gcongr
        exact hLle τ hτ
      have h4 : 1 ≤ (1 + τ) ^ (P₀ * (kg + 1) + 1) := one_le_pow₀ (by linarith)
      have h5 : (1 + τ) ^ (P₀ * (kg + 1)) ≤ (1 + τ) ^ (P₀ * (kg + 1) + 1) :=
        pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
      have h6 : τ ≤ (1 + τ) ^ (P₀ * (kg + 1) + 1) := by
        rw [pow_succ]
        nlinarith
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      calc _ ≤ |Kg| * (2 * (2 * (1 + u) ^ P₀) ^ (kg + 1) * (1 + τ) ^ (P₀ * (kg + 1) + 1) +
            (2 / C₀ * Ma * (1 + τ) ^ (P₀ * (kg + 1) + 1) +
              (1 + τ) ^ (P₀ * (kg + 1) + 1) * (4 * K₀ * M))) := by
            gcongr
            · exact h1.trans (h3.trans (by gcongr))
            · refine (hsum τ hτ n).trans (add_le_add (le_mul_of_one_le_right (by positivity) h4) ?_)
              gcongr
        _ = |Kg| * C₁ * (1 + τ) ^ (P₀ * (kg + 1) + 1) := by ring
        _ ≤ _ := by gcongr; linarith
  · intro X _ _ κ _ T Φ rad hHerm hdec htail s hs x y U hU W hW hU1 hW1
    -- the bound at every distance `j ≥ L`, from the cutoff `ρ j`
    have hj (j : ℕ) (hj : L τ ≤ j) (hxy : (j : ℕ∞) ≤ G.edist x y) :
        ‖heisenbergEvolution Φ.hamiltonian s U * W - W * heisenbergEvolution Φ.hamiltonian s U‖ ≤
          a j + τ * e j := by
      obtain ⟨hj1, hjL⟩ := hL τ hτ j hj
      have hc : (j : ℝ) ^ η / 2 ≤ 1 / ((ρ j : ℝ) + 1) * j := rpow_div_two_le_div_floor hη hη1 j
      have hF' := hF G hG (1 / ((ρ j : ℝ) + 1)) 1 (by positivity) one_pos le_rfl
      refine (norm_commutator_heisenbergEvolution_le_of_truncation G (by positivity) hq0 hF'.1 hC₀
        hF'.2 Φ (fun k ↦ rad k ≤ ρ j) hb0 hN.le (hε0 _) hHerm (hdec _) (htail _) hj1 hxy hU hW hU1
        hW1 (t := s) ?_).trans ?_
      · calc 4 * b * C₀ * |s| ≤ 4 * b * C₀ * τ := by gcongr
          _ = u * τ / 2 := by rw [hu]; ring
          _ ≤ _ := le_trans (by gcongr) hc
      · have hcard := card_graphBall_le_of_card_sphere_le hG x j
        have h1 : ((graphBall G x j).card : ℝ) + N / C₀ ≤ K₀ * ((j : ℝ) + 1) ^ (kg + 1) := by
          rw [hK₀, add_mul]
          gcongr
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
        have hεj := hε0 (ρ j)
        refine add_le_add ?_ ?_
        · simp only [ha]
          gcongr
          linarith
        · calc _ ≤ 4 * τ * ε (ρ j) * (K₀ * ((j : ℝ) + 1) ^ (kg + 1)) := by gcongr
            _ = _ := by simp only [he]; ring
    beta_reduce
    split_ifs with h1 h2
    · -- at infinite distance the bound holds for all `j`
      have hlim : Filter.Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1) ^ kg * (a j + τ * e j)) Filter.atTop
          (nhds 0) := (summable_of_sum_range_le (fun j ↦ by
            have := ha0 j; have := he0 j; positivity) (hsum τ hτ)).tendsto_atTop_zero
      refine ge_of_tendsto hlim ((Filter.eventually_ge_atTop (L τ)).mono fun j hj' ↦ ?_)
      refine (hj j hj' (by simp [h1])).trans (le_mul_of_one_le_left ?_ (one_le_pow₀ (by simp)))
      have := ha0 j; have := he0 j; positivity
    · refine (norm_commutator_le _ _).trans ?_
      rw [norm_heisenbergEvolution (Interaction.isHermitian_hamiltonian hHerm)]
      nlinarith [norm_nonneg U, norm_nonneg W]
    · exact hj _ (not_lt.mp h2) (ENat.natCast_toNat h1).le

/-- **Removing the terms of large radius.** Let the terms of an interaction of radius at most `R`
have the decay bound `b` with the function `e^{-d / (R + 1)} (d + 1)^{-q}`, for every `R`, and let
the terms of radius above `R` have a total norm at most `ε R` at every site, where
`∑_j (j + 1)^{2 kg + 1} ε(j^{1-η})` is finite. Then removing the terms of radius above `R` changes
the evolution of `A` on `S` by at most `C ‖A‖ |S| ε(R) (1 + |t|)^P`. The constants do not depend on
`R`, the graph or the interaction, and the volume of a region on which the evolved operator is
localized does not occur. -/
theorem exists_norm_heisenbergEvolution_sub_restrict_le_of_tail (Kg : ℝ) (kg : ℕ) {q η b M : ℝ}
    (hq : (kg : ℝ) + 1 < q) (hη : 0 < η) (hη1 : η ≤ 1) (hb0 : 0 ≤ b) {ε : ℕ → ℝ}
    (hε0 : ∀ R, 0 ≤ ε R)
    (hM : ∀ n, ∑ j ∈ Finset.range n,
      ((j : ℝ) + 1) ^ (2 * kg + 1) * ε ⌊(j : ℝ) ^ (1 - η)⌋₊ ≤ M) :
    ∃ (C : ℝ) (P : ℕ), 0 < C ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V} (G : SimpleGraph V),
        (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
          Kg * ((d : ℝ) + 1) ^ kg) →
        ∀ (Φ : Interaction X T) (rad : κ → ℕ), (∀ k, (Φ.term k).IsHermitian) →
        (∀ R : ℕ, HasDecayBound G T (fun k ↦ ‖(Φ.restrict fun k ↦ rad k ≤ R).term k‖)
          (stretchedDecayFunction (1 / ((R : ℝ) + 1)) 1 q) b) →
        (∀ (R : ℕ) (y : V), ∑ k with y ∈ T k ∧ ¬ rad k ≤ R, ‖Φ.term k‖ ≤ ε R) →
        ∀ (R : ℕ) (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ t : ℝ,
          ‖heisenbergEvolution Φ.hamiltonian t A -
              heisenbergEvolution (Φ.restrict fun k ↦ rad k ≤ R).hamiltonian t A‖ ≤
            C * ‖A‖ * S.card * ε R * (1 + |t|) ^ P := by
  obtain ⟨C, P, hC, h⟩ := exists_siteWeight.{uV, uX, uk} Kg kg hq hη hη1 hb0 hε0 hM
  refine ⟨4 * C, P + 1, by positivity, ?_⟩
  intro V _ _ X _ _ κ _ T G hG Φ rad hHerm hdec htail R S A hA t
  obtain ⟨g, hg0, hg⟩ := h |t| (abs_nonneg t)
  obtain ⟨hgsum, hgcomm⟩ := hg G hG
  set Φ' := Φ.restrict fun k ↦ rad k ≤ R
  have hrH (k : κ) : (Φ'.term k).IsHermitian :=
    Interaction.forall_restrict_term isHermitian_zero (hHerm k)
  -- the remaining interaction satisfies the same hypotheses
  have hdec' (R' : ℕ) : HasDecayBound G T (fun k ↦ ‖(Φ'.restrict fun k ↦ rad k ≤ R').term k‖)
      (stretchedDecayFunction (1 / ((R' : ℝ) + 1)) 1 q) b := fun x y ↦
    (Finset.sum_le_sum fun k _ ↦ by
      by_cases hk : rad k ≤ R'
      · rw [Interaction.restrict_term_of_pos (Φ := Φ') (p := fun k ↦ rad k ≤ R') hk,
          Interaction.restrict_term_of_pos (Φ := Φ) (p := fun k ↦ rad k ≤ R') hk]
        exact Φ.norm_restrict_term_le _ k
      · rw [Interaction.restrict_term_of_neg (Φ := Φ') (p := fun k ↦ rad k ≤ R') hk, norm_zero]
        exact norm_nonneg _).trans (hdec R' x y)
  have htail' (R' : ℕ) (y : V) : ∑ k with y ∈ T k ∧ ¬ rad k ≤ R', ‖Φ'.term k‖ ≤ ε R' :=
    (Finset.sum_le_sum fun k _ ↦ Φ.norm_restrict_term_le _ k).trans (htail R' y)
  have hεR := hε0 R
  refine (norm_heisenbergEvolution_sub_restrict_le_of_weight Φ (fun k ↦ rad k ≤ R) hHerm (htail R)
    (w := fun y ↦ 2 * ∑ x ∈ S, g (G.edist x y))
    (fun y ↦ mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ hg0 _)) A t
    fun s hs k _ ↦ ?_).trans ?_
  · have hst : |s| ≤ |t| := by simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc hs
    refine (norm_commutator_heisenbergEvolution_le_sum_sites
      (Interaction.isHermitian_hamiltonian hrH) s hA (Φ.mem k)
      fun x _ y _ U hU W hW hU1 hW1 ↦
        hgcomm Φ' rad hrH hdec' htail' s hst x y U hU W hW hU1 hW1).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    ring
  · have h1 : ∑ y, 2 * ∑ x ∈ S, g (G.edist x y) ≤ 2 * (S.card * (C * (1 + |t|) ^ P)) := by
      rw [← Finset.mul_sum, Finset.sum_comm, ← nsmul_eq_mul]
      gcongr
      exact Finset.sum_le_card_nsmul _ _ _ fun x _ ↦ hgsum x
    calc _ ≤ 2 * ‖A‖ * ε R * (2 * (S.card * (C * (1 + |t|) ^ P))) * (1 + |t|) := by
          gcongr
          exact le_add_of_nonneg_left zero_le_one
      _ = _ := by ring

end ManyBody
