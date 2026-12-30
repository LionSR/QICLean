/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.BoxDecay
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Global Markov property of quantum Gibbs states

This module assembles the strip Poisson derivative bound (`Complex.strip_deriv_le_sinh_integral`),
the Hirschman strip functional (`ManyBody.GlobalMarkov.medStripFun`), and the
interaction-profile estimates (`ManyBody.GlobalMarkov.IsLocalHamiltonian.excess_path`)
to prove the main results of Isaac H. Kim,
*Global Markov property of quantum Gibbs states* (`hexagon:2612.03328v1`):

* **Proposition 1** (`prop:free-energy`):
  `ManyBody.GlobalMarkov.med_freeEnergy_gap_le_sinh_integral`
* **Theorem 3** (`thm:med`): `ManyBody.GlobalMarkov.med_freeEnergy_gap_le`
* **Theorem 2** (`thm:arbitrary`):
  `ManyBody.GlobalMarkov.conditionalMutualInformation_le_relativeEntropy_add`
* **Theorem 1** (`thm:cmi`): `ManyBody.GlobalMarkov.gibbsState_conditionalMutualInformation_le`
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace ManyBody.GlobalMarkov

open integerBoxGraph (crossingFactor)

/-! ### Explicit universal constants and elementary real inequalities -/

/-- Explicit exponential decay rate `c(D, d, r_H) > 0` in the global Markov theorems. -/
noncomputable def globalMarkovDecayRate (D d r_H : ℕ) : ℝ :=
  1 / (4 * (max r_H 1 : ℕ) * localityVelocityFactor D d r_H)

/-- Explicit prefactor `M(D, d, r_H) > 0` in the global Markov theorems. -/
noncomputable def globalMarkovPrefactor (D d r_H : ℕ) : ℝ :=
  max (22 * localityPrefactor D d r_H * localityVelocityFactor D d r_H)
    (2 * (crossingFactor D r_H : ℝ) * Real.exp (1 / 2))

theorem globalMarkovDecayRate_pos (D d r_H : ℕ) : 0 < globalMarkovDecayRate D d r_H := by
  unfold globalMarkovDecayRate
  have h2 : 0 < localityVelocityFactor D d r_H :=
    lt_of_lt_of_le zero_lt_one (one_le_localityVelocityFactor D d r_H)
  positivity

theorem globalMarkovPrefactor_pos (D d r_H : ℕ) : 0 < globalMarkovPrefactor D d r_H := by
  unfold globalMarkovPrefactor
  have h1 : 0 < localityPrefactor D d r_H := localityPrefactor_pos D d r_H
  have h2 : 0 < localityVelocityFactor D d r_H :=
    lt_of_lt_of_le zero_lt_one (one_le_localityVelocityFactor D d r_H)
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- For nearest neighbours in every positive lattice dimension the
decay rate has only a quadratic dependence on the on-site dimension. -/
theorem globalMarkovDecayRate_one (D d : ℕ) :
    globalMarkovDecayRate (D + 1) d 1 =
      1 / (16 * Real.exp 2 * ((max d 1 : ℕ) : ℝ) ^ 2) := by
  simp only [globalMarkovDecayRate, localityVelocityFactor, localityStepFactor, localBallCard,
    localExpansionCost, IntegerLattice.diameterBound_one, max_self, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- On a chain the exponent on the local dimension is `r_H + 1`. -/
theorem globalMarkovDecayRate_chain (d r_H : ℕ) :
    globalMarkovDecayRate 1 d r_H =
      1 / (8 * (max r_H 1 : ℕ) * (r_H + 1 : ℝ) * Real.exp 2 *
        ((max d 1 : ℕ) : ℝ) ^ (r_H + 1)) := by
  simp only [globalMarkovDecayRate, localityVelocityFactor, localityStepFactor, localBallCard,
    localExpansionCost, IntegerLattice.diameterBound_one_dim, Nat.cast_add, Nat.cast_one]
  ring

/-- Comparison with the cube estimate even if it uses the improved linear
coefficient cost. The cube has volume `(2 r_H + 1)^D`. -/
theorem cube_le_globalMarkovDecayRate (D d r_H : ℕ) :
    let N := (2 * r_H + 1) ^ D
    1 / (8 * (max r_H 1 : ℕ) * N * ((max d 1 : ℕ) : ℝ) ^ N * Real.exp 2) ≤
      globalMarkovDecayRate D d r_H := by
  intro N
  have hN : localBallCard D r_H ≤ N :=
    (IntegerLattice.diameterBound_le_delannoy D r_H).trans
      (IntegerLattice.delannoy_le_pow D r_H)
  have hd : (1 : ℝ) ≤ ((max d 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right d 1
  have hvel := one_le_localityVelocityFactor D d r_H
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc _ = 8 * (max r_H 1 : ℕ) * (localBallCard D r_H : ℝ) *
      ((max d 1 : ℕ) : ℝ) ^ localBallCard D r_H * Real.exp 2 := by
        unfold localityVelocityFactor localityStepFactor localExpansionCost
        ring
    _ ≤ _ := by gcongr

theorem globalMarkovDecayRate_mul_range_le_one (D d : ℕ) {r_H : ℕ} (hr : 1 ≤ r_H) :
    globalMarkovDecayRate D d r_H * (r_H : ℝ) ≤ 1 := by
  unfold globalMarkovDecayRate
  have hmax : (max r_H 1 : ℕ) = r_H := max_eq_left hr
  have hr_pos : (0 : ℝ) < (r_H : ℝ) := by exact_mod_cast hr
  have hv0 : 1 ≤ localityVelocityFactor D d r_H := one_le_localityVelocityFactor D d r_H
  rw [hmax, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  nlinarith only [hv0]

private theorem arityCost_le_local (D d r : ℕ) :
    arityCost (localBallCard D r) d ≤ localExpansionCost D d r := by
  unfold arityCost localExpansionCost
  rw [max_comm 1 d]
  exact min_le_left _ _

/-- Exact gain over the single time cutoff with trace-orthogonal
expansion. The dimension-dependent ratio is always at least one. -/
theorem pathMarkovRate_eq (D d r : ℕ) :
    pathMarkovRate D d r =
      4 * Real.exp 2 * (localExpansionCost D d r / arityCost (localBallCard D r) d) *
        globalMarkovDecayRate D d r := by
  have he := Real.exp_pos 2
  have hv : (0 : ℝ) < localBallCard D r := by
    exact_mod_cast zero_lt_one.trans_le (one_le_localBallCard D r)
  have ha := zero_lt_one.trans_le (one_le_arityCost (localBallCard D r) d)
  have hb := zero_lt_one.trans_le (one_le_localExpansionCost D d r)
  unfold pathMarkovRate globalMarkovDecayRate localityVelocityFactor localityStepFactor
    boxCostFactor
  field_simp

theorem four_exp_mul_globalMarkovDecayRate_le (D d r : ℕ) :
    4 * Real.exp 2 * globalMarkovDecayRate D d r ≤ pathMarkovRate D d r := by
  rw [pathMarkovRate_eq]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    ((one_le_div (zero_lt_one.trans_le (one_le_arityCost _ _))).mpr (arityCost_le_local D d r)))
    (globalMarkovDecayRate_pos _ _ _).le

theorem globalMarkovDecayRate_le_pathMarkovRate (D d r : ℕ) :
    globalMarkovDecayRate D d r ≤ pathMarkovRate D d r := by
  refine le_trans ?_ (four_exp_mul_globalMarkovDecayRate_le D d r)
  exact le_mul_of_one_le_left (globalMarkovDecayRate_pos _ _ _).le
    (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)])

private theorem crossingFactor_le_twice (D d r : ℕ) :
    max 1 (crossingFactor D r : ℝ) ≤ 2 * localityPrefactor D d r := by
  have hc := one_le_localityPrefactor D d r
  refine max_le (by linarith) ?_
  let a := max (r : ℝ) 1
  have ha : 1 ≤ a := le_max_right _ _
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let z := Real.exp (-(1 / a))
  let u := (1 + z) / (1 - z)
  have hz : 0 < z := Real.exp_pos _
  have hden : 0 < 1 - z := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hu : 2 ≤ u := by
    have h1 : 1 / a ≤ 1 := (div_le_one ha0).mpr ha
    have h2 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    have h3 : 1 / 3 ≤ z := h2.trans (Real.exp_le_exp.mpr (neg_le_neg h1))
    exact (le_div_iff₀ hden).mpr (by linarith)
  have har : (r : ℝ) ≤ u := by
    refine (le_max_left (r : ℝ) 1).trans ((le_div_iff₀ hden).mpr ?_)
    have h1 : 1 - z ≤ 1 / a := by
      unfold z
      linarith [Real.add_one_le_exp (-(1 / a))]
    have h2 := (le_div_iff₀ ha0).mp h1
    change a * (1 - z) ≤ 1 + z
    linarith
  have hD : D * (r : ℝ) ≤ u ^ D := by
    cases D with
    | zero => simp
    | succ n =>
      have hn : (↑(n + 1) : ℝ) ≤ 2 ^ n := by
        exact_mod_cast (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self)
      rw [pow_succ]
      exact mul_le_mul (hn.trans (pow_le_pow_left₀ zero_le_two hu n)) har
        (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  have hnat : crossingFactor D r ≤ 2 * D * r := min_le_right _ _
  refine (Nat.cast_le (α := ℝ) |>.mpr hnat).trans ?_
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD.trans (le_max_right _ _)) zero_le_two

/-- The improved rate comes with at least a tenfold reduction
in the uniform prefactor, for every choice of the parameters. -/
theorem ten_mul_pathMarkovPrefactor_le (D d r : ℕ) :
    10 * pathMarkovPrefactor D d r ≤ globalMarkovPrefactor D d r := by
  have hk := zero_lt_one.trans_le (one_le_boxCostFactor D d r)
  have hc := localityPrefactor_pos D d r
  have he : 320 ≤ 44 * Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hv : 2 * boxCostFactor D d r * Real.exp 2 ≤ localityVelocityFactor D d r := by
    unfold localityVelocityFactor localityStepFactor boxCostFactor
    rw [← mul_assoc]
    gcongr
    exact arityCost_le_local D d r
  refine le_trans ?_ (le_max_left _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num) hc.le))
  unfold pathMarkovPrefactor
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (crossingFactor_le_twice D d r) (by positivity : 0 ≤ 16 * boxCostFactor D d r))
    (by norm_num : (0 : ℝ) ≤ 10)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hk.le hc.le)]

private theorem normalized_le_global (D d r n : ℕ) {m k : ℕ} (hm : m ≤ k)
    {u : ℝ} (hu : 0 ≤ u) :
    pathMarkovPrefactor D d r * (1 + u) * m *
      (u / (1 + u)) ^ (pathMarkovRate D d r * (n : ℝ)) ≤
    globalMarkovPrefactor D d r * (1 + u) * k *
      (u / (1 + u)) ^ (globalMarkovDecayRate D d r * (n : ℝ)) := by
  have hp := pathMarkovPrefactor_pos D d r
  have hg := globalMarkovPrefactor_pos D d r
  have hc := globalMarkovDecayRate_pos D d r
  have hle := mul_le_mul_of_nonneg_right (globalMarkovDecayRate_le_pathMarkovRate D d r)
    (Nat.cast_nonneg n (α := ℝ))
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_ge_of_imp (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity)) hle ?_) (by positivity) (by positivity)
  · have hM : pathMarkovPrefactor D d r ≤ globalMarkovPrefactor D d r := by
      linarith [ten_mul_pathMarkovPrefactor_le D d r]
    gcongr
  · intro _ hz
    exact le_antisymm (hle.trans_eq hz) (by positivity)

section LatticeBounds

variable {D d : ℕ} {a b : Fin D → ℤ}
variable {X : integerBox a b → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]

/-- Explicit-constant form of **Theorem 3** (`thm:med`). -/
theorem med_freeEnergy_gap_le_explicit [∀ x, Nonempty (X x)]
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    {A B C : Finset (integerBox a b)} (hpart : IsTripartition A B C)
    {r_H : ℕ} (hr : 1 ≤ r_H) (hdist : r_H < regionDist A C)
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (Φ : Interaction X S) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hDiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
    {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (hBudget : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J) :
    let H_L := Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B)
    let H_R := Φ.hamiltonian - H_L
    optimalFreeEnergy β Φ.hamiltonian -
        optimalMedFreeEnergy β H_L H_R hpart.disjoint_AB hpart.disjoint_BC ≤
      globalMarkovPrefactor D d r_H * (1 + β * J) * (boxBoundary A).card *
        (β * J / (1 + β * J)) ^ (globalMarkovDecayRate D d r_H * (regionDist A C : ℝ)) := by
  -- The profile estimate also applies without the paper's separation assumption.
  have _ := hdist
  have hH : IsLocalHamiltonian r_H J Φ := ⟨hHerm, hDiam, hBudget⟩
  have h := hH.medGap_le_normalized hdim hpart hr hJ β
  rw [abs_of_nonneg hβ] at h
  exact h.trans (normalized_le_global _ _ _ _ le_rfl (mul_nonneg hβ hJ))

/-- Explicit-constant form of **Theorem 2** (`thm:arbitrary`). -/
theorem conditionalMutualInformation_le_relativeEntropy_add_explicit [∀ x, Nonempty (X x)]
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    {A B C : Finset (integerBox a b)} (hpart : IsTripartition A B C)
    {r_H : ℕ} (hr : 1 ≤ r_H)
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (Φ : Interaction X S) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hDiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
    {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (hBudget : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J)
    (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C ≤
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian) +
        globalMarkovPrefactor D d r_H * (1 + β * J) * (boxBoundary A).card *
          (β * J / (1 + β * J)) ^ (globalMarkovDecayRate D d r_H * (regionDist A C : ℝ)) := by
  have hH : IsLocalHamiltonian r_H J Φ := ⟨hHerm, hDiam, hBudget⟩
  have h := hH.mixedCMI_le_normalized hdim hpart hr hJ β hρ hρ1
  rw [abs_of_nonneg hβ] at h
  exact h.trans (add_le_add le_rfl (normalized_le_global _ _ _ _
    (min_le_left _ _) (mul_nonneg hβ hJ)))

/-- Two-sided geometric refinement for a general state. The smaller
of the two inner boundaries controls the distance-dependent term. -/
theorem mixedCMI_le_relativeEntropy_add_min_boundary [∀ x, Nonempty (X x)]
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    {A B C : Finset (integerBox a b)} (hpart : IsTripartition A B C)
    {r_H : ℕ} (hr : 1 ≤ r_H)
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (Φ : Interaction X S) {β J : ℝ} (hH : IsLocalHamiltonian r_H J Φ)
    (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (ρ : Matrix (Config X) (Config X) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C ≤
      quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian) +
        globalMarkovPrefactor D d r_H * (1 + β * J) *
          (min (boxBoundary A).card (boxBoundary C).card : ℕ) *
          (β * J / (1 + β * J)) ^ (globalMarkovDecayRate D d r_H * (regionDist A C : ℝ)) := by
  have h := hH.mixedCMI_le_normalized hdim hpart hr hJ β hρ hρ1
  rw [abs_of_nonneg hβ] at h
  exact h.trans (add_le_add le_rfl (normalized_le_global _ _ _ _ le_rfl (mul_nonneg hβ hJ)))

/-- Explicit Gibbs-state decay with the smaller inner boundary. -/
theorem gibbsState_mixedCMI_le_min_boundary [∀ x, Nonempty (X x)]
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    {A B C : Finset (integerBox a b)} (hpart : IsTripartition A B C)
    {r_H : ℕ} (hr : 1 ≤ r_H)
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (Φ : Interaction X S) {β J : ℝ} (hH : IsLocalHamiltonian r_H J Φ)
    (hβ : 0 ≤ β) (hJ : 0 ≤ J) :
    mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hH.hermitian)) A B C ≤
      globalMarkovPrefactor D d r_H * (1 + β * J) *
        (min (boxBoundary A).card (boxBoundary C).card : ℕ) *
        (β * J / (1 + β * J)) ^ (globalMarkovDecayRate D d r_H * (regionDist A C : ℝ)) := by
  have hHam := Φ.isHermitian_hamiltonian hH.hermitian
  have h := mixedCMI_le_relativeEntropy_add_min_boundary hdim hpart hr Φ hH hβ hJ
    _ (gibbsState_posSemidef β hHam) (gibbsState_trace β hHam)
  rwa [quantumRelativeEntropy_self, zero_add] at h

end LatticeBounds

/-! ### Main theorems (Kim, Theorems 1–3) -/

/-- **Theorem 3** (`thm:med`, Accuracy of the Markov entropy decomposition).
There are constants `M, c > 0` depending only on `D, d, r_H` such that whenever
`dist(A, C) > r_H`, the Markov entropy decomposition free-energy relaxation error satisfies
`F⋆ - F⋆_{A:C|B} ≤ M (1 + β J) |∂A| (β J / (1 + β J))^{c · dist(A, C)}`. -/
theorem med_freeEnergy_gap_le (D d r_H : ℕ) (hr : 1 ≤ r_H) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (a b : Fin D → ℤ)
        (X : integerBox a b → Type)
        [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
        (A B C : Finset (integerBox a b))
        {ι : Type} [Fintype ι]
        (S : ι → Finset (integerBox a b))
        (Φ : Interaction X S)
        (β J : ℝ),
        (∀ x, Fintype.card (X x) ≤ d) →
        (hpart : IsTripartition A B C) →
        r_H < regionDist A C →
        IsLocalHamiltonian r_H J Φ →
        0 ≤ β → 0 ≤ J →
        let H_L := Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B)
        let H_R := Φ.hamiltonian - H_L
        optimalFreeEnergy β Φ.hamiltonian -
          optimalMedFreeEnergy β H_L H_R hpart.disjoint_AB hpart.disjoint_BC ≤
          M * (1 + β * J) * (boxBoundary A).card *
            (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) :=
  ⟨globalMarkovPrefactor D d r_H, globalMarkovPrefactor_pos D d r_H,
    globalMarkovDecayRate D d r_H, globalMarkovDecayRate_pos D d r_H,
    fun _ _ _ _ _ _ _ _ _ _ _ _ Φ _ _ hdim hpart hr_dist hH hβ hJ ↦
      med_freeEnergy_gap_le_explicit hdim hpart hr hr_dist Φ
        hH.hermitian hH.diam_le hβ hJ hH.budget_le⟩

/-- **Theorem 2** (`thm:arbitrary`, Conditional mutual information of arbitrary states).
Under the same assumptions and with the same constants `M, c > 0` depending only on `D, d, r_H`,
every state `ρ` on `Λ` satisfies
`I(A : C | B)_ρ ≤ D(ρ ‖ σ) + M (1 + β J) |∂A| (β J / (1 + β J))^{c · dist(A, C)}`. -/
theorem conditionalMutualInformation_le_relativeEntropy_add (D d r_H : ℕ) (hr : 1 ≤ r_H) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (a b : Fin D → ℤ)
        (X : integerBox a b → Type)
        [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
        (A B C : Finset (integerBox a b))
        {ι : Type} [Fintype ι]
        (S : ι → Finset (integerBox a b))
        (Φ : Interaction X S)
        (β J : ℝ),
        (∀ x, Fintype.card (X x) ≤ d) →
        IsTripartition A B C →
        IsLocalHamiltonian r_H J Φ →
        0 ≤ β → 0 ≤ J →
        ∀ (ρ : Matrix (Config X) (Config X) ℂ) (hρ : IsDensityMatrix ρ),
          mixedCMI ρ hρ.1.isHermitian A B C ≤
            quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian) +
              M * (1 + β * J) * (boxBoundary A).card *
                (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) :=
  ⟨globalMarkovPrefactor D d r_H, globalMarkovPrefactor_pos D d r_H,
    globalMarkovDecayRate D d r_H, globalMarkovDecayRate_pos D d r_H,
    fun _ _ _ _ _ _ _ _ _ _ _ _ Φ _ _ hdim hpart hH hβ hJ ρ hρ ↦
      conditionalMutualInformation_le_relativeEntropy_add_explicit
        hdim hpart hr Φ hH.hermitian hH.diam_le hβ hJ hH.budget_le ρ hρ.1 hρ.2⟩

/-- **Theorem 1** (`thm:cmi`, Decay of conditional mutual information).
For any finite box `Λ ⊆ ℤ^D`, local Hilbert spaces of dimension at most `d`, tripartition
`A, B, C` of `Λ`, and local Hamiltonian `H = ∑_Z h_Z` with range `≤ r_H` and site norm budget
`≤ J`, the Gibbs state `σ = e^{-β H} / Z_β` satisfies
`I(A : C | B)_σ ≤ M (1 + β J) |∂A| (β J / (1 + β J))^{c · dist(A, C)}`
for constants `M, c > 0` depending only on `D, d, r_H`. -/
theorem gibbsState_conditionalMutualInformation_le (D d r_H : ℕ) (hr : 1 ≤ r_H) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (a b : Fin D → ℤ)
        (X : integerBox a b → Type)
        [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] [∀ x, Nonempty (X x)]
        (A B C : Finset (integerBox a b))
        {ι : Type} [Fintype ι]
        (S : ι → Finset (integerBox a b))
        (Φ : Interaction X S)
        (β J : ℝ),
        (∀ x, Fintype.card (X x) ≤ d) →
        IsTripartition A B C →
        (hH : IsLocalHamiltonian r_H J Φ) →
        0 ≤ β → 0 ≤ J →
        mixedCMI (gibbsState β Φ.hamiltonian)
          (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hH.hermitian)) A B C ≤
          M * (1 + β * J) * (boxBoundary A).card *
            (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
  refine ⟨globalMarkovPrefactor D d r_H, globalMarkovPrefactor_pos D d r_H,
    globalMarkovDecayRate D d r_H, globalMarkovDecayRate_pos D d r_H,
    fun a b X _ _ _ A B C ι _ S Φ β J hdim hpart hH hβ hJ ↦ ?_⟩
  have hHam : Φ.hamiltonian.IsHermitian := Φ.isHermitian_hamiltonian hH.hermitian
  have h := conditionalMutualInformation_le_relativeEntropy_add_explicit
    hdim hpart hr Φ hH.hermitian hH.diam_le hβ hJ hH.budget_le
    (gibbsState β Φ.hamiltonian) (gibbsState_posSemidef β hHam) (gibbsState_trace β hHam)
  rwa [quantumRelativeEntropy_self, zero_add] at h

end ManyBody.GlobalMarkov
