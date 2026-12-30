/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.ManyBody.Entropy.GibbsMarkov.StripFunction
public import QICLean.ManyBody.Sites.Lattice.BoxCrossing
public import QICLean.ManyBody.Sites.OrderedNorm
public import QICLean.ManyBody.Dynamics.OrderedLocality.Supremum
import QICLean.Analysis.Complex.StripPoisson
import QICLean.Analysis.Real.SinhIntegral
import QICLean.ManyBody.Dynamics.OrderedLocality.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Global Markov property of quantum Gibbs states

This module assembles the strip Poisson derivative bound (`Complex.strip_deriv_le_sinh_integral`),
the Hirschman strip functional (`ManyBody.GlobalMarkov.medStripFun`), and the ordered-norm
locality bound (`ManyBody.orderedNorm_exp_le_locality`) to prove the main results of Isaac H. Kim,
*Global Markov property of quantum Gibbs states* (`hexagon:2612.03328v1`):

* **Proposition 1** (`prop:free-energy`):
  `ManyBody.GlobalMarkov.med_freeEnergy_gap_le_sinh_integral`
* **Theorem 3** (`thm:med`): `ManyBody.GlobalMarkov.med_freeEnergy_gap_le`
* **Theorem 2** (`thm:arbitrary`):
  `ManyBody.GlobalMarkov.conditionalMutualInformation_le_relativeEntropy_add`
* **Theorem 1** (`thm:cmi`): `ManyBody.GlobalMarkov.gibbsState_conditionalMutualInformation_le`
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace ManyBody.GlobalMarkov

open integerBoxGraph (crossingFactor)

/-! ### Proposition 1: Free-energy gap via the strip Poisson integral -/

/-- **Proposition 1** (`prop:free-energy`) of Isaac H. Kim: for any tripartition `A, B, C` of a
finite site system and split Hermitian Hamiltonian `H = H_L + H_R` with `H_L ∈ Alg_{AB}` and
`H_R ∈ Alg_{BC}`, the Markov entropy decomposition free-energy gap satisfies
`F⋆ - F⋆_{A:C|B} ≤ ∫ (π / sinh²(π t)) log ‖e^{-i β t (H_L + H_R)}‖_{A:C|B} dt`. -/
theorem med_freeEnergy_gap_le_sinh_integral
    {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
    {A B C : Finset V} (hpart : IsTripartition A B C)
    (β : ℝ) {H_L H_R : Matrix (Config X) (Config X) ℂ}
    (hHL : H_L ∈ supportedOperators X (A ∪ B)) (hHR : H_R ∈ supportedOperators X (B ∪ C))
    (hHL_herm : H_L.IsHermitian) (hHR_herm : H_R.IsHermitian) :
    optimalFreeEnergy β (H_L + H_R) -
        optimalMedFreeEnergy β H_L H_R hpart.disjoint_AB hpart.disjoint_BC ≤
      ∫ t : ℝ, (Real.pi / Real.sinh (Real.pi * t) ^ 2) *
        Real.log (orderedNorm A B C
          (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • (H_L + H_R)))) := by
  let H := H_L + H_R
  have hH : H.IsHermitian := hHL_herm.add hHR_herm
  let g : ℝ → ℝ := fun t ↦ Real.log (orderedNorm A B C
    (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)))
  refine optimalFreeEnergy_sub_optimalMedFreeEnergy_le_of_posDef β H_L H_R
    hpart.disjoint_AB hpart.disjoint_BC _ fun ω_AB ω_BC hcons hω_AB hω_BC ↦ ?_
  obtain ⟨K, hK, hquad⟩ :=
    log_orderedNorm_exp_quadratic_near_zero hpart β hHL hHR hHL_herm hHR_herm
  have hdiff := differentiable_medStripFun (C := C) hpart.disjoint_AB β H ω_AB ω_BC
  have hleft : ∀ t : ℝ,
      ‖medStripFun (C := C) hpart.disjoint_AB β H ω_AB ω_BC (t * Complex.I)‖ ≤
        Real.exp (g t) := by
    intro t
    have hpos : 0 < orderedNorm A B C
        (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)) :=
      lt_of_lt_of_le zero_lt_one (one_le_orderedNorm_exp hpart β hH t)
    simpa only [g, Real.exp_log hpos] using
      norm_medStripFun_im_le hpart β hH hcons hω_AB hω_BC t
  have hbound := Complex.strip_deriv_le_sinh_integral
    (f := medStripFun (C := C) hpart.disjoint_AB β H ω_AB ω_BC) (g := g)
    (d := ((optimalFreeEnergy β H -
      medFreeEnergy β H_L H_R hpart.disjoint_AB ω_AB ω_BC
        hω_AB.isHermitian hω_BC.isHermitian : ℝ) : ℂ))
    hdiff.differentiableOn hdiff.continuous.continuousOn
    (medStripFun_bounded_on_strip (C := C) hpart.disjoint_AB β H ω_AB ω_BC)
    (norm_medStripFun_half_add_im_le hpart β hH hcons hω_AB hω_BC) hleft
    (continuous_log_orderedNorm_exp hpart β hH)
    (log_orderedNorm_exp_nonneg hpart β hH)
    (log_orderedNorm_exp_bddAbove hpart β hH)
    (medStripFun_zero hpart β H hcons hω_AB hω_BC)
    (hasDerivAt_medStripFun_zero hpart β hHL hHR hHL_herm hHR_herm hcons hω_AB hω_BC)
    ⟨K, hK, 1, zero_lt_one, hquad⟩
  simpa only [Complex.ofReal_re] using hbound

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

private theorem exp_neg_eta_div_four_v_le (D d : ℕ) {r_H : ℕ} (hr : 1 ≤ r_H)
    {x : ℝ} (hx : 0 < x) (r : ℕ) :
    let v := localityVelocityFactor D d r_H * (1 + x)
    let η := (1 + Real.log (1 + 1 / x)) / (r_H : ℝ)
    Real.exp (-(η * (r : ℝ) / (4 * v))) ≤
      (x / (1 + x)) ^ (globalMarkovDecayRate D d r_H * (r : ℝ)) := by
  intro v η
  have hr_pos : (0 : ℝ) < (r_H : ℝ) := by exact_mod_cast hr
  have hv0 : 0 < localityVelocityFactor D d r_H :=
    lt_of_lt_of_le zero_lt_one (one_le_localityVelocityFactor D d r_H)
  have h1x : 0 < 1 + x := by linarith
  have h1inv : 0 < 1 + 1 / x := by positivity
  have hratio : x / (1 + x) = (1 + 1 / x)⁻¹ := by
    field_simp [hx.ne', h1x.ne']
    ring
  rw [Real.rpow_def_of_pos (div_pos hx h1x), hratio, Real.log_inv]
  refine Real.exp_le_exp.mpr ?_
  have hlog : x * Real.log (1 + 1 / x) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos h1inv
    have h2 := mul_le_mul_of_nonneg_left h1 hx.le
    rw [show x * (1 + 1 / x - 1) = 1 by field_simp [hx.ne']; ring] at h2
    exact h2
  have hfrac : Real.log (1 + 1 / x) * globalMarkovDecayRate D d r_H ≤ η / (4 * v) := by
    have hmax : (max r_H 1 : ℕ) = r_H := max_eq_left hr
    have hden : 0 < 4 * (r_H : ℝ) * localityVelocityFactor D d r_H * (1 + x) := by positivity
    unfold globalMarkovDecayRate
    rw [hmax, show η / (4 * v) =
        (1 + Real.log (1 + 1 / x)) / (4 * (r_H : ℝ) * localityVelocityFactor D d r_H * (1 + x)) by
      dsimp only [η, v]; field_simp [hr_pos.ne', hv0.ne', h1x.ne']]
    rw [show Real.log (1 + 1 / x) * (1 / (4 * (r_H : ℝ) * localityVelocityFactor D d r_H)) =
        (Real.log (1 + 1 / x) * (1 + x)) /
          (4 * (r_H : ℝ) * localityVelocityFactor D d r_H * (1 + x)) by
      field_simp [hr_pos.ne', hv0.ne', h1x.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  have hmul := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg r)
  have heq : η / (4 * v) * (r : ℝ) = η * (r : ℝ) / (4 * v) := by ring
  linarith

private theorem sq_mul_exp_neg_mul_le {v T : ℝ} (hv : 1 ≤ v) (hT : 1 ≤ T) :
    v ^ 2 * Real.exp (-(v * T)) ≤ v * Real.exp (-(T / 2)) := by
  have h1 : v ≤ Real.exp (v - 1 / 2) := by linarith [Real.add_one_le_exp (v - 1 / 2)]
  have h2 : v - 1 / 2 ≤ v * T - T / 2 := by nlinarith
  have h3 : v ≤ Real.exp (v * T - T / 2) := h1.trans (Real.exp_le_exp.mpr h2)
  have h4 := mul_le_mul_of_nonneg_right h3
    (mul_nonneg (by linarith : (0 : ℝ) ≤ v) (Real.exp_pos (-(v * T))).le)
  calc v ^ 2 * Real.exp (-(v * T))
      = v * (v * Real.exp (-(v * T))) := by ring
    _ ≤ Real.exp (v * T - T / 2) * (v * Real.exp (-(v * T))) := h4
    _ = v * (Real.exp (v * T - T / 2) * Real.exp (-(v * T))) := by ring
    _ = v * Real.exp (-(T / 2)) := by rw [← Real.exp_add]; congr 2; ring

private theorem mul_le_add_one_mul_rpow {x α : ℝ} (hx : 0 < x) (hα : α ≤ 1) :
    x ≤ (1 + x) * (x / (1 + x)) ^ α := by
  have h1x : 0 < 1 + x := by linarith
  have hq_pos : 0 < x / (1 + x) := div_pos hx h1x
  have hq_le : x / (1 + x) ≤ 1 := (div_le_one h1x).mpr (by linarith)
  have hrpow : (x / (1 + x)) ^ (1 : ℝ) ≤ (x / (1 + x)) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le hα
  rw [Real.rpow_one] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow h1x.le
  rwa [mul_div_cancel₀ _ h1x.ne'] at hmul

/-! ### Hamiltonian splitting and crossing-term bounds -/

section LatticeBounds

variable {D d : ℕ} {a b : Fin D → ℤ}
variable {X : integerBox a b → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]

private theorem split_hamiltonian_props
    {A B C : Finset (integerBox a b)} (hpart : IsTripartition A B C)
    {r_H : ℕ} (hdist : r_H < regionDist A C)
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (Φ : Interaction X S) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hDiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H) :
    let H_L := Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B)
    let H_R := Φ.hamiltonian - H_L
    H_L + H_R = Φ.hamiltonian ∧
    H_L ∈ supportedOperators X (A ∪ B) ∧
    H_R ∈ supportedOperators X (B ∪ C) ∧
    H_L.IsHermitian ∧ H_R.IsHermitian := by
  intro H_L H_R
  have hsum : H_L + H_R = Φ.hamiltonian := add_sub_cancel H_L Φ.hamiltonian
  have hHL_supp : H_L ∈ supportedOperators X (A ∪ B) :=
    Subalgebra.sum_mem _ fun i hi ↦
      supportedOperators_mono (Finset.mem_filter.mp hi).2 (Φ.mem i)
  have hHR_eq : H_R = Φ.partialHamiltonian (Finset.univ.filter fun i ↦ ¬ S i ⊆ A ∪ B) := by
    dsimp only [H_R, H_L]
    rw [← Φ.partialHamiltonian_filter_add_filter_not (fun i ↦ S i ⊆ A ∪ B)]
    abel
  have hHR_supp : H_R ∈ supportedOperators X (B ∪ C) := by
    rw [hHR_eq]
    refine Subalgebra.sum_mem _ fun i hi ↦ ?_
    have hnot : ¬ S i ⊆ A ∪ B := (Finset.mem_filter.mp hi).2
    have hsub : S i ⊆ B ∪ C :=
      (subset_union_of_diam_lt_regionDist hpart.union_eq_univ (hDiam i) hdist).resolve_left hnot
    exact supportedOperators_mono hsub (Φ.mem i)
  have hHL_herm : H_L.IsHermitian := by
    dsimp only [H_L]
    rw [Matrix.IsHermitian, LocalInteraction.partialHamiltonian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hHerm i).eq
  have hHR_herm : H_R.IsHermitian := by
    rw [hHR_eq, Matrix.IsHermitian, LocalInteraction.partialHamiltonian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hHerm i).eq
  exact ⟨hsum, hHL_supp, hHR_supp, hHL_herm, hHR_herm⟩

private theorem crossing_term_bound
    (A : Finset (integerBox a b)) {r_H : ℕ}
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (Φ : Interaction X S)
    (hDiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
    {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (hBudget : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J) :
    2 * β * ∑ i ∈ Finset.univ.filter
        (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), ‖Φ.term i‖ ≤
      2 * (crossingFactor D r_H : ℝ) * (β * J) * (boxBoundary A).card := by
  have hsum := integerBoxGraph.sum_weight_crossing_le_crossingFactor A S (fun i ↦ ‖Φ.term i‖) J r_H
    (fun _ ↦ norm_nonneg _) hJ hDiam hBudget
  calc 2 * β * ∑ i ∈ Finset.univ.filter
          (fun i ↦ (∃ x ∈ S i, x ∈ A) ∧ (∃ y ∈ S i, y ∉ A)), ‖Φ.term i‖
      ≤ 2 * β * ((crossingFactor D r_H : ℝ) * J * (boxBoundary A).card) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * (crossingFactor D r_H : ℝ) * (β * J) * (boxBoundary A).card := by ring

private theorem med_freeEnergy_gap_le_crossing_explicit [∀ x, Nonempty (X x)]
    {A B C : Finset (integerBox a b)} (hpart : IsTripartition A B C)
    {r_H : ℕ} {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (Φ : Interaction X S) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hDiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
    {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (hBudget : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J) :
    let H_L := Φ.partialHamiltonian (Finset.univ.filter fun i ↦ S i ⊆ A ∪ B)
    let H_R := Φ.hamiltonian - H_L
    optimalFreeEnergy β Φ.hamiltonian -
        optimalMedFreeEnergy β H_L H_R hpart.disjoint_AB hpart.disjoint_BC ≤
      2 * (crossingFactor D r_H : ℝ) * (β * J) * (boxBoundary A).card := by
  intro H_L H_R
  have hsum : H_L + H_R = Φ.hamiltonian := add_sub_cancel H_L Φ.hamiltonian
  rw [← hsum, optimalFreeEnergy_sub_optimalMedFreeEnergy_le_iff, hsum]
  intro ω_AB ω_BC hcons
  exact (optimalFreeEnergy_sub_medFreeEnergy_le_crossing hpart Φ
    (Φ.isHermitian_hamiltonian hHerm) rfl rfl hβ hcons).trans
    (crossing_term_bound A Φ hDiam hβ hJ hBudget)

private theorem sinh_integral_locality_le [∀ x, Nonempty (X x)]
    (hdim : ∀ x, Fintype.card (X x) ≤ d)
    {A B C : Finset (integerBox a b)} (hpart : IsTripartition A B C)
    {r_H : ℕ} (hr : 1 ≤ r_H) (hdist : r_H < regionDist A C)
    {ι : Type*} [Fintype ι] {S : ι → Finset (integerBox a b)}
    (Φ : Interaction X S) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hDiam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, l1Dist x.val y.val ≤ r_H)
    {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J) (hβJ : 0 < β * J)
    (hBudget : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ J)
    (hT : 1 ≤ ((1 + Real.log (1 + 1 / (β * J))) / (r_H : ℝ)) * (regionDist A C : ℝ) /
      (2 * (localityVelocityFactor D d r_H * (1 + β * J)))) :
    let v := localityVelocityFactor D d r_H * (1 + β * J)
    let η := (1 + Real.log (1 + 1 / (β * J))) / (r_H : ℝ)
    let T := η * (regionDist A C : ℝ) / (2 * v)
    ∫ t : ℝ, (Real.pi / Real.sinh (Real.pi * t) ^ 2) *
        Real.log (orderedNorm A B C
          (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • Φ.hamiltonian))) ≤
      22 * localityPrefactor D d r_H * localityVelocityFactor D d r_H *
        (1 + β * J) * (boxBoundary A).card * Real.exp (-(T / 2)) := by
  intro v η T
  set C₀ := localityPrefactor D d r_H
  set v₀ := localityVelocityFactor D d r_H
  set A_coeff := C₀ * (boxBoundary A).card
  set g : ℝ → ℝ := fun t ↦ Real.log (orderedNorm A B C
    (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • Φ.hamiltonian)))
  have hH : Φ.hamiltonian.IsHermitian := Φ.isHermitian_hamiltonian hHerm
  have hv0_ge1 : 1 ≤ v₀ := one_le_localityVelocityFactor D d r_H
  have hv_ge1 : 1 ≤ v := by dsimp only [v]; nlinarith only [hβJ, hv0_ge1]
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv_ge1
  have hA_nn : 0 ≤ A_coeff := mul_nonneg (localityPrefactor_pos D d r_H).le (Nat.cast_nonneg _)
  have ⟨hsum, hHL_supp, hHR_supp, hHL_herm, hHR_herm⟩ :=
    split_hamiltonian_props hpart hdist Φ hHerm hDiam
  obtain ⟨K, hK, hquad⟩ :=
    log_orderedNorm_exp_quadratic_near_zero hpart β hHL_supp hHR_supp hHL_herm hHR_herm
  rw [hsum] at hquad
  have hint_all : Integrable (fun t : ℝ ↦ (Real.pi / Real.sinh (Real.pi * t) ^ 2) * g t) :=
    Complex.integrable_pi_div_sinh_sq_mul
      (continuous_log_orderedNorm_exp hpart β hH)
      (log_orderedNorm_exp_nonneg hpart β hH)
      (log_orderedNorm_exp_bddAbove hpart β hH)
      ⟨K, hK, 1, zero_lt_one, hquad⟩
  have hcompl : (Set.Icc (-T) T)ᶜ = {t : ℝ | T < |t|} := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, not_le]
  rw [← integral_add_compl measurableSet_Icc hint_all, hcompl]
  have h2vT : 2 * v * T = η * (regionDist A C : ℝ) :=
    mul_div_cancel₀ _ (by positivity)
  have hinner : ∫ t in Set.Icc (-T) T, (Real.pi / Real.sinh (Real.pi * t) ^ 2) * g t ≤
      2 * A_coeff * v * Real.exp (-(T / 2)) := by
    have hpt : ∀ t ∈ Set.Icc (-T) T,
        (Real.pi / Real.sinh (Real.pi * t) ^ 2) * g t ≤
          (A_coeff * v ^ 2 * Real.exp (-(v * T))) *
            (Real.pi * t ^ 2 / Real.sinh (Real.pi * t) ^ 2) := by
      intro t ht
      have hloc := (orderedNorm_exp_le_locality hdim hpart.union_eq_univ hr hdist Φ hHerm hDiam
        hJ hβ hβJ hBudget t).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hA_nn)
      have habs : |t| ≤ T := abs_le.mpr ht
      have hexp : Real.exp (v * |t| - η * (regionDist A C : ℝ)) ≤ Real.exp (-(v * T)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hv_ge1, h2vT, habs])
      have hgt : g t ≤ A_coeff * v ^ 2 * Real.exp (-(v * T)) * t ^ 2 := by
        calc g t
            ≤ A_coeff * ((v * t) ^ 2 * Real.exp (v * |t| - η * (regionDist A C : ℝ))) := hloc
          _ ≤ A_coeff * ((v * t) ^ 2 * Real.exp (-(v * T))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)) hA_nn
          _ = A_coeff * v ^ 2 * Real.exp (-(v * T)) * t ^ 2 := by ring
      calc (Real.pi / Real.sinh (Real.pi * t) ^ 2) * g t
          ≤ (Real.pi / Real.sinh (Real.pi * t) ^ 2) *
              (A_coeff * v ^ 2 * Real.exp (-(v * T)) * t ^ 2) :=
            mul_le_mul_of_nonneg_left hgt (by positivity)
        _ = (A_coeff * v ^ 2 * Real.exp (-(v * T))) *
              (Real.pi * t ^ 2 / Real.sinh (Real.pi * t) ^ 2) := by ring
    have h1 := setIntegral_mono_on hint_all.integrableOn
      (Complex.integrable_pi_mul_sq_div_sinh_sq.const_mul _).integrableOn measurableSet_Icc hpt
    rw [integral_const_mul] at h1
    have h2 : ∫ t in Set.Icc (-T) T, Real.pi * t ^ 2 / Real.sinh (Real.pi * t) ^ 2 ≤ 2 :=
      (setIntegral_le_integral Complex.integrable_pi_mul_sq_div_sinh_sq
        (Filter.Eventually.of_forall fun _ ↦ by positivity)).trans
        Complex.integral_pi_mul_sq_div_sinh_sq_le
    calc ∫ t in Set.Icc (-T) T, (Real.pi / Real.sinh (Real.pi * t) ^ 2) * g t
        ≤ (A_coeff * v ^ 2 * Real.exp (-(v * T))) * 2 :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 2 * A_coeff * (v ^ 2 * Real.exp (-(v * T))) := by ring
      _ ≤ 2 * A_coeff * (v * Real.exp (-(T / 2))) :=
          mul_le_mul_of_nonneg_left (sq_mul_exp_neg_mul_le hv_ge1 hT) (by positivity)
      _ = 2 * A_coeff * v * Real.exp (-(T / 2)) := by ring
  have htail : ∫ t in {t : ℝ | T < |t|}, (Real.pi / Real.sinh (Real.pi * t) ^ 2) * g t ≤
      20 * A_coeff * v * Real.exp (-(T / 2)) := by
    have hpt : ∀ t ∈ {t : ℝ | T < |t|},
        (Real.pi / Real.sinh (Real.pi * t) ^ 2) * g t ≤
          (A_coeff * v) * (Real.pi * |t| / Real.sinh (Real.pi * t) ^ 2) := by
      intro t _
      have hloc := (orderedNorm_exp_le_locality hdim hpart.union_eq_univ hr hdist Φ hHerm hDiam
        hJ hβ hβJ hBudget t).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hA_nn)
      calc (Real.pi / Real.sinh (Real.pi * t) ^ 2) * g t
          ≤ (Real.pi / Real.sinh (Real.pi * t) ^ 2) * (A_coeff * (v * |t|)) :=
            mul_le_mul_of_nonneg_left hloc (by positivity)
        _ = (A_coeff * v) * (Real.pi * |t| / Real.sinh (Real.pi * t) ^ 2) := by ring
    have h1 := setIntegral_mono_on hint_all.integrableOn
      ((Complex.integrableOn_tail_pi_mul_abs_div_sinh_sq hT).const_mul (A_coeff * v))
      (hcompl ▸ measurableSet_Icc.compl) hpt
    rw [integral_const_mul] at h1
    calc ∫ t in {t : ℝ | T < |t|}, (Real.pi / Real.sinh (Real.pi * t) ^ 2) * g t
        ≤ (A_coeff * v) * (20 * Real.exp (-(T / 2))) :=
          h1.trans (mul_le_mul_of_nonneg_left
            (Complex.integral_tail_pi_mul_abs_div_sinh_sq_le hT) (by positivity))
      _ = 20 * A_coeff * v * Real.exp (-(T / 2)) := by ring
  have hadd : 2 * A_coeff * v * Real.exp (-(T / 2)) + 20 * A_coeff * v * Real.exp (-(T / 2)) =
      22 * C₀ * v₀ * (1 + β * J) * (boxBoundary A).card * Real.exp (-(T / 2)) := by
    dsimp only [A_coeff, v]; ring
  linarith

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
  intro H_L H_R
  set M := globalMarkovPrefactor D d r_H
  set c := globalMarkovDecayRate D d r_H
  have hM_pos : 0 < M := globalMarkovPrefactor_pos D d r_H
  rcases eq_or_lt_of_le (mul_nonneg hβ hJ) with hβJ0 | hβJ
  · have hcross := med_freeEnergy_gap_le_crossing_explicit hpart Φ hHerm hDiam hβ hJ hBudget
    rw [← hβJ0, mul_zero, zero_mul] at hcross
    have hrhs_nn : 0 ≤ M * (1 + β * J) * (boxBoundary A).card *
        (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hM_pos.le (by linarith)) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (div_nonneg (mul_nonneg hβ hJ) (by linarith)) _)
    exact hcross.trans hrhs_nn
  · set v := localityVelocityFactor D d r_H * (1 + β * J)
    set η := (1 + Real.log (1 + 1 / (β * J))) / (r_H : ℝ)
    set T := η * (regionDist A C : ℝ) / (2 * v)
    have hexp_le : Real.exp (-(T / 2)) ≤
        (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by
      have hrew : T / 2 = η * (regionDist A C : ℝ) / (4 * v) := by
        dsimp only [T]; rw [div_div, show 2 * v * 2 = 4 * v by ring]
      rw [hrew]
      exact exp_neg_eta_div_four_v_le D d hr hβJ (regionDist A C)
    rcases le_or_gt 1 T with hT | hT
    · have ⟨hsum, hHL_supp, hHR_supp, hHL_herm, hHR_herm⟩ :=
        split_hamiltonian_props hpart hdist Φ hHerm hDiam
      have hprop1 := med_freeEnergy_gap_le_sinh_integral hpart β hHL_supp hHR_supp hHL_herm hHR_herm
      rw [hsum] at hprop1
      have hloc := sinh_integral_locality_le hdim hpart hr hdist Φ hHerm hDiam hβ hJ hβJ hBudget hT
      have hM1 : 22 * localityPrefactor D d r_H * localityVelocityFactor D d r_H ≤ M :=
        le_max_left _ _
      have hfac_nn : 0 ≤ (1 + β * J) * (boxBoundary A).card := by positivity
      calc optimalFreeEnergy β Φ.hamiltonian -
              optimalMedFreeEnergy β H_L H_R hpart.disjoint_AB hpart.disjoint_BC
          ≤ 22 * localityPrefactor D d r_H * localityVelocityFactor D d r_H *
              (1 + β * J) * (boxBoundary A).card * Real.exp (-(T / 2)) := hprop1.trans hloc
        _ ≤ M * (1 + β * J) * (boxBoundary A).card * Real.exp (-(T / 2)) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM1 hfac_nn)
              (Real.exp_pos (-(T / 2))).le
            linarith
        _ ≤ M * (1 + β * J) * (boxBoundary A).card *
              (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
    · have hcross := med_freeEnergy_gap_le_crossing_explicit hpart Φ hHerm hDiam hβ hJ hBudget
      have h1_le : (1 : ℝ) ≤ Real.exp (1 / 2) * Real.exp (-(T / 2)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have hM2 : 2 * (crossingFactor D r_H : ℝ) * Real.exp (1 / 2) ≤ M := le_max_right _ _
      calc optimalFreeEnergy β Φ.hamiltonian -
              optimalMedFreeEnergy β H_L H_R hpart.disjoint_AB hpart.disjoint_BC
          ≤ 2 * (crossingFactor D r_H : ℝ) * (β * J) * (boxBoundary A).card := hcross
        _ ≤ 2 * (crossingFactor D r_H : ℝ) * (1 + β * J) * (boxBoundary A).card := by
            have : β * J ≤ 1 + β * J := by linarith
            gcongr
        _ = (2 * (crossingFactor D r_H : ℝ) * (1 + β * J) * (boxBoundary A).card) * 1 :=
            (mul_one _).symm
        _ ≤ (2 * (crossingFactor D r_H : ℝ) * (1 + β * J) * (boxBoundary A).card) *
              (Real.exp (1 / 2) * Real.exp (-(T / 2))) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (2 * (crossingFactor D r_H : ℝ) * Real.exp (1 / 2)) *
              ((1 + β * J) * (boxBoundary A).card * Real.exp (-(T / 2))) := by ring
        _ ≤ M * ((1 + β * J) * (boxBoundary A).card * Real.exp (-(T / 2))) :=
            mul_le_mul_of_nonneg_right hM2 (by positivity)
        _ = M * (1 + β * J) * (boxBoundary A).card * Real.exp (-(T / 2)) := by ring
        _ ≤ M * (1 + β * J) * (boxBoundary A).card *
              (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)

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
  set M := globalMarkovPrefactor D d r_H
  set c := globalMarkovDecayRate D d r_H
  have hM_pos : 0 < M := globalMarkovPrefactor_pos D d r_H
  by_cases hdist : r_H < regionDist A C
  · have ⟨hsum, hHL_supp, hHR_supp, _, _⟩ :=
      split_hamiltonian_props hpart hdist Φ hHerm hDiam
    have hH : Φ.hamiltonian.IsHermitian := Φ.isHermitian_hamiltonian hHerm
    have hmed := mixedCMI_sub_relativeEntropy_le_med_gap hpart.disjoint_AB hpart.disjoint_BC β
      (hsum.symm ▸ hH) hHL_supp hHR_supp hρ hρ1
    rw [hsum] at hmed
    have hgap := med_freeEnergy_gap_le_explicit hdim hpart hr hdist Φ hHerm hDiam hβ hJ hBudget
    linarith
  · have hle_rH : regionDist A C ≤ r_H := Nat.le_of_not_lt hdist
    have hcross := (mixedCMI_le_relativeEntropy_add_crossing hpart Φ
      (Φ.isHermitian_hamiltonian hHerm) hβ hρ hρ1).trans
      (add_le_add le_rfl (crossing_term_bound A Φ hDiam hβ hJ hBudget))
    refine hcross.trans (add_le_add le_rfl ?_)
    rcases eq_or_lt_of_le (mul_nonneg hβ hJ) with hβJ0 | hβJ
    · rw [← hβJ0, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg hM_pos.le (by norm_num)) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (by norm_num) _)
    · have hc_le : c * (regionDist A C : ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hle_rH)
          (globalMarkovDecayRate_pos D d r_H).le).trans
          (globalMarkovDecayRate_mul_range_le_one D d hr)
      have hrpow := mul_le_add_one_mul_rpow hβJ hc_le
      have hM_ge : 2 * (crossingFactor D r_H : ℝ) ≤ M :=
        ((mul_one _).symm.trans_le
          (mul_le_mul_of_nonneg_left (Real.one_le_exp (by norm_num)) (by positivity))).trans
          (le_max_right _ _)
      calc 2 * (crossingFactor D r_H : ℝ) * (β * J) * (boxBoundary A).card
          ≤ 2 * (crossingFactor D r_H : ℝ) *
              ((1 + β * J) * (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ))) *
              (boxBoundary A).card := by gcongr
        _ = (2 * (crossingFactor D r_H : ℝ)) *
              ((1 + β * J) * (boxBoundary A).card *
                (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ))) := by ring
        _ ≤ M * ((1 + β * J) * (boxBoundary A).card *
              (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ))) :=
            mul_le_mul_of_nonneg_right hM_ge (by positivity)
        _ = M * (1 + β * J) * (boxBoundary A).card *
              (β * J / (1 + β * J)) ^ (c * (regionDist A C : ℝ)) := by ring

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
  rcases le_total (boxBoundary A).card (boxBoundary C).card with h | h
  · rw [min_eq_left h]
    exact conditionalMutualInformation_le_relativeEntropy_add_explicit
      hdim hpart hr Φ hH.hermitian hH.diam_le hβ hJ hH.budget_le ρ hρ hρ1
  rw [min_eq_right h, mixedCMI_comm, regionDist_comm]
  exact conditionalMutualInformation_le_relativeEntropy_add_explicit
    hdim hpart.swap hr Φ hH.hermitian hH.diam_le hβ hJ hH.budget_le ρ hρ hρ1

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
