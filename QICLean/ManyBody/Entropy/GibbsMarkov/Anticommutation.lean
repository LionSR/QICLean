/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.FlatOverlap
public import QICLean.Analysis.Real.SpinPair
import QICLean.Analysis.Exponential.Involution
import QICLean.ManyBody.Entropy.GibbsMarkov.Involution
import QICLean.Entropy.VonNeumann.EntropyDecomposition

/-!
# Anticommuting spin Hamiltonians

Two anticommuting involutions form a solvable family with a nonzero
Markov entropy relaxation error. They need only be centered off one
another. The local Hilbert spaces, overlap and end regions can have
arbitrary sizes, and the couplings may differ or have either sign.
-/

@[expose] public section

open Filter Topology
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A B C : Finset V}
    {L R H ρ : Matrix (Config X) (Config X) ℂ}
local notation "Mat" D => Matrix (RegionConfig X D) (RegionConfig X D) ℂ
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- A spin pair across a tripartition. Each bond has zero conditional mean
when the external sites on its own side are integrated out. -/
structure IsSpinPair (A B C : Finset V) (L R : Op) : Prop where
  left : L.IsHermitian
  right : R.IsHermitian
  left_sq : L ^ 2 = 1
  right_sq : R ^ 2 = 1
  anticommute : L * R = -(R * L)
  left_mem : L ∈ supportedOperators X (A ∪ B)
  right_mem : R ∈ supportedOperators X (B ∪ C)
  left_centered : regionExpectation (B ∪ C) L = 0
  right_centered : regionExpectation (A ∪ B) R = 0

namespace IsSpinPair

variable (s : IsSpinPair A B C L R) (hp : IsTripartition A B C)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)

include s
omit [∀ v, Nonempty (X v)] in
/-- The weighted two-bond Hamiltonian is Hermitian. -/
theorem hermitian (a b : ℝ) : (a • L + b • R).IsHermitian :=
  (s.left.smul (IsSelfAdjoint.all a)).add (s.right.smul (IsSelfAdjoint.all b))

include hab in
omit [∀ v, Nonempty (X v)] in
/-- A unit vector of real amplitudes gives a new involution. -/
theorem sq_eq_one : (a • L + b • R) ^ 2 = 1 := by
  rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, ← sq, s.left_sq, ← sq, s.right_sq, s.anticommute, smul_neg, smul_neg,
    smul_comm b a (R * L), add_add_add_comm]
  rw [add_assoc, add_neg_cancel_left, smul_smul, smul_smul, ← add_smul,
    ← sq, ← sq, hab, one_smul]

omit [∀ v, Nonempty (X v)] in
private theorem traces : L.trace = 0 ∧ R.trace = 0 := by
  constructor
  · rw [← trace_regionExpectation (D := B ∪ C) L, s.left_centered, trace_zero]
  rw [← trace_regionExpectation (D := A ∪ B) R, s.right_centered, trace_zero]

omit [∀ v, Nonempty (X v)] in
/-- Vanishing trace of the spin Hamiltonian. -/
theorem trace_eq_zero (a b : ℝ) : (a • L + b • R).trace = 0 := by
  rw [trace_add, trace_smul, trace_smul, s.traces.1, s.traces.2, smul_zero, smul_zero, add_zero]

include hp in
omit [∀ v, Nonempty (X v)] in
private theorem centered : regionExpectation B L = 0 ∧ regionExpectation B R = 0 := by
  constructor
  · rw [← hp.inter, ← regionExpectation_inter, s.left_centered, regionExpectation_zero]
  rw [← hp.inter, Finset.inter_comm, ← regionExpectation_inter, s.right_centered,
    regionExpectation_zero]

omit s [∀ v, Nonempty (X v)] in
private theorem flat {S : Matrix (Config X) (Config X) ℂ} (h : S.IsHermitian)
    (hs : S ^ 2 = 1) (ht : S.trace = 0) (hb : regionExpectation B S = 0) (u β : ℝ) :
    regionExpectation B (gibbsState β (u • S)) =
      (Fintype.card (Config X) : ℝ)⁻¹ • (1 : Op) := by
  have he : gibbsState β (u • S) = gibbsState (u * β) S := by
    unfold gibbsState
    rw [smul_smul, neg_mul, mul_comm β]
  rw [he, gibbsState_involution h hs ht, regionExpectation_real_smul, regionExpectation_sub,
    regionExpectation_one, regionExpectation_real_smul, hb, smul_zero, sub_zero]

include hab in
/-- The full Hamiltonian has operator norm one, independently of all site dimensions. -/
theorem norm_eq_one : ‖a • L + b • R‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (s.hermitian a b).eq,
    ← sq, s.sq_eq_one hab]

include hp hab

/-- Exact value of the relaxation gap at every signed inverse temperature. -/
theorem med_gap (β : ℝ) :
    optimalFreeEnergy β (a • L + b • R) -
      optimalMedFreeEnergy β (a • L) (b • R) hp.disjoint_AB hp.disjoint_BC =
        Real.spinPairGap a b β := by
  have h₁ := s.left.smul (IsSelfAdjoint.all a)
  have h₂ := s.right.smul (IsSelfAdjoint.all b)
  have hl : a • L ∈ supportedOperators X (A ∪ B) := by
    rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ s.left_mem
  have hr : b • R ∈ supportedOperators X (B ∪ C) := by
    rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ s.right_mem
  have hd : (Fintype.card (Config X) : ℝ) ≠ 0 := by positivity
  rw [optimalMedFreeEnergy_of_flat hp h₁ h₂ hl hr β
      (flat s.left s.left_sq s.traces.1 (s.centered hp).1 a β)
      (flat s.right s.right_sq s.traces.2 (s.centered hp).2 b β),
    optimalFreeEnergy_eq_neg_log_trace_exp β (s.hermitian a b),
    optimalFreeEnergy_eq_neg_log_trace_exp β h₁, optimalFreeEnergy_eq_neg_log_trace_exp β h₂,
    (s.hermitian a b).trace_exp_smul_of_sq_eq_one (s.sq_eq_one hab) (s.trace_eq_zero a b),
    smul_smul, smul_smul, s.left.trace_exp_smul_of_sq_eq_one s.left_sq s.traces.1,
    s.right.trace_exp_smul_of_sq_eq_one s.right_sq s.traces.2, neg_mul, neg_mul,
    Real.cosh_neg, Real.cosh_neg, Real.cosh_neg, mul_comm β a, mul_comm β b,
    Real.log_mul hd (Real.cosh_pos _).ne', Real.log_mul hd (Real.cosh_pos _).ne',
    Real.log_mul hd (Real.cosh_pos _).ne', Real.spinPairGap]
  ring

omit [∀ v, Nonempty (X v)] in
/-- Both Gibbs marginals have an explicit effective field. -/
theorem gibbs_marginals (β : ℝ) :
    let ρ := gibbsState β (a • L + b • R)
    regionExpectation (A ∪ B) ρ = gibbsState (Real.effectiveField a β) L ∧
    regionExpectation (B ∪ C) ρ = gibbsState (Real.effectiveField b β) R ∧
    regionExpectation B ρ = (Fintype.card (Config X) : ℝ)⁻¹ • (1 : Op) := by
  have ha : a ^ 2 ≤ 1 := by nlinarith
  have hb : b ^ 2 ≤ 1 := by nlinarith
  dsimp only
  rw [gibbsState_involution (s.hermitian a b) (s.sq_eq_one hab) (s.trace_eq_zero a b),
    gibbsState_involution s.left s.left_sq s.traces.1,
    gibbsState_involution s.right s.right_sq s.traces.2, Real.tanh_effectiveField ha,
    Real.tanh_effectiveField hb]
  simp only [regionExpectation_real_smul, regionExpectation_sub, regionExpectation_one,
    regionExpectation_add, s.left_centered, s.right_centered, (s.centered hp).1, (s.centered hp).2,
    regionExpectation_of_mem_supportedOperators s.left_mem,
    regionExpectation_of_mem_supportedOperators s.right_mem, smul_zero, zero_add, add_zero,
    sub_zero, smul_smul, mul_comm (Real.tanh β), and_self]

/-- Exact Gibbs conditional mutual information for anticommuting bonds. -/
theorem gibbs_cmi (β : ℝ) :
    mixedCMI (gibbsState β (a • L + b • R))
      (gibbsState_isHermitian β (s.hermitian a b)) A B C = Real.spinPairCMI a b β := by
  obtain ⟨hl, hr, he⟩ := s.gibbs_marginals hp hab β
  rw [← Complex.coe_smul (Fintype.card (Config X) : ℝ)⁻¹, Complex.ofReal_inv,
    Complex.ofReal_natCast] at he
  have h := gibbsState_posSemidef β (s.hermitian a b)
  have hh := isHermitian_regionExpectation (D := B) h.isHermitian
  rw [he] at hh
  have he' := (congrArg (fun D ↦ regionExpectation D
    (gibbsState β (a • L + b • R))) hp.inter).trans he
  rw [mixedCMI_eq_entropyDifference hp h (gibbsState_trace β (s.hermitian a b)),
    entropyDifference,
    vonNeumannEntropy_congr hl _ (gibbsState_isHermitian _ s.left),
    vonNeumannEntropy_congr hr _ (gibbsState_isHermitian _ s.right),
    vonNeumannEntropy_congr he' _ hh,
    vonNeumannEntropy_inv_card_smul_one _ rfl Fintype.card_pos hh,
    vonNeumannEntropy_gibbsState_involution s.left s.left_sq s.traces.1,
    vonNeumannEntropy_gibbsState_involution s.right s.right_sq s.traces.2,
    vonNeumannEntropy_gibbsState_involution (s.hermitian a b) (s.sq_eq_one hab)
      (s.trace_eq_zero a b), Real.spinPairCMI]
  ring

/-- Global sharp bounds for both the Gibbs state and the full relaxation. -/
theorem bounds (β : ℝ) :
    let Δ := optimalFreeEnergy β (a • L + b • R) -
      optimalMedFreeEnergy β (a • L) (b • R) hp.disjoint_AB hp.disjoint_BC
    let I := mixedCMI (gibbsState β (a • L + b • R))
      (gibbsState_isHermitian β (s.hermitian a b)) A B C
    a ^ 2 * b ^ 2 * Real.tanh β ^ 4 / 6 ≤ I ∧ I ≤ Δ ∧
      Δ ≤ a ^ 2 * b ^ 2 * β ^ 4 / 6 ∧ Δ - I ≤ a ^ 2 * b ^ 2 * β ^ 6 / 18 := by
  dsimp only
  rw [s.med_gap hp hab, s.gibbs_cmi hp hab]
  obtain ⟨h₁, h₂, h₃⟩ := Real.spinPair_quartic hab β
  exact ⟨h₁, h₂, h₃, Real.spinPair_sixth hab β⟩

/-- Both powers and both coefficients are necessary if neither bond vanishes. -/
theorem sharp :
    let Δ (β : ℝ) := optimalFreeEnergy β (a • L + b • R) -
      optimalMedFreeEnergy β (a • L) (b • R) hp.disjoint_AB hp.disjoint_BC
    let I (β : ℝ) := mixedCMI (gibbsState β (a • L + b • R))
      (gibbsState_isHermitian β (s.hermitian a b)) A B C
    Tendsto (fun β ↦ I β / β ^ 4) (𝓝[≠] 0) (𝓝 (a ^ 2 * b ^ 2 / 6)) ∧
    Tendsto (fun β ↦ Δ β / β ^ 4) (𝓝[≠] 0) (𝓝 (a ^ 2 * b ^ 2 / 6)) ∧
    Tendsto (fun β ↦ (Δ β - I β) / β ^ 6) (𝓝[≠] 0) (𝓝 (a ^ 2 * b ^ 2 / 18)) := by
  simp only [s.med_gap hp hab, s.gibbs_cmi hp hab]
  exact ⟨(Real.tendsto_spinPair_div_fourth hab).1, (Real.tendsto_spinPair_div_fourth hab).2,
    Real.tendsto_spinPair_div_sixth hab⟩

end IsSpinPair

end ManyBody.GlobalMarkov
