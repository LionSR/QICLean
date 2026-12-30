/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.HighTemperature
public import QICLean.ManyBody.Entropy.GibbsMarkov.RelaxationError
public import QICLean.ManyBody.Entropy.GibbsMarkov.ResidualBound
public import QICLean.ManyBody.Entropy.GibbsMarkov.ProfileDecay

/-!
# The Markov entropy relaxation agrees through fifth order

For any split interaction, optimizing over all consistent marginal
pairs changes the Gibbs conditional information by at most
`(81/2) β⁶ ‖H-c1‖⁶` for every real center `c`. Consequently both
have the same fourth-order coefficient. All temperatures are allowed
in the finite bound.
-/

@[expose] public section

open Filter Topology Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A B C : Finset V}
    {L R H ρ : Matrix (Config X) (Config X) ℂ}
local notation "Mat" D => Matrix (RegionConfig X D) (RegionConfig X D) ℂ

variable (hp : IsTripartition A B C)
include hp

section Split

variable (hh : (L + R).IsHermitian)
    (hl : L ∈ supportedOperators X (A ∪ B)) (hr : R ∈ supportedOperators X (B ∪ C))
include hh hl hr

/-- **Sixth-order discrepancy** between the relaxed free energy gap and the
Gibbs conditional information. The energy origin is arbitrary. -/
theorem med_gap_sub_mixedCMI_le_sixth (β c : ℝ) :
    let δ := optimalFreeEnergy β (L + R) -
      optimalMedFreeEnergy β L R hp.disjoint_AB hp.disjoint_BC -
      mixedCMI (gibbsState β (L + R)) (gibbsState_isHermitian β hh) A B C
    0 ≤ δ ∧ δ ≤ 81 / 2 * β ^ 6 * ‖L + R - c • 1‖ ^ 6 := by
  have hs : jointFluctuation (A ∪ B) (B ∪ C) ((-β) • (L + R)) = 0 := by
    rw [smul_add, ← Complex.coe_smul, ← Complex.coe_smul (-β) R]
    exact jointFluctuation_eq_zero_iff.mpr
      ⟨_, Subalgebra.smul_mem _ hl _, _, Subalgebra.smul_mem _ hr _, rfl⟩
  have he := norm_logResidual_le_shift (hh.smul (IsSelfAdjoint.all (-β))) hs (-β * c)
  rw [mul_smul, ← smul_sub, norm_smul, norm_neg, Real.norm_eq_abs] at he
  obtain ⟨ha, hb⟩ := med_gap_sub_mixedCMI_bounds hp hh hl hr β
  refine ⟨ha, hb.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) he 2) (by norm_num : (0 : ℝ) ≤ 9 / 2)).trans_eq ?_)⟩
  rw [mul_pow, ← pow_mul, mul_pow, show 3 * 2 = 6 by decide, Even.pow_abs (by decide : Even 6)]
  ring

/-- Away from equilibrium the information is controlled by its Gibbs
value, the relative entropy and the same uniform sixth-order remainder. -/
theorem mixedCMI_le_relativeEntropy_add_gibbs_add_sixth (β c : ℝ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    mixedCMI ρ hρ.isHermitian A B C ≤ quantumRelativeEntropy ρ (gibbsState β (L + R)) +
      mixedCMI (gibbsState β (L + R)) (gibbsState_isHermitian β hh) A B C +
        81 / 2 * β ^ 6 * ‖L + R - c • 1‖ ^ 6 := by
  linarith only [mixedCMI_sub_relativeEntropy_le_med_gap hp.disjoint_AB hp.disjoint_BC
    β hh hl hr hρ ht, (med_gap_sub_mixedCMI_le_sixth hp hh hl hr β c).2]

/-- **Exact quartic coefficient of the full Markov relaxation.** No
stationarity or compatibility assumption on optimizers is needed. -/
theorem tendsto_med_gap_div_fourth :
    let K := centeredCommutator (A ∪ B) (B ∪ C) (L + R)
    Tendsto (fun β : ℝ ↦ (optimalFreeEnergy β (L + R) -
      optimalMedFreeEnergy β L R hp.disjoint_AB hp.disjoint_BC) / β ^ 4) (𝓝[≠] 0)
      (𝓝 ((Kᴴ * K).trace.re / (24 * Fintype.card (Config X)))) := by
  have hs := tendsto_gibbsState_mixedCMI_div_fourth hp hh
    (jointFluctuation_eq_zero_iff.mpr ⟨_, hl, _, hr, rfl⟩)
  have hc : Continuous (fun β : ℝ ↦ 81 / 2 * β ^ 2 * ‖L + R‖ ^ 6) := by fun_prop
  have hz : Tendsto (fun β : ℝ ↦ 81 / 2 * β ^ 2 * ‖L + R‖ ^ 6)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using hc.continuousWithinAt (x := 0) (s := ({0}ᶜ : Set ℝ)) |>.tendsto
  have hu := hs.add hz
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hu ?_ ?_
  · exact Eventually.of_forall fun β ↦ div_le_div_of_nonneg_right
      (sub_nonneg.mp (med_gap_sub_mixedCMI_le_sixth hp hh hl hr β 0).1) (by positivity)
  filter_upwards [self_mem_nhdsWithin] with β hβ
  change β ≠ 0 at hβ
  have he := (med_gap_sub_mixedCMI_le_sixth hp hh hl hr β 0).2
  rw [zero_smul, sub_zero] at he
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity : 0 < β ^ 4)]
  exact he.trans_eq (by ring)

end Split

variable {ι : Type*} [Fintype ι] {S : ι → Finset V} {Φ : Interaction X S}
    (hh : ∀ i, (Φ.term i).IsHermitian) (hsplit : ∀ i, S i ⊆ A ∪ B ∨ S i ⊆ B ∪ C)
include hh hsplit

/-- The same coefficient holds for any separated interaction hypergraph. -/
theorem tendsto_medGap_div_fourth :
    let K := centeredCommutator (A ∪ B) (B ∪ C) Φ.hamiltonian
    Tendsto (fun β : ℝ ↦ medGap hp β Φ / β ^ 4) (𝓝[≠] 0)
      (𝓝 ((Kᴴ * K).trace.re / (24 * Fintype.card (Config X)))) := by
  obtain ⟨he, hl, hr, hL, hR⟩ := split_hamiltonian_props Φ hh hsplit
  have ht := tendsto_med_gap_div_fourth hp (hL.add hR) hl hr
  rw [he] at ht
  exact ht

/-- Exact Gibbs coefficient for the same interaction, including
arbitrary terms entirely inside the overlap. -/
theorem tendsto_interaction_mixedCMI_div_fourth :
    let K := centeredCommutator (A ∪ B) (B ∪ C) Φ.hamiltonian
    Tendsto (fun β : ℝ ↦ mixedCMI (gibbsState β Φ.hamiltonian)
      (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A B C / β ^ 4)
      (𝓝[≠] 0) (𝓝 ((Kᴴ * K).trace.re / (24 * Fintype.card (Config X)))) := by
  obtain ⟨he, hl, hr, _⟩ := split_hamiltonian_props Φ hh hsplit
  exact tendsto_gibbsState_mixedCMI_div_fourth hp (Φ.isHermitian_hamiltonian hh)
    (jointFluctuation_eq_zero_iff.mpr ⟨_, hl, _, hr, he.symm⟩)

end ManyBody.GlobalMarkov
