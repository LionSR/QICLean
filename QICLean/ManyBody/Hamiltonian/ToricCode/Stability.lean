/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Hamiltonian.ToricCode.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import QICLean.ManyBody.Hamiltonian.Stability.Commuting
import QICLean.Spectral.Projection.SpectralPatch

/-!
# Stability of the toric code

The Hamiltonian `H₀` of the toric code on the `L × L` torus has a fourfold degenerate ground state
and a gap one. Let `V = ∑_{x, r} V_{x,r}` be a perturbation with a Hermitian term `V_{x,r}` on the
box of radius `r` about every vertex `x`, of norm at most `J f r` with `f` of stretched-exponential
decay. If `J` is below a threshold that does not depend on `L`, then on every large torus `H₀ + V`
has exactly four eigenvalues in an interval whose width tends to zero as `L → ∞`, and all other
eigenvalues lie at least `1 / 2` above the centre of this interval.

## Main results

* `ManyBody.ToricCode.exists_stability` — the statement with the projection onto the four states.
* `ManyBody.ToricCode.exists_stability_eigenvalues` — the statement for the eigenvalues.
* `ManyBody.ToricCode.exists_stability_of_exp_decay` — exponentially decaying perturbations.

## References

* Bravyi, Hastings and Michalakis, arXiv:1001.0344, Theorem `thm:main` and Section
  `subs:stabilizer`.
* Michalakis and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace ManyBody.ToricCode

/-- A stretched exponential decays at the same rate after a shift of the radius by one. -/
private theorem hasStretchedDecay_shift {f : ℕ → ℝ} {C c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hα1 : α ≤ 1) (hf : HasStretchedDecay f C c α) (hf0 : ∀ r, 0 ≤ f r) :
    HasStretchedDecay (fun r ↦ f (r - 1)) (C * Real.exp c) c α := fun r ↦ by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((hf0 0).trans (hf 0)) (Real.exp_pos _)
  refine (hf (r - 1)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  have h1 : (r : ℝ) ≤ ((r - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : r ≤ r - 1 + 1)
  have h2 : (r : ℝ) ^ α ≤ ((r - 1 : ℕ) : ℝ) ^ α + 1 := by
    calc (r : ℝ) ^ α ≤ (((r - 1 : ℕ) : ℝ) + 1) ^ α := by gcongr
      _ ≤ ((r - 1 : ℕ) : ℝ) ^ α + 1 ^ α :=
        Real.rpow_add_le_add_rpow (Nat.cast_nonneg _) zero_le_one hα.le hα1
      _ = _ := by rw [Real.one_rpow]
  nlinarith

/-- The perturbation as an interaction on the balls of the graph of the edges. The box of radius
`r` about `x` lies in the ball of radius `r + 1` about the edge `(x, 0)`. -/
private noncomputable def boxInteraction {L N : ℕ} [NeZero L]
    (V : ZMod L × ZMod L → Fin N → Matrix (Qubit L → ZMod 2) (Qubit L → ZMod 2) ℂ)
    (hV : ∀ x (r : Fin N), V x r ∈ supportedOperators (fun _ : Qubit L ↦ ZMod 2) (box x r)) :
    Interaction (fun _ : Qubit L ↦ ZMod 2)
      (fun k : Qubit L × Fin (N + 1) ↦ graphBall (edgeGraph L) k.1 (k.2 : ℕ)) where
  term k := if k.1.2 = 0 then Fin.cases 0 (fun r ↦ V k.1.1 r) k.2 else 0
  mem k := by
    obtain ⟨⟨x, d⟩, r⟩ := k
    dsimp only
    split_ifs
    · cases r using Fin.cases with
      | zero => exact zero_mem _
      | succ r =>
        refine supportedOperators_mono ((box_mono x (Nat.le_succ r)).trans ?_) (hV x r)
        exact box_subset_graphBall (x, d) (by simp)
    · exact zero_mem _

private theorem hamiltonian_boxInteraction {L N : ℕ} [NeZero L]
    (V : ZMod L × ZMod L → Fin N → Matrix (Qubit L → ZMod 2) (Qubit L → ZMod 2) ℂ)
    (hV : ∀ x (r : Fin N), V x r ∈ supportedOperators (fun _ : Qubit L ↦ ZMod 2) (box x r)) :
    (boxInteraction V hV).hamiltonian = ∑ x, ∑ r, V x r := by
  simp [LocalInteraction.hamiltonian, boxInteraction, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- **Stability of the toric code.** Let `f ≥ 0` decay like a stretched exponential. There are a
threshold `J₀ > 0`, a function `ε` with `ε L → 0`, and a size `L₀` such that the following holds on
the `L × L` torus for every `L ≥ L₀`. Let `V_{x,r}` be Hermitian operators on the boxes of radius
`r` about the vertices `x`, with `‖V_{x,r}‖ ≤ J f r` and `J ≤ J₀`. Then there are an orthogonal
projection `P` of rank four that commutes with `H = H₀ + ∑_{x,r} V_{x,r}` and an energy `e` such
that `H` is within `ε L` of `e` on the range of `P`, and `H ≥ e + 1 / 2` on its orthogonal
complement. Bravyi, Hastings and Michalakis, arXiv:1001.0344, Theorem `thm:main`, for the toric
code.

**Scope restriction (lowest band):** The source also describes the bands of the spectrum above the
lowest one, and gives the rate at which `ε L` tends to zero. See
`docs/paper-gaps/bhm10_lowest_band.tex`. -/
theorem exists_stability {f : ℕ → ℝ} {Cf cf α : ℝ} (hcf : 0 < cf) (hα : 0 < α) (hα1 : α ≤ 1)
    (hf : HasStretchedDecay f Cf cf α) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (𝓝 0) ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (N : ℕ)
        (V : ZMod L × ZMod L → Fin N → Matrix (Qubit L → ZMod 2) (Qubit L → ZMod 2) ℂ) (J : ℝ),
        0 ≤ J → J ≤ J₀ →
        (∀ x (r : Fin N), V x r ∈ supportedOperators (fun _ : Qubit L ↦ ZMod 2) (box x r)) →
        (∀ x r, (V x r).IsHermitian) → (∀ x (r : Fin N), ‖V x r‖ ≤ J * f r) →
        ∃ (P : Matrix (Qubit L → ZMod 2) (Qubit L → ZMod 2) ℂ) (e : ℝ), IsStarProjection P ∧
          P.trace = 4 ∧ Commute (hamiltonian L + ∑ x, ∑ r, V x r) P ∧
          ‖(hamiltonian L + ∑ x, ∑ r, V x r - (e : ℂ) • 1) * P‖ ≤ ε L ∧
          ((e + 1 / 2 : ℝ) : ℂ) • (1 - P) ≤ (hamiltonian L + ∑ x, ∑ r, V x r) * (1 - P) := by
  obtain ⟨J₀, hJ₀, ε, hε, M₀, h⟩ := exists_gap_stability_of_commute.{0, 0, 0} 1 18 1 18 50 2 hcf hα
    hα1 (hasStretchedDecay_shift hcf hα hα1 hf hf0) fun r ↦ hf0 (r - 1)
  -- the linear size is the largest `M` with `4 M + 2 ≤ L`
  refine ⟨J₀, hJ₀, fun L ↦ ε ((L - 2) / 4), hε.comp ?_, 4 * M₀ + 2, ?_⟩
  · refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop (4 * b + 2)] with L hL
    omega
  intro L _ hL N V J hJ hJ1 hV hVh hVn
  set M := (L - 2) / 4 with hM
  have hcard : (Fintype.card (Qubit L) : ℝ) ≤ 50 * ((M : ℝ) + 1) ^ 2 := by
    have h1 : (L : ℝ) ≤ 5 * ((M : ℝ) + 1) := by exact_mod_cast (by omega : L ≤ 5 * (M + 1))
    have h2 : Fintype.card (Qubit L) = 2 * L ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin]; ring
    rw [h2]; push_cast
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  obtain ⟨P, e, hP, hc, htr, h1, h2⟩ := h (edgeGraph L) (interaction L)
    (isUniformlyLocal_interaction (by omega)) isStarProjection_cssInteraction_term
    commute_interaction_term (zeroSpace_interaction_ne_bot L) M (by omega) hcard
    (fun u r l hr hl _ O hO ↦ exists_compression (by omega) hl u hO) (N + 1) (boxInteraction V hV)
    J hJ hJ1 (fun k ↦ by
      obtain ⟨⟨x, d⟩, r⟩ := k
      dsimp only [boxInteraction]
      split_ifs
      · cases r using Fin.cases with
        | zero => exact isHermitian_zero
        | succ r => exact hVh x r
      · exact isHermitian_zero) fun k ↦ by
      obtain ⟨⟨x, d⟩, r⟩ := k
      have h0 : 0 ≤ J * f ((r : ℕ) - 1) := mul_nonneg hJ (hf0 _)
      dsimp only [boxInteraction]
      split_ifs
      · cases r using Fin.cases with
        | zero => simpa using h0
        | succ r => simpa using hVn x r
      · simpa using h0
  rw [hamiltonian_interaction, hamiltonian_boxInteraction] at hc h1 h2
  exact ⟨P, e, hP, htr.trans (trace_regionGroundProjection L), hc, h1, h2⟩

/-- The toric code Hamiltonian is Hermitian. -/
theorem isHermitian_hamiltonian (L : ℕ) [NeZero L] : (hamiltonian L).IsHermitian := by
  rw [← hamiltonian_interaction]
  exact Interaction.isHermitian_hamiltonian fun i ↦
    (isStarProjection_cssInteraction_term i).isSelfAdjoint

/-- **Stability of the fourfold degeneracy and of the gap of the toric code.** Under the hypotheses
of `exists_stability`, on every large torus the perturbed Hamiltonian has exactly four eigenvalues,
counted with multiplicity, within `ε L` of some energy `e`, and all other eigenvalues are at least
`e + 1 / 2`. Bravyi, Hastings and Michalakis, arXiv:1001.0344, Theorem `thm:main`, for the toric
code.

**Scope restriction (lowest band):** see `exists_stability` and
`docs/paper-gaps/bhm10_lowest_band.tex`. -/
theorem exists_stability_eigenvalues {f : ℕ → ℝ} {Cf cf α : ℝ} (hcf : 0 < cf) (hα : 0 < α)
    (hα1 : α ≤ 1) (hf : HasStretchedDecay f Cf cf α) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (𝓝 0) ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (N : ℕ)
        (V : ZMod L × ZMod L → Fin N → Matrix (Qubit L → ZMod 2) (Qubit L → ZMod 2) ℂ) (J : ℝ),
        0 ≤ J → J ≤ J₀ →
        (∀ x (r : Fin N), V x r ∈ supportedOperators (fun _ : Qubit L ↦ ZMod 2) (box x r)) →
        (∀ x r, (V x r).IsHermitian) → (∀ x (r : Fin N), ‖V x r‖ ≤ J * f r) →
        ∃ (hH : (hamiltonian L + ∑ x, ∑ r, V x r).IsHermitian) (e : ℝ),
          (Finset.univ.filter fun i ↦ |hH.eigenvalues i - e| ≤ ε L).card = 4 ∧
          ∀ i, |hH.eigenvalues i - e| ≤ ε L ∨ e + 1 / 2 ≤ hH.eigenvalues i := by
  obtain ⟨J₀, hJ₀, ε, hε, L₀, h⟩ := exists_stability hcf hα hα1 hf hf0
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp
    (hε.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨J₀, hJ₀, ε, hε, max L₀ L₁, fun L _ hL N V J hJ hJ1 hV hVh hVn ↦ ?_⟩
  obtain ⟨P, e, hP, htr, hc, h1, h2⟩ := h L ((le_max_left _ _).trans hL) N V J hJ hJ1 hV hVh hVn
  have hH : (hamiltonian L + ∑ x, ∑ r, V x r).IsHermitian :=
    (isHermitian_hamiltonian L).add (isSelfAdjoint_sum _ fun x _ ↦
      isSelfAdjoint_sum _ fun r _ ↦ (hVh x r).isSelfAdjoint)
  have hε1 := hL₁ L ((le_max_right _ _).trans hL)
  refine ⟨hH, e, ?_, hH.eigenvalues_of_patch hP hc h1 h2 hε1⟩
  exact_mod_cast (hH.card_eigenvalues_of_patch hP hc h1 h2 hε1).trans htr

/-- **Stability of the toric code under exponentially decaying perturbations**, the class of
perturbations `‖V_{x,r}‖ ≤ J e^{-μ r}` of Bravyi, Hastings and Michalakis, arXiv:1001.0344, Theorem
`thm:main`.

**Scope restriction (lowest band):** see `exists_stability` and
`docs/paper-gaps/bhm10_lowest_band.tex`. -/
theorem exists_stability_of_exp_decay {μ : ℝ} (hμ : 0 < μ) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (𝓝 0) ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (N : ℕ)
        (V : ZMod L × ZMod L → Fin N → Matrix (Qubit L → ZMod 2) (Qubit L → ZMod 2) ℂ) (J : ℝ),
        0 ≤ J → J ≤ J₀ →
        (∀ x (r : Fin N), V x r ∈ supportedOperators (fun _ : Qubit L ↦ ZMod 2) (box x r)) →
        (∀ x r, (V x r).IsHermitian) → (∀ x (r : Fin N), ‖V x r‖ ≤ J * Real.exp (-(μ * r))) →
        ∃ (hH : (hamiltonian L + ∑ x, ∑ r, V x r).IsHermitian) (e : ℝ),
          (Finset.univ.filter fun i ↦ |hH.eigenvalues i - e| ≤ ε L).card = 4 ∧
          ∀ i, |hH.eigenvalues i - e| ≤ ε L ∨ e + 1 / 2 ≤ hH.eigenvalues i :=
  exists_stability_eigenvalues (f := fun r ↦ Real.exp (-(μ * r))) (Cf := 1) (α := 1) hμ one_pos
    le_rfl (fun r ↦ by simp) fun r ↦ (Real.exp_pos _).le

end ManyBody.ToricCode
