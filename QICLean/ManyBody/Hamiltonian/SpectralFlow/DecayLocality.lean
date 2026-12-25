/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator
public import QICLean.ManyBody.Sites.RegionExpectation
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Dynamics.Interaction
import QICLean.Spectral.Filter.KernelLocality
import QICLean.Spectral.Filter.FilterLocality
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.Analysis.FilterFunction.FlowKernelDecay

/-!
# Locality of the spectral flow for interactions with decaying tails

The average `∫ f(t) τ_t(A) dt` of the Heisenberg evolution against a function `f` with
stretched-exponential decay `e^{-c₀ |t|^β}` is approximated on the neighbourhood of radius `l` of
the support of `A` up to `e^{-c' l^{αβ}}`, when the interaction has a decay bound with the function
`e^{-c d^α}`. The generator of the spectral flow and the cutoff are the cases of the two kernels,
with `β = p / (p + 1)`.

## Main results

* `ManyBody.exists_norm_heisenbergAverage_sub_le_of_hasDecayBound`: a general function `f`.
* `ManyBody.exists_norm_spectralFlowGenerator_sub_le_of_hasDecayBound`: the generator and the
  cutoff.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Section `sec:lemma`.
-/

@[expose] public section

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV uX uk

/-- **Locality of an average of the Heisenberg evolution** for an interaction with a
stretched-exponential decay bound. The constants depend on the bound `C₀ e^{-c₀ |t|^β}` of the
function `f`, on the growth of the spheres and on the bound `b₁` of the strengths, and not on the
system or on the rate `c`. -/
theorem exists_norm_heisenbergAverage_sub_le_of_hasDecayBound {β C₀ c₀ : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (Kg : ℝ) (kg : ℕ) (b₁ : ℝ) :
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧ ∀ {c α : ℝ}, 0 < c → 0 < α → α ≤ 1 →
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : Interaction X T) (b : ℝ), 0 ≤ b → b ≤ b₁ → (∀ k, (Φ.term k).IsHermitian) →
      HasDecayBound G T (fun k ↦ ‖Φ.term k‖) (stretchedDecayFunction c α (kg + 2)) b →
      ∀ f : ℝ → ℝ, (∀ t, |f t| ≤ C₀ * Real.exp (-(c₀ * |t| ^ β))) →
      ∀ S : Finset V, ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
        ‖heisenbergAverage f Φ.hamiltonian A -
            regionExpectation (graphNeighborhood G S l) (heisenbergAverage f Φ.hamiltonian A)‖ ≤
          ‖A‖ * (S.card + 1) * (C * Real.exp (-(c' * (c * (l : ℝ) ^ α) ^ β))) := by
  obtain ⟨C₁, v, hC₁, hv, hτ⟩ :=
    exists_norm_heisenbergEvolution_sub_graphNeighborhood_le.{uV, uX, uk} Kg kg b₁
  obtain ⟨C₂, c₂, hC₂, hc₂, havg⟩ :=
    exists_norm_map_integral_smul_le.{max uV uX, max uV uX} hβ hβ1 hC₀ hc₀ hv
  refine ⟨(C₁ + 2) * C₂, c₂, by positivity, hc₂, ?_⟩
  intro c α hc hα hα1 V _ _ X _ _ κ _ T G hG Φ b hb0 hb₁ hHerm hb f hf S A hA l
  set D := graphNeighborhood G S l with hD
  -- the part of an operator outside `D`
  let L : Matrix (Config X) (Config X) ℂ →L[ℝ] Matrix (Config X) (Config X) ℂ :=
    (ContinuousLinearMap.id ℂ _ - regionExpectationCLM (X := X) D).restrictScalars ℝ
  have hL (B : Matrix (Config X) (Config X) ℂ) : L B = B - regionExpectation D B := rfl
  have hH : Φ.hamiltonian.IsHermitian := Φ.isHermitian_hamiltonian hHerm
  have h := havg hf (fun t ↦ heisenbergEvolution Φ.hamiltonian t A) L (a := 2 * ‖A‖)
    (K := ‖A‖ * S.card * C₁) (m := c * (l : ℝ) ^ α) (by positivity) (by positivity)
    (fun t ↦ by
      rw [hL, two_mul]
      have h1 := norm_heisenbergEvolution hH t A
      exact (norm_sub_le _ _).trans (add_le_add h1.le ((norm_regionExpectation_le _).trans h1.le)))
    (fun t ↦ hτ hc hα hα1 G hG Φ b hb0 hb₁ hHerm hb S A hA l t)
  refine h.trans ?_
  have hK : ‖A‖ * S.card * C₁ + 2 * ‖A‖ ≤ ‖A‖ * (S.card + 1) * (C₁ + 2) := by
    have h1 : 0 ≤ ‖A‖ * S.card := by positivity
    have h2 : 0 ≤ ‖A‖ * C₁ := by positivity
    linarith
  calc _ ≤ ‖A‖ * (S.card + 1) * (C₁ + 2) *
        (C₂ * Real.exp (-(c₂ * (c * (l : ℝ) ^ α) ^ β))) := by gcongr
    _ = _ := by ring

/-- **Locality of the generator and of the cutoff** for an interaction with a stretched-exponential
decay bound: both have the error `‖A‖ (|S| + 1) C e^{-c' l^{α p/(p+1)}}` on the neighbourhood of
radius `l` of the support `S` of `A`. Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842,
Section `sec:lemma`. -/
theorem exists_norm_spectralFlowGenerator_sub_le_of_hasDecayBound {p : ℕ} (hp : 1 ≤ p) {δ : ℝ}
    (hδ : 0 < δ) (Kg : ℝ) (kg : ℕ) (b₁ : ℝ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : Interaction X T) (b : ℝ), 0 ≤ b → b ≤ b₁ → (∀ k, (Φ.term k).IsHermitian) →
      HasDecayBound G T (fun k ↦ ‖Φ.term k‖) (stretchedDecayFunction c α (kg + 2)) b →
      ∀ S : Finset V, ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
        ‖spectralFlowGenerator p δ Φ.hamiltonian A -
            regionExpectation (graphNeighborhood G S l)
              (spectralFlowGenerator p δ Φ.hamiltonian A)‖ ≤
          ‖A‖ * (S.card + 1) * (C * Real.exp (-(c' * (l : ℝ) ^ (α * (p / (p + 1)))))) ∧
        ‖filterIntegral p δ Φ.hamiltonian A -
            regionExpectation (graphNeighborhood G S l)
              (filterIntegral p δ Φ.hamiltonian A)‖ ≤
          ‖A‖ * (S.card + 1) * (C * Real.exp (-(c' * (l : ℝ) ^ (α * (p / (p + 1)))))) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hW⟩ := exists_abs_spectralFlowKernel_le_exp hp hδ
  obtain ⟨C₂, c₂, hC₂, hc₂, hw⟩ := exists_abs_spectralKernel_le_exp hp hδ
  -- one bound for the two kernels
  have hle {C' c' t : ℝ} (hC' : C' ≤ max C₁ C₂) (hc' : min c₁ c₂ ≤ c') :
      C' * Real.exp (-(c' * |t| ^ ((p : ℝ) / (p + 1)))) ≤
        max C₁ C₂ * Real.exp (-(min c₁ c₂ * |t| ^ ((p : ℝ) / (p + 1)))) := by
    have : 0 ≤ |t| ^ ((p : ℝ) / (p + 1)) := Real.rpow_nonneg (abs_nonneg t) _
    gcongr
  obtain ⟨C, c', hC, hc', h⟩ := exists_norm_heisenbergAverage_sub_le_of_hasDecayBound.{uV, uX, uk}
    (kernelExponent_pos hp) (kernelExponent_le_one p) (hC₁.le.trans (le_max_left C₁ C₂))
    (lt_min hc₁ hc₂) Kg kg b₁
  refine ⟨C, c' * c ^ ((p : ℝ) / (p + 1)), hC, by positivity, ?_⟩
  intro V _ _ X _ _ κ _ T G hG Φ b hb0 hb₁ hHerm hb S A hA l
  have hpow : c' * c ^ ((p : ℝ) / (p + 1)) * (l : ℝ) ^ (α * (p / (p + 1))) =
      c' * (c * (l : ℝ) ^ α) ^ ((p : ℝ) / (p + 1)) := by
    rw [Real.mul_rpow hc.le (by positivity), Real.rpow_mul (Nat.cast_nonneg l), mul_assoc]
  rw [hpow]
  refine ⟨h hc hα hα1 G hG Φ b hb0 hb₁ hHerm hb _
    (fun t ↦ (hW t).trans (hle (le_max_left _ _) (min_le_left _ _))) S A hA l, ?_⟩
  rw [filterIntegral_eq_heisenbergAverage]
  exact h hc hα hα1 G hG Φ b hb0 hb₁ hHerm hb _
    (fun t ↦ (hw t).trans (hle (le_max_right _ _) (min_le_right _ _))) S A hA l

end ManyBody
