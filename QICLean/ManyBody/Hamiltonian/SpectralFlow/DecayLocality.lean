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
import QICLean.Spectral.Filter.FilterLocality
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Dynamics.RapidDecayLocalization
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Locality

/-!
# Locality of the spectral flow for interactions with decaying tails

The generator of the spectral flow and the cutoff are averages of the Heisenberg evolution against
kernels that decay like `e^{-c₀ |t|^β}` with `β = p / (p + 1)`. If the interaction has a decay bound
with the function `e^{-c d^α}`, they are approximated on the neighbourhood of radius `l` of the
support of the operator up to `e^{-c' l^{αβ}}`. If the interaction decays faster than every power of
the distance, the error decays faster than every power of `l`.

## Main results

* `ManyBody.exists_norm_spectralFlowGenerator_sub_le_of_hasDecayBound`: interactions with a
  stretched-exponential decay bound.
* `ManyBody.exists_norm_spectralFlowGenerator_sub_le_of_forall_pow`: interactions that decay faster
  than every power.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Section `sec:lemma`.
* Michalakis and Zwolak, arXiv:1109.1588, Lemma `lemma:local`.
-/

@[expose] public section

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV uX uk

/-- **Locality of the generator and of the cutoff** for an interaction with a stretched-exponential
decay bound: both have the error `‖A‖ (|S| + 1) C e^{-c' l^{α p/(p+1)}}` on the neighbourhood of
radius `l` of the support `S` of `A`. The constants depend on the filter, on the growth of the
spheres and on the interaction parameters, and not on the system. Bachmann, Michalakis, Nachtergaele
and Sims, arXiv:1102.0842, Section `sec:lemma`. -/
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
  obtain ⟨C₁, v, hC₁, hv, hτ⟩ :=
    exists_norm_heisenbergEvolution_sub_graphNeighborhood_le.{uV, uX, uk} Kg kg b₁
  obtain ⟨C₂, c₂, hC₂, hc₂, havg⟩ :=
    exists_norm_spectralFlowGenerator_sub_regionExpectation_le.{uV, uX} hp hδ hv
  refine ⟨(C₁ + 1) * C₂, c₂ * c ^ ((p : ℝ) / (p + 1)), by positivity, by positivity, ?_⟩
  intro V _ _ X _ _ κ _ T G hG Φ b hb0 hb₁ hHerm hb S A hA l
  have h := havg (Φ.isHermitian_hamiltonian hHerm) A (graphNeighborhood G S l)
    (‖A‖ * S.card * C₁) (c * (l : ℝ) ^ α) 0 (by positivity) (by positivity) le_rfl fun t ↦
      (hτ G hG c α hc hα hα1 Φ b hb0 hb₁ hHerm hb S A hA l t).trans_eq (zero_add _).symm
  rw [mul_zero, add_zero, Real.mul_rpow hc.le (by positivity),
    ← Real.rpow_mul (Nat.cast_nonneg l), ← mul_assoc c₂] at h
  have hK : ‖A‖ * S.card * C₁ + ‖A‖ ≤ ‖A‖ * (S.card + 1) * (C₁ + 1) := by
    have h1 : 0 ≤ ‖A‖ * S.card := by positivity
    have h2 : 0 ≤ ‖A‖ * C₁ := by positivity
    linarith
  have hle : (‖A‖ * S.card * C₁ + ‖A‖) *
      (C₂ * Real.exp (-(c₂ * c ^ ((p : ℝ) / (p + 1)) * (l : ℝ) ^ (α * (p / (p + 1)))))) ≤
      ‖A‖ * (S.card + 1) * ((C₁ + 1) * C₂ *
        Real.exp (-(c₂ * c ^ ((p : ℝ) / (p + 1)) * (l : ℝ) ^ (α * (p / (p + 1)))))) := by
    calc _ ≤ ‖A‖ * (S.card + 1) * (C₁ + 1) * (C₂ *
          Real.exp (-(c₂ * c ^ ((p : ℝ) / (p + 1)) * (l : ℝ) ^ (α * (p / (p + 1)))))) := by gcongr
      _ = _ := by ring
  exact ⟨h.1.trans hle, h.2.trans hle⟩

/-- **Locality of the generator and of the cutoff** for an interaction that decays faster than every
power: both have the error `‖A‖ (|S| + 1) F l` on the neighbourhood of radius `l` of the support `S`
of `A`, with a function `F` of rapid decay that depends on the filter, on the growth of the spheres
and on the constants `B q` of the decay bounds, and not on the system. Compare Michalakis and
Zwolak, arXiv:1109.1588, Lemma `lemma:local`. -/
theorem exists_norm_spectralFlowGenerator_sub_le_of_forall_pow {p : ℕ} (hp : 1 ≤ p) {δ : ℝ}
    (hδ : 0 < δ) (Kg : ℝ) (kg : ℕ) (B : ℕ → ℝ) :
    ∃ F : ℕ → ℝ, HasRapidDecay F ∧ (∀ l, 0 ≤ F l) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ Φ : Interaction X T, (∀ k, (Φ.term k).IsHermitian) →
      (∀ q, HasDecayBound G T (fun k ↦ ‖Φ.term k‖) (stretchedDecayFunction 0 1 q) (B q)) →
      ∀ S : Finset V, ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
        ‖spectralFlowGenerator p δ Φ.hamiltonian A -
            regionExpectation (graphNeighborhood G S l)
              (spectralFlowGenerator p δ Φ.hamiltonian A)‖ ≤ ‖A‖ * (S.card + 1) * F l ∧
        ‖filterIntegral p δ Φ.hamiltonian A -
            regionExpectation (graphNeighborhood G S l)
              (filterIntegral p δ Φ.hamiltonian A)‖ ≤ ‖A‖ * (S.card + 1) * F l := by
  obtain ⟨E, hE, hE0, K, v, hK, hv, hτ⟩ :=
    exists_norm_heisenbergEvolution_sub_graphNeighborhood_le_of_forall_pow.{uV, uX, uk} Kg kg B
  obtain ⟨C, c, hC, hc, havg⟩ :=
    exists_norm_spectralFlowGenerator_sub_regionExpectation_le.{uV, uX} hp hδ hv
  set β : ℝ := (p : ℝ) / (p + 1) with hβ
  have hrap : HasRapidDecay fun l : ℕ ↦ Real.exp (-(c * (1 / 3) ^ β * (l.sqrt : ℝ) ^ β)) :=
    (hasRapidDecay_exp_rpow (c := c * (1 / 3) ^ β) (by positivity)
      (kernelExponent_pos hp)).comp_sqrt
  refine ⟨fun l ↦ (K + 1) * C * Real.exp (-(c * (1 / 3) ^ β * (l.sqrt : ℝ) ^ β)) + C * E l,
    (hrap.const_mul _).add (hE.const_mul C),
    fun l ↦ add_nonneg (by positivity) (mul_nonneg hC.le (hE0 l)), ?_⟩
  intro V _ _ X _ _ κ _ T G hG Φ hHerm hB S A hA l
  have hEl := hE0 l
  have h := havg (Φ.isHermitian_hamiltonian hHerm) A (graphNeighborhood G S l)
    (‖A‖ * (S.card + 1) * K) ((l.sqrt : ℝ) / 3) (‖A‖ * (S.card + 1) * E l) (by positivity)
    (by positivity) (by positivity) fun t ↦
      (hτ G hG Φ hHerm hB S A hA l t).trans_eq (by ring)
  rw [show (l.sqrt : ℝ) / 3 = 1 / 3 * l.sqrt by ring, Real.mul_rpow (by norm_num) (by positivity),
    ← mul_assoc c] at h
  have hle : (‖A‖ * (S.card + 1) * K + ‖A‖) *
      (C * Real.exp (-(c * (1 / 3) ^ β * (l.sqrt : ℝ) ^ β))) + C * (‖A‖ * (S.card + 1) * E l) ≤
      ‖A‖ * (S.card + 1) *
        ((K + 1) * C * Real.exp (-(c * (1 / 3) ^ β * (l.sqrt : ℝ) ^ β)) + C * E l) := by
    have h1 : ‖A‖ ≤ ‖A‖ * (S.card + 1) := le_mul_of_one_le_right (norm_nonneg A) (by simp)
    calc _ ≤ (‖A‖ * (S.card + 1) * K + ‖A‖ * (S.card + 1)) *
          (C * Real.exp (-(c * (1 / 3) ^ β * (l.sqrt : ℝ) ^ β))) +
            C * (‖A‖ * (S.card + 1) * E l) := by gcongr
      _ = _ := by ring
  exact ⟨h.1.trans hle, h.2.trans hle⟩

end ManyBody
