/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator
public import QICLean.ManyBody.Sites.RegionExpectation
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.Spectral.Filter.KernelLocality
import QICLean.Spectral.Filter.FilterLocality
import QICLean.ManyBody.Dynamics.GraphLocalization
import QICLean.Analysis.FilterFunction.FlowKernelDecay

/-!
# Locality of the generator of the spectral flow

If the Heisenberg evolution of `A` is approximated by its region expectation onto `D` up to
`K e^{v|t| - m}`, then its average `∫ f(t) τ_t(A) dt` against a function `f` that decays like
`e^{-c₀ |t|^β}` is approximated by its own region expectation up to `(K + ‖A‖) C e^{-c m^β}`. The
generator of the spectral flow is the case `f = W` with `β = p / (p + 1)`. For an interaction of
bounded range on a graph with spheres of polynomial size, the Lieb–Robinson bound supplies the
hypothesis with `D` the neighbourhood of radius `l` of the support of `A` and `m = l / 2`. The
constants depend on the parameters of the interaction and not on the number of sites.

The statement for the average against the even kernel is
`SpectralFilter.norm_filterIntegral_sub_map_le_filterLocalityConst_mul`.

## Main results

* `ManyBody.exists_norm_heisenbergAverage_sub_regionExpectation_le` — locality of an average from
  a propagation bound.
* `ManyBody.exists_norm_spectralFlowGenerator_sub_graphNeighborhood_le` — the case of an
  interaction of bounded range on a graph.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Section `sec:lemma`.
-/

@[expose] public section

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV uX uk

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The part `A - E_D(A)` of an operator outside a region, as a continuous real-linear map. -/
private noncomputable def outsidePart (D : Finset V) :
    Matrix (Config X) (Config X) ℂ →L[ℝ] Matrix (Config X) (Config X) ℂ :=
  (ContinuousLinearMap.id ℂ _ - regionExpectationCLM (X := X) D).restrictScalars ℝ

private theorem outsidePart_apply (D : Finset V) (A : Matrix (Config X) (Config X) ℂ) :
    outsidePart D A = A - regionExpectation D A := rfl

private theorem norm_outsidePart_le (D : Finset V) (A : Matrix (Config X) (Config X) ℂ) :
    ‖outsidePart D A‖ ≤ 2 * ‖A‖ := by
  rw [outsidePart_apply, two_mul]
  exact (norm_sub_le _ _).trans (by gcongr; exact norm_regionExpectation_le A)

/-- **Locality of an average from a propagation bound with velocity `v`.** The average is taken
against a function `f` with `|f t| ≤ C₀ e^{-c₀ |t|^β}`, and the constants depend only on this bound
and on `v`. Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, the use of Assumption
`ass:unilrb` in Section `sec:lemma`. -/
theorem exists_norm_heisenbergAverage_sub_regionExpectation_le {β C₀ c₀ v : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (hv : 0 < v) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {H : Matrix (Config X) (Config X) ℂ},
      H.IsHermitian → ∀ f : ℝ → ℝ, (∀ t, |f t| ≤ C₀ * Real.exp (-(c₀ * |t| ^ β))) →
      ∀ (A : Matrix (Config X) (Config X) ℂ) (D : Finset V) (K m : ℝ), 0 ≤ K → 0 ≤ m →
      (∀ t : ℝ, ‖heisenbergEvolution H t A - regionExpectation D (heisenbergEvolution H t A)‖ ≤
        K * Real.exp (v * |t| - m)) →
      ‖heisenbergAverage f H A - regionExpectation D (heisenbergAverage f H A)‖ ≤
        (K + ‖A‖) * (C * Real.exp (-(c * m ^ β))) := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    exists_norm_map_integral_smul_le.{max uV uX, max uV uX} hβ hβ1 hC₀ hc₀ hv
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  intro V _ _ X _ _ H hH f hf A D K m hK hm hτ
  refine (h hf (fun t ↦ heisenbergEvolution H t A) (outsidePart D) (a := 2 * ‖A‖) hK hm
    (fun t ↦ (norm_outsidePart_le D _).trans_eq (by rw [norm_heisenbergEvolution hH])) hτ).trans ?_
  have : 0 ≤ C * Real.exp (-(c * m ^ β)) := by positivity
  nlinarith [mul_nonneg hK this]

/-- **Locality of the generator for an interaction of bounded range.** The generator `D(H, A)` of an
operator `A` on a region `S` of at most `vR` sites is approximated by its region expectation onto
the neighbourhood of radius `l` of `S` up to `‖A‖ C e^{-c l^{p/(p+1)}}`. The constants depend on the
listed parameters only. Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842,
Section `sec:lemma`, for interactions of bounded range. -/
theorem exists_norm_spectralFlowGenerator_sub_graphNeighborhood_le {p : ℕ} (hp : 1 ≤ p) {δ : ℝ}
    (hδ : 0 < δ) (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
      (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
      (∀ i, (Φ.term i).IsHermitian) → ∀ S : Finset V, S.card ≤ vR →
      ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
        ‖spectralFlowGenerator p δ Φ.hamiltonian A -
            regionExpectation (graphNeighborhood G S l)
              (spectralFlowGenerator p δ Φ.hamiltonian A)‖ ≤
          ‖A‖ * (C * Real.exp (-(c * (l : ℝ) ^ ((p : ℝ) / (p + 1))))) := by
  set v : ℝ := 2 * vR * |b₀| * Real.exp (2 * R) + 1
  have hv : 0 < v := by positivity
  obtain ⟨C₀, c₀, hC₀, hc₀, hk⟩ := exists_abs_spectralFlowKernel_le_exp hp hδ
  obtain ⟨C, c, hC, hc, h⟩ := exists_norm_heisenbergAverage_sub_regionExpectation_le.{uV, uX}
    (β := (p : ℝ) / (p + 1)) (kernelExponent_pos hp) (kernelExponent_le_one p) hC₀.le hc₀ hv
  have hden : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  set B : ℝ := (2 + 4 * |b₀| * Real.exp (2 * R)) * (vR : ℝ) ^ 2 * |Kg| *
    (2 ^ kg * (kg.factorial : ℝ) * Real.exp (1 / 2) / (1 - Real.exp (-(1 / 2)))) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨(B + 1) * C, c * (1 / 2) ^ ((p : ℝ) / (p + 1)), by positivity, by positivity, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hHerm S hS A hA l
  have hLR (t : ℝ) := norm_heisenberg_sub_regionExpectation_graphNeighborhood_le G Φ hHerm R
    hΦ.edist_le vR hΦ.card_le b₀ hΦ.sum_norm_le Kg kg hΦ.card_sphere_le S hA l t
  have hb := h (Interaction.isHermitian_hamiltonian hHerm) _ hk A (graphNeighborhood G S l)
    (B * ‖A‖) (l / 2) (by positivity) (by positivity) fun t ↦ (hLR t).trans ?_
  · refine hb.trans_eq ?_
    rw [show (l : ℝ) / 2 = 1 / 2 * l by ring, Real.mul_rpow (by norm_num) (by positivity)]
    ring_nf
  · have hScard : (S.card : ℝ) ^ 2 ≤ (vR : ℝ) ^ 2 := by gcongr
    have hKg : Kg ≤ |Kg| := le_abs_self Kg
    set E := Real.exp (v * |t| - l / 2)
    calc (2 + 4 * |b₀| * Real.exp (2 * R)) * (S.card : ℝ) ^ 2 * ‖A‖ * Kg *
          (2 ^ kg * (kg.factorial : ℝ) * Real.exp (1 / 2) / (1 - Real.exp (-(1 / 2)))) * E
        ≤ (2 + 4 * |b₀| * Real.exp (2 * R)) * (S.card : ℝ) ^ 2 * ‖A‖ * |Kg| *
          (2 ^ kg * (kg.factorial : ℝ) * Real.exp (1 / 2) / (1 - Real.exp (-(1 / 2)))) * E := by
          gcongr
      _ ≤ (2 + 4 * |b₀| * Real.exp (2 * R)) * (vR : ℝ) ^ 2 * ‖A‖ * |Kg| *
          (2 ^ kg * (kg.factorial : ℝ) * Real.exp (1 / 2) / (1 - Real.exp (-(1 / 2)))) * E := by
          gcongr
      _ = B * ‖A‖ * E := by rw [hB]; ring

end ManyBody
