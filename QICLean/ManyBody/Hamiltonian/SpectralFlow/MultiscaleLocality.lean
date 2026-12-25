/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.RegionExpectation
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator
import QICLean.ManyBody.Dynamics.MultiscalePropagation
import QICLean.Analysis.FilterFunction.FlowKernelDecay

/-!
# Locality of time averages for terms of bounded radius with power decay

The evolution of an interaction whose terms act on balls of radius at most `R` is localized up to
powers of `(R + 1)^{1 + ε} / (l + 1)`, with a constant that is a polynomial in the time, as soon as
the norms about each site decay with an exponent `p > kg + 1` in the radius. A kernel with
stretched-exponential decay integrates every polynomial. The average therefore has the same
localization.

## Main results

* `ManyBody.norm_heisenbergAverage_sub_regionExpectation_le_integral`: the average of a
  localization error.
* `ManyBody.exists_norm_heisenbergAverage_sub_le_rpow`: the average for terms of bounded radius.
-/

public section

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- The localization error of an average is at most the average of the localization errors. -/
theorem norm_heisenbergAverage_sub_regionExpectation_le_integral {V : Type*} [Fintype V]
    [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {H : Matrix (Config X) (Config X) ℂ} (hH : H.IsHermitian) {k g : ℝ → ℝ} (hk : Integrable k)
    (hg : Integrable g) (A : Matrix (Config X) (Config X) ℂ) (D : Finset V)
    (h : ∀ t, |k t| *
      ‖heisenbergEvolution H t A - regionExpectation D (heisenbergEvolution H t A)‖ ≤ g t) :
    ‖heisenbergAverage k H A - regionExpectation D (heisenbergAverage k H A)‖ ≤ ∫ t, g t := by
  let L : Matrix (Config X) (Config X) ℂ →L[ℝ] Matrix (Config X) (Config X) ℂ :=
    (ContinuousLinearMap.id ℂ _ - regionExpectationCLM (X := X) D).restrictScalars ℝ
  have hL (B) : L B = B - regionExpectation D B := rfl
  rw [← hL, heisenbergAverage, ← L.integral_comp_comm (integrable_smul_heisenbergEvolution hk hH A)]
  refine norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [map_smul, norm_smul, hL, Real.norm_eq_abs]
  exact h t

universe uV uX uk

/-- **Locality of time averages for terms of bounded radius with power decay.** Let the terms `h_k`
of a Hermitian interaction act on the balls `B_{r k}(a k)`, and let the terms about each site of
radius at least `R'` have total norm at most `J (R' + 1)^{-p}`, where `p > kg + 1`. If all radii are
at most `R`, the average of the evolution of an operator `A` on `S` against a kernel `k` with
`|k t| ≤ C₀ e^{-c₀ |t|^β}` is localized on the neighbourhood of radius `l` of `S` up to
`‖A‖ |S| C ((R + 1)^{1 + ε} / (l + 1))^P`, for given `P` and `ε > 0`. The constant does not depend
on `R`. -/
theorem exists_norm_heisenbergAverage_sub_le_rpow {β C₀ c₀ : ℝ} (hβ : 0 < β) (hC₀ : 0 ≤ C₀)
    (hc₀ : 0 < c₀) (Kg : ℝ) (kg : ℕ) {p ε P J : ℝ} (hp : (kg : ℝ) + 1 < p) (hε : 0 < ε)
    (hP : 0 ≤ P) (hJ : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V), (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : Interaction X T) (a : κ → V) (r : κ → ℕ) (R : ℕ),
      (∀ k, T k ⊆ graphBall G (a k) (r k)) → (∀ k, (Φ.term k).IsHermitian) →
      (∀ u (R' : ℕ), ∑ k with a k = u ∧ R' ≤ r k, ‖Φ.term k‖ ≤ J / ((R' : ℝ) + 1) ^ p) →
      (∀ k, R < r k → Φ.term k = 0) →
      ∀ k : ℝ → ℝ, Integrable k → (∀ t, |k t| ≤ C₀ * Real.exp (-(c₀ * |t| ^ β))) →
      ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
        ‖heisenbergAverage k Φ.hamiltonian A - regionExpectation (graphNeighborhood G S l)
            (heisenbergAverage k Φ.hamiltonian A)‖ ≤
          ‖A‖ * S.card * (C * (((R : ℝ) + 1) ^ (1 + ε) / ((l : ℝ) + 1)) ^ P) := by
  obtain ⟨C, N, hC, h⟩ :=
    exists_norm_heisenbergEvolution_sub_le_of_radius_le.{uV, uX, uk} Kg kg hp hε hP
  have hint : Integrable fun t : ℝ ↦ (1 + J * |t|) ^ N * Real.exp (-(c₀ * |t| ^ β)) := by
    simp only [add_comm (1 : ℝ), add_pow, Finset.sum_mul]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    refine ((Real.integrable_pow_abs_mul_exp_neg_mul_rpow i hc₀ hβ).const_mul
      (J ^ i * N.choose i)).congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [mul_pow, one_pow, mul_one]
    ring
  set M := ∫ t : ℝ, (1 + J * |t|) ^ N * Real.exp (-(c₀ * |t| ^ β))
  have hM : 0 ≤ M := integral_nonneg fun t ↦ by positivity
  refine ⟨C₀ * C * M + 1, by positivity, ?_⟩
  intro V _ _ X _ _ κ _ T G hG Φ a r R hT hΦ htail hR k hk hkb S A hA l
  set y := (((R : ℝ) + 1) ^ (1 + ε) / ((l : ℝ) + 1)) ^ P with hy
  have hy0 : 0 ≤ y := by positivity
  refine (norm_heisenbergAverage_sub_regionExpectation_le_integral
    (Interaction.isHermitian_hamiltonian hΦ) hk (hint.const_mul (‖A‖ * S.card * (C₀ * C * y))) A _
    fun t ↦ ?_).trans ?_
  · calc _ ≤ C₀ * Real.exp (-(c₀ * |t| ^ β)) *
          (‖A‖ * S.card * (C * (1 + J * |t|) ^ N * y)) := by
          gcongr
          exacts [hkb t, h G hG Φ a r R hT hΦ J hJ htail hR S A hA l t]
      _ = _ := by ring
  · rw [integral_const_mul]
    calc _ = ‖A‖ * S.card * (C₀ * C * M * y) := by ring
      _ ≤ _ := by gcongr; linarith

end ManyBody
