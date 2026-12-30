/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.TransportPhase
public import QICLean.Analysis.Exponential.TransportErrors
public import QICLean.Analysis.Exponential.MixedError
import QICLean.Analysis.Exponential.MixedEndpoint
import QICLean.Analysis.Exponential.TransportVolume
import QICLean.Analysis.Exponential.BoundaryPhase
import QICLean.Analysis.Exponential.CorrectedTransport
import QICLean.Analysis.Norm.MatrixToEuclidean
import Mathlib.Tactic.Linarith

/-!
# The integrality of transport between two commuting algebras

Let `𝓐` and `𝓑` be two commuting `*`-algebras of matrices, and let `Q = Q₁ + Q_m + Q₂` be a sum of
commuting Hermitian matrices with integer eigenvalues, `Q₁` in `𝓐`, `Q₂` in `𝓑`, and `Q_m` commuting
with both. Let `U` be a unitary matrix with `Uᴴ Q U - Q ≈ T₁ + T₂`, `T₁` in `𝓐` and `T₂` in `𝓑`. If
a unit vector `Ω` is an approximate eigenvector of `U` and of `Q - K₁ - K₂` for some `K₁` in `𝓐` and
`K₂` in `𝓑`, and if its correlations between `𝓐` and `𝓑` are small, then `⟨Ω, T₁ Ω⟩` is close to an
integer. This is the argument of Bachmann, Bols, De Roeck and Fraas for the index of charge
transport, with an explicit error; no sites are mentioned, so that it applies to the algebras of
two regions of a spin system and to the even algebras of two regions of a fermionic system.

## Main results

* `Matrix.exists_int_norm_inner_transport_rates` — simultaneous one- and two-sided estimates.
* `Matrix.exists_int_norm_inner_transport_sub_le_mixed` — only the state errors pay for size.
* `Matrix.exists_int_norm_inner_transport_sub_le_error` — the finite fluctuation bound.
* `Matrix.exists_int_norm_inner_transport_sub_le_linear` — linear dependence on clustering.
* `Matrix.exists_int_norm_inner_transport_sub_le_quadratic` — quadratic fluctuation error.
* `Matrix.exists_int_norm_inner_transport_sub_le` — the integrality of the transport.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec:Proofs`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "T" => toEuclideanCLM (n := n) (𝕜 := ℂ)

private theorem clustering_nonneg {Ω : EuclideanSpace ℂ n}
    {𝓐 𝓑 : StarSubalgebra ℂ (Matrix n n ℂ)} {ζ : ℝ} (hΩ : ‖Ω‖ = 1)
    (hclus : ∀ X ∈ 𝓐, ∀ Y ∈ 𝓑,
      ‖⟪Ω, T (X * Y) Ω⟫_ℂ - ⟪Ω, T X Ω⟫_ℂ * ⟪Ω, T Y Ω⟫_ℂ‖ ≤ ζ * (‖X‖ * ‖Y‖)) : 0 ≤ ζ := by
  have hn : ‖(1 : Matrix n n ℂ)‖ = 1 := by
    refine le_antisymm (CStarRing.norm_le_one_of_mem_unitary (one_mem _)) ?_
    simpa [hΩ] using norm_toEuclideanCLM_apply_le (1 : Matrix n n ℂ) Ω
  have := (norm_nonneg _).trans (hclus 1 (one_mem _) 1 (one_mem _))
  rwa [hn, mul_one, mul_one] at this

private theorem lift_phase {z w : ℂ} (hz : (z.re : ℂ) = z) (hw : (w.re : ℂ) = w)
    {δ ε : ℝ} (h : ‖z - w‖ ≤ δ) (he : ‖Complex.exp (2 * Real.pi * w * Complex.I) - 1‖ ≤ ε) :
    ∃ m : ℤ, ‖z - m‖ ≤ min (1 / 2) (δ + ε / 4) := by
  have cast (m : ℤ) : ‖z - m‖ = |z.re - (m : ℝ)| := by
    rw [← hz, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Complex.ofReal_re]
  rcases le_total (1 / 2 : ℝ) (δ + ε / 4) with hle | hle
  · exact ⟨round z.re, by rw [cast, min_eq_left hle]; exact abs_sub_round _⟩
  obtain ⟨m, hm⟩ := Complex.exists_int_abs_sub_le_of_norm_exp_sub_one_le
    (x := w.re) (ε := ε) (by rw [hw]; exact he)
  refine ⟨m, ?_⟩
  rw [cast, min_eq_right hle]
  refine (abs_sub_le z.re w.re m).trans (add_le_add ?_ hm)
  rwa [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hz, hw]

variable {𝓐 𝓑 : StarSubalgebra ℂ (Matrix n n ℂ)}
  (hcomm : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑, Commute A B) {Q₁ Qm Q₂ U T₁ T₂ K₁ K₂ K₁' K₂' : Matrix n n ℂ}
  (hQ₁ : Q₁ ∈ 𝓐) (hQ₂ : Q₂ ∈ 𝓑) (hm₁ : ∀ A ∈ 𝓐, Commute A Qm) (hm₂ : ∀ B ∈ 𝓑, Commute Qm B)
  (hQ₁H : Q₁.IsHermitian) (hQmH : Qm.IsHermitian) (hQ₂H : Q₂.IsHermitian)
  (hQ₁i : hermitianUnitaryPath Q₁ (2 * Real.pi) = 1)
  (hQmi : hermitianUnitaryPath Qm (2 * Real.pi) = 1)
  (hQ₂i : hermitianUnitaryPath Q₂ (2 * Real.pi) = 1)
  (hU : U ∈ unitaryGroup n ℂ) (hT₁ : T₁ ∈ 𝓐) (hT₂ : T₂ ∈ 𝓑) (hK₁ : K₁ ∈ 𝓐) (hK₂ : K₂ ∈ 𝓑)
  (hK₁' : K₁' ∈ 𝓐) (hK₂' : K₂' ∈ 𝓑) (hT₁H : T₁.IsHermitian) (hT₂H : T₂.IsHermitian)
  (hK₁H : K₁.IsHermitian) (hK₂H : K₂.IsHermitian) (hK₁H' : K₁'.IsHermitian)
  (hK₂H' : K₂'.IsHermitian) {Ω : EuclideanSpace ℂ n} (hΩ : ‖Ω‖ = 1)
  {M εT εc εU ν κ ζ : ℝ} (hMT : ‖T₁‖ ≤ M) (hMK : ‖K₁‖ ≤ M)
  (hT : ‖Uᴴ * (Q₁ + Qm + Q₂) * U - (Q₁ + Qm + Q₂) - T₁ - T₂‖ ≤ εT)
  (hc : ‖hermitianUnitaryPath (Q₁ + Qm + Q₂ + T₁) (2 * Real.pi) - 1‖ ≤ εc)
  (hU₁ : ‖Uᴴ * K₁ * U - K₁'‖ ≤ εU) (hU₂ : ‖Uᴴ * K₂ * U - K₂'‖ ≤ εU)
  (hν : 0 ≤ ν) (hinv : vectorVariance Ω U ≤ ν ^ 2)
  (hκ : 0 ≤ κ) (hK : vectorVariance Ω (Q₁ + Qm + Q₂ - K₁ - K₂) ≤ κ ^ 2)
  (hclus : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑,
    ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A * B) Ω⟫_ℂ -
      ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ *
      ⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ ≤ ζ * (‖A‖ * ‖B‖))

include hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hQ₁i hQmi hQ₂i
  hU hT₁ hT₂ hK₁ hK₂ hK₁' hK₂' hT₁H hT₂H hK₁H hK₂H hK₁H' hK₂H' hΩ hMT hMK hT hc hU₁ hU₂
  hν hinv hκ hK hclus

/-- The ordinary and mixed twists control the same integer.
No norm bound on the total charge or the second side is needed. -/
theorem exists_int_norm_inner_transport_errors :
    ∃ m : ℤ, ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤
        transportError M (√(vectorVariance Ω (T₁ + K₁ - K₁'))) εT εc εU ν κ ζ ∧
      ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤ mixedTransportError M ‖T₁ + K₁ - K₁'‖
        (√(vectorVariance Ω (T₁ + K₁ - K₁'))) εT εc εU ν κ ζ := by
  have hζ := clustering_nonneg hΩ hclus
  let s : ℝ := 2 * Real.pi
  have hs0 : 0 ≤ s := by unfold s; positivity
  -- the decomposed charges and their commutation relations
  set A := Q₁ - K₁ with hAdef
  set B := Q₂ - K₂ with hBdef
  set A' := Q₁ + T₁ - K₁' with hAdef'
  set B' := Q₂ + T₂ - K₂' with hBdef'
  have hA : A ∈ 𝓐 := sub_mem hQ₁ hK₁
  have hB : B ∈ 𝓑 := sub_mem hQ₂ hK₂
  have hA' : A' ∈ 𝓐 := sub_mem (add_mem hQ₁ hT₁) hK₁'
  have hB' : B' ∈ 𝓑 := sub_mem (add_mem hQ₂ hT₂) hK₂'
  have hAH : A.IsHermitian := hQ₁H.sub hK₁H
  have hBH : B.IsHermitian := hQ₂H.sub hK₂H
  have hAH' : A'.IsHermitian := (hQ₁H.add hT₁H).sub hK₁H'
  have hBH' : B'.IsHermitian := (hQ₂H.add hT₂H).sub hK₂H'
  have hD : A' - A = T₁ + K₁ - K₁' := by rw [hAdef, hAdef']; abel
  have hP : Q₁ + Qm + Q₂ - K₁ - K₂ = A + Qm + B := by rw [hAdef, hBdef]; abel
  have hPU : ‖A' + Qm + B' - Uᴴ * (A + Qm + B) * U‖ ≤ εT + 2 * εU := by
    have h1 := norm_correctedTransport_sum_sub_le hT hU₁ hU₂
    rw [hP] at h1
    refine le_of_eq_of_le (congrArg norm ?_) h1
    rw [hAdef, hBdef, hAdef', hBdef']
    abel
  have hAs := norm_path_two_pi_sub_le hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hs0 hQ₁i hQmi hQ₂i
    hU hT₁ hT₂ hK₁ hK₁' hT₁H hT₂H hK₁H hK₁H' hT hc hU₁
  rw [hP] at hK
  have hδ := norm_correctedTransport_le hU hMT hMK hU₁
  rw [← hD] at hδ
  have he := norm_exp_boundary_sub_one_le hΩ hcomm hm₁ hm₂ hA hA' hB hB' hAH hAH' hQmH
    hBH hBH' hζ hclus hU hν hinv hκ hK hδ le_rfl hs0 hQmi hPU hAs
  have hBs := norm_opposite_path_sub_le hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hs0 hQ₁i hQmi hQ₂i
    hU hT₁ hT₂ hK₂ hK₂' hT₁H hT₂H hK₂H hK₂H' hT hc hU₂
  have he' := norm_exp_mixedBoundary_sub_one_le hΩ hcomm hm₁ hm₂ hA hA' hB hB' hAH hAH' hQmH
    hBH hBH' hζ hclus hU hν hinv hκ hK hPU le_rfl le_rfl hs0 hQmi hBs
  have hv : √(vectorVariance Ω U) ≤ ν := by
    rw [sqrt_vectorVariance]
    exact norm_apply_sub_le_of_vectorVariance_le hν hinv
  have hΔ : ‖⟪Ω, T T₁ Ω⟫_ℂ - ⟪Ω, T (A' - A) Ω⟫_ℂ‖ ≤ εU + 2 * M * ν := by
    have h1 := (norm_inner_conj_sub_le_variance hΩ hU K₁).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hMK zero_le_two) hv (Real.sqrt_nonneg _)
        (mul_nonneg zero_le_two ((norm_nonneg _).trans hMK)))
    have h2 := (norm_inner_le_of_unit hΩ _).trans hU₁
    refine le_of_eq_of_le (congrArg norm ?_) ((norm_add_le _ _).trans
      (add_le_add ((norm_neg _).trans_le h2) h1))
    rw [hD]
    simp only [map_sub, map_add, _root_.sub_apply, _root_.add_apply, inner_sub_right,
      inner_add_right]
    ring
  have hu := (isSymmetric_toEuclideanLin_iff.mpr hT₁H).coe_re_inner_self_apply Ω
  have hw := (isSymmetric_toEuclideanLin_iff.mpr (hAH'.sub hAH)).coe_re_inner_self_apply Ω
  rw [← hD]
  unfold s at he he'
  push_cast at he he'
  obtain ⟨m, hm⟩ := lift_phase hu hw hΔ (le_min he he')
  exact ⟨m, hm.trans (min_le_min le_rfl (add_le_add le_rfl
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))),
    hm.trans (min_le_min le_rfl (add_le_add le_rfl
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))))⟩

/-- **Finite index estimate using the fluctuation of the corrected transport.**
No bound on the second side is required. -/
theorem exists_int_norm_inner_transport_sub_le_error :
    ∃ m : ℤ, ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤
      transportError M (√(vectorVariance Ω (T₁ + K₁ - K₁'))) εT εc εU ν κ ζ := by
  obtain ⟨m, hm, _⟩ := exists_int_norm_inner_transport_errors
    hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hQ₁i hQmi hQ₂i
    hU hT₁ hT₂ hK₁ hK₂ hK₁' hK₂' hT₁H hT₂H hK₁H hK₂H hK₁H' hK₂H' hΩ hMT hMK hT hc hU₁ hU₂
    hν hinv hκ hK hclus
  exact ⟨m, hm⟩

/-- Three simultaneous estimates. The mixed and linear bounds
use only the measured side. The third estimate can improve
the coefficient on first-order errors in large systems. -/
theorem exists_int_norm_inner_transport_rates :
    ∃ m : ℤ, ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤
        min (1 / 2) ((5 + 60 * M) * (εT + εc + εU + ν + κ + ζ)) ∧
      ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤
        4 * εT + εc / 4 + 9 * εU + ν ^ 2 + 90 * κ ^ 2 +
          10 * M * ν + (2 + 8 * M) * ζ ∧
      (‖Q₁ + Qm + Q₂‖ ≤ M → ‖T₂‖ ≤ M → ‖K₂‖ ≤ M →
        ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤
          min (4 * (εT + εc + εU) + 2 * M * ν +
              (100 + 240 * M) * (ν ^ 2 + (κ + εT + εU) ^ 2 + ζ))
            (4 * (εT + εc + εU) + 2 * M * ν +
              360 * (εT + εU + (1 + M) * (ν + κ + √ζ)) ^ 2)) := by
  have hεT := (norm_nonneg _).trans hT
  have hεc := (norm_nonneg _).trans hc
  have hεU := (norm_nonneg _).trans hU₁
  have hM := (norm_nonneg _).trans hMT
  have hζ := clustering_nonneg hΩ hclus
  obtain ⟨m, hm, hm'⟩ := exists_int_norm_inner_transport_errors
    hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hQ₁i hQmi hQ₂i
    hU hT₁ hT₂ hK₁ hK₂ hK₁' hK₂' hT₁H hT₂H hK₁H hK₂H hK₁H' hK₂H' hΩ hMT hMK hT hc hU₁ hU₂
    hν hinv hκ hK hclus
  refine ⟨m, le_min (hm.trans transportError_le_half)
    (hm.trans (transportError_le_linear hM hεT hεc hεU hν hκ hζ)), hm'.trans ?_, ?_⟩
  · exact mixedTransportError_le hM hεT hεc hεU hν hζ (Real.sqrt_nonneg _)
      (sqrt_vectorVariance_le_norm hΩ _) (norm_correctedTransport_le hU hMT hMK hU₁)
  intro hMQ hMT' hMK'
  have hσ := sqrt_vectorVariance_correctedTransport_le hΩ hU hν hinv hκ hK
    hMQ hMT hMT' hMK hMK' hT hU₁ hU₂ ((hT₁H.add hK₁H).sub hK₁H') hζ
      (hclus _ (sub_mem (add_mem hT₁ hK₁) hK₁') _ (sub_mem (add_mem hT₂ hK₂) hK₂'))
  exact hm.trans (le_min (transportError_le_quadratic hM hεT hεc hεU hν hκ hζ
    (Real.sqrt_nonneg _) hσ) (transportError_le_volume hM hεT hεc hεU hν hκ hζ hσ))

/-- A one-sided bound with an absolute cost for the charge
variance and for all operator errors. -/
theorem exists_int_norm_inner_transport_sub_le_mixed :
    ∃ m : ℤ, ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤
      4 * εT + εc / 4 + 9 * εU + ν ^ 2 + 90 * κ ^ 2 +
        10 * M * ν + (2 + 8 * M) * ζ := by
  obtain ⟨m, _, hm, _⟩ := exists_int_norm_inner_transport_rates
    hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hQ₁i hQmi hQ₂i
    hU hT₁ hT₂ hK₁ hK₂ hK₁' hK₂' hT₁H hT₂H hK₁H hK₂H hK₁H' hK₂H' hΩ hMT hMK hT hc hU₁ hU₂
    hν hinv hκ hK hclus
  exact ⟨m, hm⟩

/-- Linear error in the clustering bound. Only the norms of the
transport and the correction on the measured boundary enter. -/
theorem exists_int_norm_inner_transport_sub_le_linear :
    ∃ m : ℤ, ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤
      min (1 / 2) ((5 + 60 * M) * (εT + εc + εU + ν + κ + ζ)) := by
  obtain ⟨m, hm, _⟩ := exists_int_norm_inner_transport_rates
    hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hQ₁i hQmi hQ₂i
    hU hT₁ hT₂ hK₁ hK₂ hK₁' hK₂' hT₁H hT₂H hK₁H hK₂H hK₁H' hK₂H' hΩ hMT hMK hT hc hU₁ hU₂
    hν hinv hκ hK hclus
  exact ⟨m, hm⟩

/-- A quadratic charge fluctuation cost with norm bounds on the
total charge and on both sides. In the exactly invariant case the
operator error is linear plus a quadratic correction. -/
theorem exists_int_norm_inner_transport_sub_le_quadratic
    (hMQ : ‖Q₁ + Qm + Q₂‖ ≤ M) (hMT' : ‖T₂‖ ≤ M) (hMK' : ‖K₂‖ ≤ M) :
    ∃ m : ℤ, ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤
      4 * (εT + εc + εU) + 2 * M * ν +
        (100 + 240 * M) * (ν ^ 2 + (κ + εT + εU) ^ 2 + ζ) := by
  obtain ⟨m, _, _, hm⟩ := exists_int_norm_inner_transport_rates
    hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hQ₁i hQmi hQ₂i
    hU hT₁ hT₂ hK₁ hK₂ hK₁' hK₂' hT₁H hT₂H hK₁H hK₂H hK₁H' hK₂H' hΩ hMT hMK hT hc hU₁ hU₂
    hν hinv hκ hK hclus
  exact ⟨m, (hm hMQ hMT' hMK').trans (min_le_left _ _)⟩

/-- **Integrality of the transport between two commuting algebras.** Let `𝓐` and `𝓑` be commuting
`*`-algebras of matrices, `Q₁` in `𝓐`, `Q₂` in `𝓑` and `Q_m` commuting with both, all Hermitian with
integer eigenvalues, which is stated as `e^{2πi Q} = 1`, and `Q = Q₁ + Q_m + Q₂`. Assume

* the transported quantity splits: `‖Uᴴ Q U - Q - T₁ - T₂‖ ≤ ε_T`, with `T₁` in `𝓐` and `T₂` in `𝓑`
  chosen so that `‖e^{2πi (Q + T₁)} - 1‖ ≤ ε_c`;
* `Ω` is a unit vector, an approximate eigenvector of `U`, with variance at most `ν²`, and of
  `Q - K₁ - K₂`, with variance at most `κ²`, for some `K₁` in `𝓐` and `K₂` in `𝓑`;
* `Uᴴ K₁ U` and `Uᴴ K₂ U` are within `ε_U` of elements `K₁'` of `𝓐` and `K₂'` of `𝓑`;
* the correlations of `Ω` between `𝓐` and `𝓑` are at most `ζ`.

Then `⟨Ω, T₁ Ω⟩` is within `125 (1 + M) (ε_T + ε_c + ε_U + ν + κ + √ζ)` of an integer, for any bound
`M` on the norms of `T₁` and `K₁`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, proof of
Theorem `thm:main`. -/
theorem exists_int_norm_inner_transport_sub_le :
    ∃ m : ℤ, ‖⟪Ω, T T₁ Ω⟫_ℂ - m‖ ≤ 125 * (1 + M) * (εT + εc + εU + ν + κ + √ζ) := by
  have hεT := (norm_nonneg _).trans hT
  have hεc := (norm_nonneg _).trans hc
  have hεU := (norm_nonneg _).trans hU₁
  have hM := (norm_nonneg _).trans hMT
  have hζ := clustering_nonneg hΩ hclus
  obtain ⟨m, hm⟩ := exists_int_norm_inner_transport_sub_le_linear
    hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hQ₁i hQmi hQ₂i
    hU hT₁ hT₂ hK₁ hK₂ hK₁' hK₂' hT₁H hT₂H hK₁H hK₂H hK₁H' hK₂H' hΩ hMT hMK hT hc hU₁ hU₂
    hν hinv hκ hK hclus
  refine ⟨m, hm.trans ?_⟩
  rcases le_total ζ 1 with h | h
  · have h1 : ζ ≤ √ζ := Real.le_sqrt_of_sq_le (by nlinarith)
    refine (min_le_right _ _).trans (mul_le_mul (by linarith)
      (add_le_add le_rfl h1) (by positivity) (by positivity))
  · have h1 : 1 ≤ √ζ := Real.le_sqrt_of_sq_le (by simpa using h)
    refine (min_le_left _ _).trans ?_
    have h2 : 1 ≤ εT + εc + εU + ν + κ + √ζ := by linarith
    exact le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
      (one_le_mul_of_one_le_of_one_le (by linarith) h2)

end Matrix
