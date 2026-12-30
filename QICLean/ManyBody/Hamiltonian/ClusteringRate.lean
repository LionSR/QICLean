/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.ClusteringRate
public import QICLean.ManyBody.Hamiltonian.GroundPatch
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# From commutator amplitudes to low-energy correlations

If the normalized commutator grows at most as `C (exp(v |t|) - 1)`, raise `C` to a
gap-dependent power. For an arbitrary band the effective separation is `(γ - w) / 2`.
At exact degeneracy symmetrizing the product inside the band restores the full gap `γ`.
In rank one this is the usual connected correlation.
-/

@[expose] public section

open Matrix GaussianFilter Real
open scoped Matrix.Norms.L2Operator InnerProductSpace Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {H P : Matrix n n ℂ}

namespace Matrix

/-- A uniform short-distance bound for a band correlation. -/
theorem norm_bandCorrelation_le (hP : IsStarProjection P) {c : ℂ} (hc : ‖c‖ ≤ 1 / 2)
    (A B : Matrix n n ℂ) :
    ‖bandCorrelation c P A B‖ ≤ 2 * (‖A‖ * ‖B‖) := by
  have hb (M N Q : Matrix n n ℂ) (hQ : ‖Q‖ ≤ 1) :
      ‖P * M * Q * N * P‖ ≤ ‖M‖ * ‖N‖ := by
    calc
      _ ≤ ‖P * M * Q * N‖ := (norm_mul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hP.norm_le)
      _ ≤ ‖P * M * Q‖ * ‖N‖ := norm_mul_le _ _
      _ ≤ ‖P * M‖ * ‖N‖ := mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hQ)) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)) (norm_nonneg _)
  have hs := (norm_sub_le _ _).trans (add_le_add (hb A B P hP.norm_le) (hb B A P hP.norm_le))
  unfold bandCorrelation
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  exact (add_le_add (hb A B _ hP.one_sub.norm_le)
    (mul_le_mul hc hs (norm_nonneg _) (by norm_num))).trans_eq (by ring)

/-- For a line projection every choice of symmetrization gives the same scalar covariance. -/
theorem norm_bandCorrelation_vecMulVec (c : ℂ) {Ω : EuclideanSpace ℂ n} (hΩ : ‖Ω‖ = 1)
    (A B : Matrix n n ℂ) :
    ‖bandCorrelation c (vecMulVec Ω.ofLp (star Ω.ofLp)) A B‖ =
      ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A * B) Ω⟫_ℂ - ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ *
        ⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ := by
  let P := vecMulVec Ω.ofLp (star Ω.ofLp)
  let m (M : Matrix n n ℂ) := ⟪Ω, toEuclideanCLM (𝕜 := ℂ) M Ω⟫_ℂ
  have hP : ‖P‖ = 1 := (isStarProjection_vecMulVec_of_norm_eq_one hΩ).norm_eq_one_iff.mpr
    fun hz ↦ by
      have ht : P.trace = 1 := trace_vecMulVec_star_self hΩ
      change P = 0 at hz
      rw [hz, trace_zero] at ht
      exact zero_ne_one ht
  have hm (M : Matrix n n ℂ) : P * M * P = m M • P := by
    unfold P m
    rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec,
      vecMulVec_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hp (M N : Matrix n n ℂ) : P * M * P * N * P = (m M * m N) • P := by
    rw [hm, Matrix.smul_mul, Matrix.smul_mul, hm, mul_smul]
  change ‖bandCorrelation c P A B‖ = ‖m (A * B) - m A * m B‖
  rw [bandCorrelation, hp, hp, mul_comm (m B), sub_self, smul_zero, add_zero, mul_sub,
    sub_mul, sub_mul, mul_one, mul_assoc P A B, hm, hp, ← sub_smul, norm_smul, hP, mul_one]

end Matrix

namespace ManyBody

variable {w γ η v C : ℝ} {A B : Matrix n n ℂ}

private theorem norm_bandCorrelation_le_exp {μ : ℝ} {c : ℂ} {L : ℝ}
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian)
    (hη : 0 < η) (hγ : μ + η ≤ γ)
    (hμ : (c = 0 ∧ η + w ≤ μ) ∨ (c = 1 / 2 ∧ w = 0 ∧ μ = 0)) (hv : 0 ≤ v)
    (hLR : ∀ t : ℝ, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * exp (-L) * (exp (v * |t|) - 1)) :
    ‖bandCorrelation c P A B‖ ≤ 6 * exp (-(clusteringPower η v * L)) * (‖A‖ * ‖B‖) := by
  set q := 2 * clusteringPower η v * L
  rcases le_or_gt 1 q with hq | hq
  · have hq' : 0 < q := by linarith
    have he : -(clusteringPower η v * L) = -q / 2 := by unfold q; ring
    rw [he]
    refine (hP.norm_bandCorrelation_le_of_filter hH hq' hη
      (K := 13 / 3 * exp (-q / 2) * (‖A‖ * ‖B‖)) hγ hμ A B ?_).trans ?_
    · intro ε hε
      refine (norm_commutator_shiftedFrequencyOperator_le_profile _ hH A B μ hε
        (by positivity : 0 < q / η) hLR).trans ?_
      rw [mul_assoc 2 ‖A‖ ‖B‖]
      exact balanced_cauchy_error_le hη hv (L := L) (D := ‖A‖ * ‖B‖) (by positivity) hε hq rfl
    · linarith [show 0 ≤ exp (-q / 2) * (‖A‖ * ‖B‖) by positivity]
  have hc : ‖c‖ ≤ 1 / 2 := by
    rcases hμ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  refine (norm_bandCorrelation_le hP.isStarProjection hc A B).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold q at hq
  linarith [add_one_le_exp (-(clusteringPower η v * L))]

/-- Optimized, rank-independent clustering from a commutator estimate. A vanishing
amplitude gives exact factorization, with no lower bound on the velocity. -/
theorem IsLowEnergyPatch.norm_bandCorrelation_le_rpow {μ : ℝ} {c : ℂ}
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian)
    (hη : 0 < η) (hγ : μ + η ≤ γ)
    (hμ : (c = 0 ∧ η + w ≤ μ) ∨ (c = 1 / 2 ∧ w = 0 ∧ μ = 0)) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hLR : ∀ t : ℝ, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1)) :
    ‖bandCorrelation c P A B‖ ≤ 6 * C ^ clusteringPower η v * (‖A‖ * ‖B‖) := by
  have hlim := (show Filter.Tendsto (fun x : ℝ ↦ x) (𝓝[>] C) (𝓝 C) from
    nhdsWithin_le_nhds).rpow_const (Or.inr (clusteringPower_pos hη v).le)
  refine ge_of_tendsto ((hlim.const_mul 6).mul_const (‖A‖ * ‖B‖)) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hCx : C < x := hx
  have hx' := hC.trans_lt hCx
  rw [rpow_def_of_pos hx', show log x * clusteringPower η v =
    -(clusteringPower η v * -log x) by ring]
  refine norm_bandCorrelation_le_exp hP hH hη hγ hμ hv fun t ↦ (hLR t).trans ?_
  rw [neg_neg, exp_log hx']
  have := sub_nonneg.mpr (one_le_exp (show 0 ≤ v * |t| by positivity))
  gcongr

/-- Unsymmetrized band correlation, using the largest possible common separation. -/
theorem IsLowEnergyPatch.norm_connected_le_rpow (hP : IsLowEnergyPatch H P w γ)
    (hH : H.IsHermitian) (hγ : w < γ) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hLR : ∀ t : ℝ, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1)) :
    ‖P * A * (1 - P) * B * P‖ ≤
      6 * C ^ clusteringPower ((γ - w) / 2) v * (‖A‖ * ‖B‖) := by
  rw [← bandCorrelation_zero]
  exact hP.norm_bandCorrelation_le_rpow hH (by linarith : 0 < (γ - w) / 2)
    (μ := (γ + w) / 2) (by linarith) (.inl ⟨rfl, by linarith⟩) hv hC hLR

/-- Symmetrized correlation for a flat band uses the full gap, even at high degeneracy. -/
theorem IsLowEnergyPatch.norm_symmetrized_le_rpow (hP : IsLowEnergyPatch H P 0 γ)
    (hH : H.IsHermitian) (hγ : 0 < γ) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hLR : ∀ t : ℝ, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1)) :
    ‖bandCorrelation (1 / 2) P A B‖ ≤
      6 * C ^ clusteringPower γ v * (‖A‖ * ‖B‖) :=
  hP.norm_bandCorrelation_le_rpow hH hγ (μ := 0) (by simp)
    (.inr ⟨rfl, rfl, rfl⟩) hv hC hLR

/-- Unique gapped ground state, without centering losses. -/
theorem IsGapped.norm_ground_correlation_le_rpow {E : ℝ} (hgap : IsGapped H E γ)
    (hH : H.IsHermitian) {Ω : EuclideanSpace ℂ n} (hΩ : ‖Ω‖ = 1)
    (hline : groundSpace H E = Submodule.span ℂ {Ω}) (hγ : 0 < γ) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hLR : ∀ t : ℝ, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1)) :
    ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A * B) Ω⟫_ℂ - ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ *
      ⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ ≤
      6 * C ^ clusteringPower γ v * (‖A‖ * ‖B‖) := by
  rw [← norm_bandCorrelation_vecMulVec (1 / 2) hΩ]
  exact (hgap.isLowEnergyPatch_vecMulVec hH hΩ hline).norm_symmetrized_le_rpow hH hγ hv hC hLR

end ManyBody
