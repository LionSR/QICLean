/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
public import QICLean.Analysis.Exponential.MatrixFilter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Unitary
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Projection
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Algebra.Order.Star.Real
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# The Hamiltonian in the frame of the spectral flow

Let `U` solve the flow equation `U' = i D(H, H') U`, `U(0) = 1`, along a path `H(s)`, `0 ≤ s ≤ 1`,
of Hermitian matrices, and let `F(H, K)` be the filtered operator `SpectralFilter.filterIntegral`.
Since `K + i [H, D(H, K)] = F(H, K)`, the matrix `U(s)ᴴ H(s) U(s)` has the derivative
`U(s)ᴴ F(H(s), H'(s)) U(s)`. For `H' = ∑ₖ Kₖ` this gives `U(1)ᴴ H(1) U(1) = H(0) + ∑ₖ Xₖ` with
`Xₖ = ∫₀¹ U(s)ᴴ F(H(s), Kₖ(s)) U(s) ds`, and each `Xₖ` commutes with the initial spectral patch.

## Main results

* `ManyBody.hasDerivWithinAt_conj_spectralFlow` — the derivative of `U(s)ᴴ H(s) U(s)`.
* `ManyBody.conj_spectralFlow_eq_add_sum` — the Hamiltonian in the frame of the flow.
* `ManyBody.norm_integral_conj_filterIntegral_le` — the bound `‖Xₖ‖ ≤ (∫ |w|) sup ‖Kₖ(s)‖`.
* `ManyBody.isHermitian_integral_conj_filterIntegral` — `Xₖ` is Hermitian when `Kₖ` is.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:perturbation`.
-/

@[expose] public section

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} {δ : ℝ} {H U : ℝ → Matrix n n ℂ}

/-- The derivative of `U(s)ᴴ H(s) U(s)` along the flow is `U(s)ᴴ F(H(s), H'(s)) U(s)`, because
`K + i [H, D(H, K)]` is the filtered operator `F(H, K)`. It replaces the decomposition of Michalakis
and Zwolak, arXiv:1109.1588, Section `sec:perturbation`, in which the terms of `H(s)` and of `H(0)`
are compared. -/
theorem hasDerivWithinAt_conj_spectralFlow (hp : 1 ≤ p) (hδ : 0 < δ) {H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U
      (Complex.I • (spectralFlowGenerator p δ (H s) (H' s) * U s)) (Set.Icc 0 1) s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ (U s)ᴴ * H s * U s)
      ((U s)ᴴ * filterIntegral p δ (H s) (H' s) * U s) (Set.Icc 0 1) s := by
  have hG := isHermitian_spectralFlowGenerator_path p δ hH hH' s hs
  have hc := mul_spectralFlowGenerator_sub hp hδ (hH s hs) (H' s)
  have hUs := hU s hs
  generalize hD : (fun r ↦ spectralFlowGenerator p δ (H r) (H' r)) = D
  replace hD : spectralFlowGenerator p δ (H s) (H' s) = D s := congrFun hD s
  rw [hD] at hG hc hUs
  refine (MatrixEvolution.hasDerivWithinAt_conjTranspose_mul_mul hG hUs (hH' s hs)
    hUs).congr_deriv ?_
  rw [hc, smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub, sub_add_cancel]

/-- The transformed filtered operator is continuous along the path. -/
theorem continuousOn_conj_filterIntegral (hp : 1 ≤ p) (hδ : 0 < δ) {K : ℝ → Matrix n n ℂ}
    {S : Set ℝ} (hH : ∀ s ∈ S, (H s).IsHermitian) (hHc : ContinuousOn H S)
    (hKc : ContinuousOn K S) (hUc : ContinuousOn U S) :
    ContinuousOn (fun s ↦ (U s)ᴴ * filterIntegral p δ (H s) (K s) * U s) S :=
  (hUc.star.mul (continuousOn_filterIntegral hp hδ hH hHc hKc)).mul hUc

/-- If `P(s) = U(s) P(0) U(s)ᴴ` is a spectral patch of `H(s)` for every `s`, the integral of the
transformed filtered operators commutes with `P(0)`. -/
theorem commute_integral_conj_filterIntegral (hp : 1 ≤ p) (hδ : 0 < δ) {K P : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian) (hHc : ContinuousOn H (Set.Icc 0 1))
    (hKc : ContinuousOn K (Set.Icc 0 1)) (hUc : ContinuousOn U (Set.Icc 0 1))
    (hP : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralPatch (H s) (P s) δ)
    (hUu : ∀ s ∈ Set.Icc (0 : ℝ) 1, U s ∈ unitaryGroup n ℂ)
    (hPU : ∀ s ∈ Set.Icc (0 : ℝ) 1, P s = U s * P 0 * (U s)ᴴ) :
    Commute (∫ s in (0 : ℝ)..1, (U s)ᴴ * filterIntegral p δ (H s) (K s) * U s) (P 0) := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip (P 0) -
      ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (P 0)
  have h := L.intervalIntegral_comp_comm
    ((continuousOn_conj_filterIntegral hp hδ hH hHc hKc hUc).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one)
  rw [intervalIntegral.integral_congr (g := fun _ ↦ 0), intervalIntegral.integral_zero] at h
  · exact sub_eq_zero.1 h.symm
  · intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hu : (U s)ᴴ * U s = 1 := mem_unitaryGroup_iff'.1 (hUu s hs)
    have hc := (commute_filterIntegral hp hδ (hH s hs) (hP s hs) (K s)).eq
    change (U s)ᴴ * filterIntegral p δ (H s) (K s) * U s * P 0 -
      P 0 * ((U s)ᴴ * filterIntegral p δ (H s) (K s) * U s) = 0
    generalize filterIntegral p δ (H s) (K s) = F at hc ⊢
    refine sub_eq_zero.2 ?_
    calc (U s)ᴴ * F * U s * P 0 = (U s)ᴴ * (F * (U s * P 0 * (U s)ᴴ)) * U s := by
          simp only [mul_assoc, hu, mul_one]
      _ = (U s)ᴴ * U s * P 0 * ((U s)ᴴ * F * U s) := by
          rw [← hPU s hs, hc, hPU s hs]
          simp only [mul_assoc]
      _ = P 0 * ((U s)ᴴ * F * U s) := by rw [hu, one_mul]

/-- **Symmetries of the terms of the transformed perturbation.** A matrix that commutes with `H(s)`
and `K(s)` for every `s` commutes with `∫₀¹ U(s)ᴴ F(H(s), K(s)) U(s) ds`. -/
theorem commute_integral_conj_filterIntegral_of_commute (hp : 1 ≤ p) (hδ : 0 < δ)
    {H' K : ℝ → Matrix n n ℂ} (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hH'c : ContinuousOn H' (Set.Icc 0 1)) (hKc : ContinuousOn K (Set.Icc 0 1))
    {U : ℝ → Matrix n n ℂ} (hU₀ : U 0 = 1) (hUu : ∀ s ∈ Set.Icc (0 : ℝ) 1, U s ∈ unitaryGroup n ℂ)
    (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U
      (Complex.I • (spectralFlowGenerator p δ (H s) (H' s) * U s)) (Set.Icc 0 1) s)
    {M : Matrix n n ℂ} (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute M (H s))
    (hMK : ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute M (K s)) :
    Commute M (∫ s in (0 : ℝ)..1, (U s)ᴴ * filterIntegral p δ (H s) (K s) * U s) := by
  have hc (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      Commute M ((U s)ᴴ * filterIntegral p δ (H s) (K s) * U s) := by
    have h1 : Commute M (U s) := commute_spectralFlow hp hδ hH hH' hH'c hU₀ hU hM hs
    have h2 : Commute M (U s)ᴴ := by
      have hu : (U s)ᴴ * U s = 1 := mem_unitaryGroup_iff'.1 (hUu s hs)
      have hu' : U s * (U s)ᴴ = 1 := mem_unitaryGroup_iff.1 (hUu s hs)
      calc M * (U s)ᴴ = (U s)ᴴ * (U s * M) * (U s)ᴴ := by rw [← mul_assoc, hu, one_mul]
        _ = (U s)ᴴ * M := by rw [← h1.eq, mul_assoc, mul_assoc, hu', mul_one]
    exact (h2.mul_right (commute_filterIntegral_of_commute hp hδ (hH s hs) (hM s hs)
      (hMK s hs))).mul_right h1
  have hi := (continuousOn_conj_filterIntegral hp hδ hH (fun s hs ↦ (hH' s hs).continuousWithinAt)
    hKc fun s hs ↦ (hU s hs).continuousWithinAt).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have h1 := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ) M).intervalIntegral_comp_comm hi
  have h2 := ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip M).intervalIntegral_comp_comm hi
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at h1 h2
  rw [Commute, SemiconjBy, ← h1, ← h2]
  refine intervalIntegral.integral_congr fun s hs ↦ (hc s ?_).eq
  rwa [Set.uIcc_of_le zero_le_one] at hs

/-- **The Hamiltonian in the frame of the flow.** For `H' = ∑ₖ Kₖ`,
`U(1)ᴴ H(1) U(1) = H(0) + ∑ₖ Xₖ` with `Xₖ = ∫₀¹ U(s)ᴴ F(H(s), Kₖ(s)) U(s) ds`, and every `Xₖ`
commutes with the initial spectral patch. Compare Michalakis and Zwolak, arXiv:1109.1588,
Section `sec:perturbation`. -/
theorem conj_spectralFlow_eq_add_sum (hp : 1 ≤ p) (hδ : 0 < δ)
    {κ : Type*} [Fintype κ] {P : ℝ → Matrix n n ℂ} {K : κ → ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (∑ k, K k s) (Set.Icc 0 1) s)
    (hKc : ∀ k, ContinuousOn (K k) (Set.Icc 0 1))
    (hP : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralPatch (H s) (P s) δ)
    (hU0 : U 0 = 1) (hUu : ∀ s ∈ Set.Icc (0 : ℝ) 1, U s ∈ unitaryGroup n ℂ)
    (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U
      (Complex.I • (spectralFlowGenerator p δ (H s) (∑ k, K k s) * U s)) (Set.Icc 0 1) s)
    (hPU : ∀ s ∈ Set.Icc (0 : ℝ) 1, P s = U s * P 0 * (U s)ᴴ) :
    (U 1)ᴴ * H 1 * U 1 =
        H 0 + ∑ k, ∫ s in (0 : ℝ)..1, (U s)ᴴ * filterIntegral p δ (H s) (K k s) * U s ∧
      ∀ k, Commute (∫ s in (0 : ℝ)..1, (U s)ᴴ * filterIntegral p δ (H s) (K k s) * U s)
        (P 0) := by
  have hHc : ContinuousOn H (Set.Icc 0 1) := fun s hs ↦ (hH' s hs).continuousWithinAt
  have hUc : ContinuousOn U (Set.Icc 0 1) := fun s hs ↦ (hU s hs).continuousWithinAt
  refine ⟨?_, fun k ↦ commute_integral_conj_filterIntegral hp hδ hH hHc (hKc k) hUc hP hUu hPU⟩
  have hd := fun s hs ↦ hasDerivWithinAt_conj_spectralFlow hp hδ hH hH' hU (s := s) hs
  have hi (k : κ) := (continuousOn_conj_filterIntegral hp hδ hH hHc (hKc k)
    hUc).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hint := (continuousOn_conj_filterIntegral hp hδ hH hHc
    (continuousOn_finsetSum Finset.univ fun k _ ↦ hKc k) hUc).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun s hs ↦ (hd s hs).continuousWithinAt)
    (fun s hs ↦ (hd s (Set.Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hint
  rw [← intervalIntegral.integral_finsetSum fun k _ ↦ hi k, ← sub_eq_iff_eq_add']
  simp only [hU0, conjTranspose_one, one_mul, mul_one] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  simp only [filterIntegral_finset_sum hp hδ (hH s hs), Finset.mul_sum, Finset.sum_mul]

/-- The integral of the transformed filtered operators is at most the `L¹` norm of the filter times
a bound on the operators `K(s)`. -/
theorem norm_integral_conj_filterIntegral_le (hp : 1 ≤ p) (hδ : 0 < δ) {K : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hUu : ∀ s ∈ Set.Icc (0 : ℝ) 1, U s ∈ unitaryGroup n ℂ) {a : ℝ}
    (hK : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖K s‖ ≤ a) :
    ‖∫ s in (0 : ℝ)..1, (U s)ᴴ * filterIntegral p δ (H s) (K s) * U s‖ ≤
      (∫ t, |spectralKernel p δ t|) * a := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans_eq
    (by rw [sub_zero, abs_one, mul_one])
  rw [Set.uIoc_of_le zero_le_one] at hs
  replace hs := Set.Ioc_subset_Icc_self hs
  rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq (hUu s hs) (hUu s hs)]
  exact (norm_filterIntegral_le hp hδ (hH s hs) (K s)).trans
    (mul_le_mul_of_nonneg_left (hK s hs) (integral_nonneg fun _ ↦ abs_nonneg _))

/-- The integral of the transformed filtered operators is Hermitian when the operators `K(s)` are;
`U` may be any family of matrices. -/
theorem isHermitian_integral_conj_filterIntegral (p : ℕ) (δ : ℝ) (U : ℝ → Matrix n n ℂ)
    {K : ℝ → Matrix n n ℂ} (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hK : ∀ s ∈ Set.Icc (0 : ℝ) 1, (K s).IsHermitian) :
    (∫ s in (0 : ℝ)..1, (U s)ᴴ * filterIntegral p δ (H s) (K s) * U s).IsHermitian := by
  rw [intervalIntegral.integral_of_le zero_le_one, IsHermitian, ← star_eq_conjTranspose]
  refine ((starL' ℝ : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ).integral_comp_comm _).symm.trans
    (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
  replace hs := Set.Ioc_subset_Icc_self hs
  exact isHermitian_conjTranspose_mul_mul (U s)
    (isHermitian_filterIntegral p δ (hH s hs) (hK s hs))

end ManyBody
