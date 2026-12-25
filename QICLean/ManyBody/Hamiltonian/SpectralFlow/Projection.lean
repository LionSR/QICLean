/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
public import QICLean.Analysis.Exponential.MatrixFilter
import Mathlib.Analysis.Calculus.Deriv.Slope
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator
import QICLean.Analysis.FilterFunction.FlowKernelDecay
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Algebra.Order.Star.Real

/-!
# Spectral patches: the filtered operator and the derivative along a path

Let `P` be a spectral patch of a Hermitian matrix `H` with separation `δ`. The filtered operator
`F(H, K)`, `SpectralFilter.filterIntegral`, has no matrix elements between the patch and its
complement, so it commutes with `P`. The commutator identity `D(H, [H, X]) = i (X - F(H, X))` then
recovers the off-diagonal blocks of any `X` from `[H, X]`.

Along a differentiable path `H(s)` with a continuous family `P(s)` of spectral patches this gives
the derivative `P' = i [D(H, H'), P]`. With `Δ = P(r) - P(s)` one has the exact identity
`[H(s), Δ] = [H(s) - H(r), P(r)]`, which determines the off-diagonal blocks of `Δ`; the diagonal
blocks are quadratic in `Δ`, because `P(r)` and `P(s)` are projections. Continuity of `P` is a
hypothesis: the separation alone does not imply it, since the patch may be exchanged for another
set of energies at any value of `s`.

## Main results

* `ManyBody.commute_filterIntegral` — the filtered operator commutes with a spectral patch.
* `ManyBody.hasDerivWithinAt_of_isSpectralPatch` — the derivative of a family of spectral patches.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Proposition `prop:main` and the
  display after it.
* Michalakis and Zwolak, arXiv:1109.1588, Lemma `lemma:global`.
-/

@[expose] public section

open Matrix MeasureTheory SpectralFilter Filter
open scoped Matrix.Norms.L2Operator Topology

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} {δ : ℝ}

/-- **The filtered operator commutes with a spectral patch.** Michalakis and Zwolak,
arXiv:1109.1588, Lemma `lemma:global` (ii). -/
theorem commute_filterIntegral (hp : 1 ≤ p) (hδ : 0 < δ) {H P : Matrix n n ℂ}
    (hH : H.IsHermitian) (hP : IsSpectralPatch H P δ) (K : Matrix n n ℂ) :
    Commute (filterIntegral p δ H K) P := by
  have hPh : P.IsHermitian := hP.isStarProjection.isSelfAdjoint
  obtain ⟨U, a, b, hU, hU', hHd, hPd⟩ : ∃ (U : Matrix n n ℂ) (a b : n → ℝ), Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧ H = U * diagonal (fun j ↦ (a j : ℂ)) * Uᴴ ∧
        P = U * diagonal (fun j ↦ (b j : ℂ)) * Uᴴ := by
    obtain ⟨U, c, hU, hU', h⟩ := exists_unitary_diagonal_of_pairwise_commute
      (fun i : Bool ↦ if i then H else P) (by rintro (_ | _) <;> simpa)
      (by
        rintro (_ | _) (_ | _)
        exacts [Commute.refl _, hP.commute.symm, hP.commute, Commute.refl _])
    exact ⟨U, c true, c false, hU, hU', h true, h false⟩
  -- The columns of `U` are common eigenvectors.
  have hcol {M : Matrix n n ℂ} {c : n → ℝ} (hM : M = U * diagonal (fun j ↦ (c j : ℂ)) * Uᴴ)
      (k : n) : M *ᵥ U.col k = (c k : ℂ) • U.col k := by
    have h1 : M * U = U * diagonal (fun j ↦ (c j : ℂ)) := by rw [hM, mul_assoc, hU, mul_one]
    ext i
    have h2 := congrFun (congrFun h1 i) k
    rw [mul_diagonal, mul_comm] at h2
    exact h2
  have hne (k : n) : U.col k ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun hU k) k
    rw [Matrix.mul_apply, one_apply_eq] at h1
    refine zero_ne_one (α := ℂ) (Eq.trans (Finset.sum_eq_zero fun i _ ↦ ?_).symm h1)
    rw [show U i k = 0 from congrFun h0 i, mul_zero]
  have hb (k : n) : b k = 0 ∨ b k = 1 := by
    have h1 : P *ᵥ P *ᵥ U.col k = P *ᵥ U.col k := by
      rw [mulVec_mulVec, hP.isStarProjection.isIdempotentElem.eq]
    rw [hcol hPd, mulVec_smul, hcol hPd, smul_smul] at h1
    have h2 := smul_left_injective ℂ (hne k) h1
    have h3 : b k * b k = b k := by exact_mod_cast h2
    rcases eq_or_ne (b k) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (mul_left_cancel₀ h (h3.trans (mul_one _).symm))
  set F := filterIntegral p δ H K
  -- In the common eigenbasis `F` vanishes between the two sides of the patch.
  have hF (k l : n) (hkl : b k ≠ b l) : (Uᴴ * F * U) k l = 0 := by
    have h1 : (Uᴴ * F * U) k l = star (U.col k) ⬝ᵥ (F *ᵥ U.col l) := star_mul_mul_apply U F k l
    have hsep : δ ≤ |a k - a l| := by
      rcases hb k with hk | hk <;> rcases hb l with hl | hl
      · exact absurd (hk.trans hl.symm) hkl
      · rw [abs_sub_comm]
        exact hP.separated _ _ _ _ (hne l) (hne k) (hcol hHd l) (by simp [hcol hPd, hl])
          (hcol hHd k) (by simp [hcol hPd, hk])
      · exact hP.separated _ _ _ _ (hne k) (hne l) (hcol hHd k) (by simp [hcol hPd, hk])
          (hcol hHd l) (by simp [hcol hPd, hl])
      · exact absurd (hk.trans hl.symm) hkl
    rw [h1, dotProduct_filterIntegral_mulVec hp hδ hH K (hcol hHd k) (hcol hHd l),
      spectralCutoff_eq_zero_of_le_abs p hsep, Complex.ofReal_zero, zero_mul]
  have hcomm : (Uᴴ * F * U) * diagonal (fun j ↦ (b j : ℂ)) =
      diagonal (fun j ↦ (b j : ℂ)) * (Uᴴ * F * U) := by
    ext k l
    rw [mul_diagonal, diagonal_mul]
    by_cases hkl : b k = b l
    · rw [hkl, mul_comm]
    · rw [hF k l hkl, zero_mul, mul_zero]
  have hFU : F = U * (Uᴴ * F * U) * Uᴴ := by
    rw [show U * (Uᴴ * F * U) * Uᴴ = (U * Uᴴ) * F * (U * Uᴴ) by simp only [mul_assoc], hU',
      one_mul, mul_one]
  have hconj (A B : Matrix n n ℂ) : (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
    rw [show (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ by simp only [mul_assoc], hU,
      mul_one, mul_assoc U A B]
  change F * P = P * F
  rw [hFU, hPd, hconj, hconj, hcomm]

omit [DecidableEq n] in
/-- A matrix that commutes with `H` commutes with every spectral patch of `H`. -/
theorem commute_of_isSpectralPatch (hδ : 0 < δ) {H P A : Matrix n n ℂ} (hH : H.IsHermitian)
    (hP : IsSpectralPatch H P δ) (hA : Commute H A) : Commute A P := by
  classical
  have h := spectralFlowGenerator_commutator le_rfl hδ hH A
  rw [hA.eq, sub_self, ← zero_smul ℂ (0 : Matrix n n ℂ), spectralFlowGenerator_smul, zero_smul,
    eq_comm, smul_eq_zero_iff_right Complex.I_ne_zero, sub_eq_zero] at h
  rw [h]
  exact commute_filterIntegral le_rfl hδ hH hP A

/-- The part of a matrix between the range and the kernel of a projection. -/
private noncomputable def offDiagonal (P X : Matrix n n ℂ) : Matrix n n ℂ :=
  P * X * (1 - P) + (1 - P) * X * P

/-- The off-diagonal blocks of `X` for a spectral patch are determined by `[H, X]`. -/
private theorem offDiagonal_eq (hp : 1 ≤ p) (hδ : 0 < δ) {H P : Matrix n n ℂ}
    (hH : H.IsHermitian) (hP : IsSpectralPatch H P δ) (X : Matrix n n ℂ) :
    offDiagonal P X =
      -(Complex.I • offDiagonal P (spectralFlowGenerator p δ H (H * X - X * H))) := by
  have hPP : P * P = P := hP.isStarProjection.isIdempotentElem.eq
  have hc := (commute_filterIntegral hp hδ hH hP X).eq
  set F := filterIntegral p δ H X
  have hF : offDiagonal P F = 0 := by
    have h1 : P * F * (1 - P) = 0 := by rw [← hc, mul_assoc, mul_sub, mul_one, hPP, sub_self,
      mul_zero]
    have h2 : (1 - P) * F * P = 0 := by rw [mul_assoc, hc, ← mul_assoc, sub_mul, one_mul, hPP,
      sub_self, zero_mul]
    rw [offDiagonal, h1, h2, add_zero]
  have hlin : offDiagonal P (Complex.I • (X - F)) = Complex.I • offDiagonal P X := by
    rw [← sub_zero (offDiagonal P X), ← hF]
    simp only [offDiagonal, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub, smul_add]
    abel
  rw [spectralFlowGenerator_commutator hp hδ hH, hlin, smul_smul, Complex.I_mul_I, neg_one_smul,
    neg_neg]

/-- For two projections the diagonal blocks of the difference are quadratic in it. -/
private theorem sub_offDiagonal_eq {P Q : Matrix n n ℂ} (hP : P * P = P) (hQ : Q * Q = Q) :
    (Q - P) - offDiagonal P (Q - P) =
      (1 - P) * ((Q - P) * (Q - P)) * (1 - P) - P * ((Q - P) * (Q - P)) * P := by
  have hP' (X : Matrix n n ℂ) : P * (P * X) = P * X := by rw [← mul_assoc, hP]
  simp only [offDiagonal, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hP, hQ, hP']
  abel

/-- If `y` differs from a convergent function by a vanishing multiple of its own size, it converges
to the same limit. -/
private theorem tendsto_of_norm_sub_le_mul {α E : Type*} [SeminormedAddCommGroup E] {l : Filter α}
    {y g : α → E} {e : α → ℝ} {L : E} (hg : Tendsto g l (𝓝 L)) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ r in l, ‖y r - g r‖ ≤ e r * ‖y r‖) : Tendsto y l (𝓝 L) := by
  have hsub : Tendsto (fun r ↦ y r - g r) l (𝓝 0) := by
    have hlim : Tendsto (fun r ↦ |e r| * (2 * (‖L‖ + 1))) l (𝓝 0) := by
      simpa using he.abs.mul_const (2 * (‖L‖ + 1))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [h, he.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
      hg.norm.eventually_le_const (lt_add_one ‖L‖)] with r hr her hgr
    have hy : ‖y r‖ ≤ 2 * (‖L‖ + 1) := by
      have h1 := norm_le_norm_sub_add (y r) (g r)
      nlinarith [norm_nonneg (y r)]
    exact hr.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _)))
  simpa using hsub.add hg

/-- **The derivative of a family of projections at a spectral patch.** The separation is needed only
at the point `s`; elsewhere `P(r)` is any projection commuting with `H(r)`. -/
theorem hasDerivWithinAt_of_isSpectralPatch_at (hp : 1 ≤ p) (hδ : 0 < δ) {S : Set ℝ}
    {H P : ℝ → Matrix n n ℂ} {K : Matrix n n ℂ} {s : ℝ} (hH : (H s).IsHermitian)
    (hK : HasDerivWithinAt H K S s) (hP : IsSpectralPatch (H s) (P s) δ)
    (hPr : ∀ r ∈ S, IsStarProjection (P r) ∧ Commute (H r) (P r))
    (hPc : ContinuousWithinAt P S s) :
    HasDerivWithinAt P (Complex.I • (spectralFlowGenerator p δ (H s) K * P s -
      P s * spectralFlowGenerator p δ (H s) K)) S s := by
  have hW := integrable_spectralFlowKernel hp hδ
  have hPP : P s * P s = P s := hP.isStarProjection.isIdempotentElem.eq
  set D := spectralFlowGenerator p δ (H s) K with hD
  have hsub : 𝓝[S \ {s}] s ≤ 𝓝[S] s := nhdsWithin_mono _ Set.sdiff_subset
  have hPt : Tendsto P (𝓝[S \ {s}] s) (𝓝 (P s)) := hPc.mono_left hsub
  rw [hasDerivWithinAt_iff_tendsto_slope] at hK ⊢
  -- The off-diagonal blocks of the difference quotient converge.
  have hDc : Continuous fun L ↦ spectralFlowGenerator p δ (H s) L :=
    continuousOn_univ.1 (continuousOn_spectralFlowGenerator hp hδ (fun _ _ ↦ hH)
      continuousOn_const continuousOn_id)
  have hod : Tendsto (fun r ↦ offDiagonal (P s) (slope P s r)) (𝓝[S \ {s}] s)
      (𝓝 (Complex.I • (D * P s - P s * D))) := by
    have hcomm (r : ℝ) (hr : r ∈ S) : H s * slope P s r - slope P s r * H s =
        P r * slope H s r - slope H s r * P r := by
      have h1 := hP.commute.eq
      have h2 := (hPr r hr).2.eq
      simp only [slope_def_module, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      congr 1
      simp only [mul_sub, sub_mul, h1, h2]
      abel
    have hlim : Tendsto (fun r ↦ -(Complex.I • offDiagonal (P s) (spectralFlowGenerator p δ (H s)
        (P r * slope H s r - slope H s r * P r)))) (𝓝[S \ {s}] s)
        (𝓝 (-(Complex.I • offDiagonal (P s) (spectralFlowGenerator p δ (H s)
          (P s * K - K * P s))))) := by
      have h1 := (hDc.tendsto _).comp ((hPt.mul hK).sub (hK.mul hPt))
      exact (((h1.const_mul (P s)).mul_const (1 - P s)).add
        ((h1.const_mul (1 - P s)).mul_const (P s))).const_smul Complex.I |>.neg
    have hval : -(Complex.I • offDiagonal (P s) (spectralFlowGenerator p δ (H s)
        (P s * K - K * P s))) = Complex.I • (D * P s - P s * D) := by
      have h1 : spectralFlowGenerator p δ (H s) (P s * K - K * P s) = P s * D - D * P s := by
        rw [hD, spectralFlowGenerator_eq, spectralFlowGenerator_eq,
          ← heisenbergAverage_mul_left hW hH hP.commute.symm,
          ← heisenbergAverage_mul_right hW hH hP.commute.symm]
        exact map_sub (heisenbergAverageₗ hW hH) _ _
      have hPP' (X : Matrix n n ℂ) : P s * (P s * X) = P s * X := by rw [← mul_assoc, hPP]
      rw [h1, ← smul_neg]
      congr 1
      simp only [offDiagonal, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hPP, hPP']
      abel
    rw [← hval]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [offDiagonal_eq hp hδ hH hP (slope P s r), hcomm r hr.1]
  -- The diagonal blocks are of size `‖P(r) - P(s)‖` times the difference quotient.
  refine tendsto_of_norm_sub_le_mul hod (e := fun r ↦ 2 * ‖P r - P s‖) ?_ ?_
  · have h1 := ((hPt.sub_const (P s)).norm.const_mul 2)
    simpa using h1
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hQQ : P r * P r = P r := (hPr r hr.1).1.isIdempotentElem.eq
    have hid : slope P s r - offDiagonal (P s) (slope P s r) =
        (1 - P s) * (slope P s r * (P r - P s)) * (1 - P s) -
          P s * (slope P s r * (P r - P s)) * P s := by
      have h1 := congrArg (fun M ↦ (r - s)⁻¹ • M) (sub_offDiagonal_eq hPP hQQ)
      rw [slope_def_module]
      generalize P r - P s = Δ at h1 ⊢
      simpa only [offDiagonal, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc] using h1
    have h1 : ‖P s‖ ≤ 1 := hP.isStarProjection.norm_le
    have h2 : ‖1 - P s‖ ≤ 1 := hP.isStarProjection.one_sub.norm_le
    have hblock {A X : Matrix n n ℂ} (hA : ‖A‖ ≤ 1) : ‖A * X * A‖ ≤ ‖X‖ := by
      calc ‖A * X * A‖ ≤ ‖A‖ * ‖X‖ * ‖A‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖X‖ * 1 := by gcongr
        _ = ‖X‖ := by ring
    rw [hid]
    calc _ ≤ ‖slope P s r * (P r - P s)‖ + ‖slope P s r * (P r - P s)‖ :=
          (norm_sub_le _ _).trans (add_le_add (hblock h2) (hblock h1))
      _ ≤ 2 * ‖P r - P s‖ * ‖slope P s r‖ := by
          have := norm_mul_le (slope P s r) (P r - P s)
          linarith

/-- **The derivative of a continuous family of spectral patches**, `P' = i [D(H, H'), P]`. Bachmann,
Michalakis, Nachtergaele and Sims, arXiv:1102.0842, the display after Proposition `prop:main`. -/
theorem hasDerivWithinAt_of_isSpectralPatch (hp : 1 ≤ p) (hδ : 0 < δ)
    {H H' P : ℝ → Matrix n n ℂ} (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hP : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralPatch (H s) (P s) δ)
    (hPc : ContinuousOn P (Set.Icc 0 1)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt P
      (Complex.I • (spectralFlowGenerator p δ (H s) (H' s) * P s -
        P s * spectralFlowGenerator p δ (H s) (H' s))) (Set.Icc 0 1) s :=
  hasDerivWithinAt_of_isSpectralPatch_at hp hδ (hH s hs) (hH' s hs) (hP s hs)
    (fun r hr ↦ ⟨(hP r hr).isStarProjection, (hP r hr).commute⟩) (hPc s hs)

end ManyBody
