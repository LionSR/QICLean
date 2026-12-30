/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayPropagation
public import QICLean.ManyBody.Dynamics.LocalInteractionOperations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import QICLean.ManyBody.Dynamics.DecayFunction.InteractionBounds
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The propagator between two times, and the difference of two propagators

Let `U` be the propagator of a time-dependent interaction on `[0, 1]`, `U' = i H(t) U`, `U(0) = 1`.
The propagator from the time `s` to the time `t` is `U(t) U(s)ᴴ`, also for `t < s`. In the variable
`r`, with the time `s + r (t - s)`, it is the propagator at the time `1` of the interaction
multiplied by `t - s`, so that the propagation bound holds between any two times.

By Duhamel's formula the conjugations of an operator with two propagators differ by the integral of
its commutators with the difference of the Hamiltonians. The terms of the difference that meet the
support are bounded by their norms, and the others by the propagation bound.

## Main results

* `ManyBody.norm_commutator_propagator_between_le`: the propagation bound between two times.
* `ManyBody.norm_conj_propagator_sub_le_integral`, `ManyBody.norm_conj_propagator_sub_le`:
  Duhamel's formula for two conjugations.
* `ManyBody.norm_propagator_sub_propagator_le`: the difference of the evolutions of two
  interactions.
* `ManyBody.norm_propagator_sub_propagator_le_of_subset`: the evolution in a region and in a
  smaller one.

## References

* B. Nachtergaele, R. Sims, A. Young, *Quasi-locality bounds for quantum lattice systems. I.
  Lieb-Robinson bounds, quasi-local maps, and spectral flow automorphisms*, arXiv:1810.02428,
  Theorems `thm:lrb` and `thm:continuity`.
-/

public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-! ### Two times -/

/-- **The propagator between two times.** For the propagator `U` of `G`, the function
`r ↦ U(s + r (t - s)) W` solves the equation of the generator `(t - s) G(s + r (t - s))`. -/
theorem hasDerivWithinAt_propagator_between {n : Type*} [Fintype n]
    {H U : ℝ → Matrix n n ℂ} (W : Matrix n n ℂ) {s t : ℝ}
    (hmaps : Set.MapsTo (fun r : ℝ ↦ s + r * (t - s)) (Set.Icc 0 1) (Set.Icc 0 1))
    (hU : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • (H r * U r)) (Set.Icc 0 1) r) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r ↦ U (s + r * (t - s)) * W)
      (Complex.I • ((t - s) • H (s + r * (t - s)) * (U (s + r * (t - s)) * W)))
      (Set.Icc 0 1) r := by
  classical
  have h1 : HasDerivWithinAt (fun r : ℝ ↦ s + r * (t - s)) (t - s) (Set.Icc 0 1) r := by
    simpa using (((hasDerivAt_id r).mul_const (t - s)).const_add s).hasDerivWithinAt
  refine ((HasDerivWithinAt.scomp r (hU _ (hmaps hr)) h1 hmaps).mul_const W).congr_deriv ?_
  simp only [smul_mul_assoc, mul_assoc, smul_comm (t - s) Complex.I]

/-- The times `s + r (t - s)`, `r ∈ [0, 1]`, lie in `[0, 1]` for `s, t ∈ [0, 1]`. -/
theorem mapsTo_between {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Set.MapsTo (fun r : ℝ ↦ s + r * (t - s)) (Set.Icc 0 1) (Set.Icc 0 1) := fun r hr ↦ by
  have h1 := mul_nonneg hr.1 ht.1
  have h2 := mul_nonneg (sub_nonneg.mpr hr.2) hs.1
  have h3 := mul_le_mul_of_nonneg_left ht.2 hr.1
  have h4 := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hr.2)
  constructor <;> linarith

/-- The integral of a nonnegative rate in the variable `r`. -/
private theorem integral_abs_mul_between {b : ℝ → ℝ} {s t : ℝ}
    (hmaps : Set.MapsTo (fun r : ℝ ↦ s + r * (t - s)) (Set.Icc 0 1) (Set.Icc 0 1))
    (hb0 : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b r) :
    ∫ r in (0 : ℝ)..1, |t - s| * b (s + r * (t - s)) = |∫ r in s..t, b r| := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) b (t - s) s
  simp only [mul_comm (t - s) _, zero_mul, add_zero, one_mul, add_sub_cancel, smul_eq_mul] at h
  rw [intervalIntegral.integral_const_mul, ← h, abs_mul, mul_comm |t - s|]
  refine congrArg (· * |t - s|) (abs_of_nonneg ?_).symm
  exact intervalIntegral.integral_nonneg zero_le_one fun r hr ↦ hb0 _ (hmaps hr)

section Propagation

variable {V : Type*} [Fintype V] [DecidableEq V] {n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕] {κ : Type*} [Fintype κ]
  {T : κ → Finset V}

/-- **The propagation bound between two times**, for the conjugation with `U(t) U(s)ᴴ`. Here `s` may
be larger than `t`. Nachtergaele, Sims and Young, arXiv:1810.02428, Theorem `thm:lrb`. -/
theorem norm_commutator_propagator_between_le (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ : ℝ → LocalInteraction 𝓡 T)
    (β : κ → ℝ → ℝ) (b : ℝ → ℝ)
    (hHerm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1))
    (hβc : ∀ k, ContinuousOn (β k) (Set.Icc 0 1)) (hbc : ContinuousOn b (Set.Icc 0 1))
    (hβ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, 0 ≤ β k t) (hb0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b t)
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, 1 < (T k).card → ‖(Φ t).term k‖ ≤ β k t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDecayBound G T (fun k ↦ β k t) F (b t))
    {U : ℝ → Matrix n n ℂ} (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t)
    {Y Z : Finset V} (hYZ : Disjoint Y Z) {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 Y) (hB : B ∈ 𝓕 Z) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(U t * (U s)ᴴ)ᴴ * A * (U t * (U s)ᴴ) * B - B * ((U t * (U s)ᴴ)ᴴ * A * (U t * (U s)ᴴ))‖ ≤
      2 * ‖A‖ * ‖B‖ * ((Real.exp (2 * C * |∫ r in s..t, b r|) - 1) / C) *
        ∑ x ∈ interactionBoundary T Y, ∑ y ∈ interactionBoundary T Z, F (G.edist x y) := by
  have hmaps := mapsTo_between hs ht
  have hpath : ContinuousOn (fun r : ℝ ↦ s + r * (t - s)) (Set.Icc 0 1) := by fun_prop
  have hUs : U s * (U s)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem
      (MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
        (fun s hs ↦ LocalInteraction.isHermitian_hamiltonian (hHerm s hs)) hU0 hU hs)
  have h := norm_commutator_propagator_le_of_continuousOn G hF hC
    (fun r ↦ (t - s) • Φ (s + r * (t - s))) (fun k r ↦ |t - s| * β k (s + r * (t - s)))
    (fun r ↦ |t - s| * b (s + r * (t - s)))
    (fun r hr k ↦ LocalInteraction.isHermitian_smul_term _ (hHerm _ (hmaps hr) k))
    (fun k ↦ ((hcont k).comp hpath hmaps).const_smul (t - s))
    (fun k ↦ ((hβc k).comp hpath hmaps).const_mul _) ((hbc.comp hpath hmaps).const_mul _)
    (fun r hr k ↦ mul_nonneg (abs_nonneg _) (hβ0 _ (hmaps hr) k))
    (fun r hr ↦ mul_nonneg (abs_nonneg _) (hb0 _ (hmaps hr)))
    (fun r hr k hk ↦ by
      rw [LocalInteraction.norm_smul_term]
      exact mul_le_mul_of_nonneg_left (hβ _ (hmaps hr) k hk) (abs_nonneg _))
    (fun r hr x y ↦ by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb _ (hmaps hr) x y) (abs_nonneg _))
    (fun r ↦ U (s + r * (t - s)) * (U s)ᴴ) (by simpa using hUs)
    (fun r hr ↦ by
      rw [LocalInteraction.hamiltonian_smul]
      exact hasDerivWithinAt_propagator_between _ hmaps hU hr) hYZ hA hB
    (Set.right_mem_Icc.mpr zero_le_one)
  rw [integral_abs_mul_between hmaps hb0] at h
  simpa only [one_mul, add_sub_cancel] using h

end Propagation

/-! ### Duhamel's formula -/

/-- The derivative of `W M Wᴴ` along the propagator `W` of `H`. -/
private theorem hasDerivWithinAt_mul_mul_conjTranspose {n : Type*} [Fintype n]
    {H W : ℝ → Matrix n n ℂ} {I : Set ℝ} {s : ℝ} (hH : (H s).IsHermitian)
    (hW : HasDerivWithinAt W (Complex.I • (H s * W s)) I s) (M : Matrix n n ℂ) :
    HasDerivWithinAt (fun s ↦ W s * M * (W s)ᴴ)
      (Complex.I • (H s * (W s * M * (W s)ᴴ) - W s * M * (W s)ᴴ * H s)) I s := by
  classical
  have h1 : HasDerivWithinAt (fun r ↦ (W r)ᴴ) (Complex.I • (H s * W s))ᴴ I s := by
    simpa only [star_eq_conjTranspose] using hW.star
  refine ((hW.mul_const M).mul h1).congr_deriv ?_
  simp only [conjTranspose_smul, conjTranspose_mul, hH.eq, Complex.star_def, Complex.conj_I,
    smul_mul_assoc, mul_smul_comm, neg_smul, mul_assoc, smul_sub, mul_neg, ← sub_eq_add_neg]

/-- **Duhamel's formula for two conjugations, integrated.** The conjugations of `A` with the
propagators `U` and `W` of `G` and `H` differ by at most the integral of a bound `φ` on the
commutators of `G - H` with `(W(t) W(s)ᴴ)ᴴ A W(t) W(s)ᴴ`. -/
theorem norm_conj_propagator_sub_le_integral_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {G H U W : ℝ → Matrix n n ℂ} (hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, (G s).IsHermitian)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian) (hU0 : U 0 = 1) (hW0 : W 0 = 1)
    (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • (G s * U s)) (Set.Icc 0 1) s)
    (hW : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt W (Complex.I • (H s * W s)) (Set.Icc 0 1) s) (A : Matrix n n ℂ)
    {t : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖(W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ) * (G s - H s) -
        (G s - H s) * ((W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ))‖ ≤ φ s) :
    ‖(U t)ᴴ * A * U t - (W t)ᴴ * A * W t‖ ≤ ∫ s in (0 : ℝ)..t, φ s := by
  have hWt : W t * (W t)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem
      (MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc hH hW0 hW ht)
  set M := (W t)ᴴ * A * W t with hM
  have hK (s : ℝ) : (W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ) = W s * M * (W s)ᴴ := by
    simp only [hM, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [hK] at hB
  have hsub : Set.Icc 0 t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right ht.2
  have h := norm_sub_le_integral_of_hasDerivWithinAt_Icc
    (f := fun s ↦ (U s)ᴴ * (W s * M * (W s)ᴴ) * U s) (φ := φ)
    (fun s hs ↦ (MatrixEvolution.hasDerivWithinAt_conjTranspose_mul_mul (hG s (hsub hs))
      (hU s (hsub hs)) (hasDerivWithinAt_mul_mul_conjTranspose (hH s (hsub hs)) (hW s (hsub hs)) M)
      (hU s (hsub hs))).mono hsub) hφ (fun s hs ↦ ?_) (Set.right_mem_Icc.mpr ht.1)
  · have h1 : (U t)ᴴ * (W t * M * (W t)ᴴ) * U t = (U t)ᴴ * A * U t := by
      rw [← hK, hWt, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have h0 : (U 0)ᴴ * (W 0 * M * (W 0)ᴴ) * U 0 = M := by simp [hU0, hW0]
    rwa [h1, h0] at h
  · have hUu := MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU0 hU (hsub hs)
    rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq hUu hUu, ← smul_add, norm_smul,
      Complex.norm_I, one_mul]
    refine le_of_eq_of_le (congrArg norm ?_) (hB s hs)
    noncomm_ring

/-- Duhamel comparison with a commutator bound on the full time interval. -/
theorem norm_conj_propagator_sub_le_integral {n : Type*} [Fintype n] [DecidableEq n]
    {G H U W : ℝ → Matrix n n ℂ} (hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, (G s).IsHermitian)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian) (hU0 : U 0 = 1) (hW0 : W 0 = 1)
    (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • (G s * U s)) (Set.Icc 0 1) s)
    (hW : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt W (Complex.I • (H s * W s)) (Set.Icc 0 1) s) (A : Matrix n n ℂ)
    {t : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ) * (G s - H s) -
        (G s - H s) * ((W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ))‖ ≤ φ s) :
    ‖(U t)ᴴ * A * U t - (W t)ᴴ * A * W t‖ ≤ ∫ s in (0 : ℝ)..t, φ s :=
  norm_conj_propagator_sub_le_integral_Icc hG hH hU0 hW0 hU hW A hφ ht
    (fun s hs ↦ hB s (Set.Icc_subset_Icc_right ht.2 hs))

/-- **Duhamel's formula for two conjugations.** The conjugations of `A` with the propagators `U` and
`W` of `G` and `H` differ by at most the largest commutator of `G - H` with
`(W(t) W(s)ᴴ)ᴴ A W(t) W(s)ᴴ`. -/
theorem norm_conj_propagator_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {G H U W : ℝ → Matrix n n ℂ} (hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, (G s).IsHermitian)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian) (hU0 : U 0 = 1) (hW0 : W 0 = 1)
    (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • (G s * U s)) (Set.Icc 0 1) s)
    (hW : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt W (Complex.I • (H s * W s)) (Set.Icc 0 1) s) (A : Matrix n n ℂ) {t B : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ) * (G s - H s) -
        (G s - H s) * ((W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ))‖ ≤ B) :
    ‖(U t)ᴴ * A * U t - (W t)ᴴ * A * W t‖ ≤ B := by
  have h := norm_conj_propagator_sub_le_integral hG hH hU0 hW0 hU hW A continuous_const ht hB
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact h.trans (mul_le_of_le_one_left ((norm_nonneg _).trans (hB t ht)) ht.2)

/-! ### The evolutions of two interactions -/

section Difference

variable {V : Type*} [Fintype V] [DecidableEq V] {n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsLocalNet 𝓡] {κ : Type*} [Fintype κ]
  {T : κ → Finset V}

/-- The difference at the time `1`, for continuous rates. -/
private theorem norm_propagator_sub_propagator_one_le (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ Ψ : ℝ → LocalInteraction 𝓡 T)
    (β : κ → ℝ → ℝ) (b d : ℝ → ℝ)
    (hΦ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hΨ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Ψ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Ψ t).term k) (Set.Icc 0 1))
    (hβc : ∀ k, ContinuousOn (β k) (Set.Icc 0 1)) (hbc : ContinuousOn b (Set.Icc 0 1))
    (hdc : ContinuousOn d (Set.Icc 0 1))
    (hβ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, 0 ≤ β k t) (hb0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b t)
    (hd0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ d t)
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, 1 < (T k).card → ‖(Ψ t).term k‖ ≤ β k t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDecayBound G T (fun k ↦ β k t) F (b t))
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDecayBound G T (fun k ↦ ‖(Φ t).term k - (Ψ t).term k‖) F (d t))
    {R : Finset V} (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, (T k).Nonempty → Disjoint R (T k) →
      (Φ t).term k = (Ψ t).term k)
    {U W : ℝ → Matrix n n ℂ} (hU0 : U 0 = 1) (hW0 : W 0 = 1)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t)
    (hW : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt W (Complex.I • ((Ψ t).hamiltonian * W t)) (Set.Icc 0 1) t)
    {S : Finset V} {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S) :
    ‖(U 1)ᴴ * A * U 1 - (W 1)ᴴ * A * W 1‖ ≤
      2 * ‖A‖ * Real.exp (2 * C * ∫ r in (0 : ℝ)..1, b r) * (∫ r in (0 : ℝ)..1, d r) *
        ∑ x ∈ S, ∑ y ∈ R, F (G.edist x y) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  have hnet : IsObservableNet 𝓡 𝓡 := { commute_field := IsLocalNet.commute_of_disjoint }
  set E : ℝ := Real.exp (2 * C * ∫ r in (0 : ℝ)..1, b r) with hE
  set M : ℝ := ∑ x ∈ S, ∑ y ∈ R, F (G.edist x y) with hMdef
  have hEb (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : Real.exp (2 * C * |∫ r in s..1, b r|) ≤ E := by
    have hi {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
        IntervalIntegrable b MeasureTheory.volume u v :=
      (hbc.mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
    have h0 : 0 ≤ ∫ r in s..1, b r :=
      intervalIntegral.integral_nonneg hs.2 fun r hr ↦ hb0 r ⟨hs.1.trans hr.1, hr.2⟩
    have h2 : 0 ≤ ∫ r in (0 : ℝ)..s, b r :=
      intervalIntegral.integral_nonneg hs.1 fun r hr ↦ hb0 r ⟨hr.1, hr.2.trans hs.2⟩
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hi (Set.left_mem_Icc.mpr zero_le_one) hs) (hi hs h1)
    rw [abs_of_nonneg h0, hE]
    gcongr
    linarith
  have hE1 : 1 ≤ E := (Real.one_le_exp (by positivity)).trans (hEb 1 h1)
  have hWu {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :=
    MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
      (fun s hs ↦ LocalInteraction.isHermitian_hamiltonian (hΨ s hs)) hW0 hW hs
  -- the commutators with the terms of the difference
  have hcomm (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖(W 1 * (W s)ᴴ)ᴴ * A * (W 1 * (W s)ᴴ) * ((Φ s).hamiltonian - (Ψ s).hamiltonian) -
        ((Φ s).hamiltonian - (Ψ s).hamiltonian) * ((W 1 * (W s)ᴴ)ᴴ * A * (W 1 * (W s)ᴴ))‖ ≤
      2 * ‖A‖ * E * d s * M := by
    set K := (W 1 * (W s)ᴴ)ᴴ * A * (W 1 * (W s)ᴴ) with hK
    have hKn : ‖K‖ = ‖A‖ := by
      have hm : W 1 * (W s)ᴴ ∈ unitaryGroup n ℂ := mul_mem (hWu h1) (Unitary.star_mem (hWu hs))
      rw [hK, MatrixEvolution.norm_conjTranspose_mul_mul_eq hm hm]
    set D : κ → Matrix n n ℂ := fun k ↦ (Φ s).term k - (Ψ s).term k with hD
    have hDm (k : κ) : D k ∈ 𝓡 (T k) := sub_mem ((Φ s).mem k) ((Ψ s).mem k)
    have hFS (Y : Finset V) : 0 ≤ ∑ x ∈ S, ∑ y ∈ Y, F (G.edist x y) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hF.nonneg _
    have hterm (k : κ) : ‖K * D k - D k * K‖ ≤ 2 * ‖A‖ *
        ((if ¬ Disjoint S (T k) ∧ ¬ Disjoint R (T k) then ‖D k‖ else 0) + (E - 1) / C *
          if ¬ Disjoint R (T k) then ‖D k‖ * ∑ x ∈ S, ∑ y ∈ T k, F (G.edist x y) else 0) := by
      have hEC : 0 ≤ (E - 1) / C := div_nonneg (sub_nonneg.mpr hE1) hC.le
      have hq := mul_nonneg (norm_nonneg (D k)) (hFS (T k))
      have hlrb (hdis : Disjoint S (T k)) : ‖K * D k - D k * K‖ ≤
          2 * ‖A‖ * ((E - 1) / C * (‖D k‖ * ∑ x ∈ S, ∑ y ∈ T k, F (G.edist x y))) := by
        refine (norm_commutator_propagator_between_le G hF hC Ψ β b hΨ hcont hβc hbc hβ0 hb0 hβ hb
          hW0 hW hdis hA (hDm k) hs h1).trans ?_
        have hsum := sum_interactionBoundary_le (G := G) hF.nonneg T S (T k)
        calc _ ≤ 2 * ‖A‖ * ‖D k‖ * ((E - 1) / C) * ∑ x ∈ S, ∑ y ∈ T k, F (G.edist x y) := by
              gcongr
              · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hF.nonneg _
              · exact hEb s hs
          _ = _ := by ring
      by_cases hRk : Disjoint R (T k)
      · rcases (T k).eq_empty_or_nonempty with he | hne
        · refine (hlrb (by simp [he])).trans_eq ?_
          simp [he]
        · have hz : D k = 0 := sub_eq_zero.mpr (hR s hs k hne hRk)
          simp [hz]
      · by_cases hSk : Disjoint S (T k)
        · simpa [hRk, hSk] using hlrb hSk
        · refine (norm_commutator_le _ _).trans ?_
          rw [hKn, ite_eq_left ⟨hSk, hRk⟩, ite_eq_left hRk, mul_assoc 2 ‖D k‖, mul_comm ‖D k‖,
            ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hEC hq))
            (by positivity)
    have hdiff : (Φ s).hamiltonian - (Ψ s).hamiltonian = ∑ k, D k :=
      (Finset.sum_sub_distrib _ _).symm
    rw [hdiff, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun k _ ↦ hterm k).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      ← Finset.sum_filter]
    have hn := (hd s hs).sum_meeting_le (fun k ↦ norm_nonneg _) S R
    have hf := (hd s hs).sum_mul_sum_sum_le (fun k ↦ norm_nonneg _) (F₁ := F) (F₁₂ := F)
      hF.nonneg (hd0 s hs) hF.sum_mul_le S R
    calc _ ≤ 2 * ‖A‖ * (d s * M + (E - 1) / C * (C * d s * M)) := by
          have hEC : 0 ≤ (E - 1) / C := div_nonneg (sub_nonneg.mpr hE1) hC.le
          gcongr
      _ = _ := by field_simp; ring
  -- a continuous extension of the rate `d`
  set d' : ℝ → ℝ := IccExtend zero_le_one fun s ↦ d s.val with hd'
  have hdd (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : d' s = d s := IccExtend_of_mem zero_le_one _ hs
  have hd'c : Continuous d' :=
    Continuous.Icc_extend' (continuousOn_iff_continuous_domRestrict.mp hdc)
  refine (norm_conj_propagator_sub_le_integral
    (fun s hs ↦ LocalInteraction.isHermitian_hamiltonian (hΦ s hs))
    (fun s hs ↦ LocalInteraction.isHermitian_hamiltonian (hΨ s hs)) hU0 hW0 hU hW A
    (φ := fun s ↦ 2 * ‖A‖ * E * d' s * M) (by fun_prop) h1 (fun s hs ↦ by
      rw [hdd s hs]
      exact hcomm s hs)).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr (g := d) fun s hs ↦ hdd s (by
      rwa [Set.uIcc_of_le zero_le_one] at hs)]

/-- **The difference of the evolutions of two interactions.** Let the terms of `Ψ` on at least two
sites have an `F`-decay bound `b(t)`, and let `Φ - Ψ` have an `F`-decay bound `d(t)` and only terms
that meet the region `R`. For `A` supported on `S`, the evolutions of `A` from the time `s` to the
time `t` differ by at most
`2 ‖A‖ e^{2C |∫ b|} |∫ d| ∑_{x ∈ S} ∑_{y ∈ R} F(d(x, y))`, with the integrals from `s` to `t`.

For `R` the set of all sites this is Theorem `thm:continuity` (i) of Nachtergaele, Sims and Young,
arXiv:1810.02428, with `d(t) = ‖Φ(t) - Ψ(t)‖_F`; the smaller of the two rates may be taken, since
the interactions may be exchanged. The terms of `Φ` need no bound of their own, and the common terms
on the single sites none at all. -/
theorem norm_propagator_sub_propagator_le (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ Ψ : ℝ → LocalInteraction 𝓡 T)
    (β : κ → ℝ → ℝ) (b d : ℝ → ℝ)
    (hΦ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hΨ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Ψ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Ψ t).term k) (Set.Icc 0 1))
    (hβc : ∀ k, ContinuousOn (β k) (Set.Icc 0 1)) (hbc : ContinuousOn b (Set.Icc 0 1))
    (hdc : ContinuousOn d (Set.Icc 0 1))
    (hβ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, 0 ≤ β k t) (hb0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b t)
    (hd0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ d t)
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, 1 < (T k).card → ‖(Ψ t).term k‖ ≤ β k t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDecayBound G T (fun k ↦ β k t) F (b t))
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDecayBound G T (fun k ↦ ‖(Φ t).term k - (Ψ t).term k‖) F (d t))
    {R : Finset V} (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, (T k).Nonempty → Disjoint R (T k) →
      (Φ t).term k = (Ψ t).term k)
    {U W : ℝ → Matrix n n ℂ} (hU0 : U 0 = 1) (hW0 : W 0 = 1)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t)
    (hW : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt W (Complex.I • ((Ψ t).hamiltonian * W t)) (Set.Icc 0 1) t)
    {S : Finset V} {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(U t * (U s)ᴴ)ᴴ * A * (U t * (U s)ᴴ) - (W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ)‖ ≤
      2 * ‖A‖ * Real.exp (2 * C * |∫ r in s..t, b r|) * |∫ r in s..t, d r| *
        ∑ x ∈ S, ∑ y ∈ R, F (G.edist x y) := by
  have hmaps := mapsTo_between hs ht
  have hpath : ContinuousOn (fun r : ℝ ↦ s + r * (t - s)) (Set.Icc 0 1) := by fun_prop
  have hunit {Ξ : ℝ → LocalInteraction 𝓡 T} {P : ℝ → Matrix n n ℂ}
      (hΞ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Ξ t).term k).IsHermitian) (hP0 : P 0 = 1)
      (hP : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt P (Complex.I • ((Ξ t).hamiltonian * P t)) (Set.Icc 0 1) t) :
      P (s + 0 * (t - s)) * (P s)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem
      (MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
        (fun s hs ↦ LocalInteraction.isHermitian_hamiltonian (hΞ s hs)) hP0 hP hs)
  have hder {Ξ : ℝ → LocalInteraction 𝓡 T} {P : ℝ → Matrix n n ℂ}
      (hP : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt P (Complex.I • ((Ξ t).hamiltonian * P t)) (Set.Icc 0 1) t) (r : ℝ)
      (hr : r ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt (fun r ↦ P (s + r * (t - s)) * (P s)ᴴ)
        (Complex.I • (((t - s) • Ξ (s + r * (t - s))).hamiltonian *
          (P (s + r * (t - s)) * (P s)ᴴ))) (Set.Icc 0 1) r := by
    rw [LocalInteraction.hamiltonian_smul]
    exact hasDerivWithinAt_propagator_between _ hmaps hP hr
  have hscale {w : κ → ℝ} {a : ℝ} (h : HasDecayBound G T w F a) :
      HasDecayBound G T (fun k ↦ |t - s| * w k) F (|t - s| * a) := fun x y ↦ by
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x y) (abs_nonneg _)
  have hsub (r : ℝ) (k : κ) : ((t - s) • Φ r).term k - ((t - s) • Ψ r).term k =
      (t - s) • ((Φ r).term k - (Ψ r).term k) := (smul_sub _ _ _).symm
  have h := norm_propagator_sub_propagator_one_le G hF hC
    (fun r ↦ (t - s) • Φ (s + r * (t - s))) (fun r ↦ (t - s) • Ψ (s + r * (t - s)))
    (fun k r ↦ |t - s| * β k (s + r * (t - s))) (fun r ↦ |t - s| * b (s + r * (t - s)))
    (fun r ↦ |t - s| * d (s + r * (t - s)))
    (fun r hr k ↦ LocalInteraction.isHermitian_smul_term _ (hΦ _ (hmaps hr) k))
    (fun r hr k ↦ LocalInteraction.isHermitian_smul_term _ (hΨ _ (hmaps hr) k))
    (fun k ↦ ((hcont k).comp hpath hmaps).const_smul (t - s))
    (fun k ↦ ((hβc k).comp hpath hmaps).const_mul _) ((hbc.comp hpath hmaps).const_mul _)
    ((hdc.comp hpath hmaps).const_mul _)
    (fun r hr k ↦ mul_nonneg (abs_nonneg _) (hβ0 _ (hmaps hr) k))
    (fun r hr ↦ mul_nonneg (abs_nonneg _) (hb0 _ (hmaps hr)))
    (fun r hr ↦ mul_nonneg (abs_nonneg _) (hd0 _ (hmaps hr)))
    (fun r hr k hk ↦ by
      rw [LocalInteraction.norm_smul_term]
      exact mul_le_mul_of_nonneg_left (hβ _ (hmaps hr) k hk) (abs_nonneg _))
    (fun r hr ↦ hscale (hb _ (hmaps hr)))
    (fun r hr ↦ by
      simp only [hsub, norm_smul, Real.norm_eq_abs]
      exact hscale (hd _ (hmaps hr))) (R := R)
    (fun r hr k hk hRk ↦ congrArg ((t - s) • ·) (hR _ (hmaps hr) k hk hRk))
    (hunit hΦ hU0 hU) (hunit hΨ hW0 hW) (hder hU) (hder hW) hA
  rw [integral_abs_mul_between hmaps hb0, integral_abs_mul_between hmaps hd0] at h
  simpa only [one_mul, add_sub_cancel] using h

/-- **The evolution in a region and in a smaller one.** Let `Φ` have an `F`-decay bound `b(t)`, and
let `W` be the propagator of the terms of `Φ` contained in the region `D`. For `A` supported on
`S ⊆ D`, the evolutions of `A` from the time `s` to the time `t` differ by at most
`2 ‖A‖ e^{2C |∫ b|} |∫ b| ∑_{x ∈ S} ∑_{y ∉ D} F(d(x, y))`. Nachtergaele, Sims and Young,
arXiv:1810.02428, Theorem `thm:continuity` (ii); the inclusion `S ⊆ D` is not used. -/
theorem norm_propagator_sub_propagator_le_of_subset (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ : ℝ → LocalInteraction 𝓡 T) (b : ℝ → ℝ)
    (hΦ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1))
    (hbc : ContinuousOn b (Set.Icc 0 1)) (hb0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDecayBound G T (fun k ↦ ‖(Φ t).term k‖) F (b t))
    (D : Finset V) {U W : ℝ → Matrix n n ℂ} (hU0 : U 0 = 1) (hW0 : W 0 = 1)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t)
    (hW : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt W
      (Complex.I • (((Φ t).restrict fun k ↦ T k ⊆ D).hamiltonian * W t)) (Set.Icc 0 1) t)
    {S : Finset V} {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(U t * (U s)ᴴ)ᴴ * A * (U t * (U s)ᴴ) - (W t * (W s)ᴴ)ᴴ * A * (W t * (W s)ᴴ)‖ ≤
      2 * ‖A‖ * Real.exp (2 * C * |∫ r in s..t, b r|) * |∫ r in s..t, b r| *
        ∑ x ∈ S, ∑ y ∈ Dᶜ, F (G.edist x y) := by
  have hle {w : κ → ℝ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ k, w k ≤ ‖(Φ r).term k‖) :
      HasDecayBound G T w F (b r) := fun x y ↦
    (Finset.sum_le_sum fun k _ ↦ hw k).trans (hb r hr x y)
  refine norm_propagator_sub_propagator_le G hF hC Φ
    (fun t ↦ (Φ t).restrict fun k ↦ T k ⊆ D) (fun k t ↦ ‖((Φ t).restrict fun k ↦ T k ⊆ D).term k‖)
    b b hΦ (fun t ht k ↦ LocalInteraction.isHermitian_restrict_term (hΦ t ht k)) ?_ ?_ hbc hbc
    (fun _ _ _ ↦ norm_nonneg _) hb0 hb0 (fun _ _ _ _ ↦ le_rfl) (fun r hr ↦ hle hr fun k ↦ ?_)
    (fun r hr ↦ hle hr fun k ↦ ?_) (fun r _ k _ hk ↦ ?_) hU0 hW0 hU hW hA hs ht
  all_goals try intro k
  · by_cases hk : T k ⊆ D
    · simpa [hk] using hcont k
    · simpa [hk] using continuousOn_const
  · by_cases hk : T k ⊆ D
    · simpa [hk] using (hcont k).norm
    · simpa [hk] using continuousOn_const
  · by_cases hk : T k ⊆ D <;> simp [hk]
  · by_cases hk : T k ⊆ D <;> simp [hk]
  · have hk' : T k ⊆ D := fun v hv ↦ by
      by_contra hvD
      exact Finset.disjoint_left.mp hk (Finset.mem_compl.mpr hvD) hv
    simp [hk']

end Difference

end ManyBody
