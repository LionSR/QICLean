/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKronecker
public import QICLean.Channel.Convexity.OperatorConvexJensen
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import QICLean.Analysis.Convexity.RpowConvexity
import QICLean.Analysis.FunctionalCalculus.FiniteKroneckerPowers
import QICLean.Analysis.FunctionalCalculus.MatrixPowers
import QICLean.Channel.Convexity.OperatorMonotoneJensen
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
import QICLean.Analysis.FunctionalCalculus.CfcKronecker

/-!
# Operator perspectives, Wolf Theorem 5.14, and Corollaries 5.4 and 5.5

This module formalizes Wolf's general joint operator convexity theorem
(*Quantum Channels & Operations*, Theorem 5.14, Equation (5.41)) together with its
operator-perspective and tensor-power consequences (Corollary 5.4(2, 3) and Corollary 5.5(2)).

## Main definitions

* `Matrix.operatorPerspective`: the operator perspective
  `F(L, R) = g(R)^{1/2} * cfc f (g(R)^{-1/2} * h(L) * g(R)^{-1/2}) * g(R)^{1/2}`
  from Wolf Equation (5.41).

## Main results

* `Matrix.convexOn_operatorPerspective_of_antitoneOn_Ici`: Wolf Theorem 5.14(1) on `[0, ∞)`:
  joint operator convexity of `F` when `g > 0` is concave, `h ≥ 0` is concave, and `f` is operator
  anti-monotone on `[0, ∞)` with `f 0 ≤ 0`.
* `Matrix.convexOn_operatorPerspective_of_monotoneOn_Iic`: companion to Wolf Theorem 5.14(1) on
  `(-∞, 0]`: joint operator convexity when `h ≤ 0` is convex and `f` is operator monotone on
  `(-∞, 0]` with `f 0 ≤ 0`.
* `Matrix.convexOn_operatorPerspective_of_convexOn` and
  `Matrix.convexOn_operatorPerspective_of_convexOn_Ici`: Wolf Theorem 5.14(2): joint operator
  convexity when `g > 0` is concave, `h` is affine, and `f` is operator convex on `I ∋ 0` with
  `f 0 ≤ 0`.
* `Matrix.isOperatorMonotoneOn_rpow`, `Matrix.isOperatorAntitoneOn_neg_rpow`,
  `Matrix.isOperatorConvexOn_rpow`, `Matrix.isOperatorConvexOn_mul_log`: standard operator
  monotonicity and convexity instances on `[0, ∞)`.
* `Matrix.concaveOn_rpow_conj_rpow_rpow`: Wolf Corollary 5.4(2): joint operator concavity of
  `(L, R) ↦ R^{β/2} (R^{-β/2} L^γ R^{-β/2})^α R^{β/2}` for `α, β, γ ∈ [0, 1]`,
  `L ≥ 0`, `R > 0`.
* `Matrix.convexOn_rpow_conj_sum_cfc`: Wolf Corollary 5.4(3): joint operator convexity of
  `(L, R) ↦ R^{β/2} f(∑_i R^{-β/2} L_i R^{-β/2}) R^{β/2}` for `β ∈ [0, 1]`, `L_i ≥ 0`,
  `R > 0`, and operator-convex `f` on `[0, ∞)` with `f 0 ≤ 0`.
* `Matrix.rpow_kronecker_rpow_concave_general`: two-factor tensor-power joint operator concavity
  for arbitrary (possibly unequal) finite index types `m` and `n`.
* `Matrix.concaveOn_piKronecker_rpow`: Wolf Corollary 5.5(2): joint operator concavity of
  `A ↦ ⨂_{i : Fin N} (A i) ^ (x i)` on positive semidefinite tuples for `x_i ≥ 0`,
  `∑ x_i ≤ 1`.

**Corrected (false-source, negative half-line and invertible denominator):** Wolf Theorem 5.14(1)
fails on the negative half-line `(-∞, 0]` as printed (the counterexample lives in
`QICLean.Channel.Convexity.OperatorConvexCounterexamples`); the counterexample and corrected
companion statement are documented in `docs/paper-gaps/wolf_ch5_thm513_and_perspective_domain.tex`.
In Corollaries 5.4(2, 3), the denominator `R` is required to be positive definite because negative
fractional powers `R^{-β/2}` appear; see
`docs/paper-gaps/wolf_ch5_quadratic_perspective_domain.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

noncomputable section

namespace Matrix

/-! ### Operator perspective definition and shared Kraus setup -/

/-- The operator perspective map of Wolf Theorem 5.14, Equation (5.41):
`F(L, R) = g(R)^{1/2} * cfc f (g(R)^{-1/2} * h(L) * g(R)^{-1/2}) * g(R)^{1/2}`. -/
def operatorPerspective {E₁ E₂ n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (g : E₂ → Matrix n n ℂ) (h : E₁ → Matrix n n ℂ)
    (p : E₁ × E₂) : Matrix n n ℂ :=
  (g p.2) ^ (1 / 2 : ℝ) *
    cfc f ((g p.2) ^ (-(1 / 2 : ℝ)) * h p.1 * (g p.2) ^ (-(1 / 2 : ℝ))) *
    (g p.2) ^ (1 / 2 : ℝ)

private def conjMap {n : Type*} [Fintype n] (K : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := Kᴴ * X * K
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

private lemma conjMap_isPositive {n : Type*} [Fintype n] (K : Matrix n n ℂ) :
    IsPositiveMap (conjMap K) := fun _ hX ↦ hX.conjTranspose_mul_mul_same K

private lemma operatorPerspective_kraus_setup {n : Type*} [Fintype n] [DecidableEq n]
    {G₁ G₂ G : Matrix n n ℂ} (hG₁ : G₁.PosDef) (hG₂ : G₂.PosDef) (hG : G.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hG_le : a • G₁ + b • G₂ ≤ G)
    (H₁ H₂ : Matrix n n ℂ) :
    let K : Fin 2 → Matrix n n ℂ :=
      ![(Real.sqrt a : ℝ) • (G₁ ^ (1 / 2 : ℝ) * G ^ (-(1 / 2 : ℝ))),
        (Real.sqrt b : ℝ) • (G₂ ^ (1 / 2 : ℝ) * G ^ (-(1 / 2 : ℝ)))]
    let X : Fin 2 → Matrix n n ℂ :=
      ![G₁ ^ (-(1 / 2 : ℝ)) * H₁ * G₁ ^ (-(1 / 2 : ℝ)),
        G₂ ^ (-(1 / 2 : ℝ)) * H₂ * G₂ ^ (-(1 / 2 : ℝ))]
    (∑ i : Fin 2, conjMap (K i) 1 ≤ 1) ∧
    (∑ i : Fin 2, conjMap (K i) (X i) =
      G ^ (-(1 / 2 : ℝ)) * (a • H₁ + b • H₂) * G ^ (-(1 / 2 : ℝ))) ∧
    (∀ Y : Fin 2 → Matrix n n ℂ,
      G ^ (1 / 2 : ℝ) * (∑ i : Fin 2, conjMap (K i) (Y i)) * G ^ (1 / 2 : ℝ) =
        a • (G₁ ^ (1 / 2 : ℝ) * Y 0 * G₁ ^ (1 / 2 : ℝ)) +
          b • (G₂ ^ (1 / 2 : ℝ) * Y 1 * G₂ ^ (1 / 2 : ℝ))) := by
  intro K X
  have hK0h : (K 0)ᴴ = (Real.sqrt a : ℝ) • (G ^ (-(1 / 2 : ℝ)) * G₁ ^ (1 / 2 : ℝ)) := by
    simp only [K, Matrix.cons_val_zero, conjTranspose_smul, star_trivial, conjTranspose_mul,
      (hG₁.rpow_isHermitian _).eq, (hG.rpow_isHermitian _).eq]
  have hK1h : (K 1)ᴴ = (Real.sqrt b : ℝ) • (G ^ (-(1 / 2 : ℝ)) * G₂ ^ (1 / 2 : ℝ)) := by
    simp only [K, Matrix.cons_val_one, Matrix.cons_val_zero, conjTranspose_smul, star_trivial,
      conjTranspose_mul, (hG₂.rpow_isHermitian _).eq, (hG.rpow_isHermitian _).eq]
  have hsq_a : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
  have hsq_b : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb
  have hK0_mul (M : Matrix n n ℂ) :
      conjMap (K 0) M =
        a • (G ^ (-(1 / 2 : ℝ)) * (G₁ ^ (1 / 2 : ℝ) * M * G₁ ^ (1 / 2 : ℝ)) *
          G ^ (-(1 / 2 : ℝ))) := by
    change (K 0)ᴴ * M * K 0 = _
    rw [hK0h]
    simp only [K, Matrix.cons_val_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq_a,
      Matrix.mul_assoc]
  have hK1_mul (M : Matrix n n ℂ) :
      conjMap (K 1) M =
        b • (G ^ (-(1 / 2 : ℝ)) * (G₂ ^ (1 / 2 : ℝ) * M * G₂ ^ (1 / 2 : ℝ)) *
          G ^ (-(1 / 2 : ℝ))) := by
    change (K 1)ᴴ * M * K 1 = _
    rw [hK1h]
    simp only [K, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hsq_b, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two, hK0_mul 1, hK1_mul 1, Matrix.mul_one, Matrix.mul_one,
      hG₁.rpow_half_mul_rpow_half, hG₂.rpow_half_mul_rpow_half]
    have hlhs : a • (G ^ (-(1 / 2 : ℝ)) * G₁ * G ^ (-(1 / 2 : ℝ))) +
        b • (G ^ (-(1 / 2 : ℝ)) * G₂ * G ^ (-(1 / 2 : ℝ))) =
        G ^ (-(1 / 2 : ℝ)) * (a • G₁ + b • G₂) * G ^ (-(1 / 2 : ℝ)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hrhs : G ^ (-(1 / 2 : ℝ)) * G * G ^ (-(1 / 2 : ℝ)) = 1 := by
      calc G ^ (-(1 / 2 : ℝ)) * G * G ^ (-(1 / 2 : ℝ))
          = G ^ (-(1 / 2 : ℝ)) * (G ^ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ)) *
              G ^ (-(1 / 2 : ℝ)) := by
            rw [hG.rpow_half_mul_rpow_half]
        _ = (G ^ (-(1 / 2 : ℝ)) * G ^ (1 / 2 : ℝ)) *
            (G ^ (1 / 2 : ℝ) * G ^ (-(1 / 2 : ℝ))) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hG.rpow_neg_mul_rpow, hG.rpow_mul_rpow_neg, Matrix.mul_one]
    rw [hlhs, ← hrhs, Matrix.le_iff]
    have h := (Matrix.le_iff.mp hG_le).conjTranspose_mul_mul_same (G ^ (-(1 / 2 : ℝ)))
    rwa [(hG.rpow_isHermitian _).eq, Matrix.mul_sub, Matrix.sub_mul] at h
  · rw [Fin.sum_univ_two, hK0_mul, hK1_mul]
    have h0 : G₁ ^ (1 / 2 : ℝ) * X 0 * G₁ ^ (1 / 2 : ℝ) = H₁ := by
      calc G₁ ^ (1 / 2 : ℝ) * (G₁ ^ (-(1 / 2 : ℝ)) * H₁ * G₁ ^ (-(1 / 2 : ℝ))) *
            G₁ ^ (1 / 2 : ℝ)
          = (G₁ ^ (1 / 2 : ℝ) * G₁ ^ (-(1 / 2 : ℝ))) * H₁ *
            (G₁ ^ (-(1 / 2 : ℝ)) * G₁ ^ (1 / 2 : ℝ)) := by simp only [Matrix.mul_assoc]
        _ = H₁ := by rw [hG₁.rpow_mul_rpow_neg, hG₁.rpow_neg_mul_rpow, Matrix.one_mul,
            Matrix.mul_one]
    have h1 : G₂ ^ (1 / 2 : ℝ) * X 1 * G₂ ^ (1 / 2 : ℝ) = H₂ := by
      calc G₂ ^ (1 / 2 : ℝ) * (G₂ ^ (-(1 / 2 : ℝ)) * H₂ * G₂ ^ (-(1 / 2 : ℝ))) *
            G₂ ^ (1 / 2 : ℝ)
          = (G₂ ^ (1 / 2 : ℝ) * G₂ ^ (-(1 / 2 : ℝ))) * H₂ *
            (G₂ ^ (-(1 / 2 : ℝ)) * G₂ ^ (1 / 2 : ℝ)) := by simp only [Matrix.mul_assoc]
        _ = H₂ := by rw [hG₂.rpow_mul_rpow_neg, hG₂.rpow_neg_mul_rpow, Matrix.one_mul,
            Matrix.mul_one]
    rw [h0, h1]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · intro Y
    rw [Fin.sum_univ_two, hK0_mul, hK1_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hcancel (M : Matrix n n ℂ) :
        G ^ (1 / 2 : ℝ) * (G ^ (-(1 / 2 : ℝ)) * M * G ^ (-(1 / 2 : ℝ))) *
          G ^ (1 / 2 : ℝ) = M := by
      calc G ^ (1 / 2 : ℝ) * (G ^ (-(1 / 2 : ℝ)) * M * G ^ (-(1 / 2 : ℝ))) * G ^ (1 / 2 : ℝ)
          = (G ^ (1 / 2 : ℝ) * G ^ (-(1 / 2 : ℝ))) * M *
            (G ^ (-(1 / 2 : ℝ)) * G ^ (1 / 2 : ℝ)) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hG.rpow_mul_rpow_neg, hG.rpow_neg_mul_rpow, Matrix.one_mul, Matrix.mul_one]
    rw [hcancel, hcancel]

/-! ### Wolf Theorem 5.14 (joint operator convexity of operator perspectives) -/

/-- **Wolf Theorem 5.14(1) on `[0, ∞)` (Equation (5.41)).**
If `g : E₂ → Matrix n n ℂ` is concave and positive definite on `D₂`,
`h : E₁ → Matrix n n ℂ` is concave and positive semidefinite on `D₁`, and `f` is
operator anti-monotone on `[0, ∞)` with `f 0 ≤ 0`, then `operatorPerspective f g h` is
jointly operator convex on `D₁ ×ˢ D₂`. -/
theorem convexOn_operatorPerspective_of_antitoneOn_Ici
    {E₁ E₂ n : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂]
    [Fintype n] [DecidableEq n] {D₁ : Set E₁} {D₂ : Set E₂}
    {g : E₂ → Matrix n n ℂ} (hg : ConcaveOn ℝ D₂ g)
    (hg_pos : ∀ R ∈ D₂, (g R).PosDef)
    {h : E₁ → Matrix n n ℂ} (hh : ConcaveOn ℝ D₁ h)
    (hh_psd : ∀ L ∈ D₁, (h L).PosSemidef)
    {f : ℝ → ℝ} (hf : IsOperatorAntitoneOn (Set.Ici (0 : ℝ)) f) (hf0 : f 0 ≤ 0) :
    ConvexOn ℝ (D₁ ×ˢ D₂) (operatorPerspective f g h) := by
  refine ⟨hh.1.prod hg.1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hLmem : a • p₁.1 + b • p₂.1 ∈ D₁ := hh.1 hp₁.1 hp₂.1 ha hb hab
  have hRmem : a • p₁.2 + b • p₂.2 ∈ D₂ := hg.1 hp₁.2 hp₂.2 ha hb hab
  set G₁ := g p₁.2
  set G₂ := g p₂.2
  set G := g (a • p₁.2 + b • p₂.2)
  set H₁ := h p₁.1
  set H₂ := h p₂.1
  set H := h (a • p₁.1 + b • p₂.1)
  have hG₁ : G₁.PosDef := hg_pos p₁.2 hp₁.2
  have hG₂ : G₂.PosDef := hg_pos p₂.2 hp₂.2
  have hG : G.PosDef := hg_pos _ hRmem
  have hH₁ : H₁.PosSemidef := hh_psd p₁.1 hp₁.1
  have hH₂ : H₂.PosSemidef := hh_psd p₂.1 hp₂.1
  have hH : H.PosSemidef := hh_psd _ hLmem
  have hG_le : a • G₁ + b • G₂ ≤ G := hg.2 hp₁.2 hp₂.2 ha hb hab
  have hH_le : a • H₁ + b • H₂ ≤ H := hh.2 hp₁.1 hp₂.1 ha hb hab
  obtain ⟨hKsub, hKsum, hKconj⟩ :=
    operatorPerspective_kraus_setup hG₁ hG₂ hG ha hb hG_le H₁ H₂
  let K : Fin 2 → Matrix n n ℂ :=
    ![(Real.sqrt a : ℝ) • (G₁ ^ (1 / 2 : ℝ) * G ^ (-(1 / 2 : ℝ))),
      (Real.sqrt b : ℝ) • (G₂ ^ (1 / 2 : ℝ) * G ^ (-(1 / 2 : ℝ)))]
  let X : Fin 2 → Matrix n n ℂ :=
    ![G₁ ^ (-(1 / 2 : ℝ)) * H₁ * G₁ ^ (-(1 / 2 : ℝ)),
      G₂ ^ (-(1 / 2 : ℝ)) * H₂ * G₂ ^ (-(1 / 2 : ℝ))]
  have hXpsd : ∀ i : Fin 2, (X i).PosSemidef := fun i ↦ by
    fin_cases i
    · simpa [X, (hG₁.rpow_isHermitian _).eq] using
        hH₁.conjTranspose_mul_mul_same (G₁ ^ (-(1 / 2 : ℝ)))
    · simpa [X, (hG₂.rpow_isHermitian _).eq] using
        hH₂.conjTranspose_mul_mul_same (G₂ ^ (-(1 / 2 : ℝ)))
  have hL_psd : (G ^ (-(1 / 2 : ℝ)) * H * G ^ (-(1 / 2 : ℝ))).PosSemidef := by
    simpa [(hG.rpow_isHermitian _).eq] using hH.conjTranspose_mul_mul_same (G ^ (-(1 / 2 : ℝ)))
  have hAvg_psd :
      (G ^ (-(1 / 2 : ℝ)) * (a • H₁ + b • H₂) * G ^ (-(1 / 2 : ℝ))).PosSemidef := by
    simpa [(hG.rpow_isHermitian _).eq] using
      ((hH₁.smul ha).add (hH₂.smul hb)).conjTranspose_mul_mul_same (G ^ (-(1 / 2 : ℝ)))
  have hStep1_arg :
      G ^ (-(1 / 2 : ℝ)) * (a • H₁ + b • H₂) * G ^ (-(1 / 2 : ℝ)) ≤
        G ^ (-(1 / 2 : ℝ)) * H * G ^ (-(1 / 2 : ℝ)) := by
    rw [Matrix.le_iff]
    have hconj := (Matrix.le_iff.mp hH_le).conjTranspose_mul_mul_same (G ^ (-(1 / 2 : ℝ)))
    rwa [(hG.rpow_isHermitian _).eq, Matrix.mul_sub, Matrix.sub_mul] at hconj
  have hStep1 :
      cfc f (G ^ (-(1 / 2 : ℝ)) * H * G ^ (-(1 / 2 : ℝ))) ≤
        cfc f (G ^ (-(1 / 2 : ℝ)) * (a • H₁ + b • H₂) * G ^ (-(1 / 2 : ℝ))) :=
    hf.apply hAvg_psd.isHermitian hL_psd.isHermitian
      (fun x hx ↦ spectrum_nonneg_of_nonneg hAvg_psd.nonneg hx)
      (fun x hx ↦ spectrum_nonneg_of_nonneg hL_psd.nonneg hx) hStep1_arg
  have hStep2 :
      cfc f (G ^ (-(1 / 2 : ℝ)) * (a • H₁ + b • H₂) * G ^ (-(1 / 2 : ℝ))) ≤
        ∑ i : Fin 2, conjMap (K i) (cfc f (X i)) := by
    rw [← hKsum]
    exact hf.jensen_sum_subunital hf0 (fun i ↦ conjMap_isPositive (K i)) hKsub hXpsd
  have hMid :
      cfc f (G ^ (-(1 / 2 : ℝ)) * H * G ^ (-(1 / 2 : ℝ))) ≤
        ∑ i : Fin 2, conjMap (K i) (cfc f (X i)) :=
    hStep1.trans hStep2
  have hFinal :
      G ^ (1 / 2 : ℝ) * cfc f (G ^ (-(1 / 2 : ℝ)) * H * G ^ (-(1 / 2 : ℝ))) *
          G ^ (1 / 2 : ℝ) ≤
        G ^ (1 / 2 : ℝ) * (∑ i : Fin 2, conjMap (K i) (cfc f (X i))) * G ^ (1 / 2 : ℝ) := by
    rw [Matrix.le_iff]
    have hconj := (Matrix.le_iff.mp hMid).conjTranspose_mul_mul_same (G ^ (1 / 2 : ℝ))
    rwa [(hG.rpow_isHermitian _).eq, Matrix.mul_sub, Matrix.sub_mul] at hconj
  rw [hKconj (fun i ↦ cfc f (X i))] at hFinal
  exact hFinal

/-- **Companion to Wolf Theorem 5.14(1) on `(-∞, 0]`.**
When `h : E₁ → Matrix n n ℂ` is **convex** and negative semidefinite on `D₁` and `f` is
operator **monotone** on `(-∞, 0]` with `f 0 ≤ 0`, `operatorPerspective f g h` is jointly
operator convex on `D₁ ×ˢ D₂`. -/
theorem convexOn_operatorPerspective_of_monotoneOn_Iic
    {E₁ E₂ n : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂]
    [Fintype n] [DecidableEq n] {D₁ : Set E₁} {D₂ : Set E₂}
    {g : E₂ → Matrix n n ℂ} (hg : ConcaveOn ℝ D₂ g)
    (hg_pos : ∀ R ∈ D₂, (g R).PosDef)
    {h : E₁ → Matrix n n ℂ} (hh : ConvexOn ℝ D₁ h)
    (hh_neg : ∀ L ∈ D₁, (-h L).PosSemidef)
    {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn (Set.Iic (0 : ℝ)) f) (hf0 : f 0 ≤ 0) :
    ConvexOn ℝ (D₁ ×ˢ D₂) (operatorPerspective f g h) := by
  let h' : E₁ → Matrix n n ℂ := fun L ↦ -h L
  let f' : ℝ → ℝ := fun x ↦ f (-x)
  have hh' : ConcaveOn ℝ D₁ h' := hh.neg
  have hf' : IsOperatorAntitoneOn (Set.Ici (0 : ℝ)) f' := by
    intro d A B hA hB hspA hspB hAB
    have hspA' : spectrum ℝ (-A) ⊆ Set.Iic 0 := by
      intro x hx
      have hneg : -x ∈ spectrum ℝ A := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hx ⊢
        have hEq : (-x) • (1 : Matrix (Fin d) (Fin d) ℂ) - A = -(x • 1 - (-A)) := by
          simp [neg_smul]; abel
        rwa [hEq, IsUnit.neg_iff]
      exact Set.mem_Iic.mpr (neg_nonneg.mp (show 0 ≤ -x from hspA hneg))
    have hspB' : spectrum ℝ (-B) ⊆ Set.Iic 0 := by
      intro x hx
      have hneg : -x ∈ spectrum ℝ B := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hx ⊢
        have hEq : (-x) • (1 : Matrix (Fin d) (Fin d) ℂ) - B = -(x • 1 - (-B)) := by
          simp [neg_smul]; abel
        rwa [hEq, IsUnit.neg_iff]
      exact Set.mem_Iic.mpr (neg_nonneg.mp (show 0 ≤ -x from hspB hneg))
    have hstep := hf d (-B) (-A) hB.neg hA.neg hspB' hspA' (neg_le_neg hAB)
    simpa only [f', cfc_comp_neg_eq hA f, cfc_comp_neg_eq hB f] using hstep
  have hf'0 : f' 0 ≤ 0 := by simpa [f'] using hf0
  have hconv := convexOn_operatorPerspective_of_antitoneOn_Ici hg hg_pos hh' hh_neg hf' hf'0
  refine ⟨hconv.1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hEq (p : E₁ × E₂) (hp : p ∈ D₁ ×ˢ D₂) :
      operatorPerspective f' g h' p = operatorPerspective f g h p := by
    have hR : (g p.2).PosDef := hg_pos p.2 hp.2
    have hZ : ((g p.2) ^ (-(1 / 2 : ℝ)) * h' p.1 * (g p.2) ^ (-(1 / 2 : ℝ))).IsHermitian := by
      have hpsd := (hh_neg p.1 hp.1).conjTranspose_mul_mul_same ((g p.2) ^ (-(1 / 2 : ℝ)))
      simpa only [(hR.rpow_isHermitian _).eq] using hpsd.isHermitian
    have hneg : -((g p.2) ^ (-(1 / 2 : ℝ)) * h' p.1 * (g p.2) ^ (-(1 / 2 : ℝ))) =
        (g p.2) ^ (-(1 / 2 : ℝ)) * h p.1 * (g p.2) ^ (-(1 / 2 : ℝ)) := by
      simp [h']
    simp only [operatorPerspective, f', cfc_comp_neg_eq hZ f, hneg]
  have hcomb : a • p₁ + b • p₂ ∈ D₁ ×ˢ D₂ := hconv.1 hp₁ hp₂ ha hb hab
  have hstep := hconv.2 hp₁ hp₂ ha hb hab
  rwa [hEq p₁ hp₁, hEq p₂ hp₂, hEq _ hcomb] at hstep

/-- **Wolf Theorem 5.14(2) (Equation (5.41)) on an arbitrary domain `I ∋ 0`.**
If `g : E₂ → Matrix n n ℂ` is concave and positive definite on `D₂`,
`h : E₁ →ᵃ[ℝ] Matrix n n ℂ` is affine with Hermitian values on convex `D₁` such that
`g(R)^{-1/2} h(L) g(R)^{-1/2}` has spectrum in `I` for all `(L, R) ∈ D₁ ×ˢ D₂`, and `f` is
operator convex on `I` with `f 0 ≤ 0`, then `operatorPerspective f g h` is jointly operator
convex on `D₁ ×ˢ D₂`. -/
theorem convexOn_operatorPerspective_of_convexOn
    {E₁ E₂ n : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂]
    [Fintype n] [DecidableEq n] {D₁ : Set E₁} {D₂ : Set E₂} {I : Set ℝ}
    (hD₁ : Convex ℝ D₁)
    {g : E₂ → Matrix n n ℂ} (hg : ConcaveOn ℝ D₂ g)
    (hg_pos : ∀ R ∈ D₂, (g R).PosDef)
    (h : E₁ →ᵃ[ℝ] Matrix n n ℂ)
    (hh_herm : ∀ L ∈ D₁, (h L).IsHermitian)
    (hsp : ∀ L ∈ D₁, ∀ R ∈ D₂,
      spectrum ℝ ((g R) ^ (-(1 / 2 : ℝ)) * h L * (g R) ^ (-(1 / 2 : ℝ))) ⊆ I)
    {f : ℝ → ℝ} (hf : IsOperatorConvexOn I f) (h0 : (0 : ℝ) ∈ I) (hf0 : f 0 ≤ 0) :
    ConvexOn ℝ (D₁ ×ˢ D₂) (operatorPerspective f g h) := by
  refine ⟨hD₁.prod hg.1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hRmem : a • p₁.2 + b • p₂.2 ∈ D₂ := hg.1 hp₁.2 hp₂.2 ha hb hab
  set G₁ := g p₁.2
  set G₂ := g p₂.2
  set G := g (a • p₁.2 + b • p₂.2)
  set H₁ := h p₁.1
  set H₂ := h p₂.1
  have hG₁ : G₁.PosDef := hg_pos p₁.2 hp₁.2
  have hG₂ : G₂.PosDef := hg_pos p₂.2 hp₂.2
  have hG : G.PosDef := hg_pos _ hRmem
  have hH_aff : h (a • p₁.1 + b • p₂.1) = a • H₁ + b • H₂ := by
    simpa only [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] using
      h.apply_lineMap p₁.1 p₂.1 b
  have hG_le : a • G₁ + b • G₂ ≤ G := hg.2 hp₁.2 hp₂.2 ha hb hab
  obtain ⟨hKsub, hKsum, hKconj⟩ :=
    operatorPerspective_kraus_setup hG₁ hG₂ hG ha hb hG_le H₁ H₂
  let K : Fin 2 → Matrix n n ℂ :=
    ![(Real.sqrt a : ℝ) • (G₁ ^ (1 / 2 : ℝ) * G ^ (-(1 / 2 : ℝ))),
      (Real.sqrt b : ℝ) • (G₂ ^ (1 / 2 : ℝ) * G ^ (-(1 / 2 : ℝ)))]
  let X : Fin 2 → Matrix n n ℂ :=
    ![G₁ ^ (-(1 / 2 : ℝ)) * H₁ * G₁ ^ (-(1 / 2 : ℝ)),
      G₂ ^ (-(1 / 2 : ℝ)) * H₂ * G₂ ^ (-(1 / 2 : ℝ))]
  have hXh : ∀ i : Fin 2, (X i).IsHermitian := fun i ↦ by
    fin_cases i
    · change (G₁ ^ (-(1 / 2 : ℝ)) * H₁ * G₁ ^ (-(1 / 2 : ℝ))).IsHermitian
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, (hG₁.rpow_isHermitian _).eq,
        (hh_herm p₁.1 hp₁.1).eq, Matrix.mul_assoc]
    · change (G₂ ^ (-(1 / 2 : ℝ)) * H₂ * G₂ ^ (-(1 / 2 : ℝ))).IsHermitian
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, (hG₂.rpow_isHermitian _).eq,
        (hh_herm p₂.1 hp₂.1).eq, Matrix.mul_assoc]
  have hXsp : ∀ i : Fin 2, spectrum ℝ (X i) ⊆ I := fun i ↦ by
    fin_cases i
    · exact hsp p₁.1 hp₁.1 p₁.2 hp₁.2
    · exact hsp p₂.1 hp₂.1 p₂.2 hp₂.2
  have hMid :
      cfc f (G ^ (-(1 / 2 : ℝ)) * (a • H₁ + b • H₂) * G ^ (-(1 / 2 : ℝ))) ≤
        ∑ i : Fin 2, conjMap (K i) (cfc f (X i)) := by
    rw [← hKsum]
    exact hf.jensen_sum_subunital h0 hf0 (fun i ↦ conjMap_isPositive (K i)) hKsub hXh hXsp
  have hFinal :
      G ^ (1 / 2 : ℝ) *
          cfc f (G ^ (-(1 / 2 : ℝ)) * (a • H₁ + b • H₂) * G ^ (-(1 / 2 : ℝ))) *
          G ^ (1 / 2 : ℝ) ≤
        G ^ (1 / 2 : ℝ) * (∑ i : Fin 2, conjMap (K i) (cfc f (X i))) * G ^ (1 / 2 : ℝ) := by
    rw [Matrix.le_iff]
    have hconj := (Matrix.le_iff.mp hMid).conjTranspose_mul_mul_same (G ^ (1 / 2 : ℝ))
    rwa [(hG.rpow_isHermitian _).eq, Matrix.mul_sub, Matrix.sub_mul] at hconj
  rw [hKconj (fun i ↦ cfc f (X i))] at hFinal
  change G ^ (1 / 2 : ℝ) *
      cfc f (G ^ (-(1 / 2 : ℝ)) * h (a • p₁.1 + b • p₂.1) * G ^ (-(1 / 2 : ℝ))) *
      G ^ (1 / 2 : ℝ) ≤ _
  rwa [hH_aff]

/-- Positive-semidefinite specialization of Wolf Theorem 5.14(2) on `[0, ∞)`. -/
theorem convexOn_operatorPerspective_of_convexOn_Ici
    {E₁ E₂ n : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂]
    [Fintype n] [DecidableEq n] {D₁ : Set E₁} {D₂ : Set E₂}
    (hD₁ : Convex ℝ D₁)
    {g : E₂ → Matrix n n ℂ} (hg : ConcaveOn ℝ D₂ g)
    (hg_pos : ∀ R ∈ D₂, (g R).PosDef)
    (h : E₁ →ᵃ[ℝ] Matrix n n ℂ)
    (hh_psd : ∀ L ∈ D₁, (h L).PosSemidef)
    {f : ℝ → ℝ} (hf : IsOperatorConvexOn (Set.Ici (0 : ℝ)) f) (hf0 : f 0 ≤ 0) :
    ConvexOn ℝ (D₁ ×ˢ D₂) (operatorPerspective f g h) :=
  convexOn_operatorPerspective_of_convexOn hD₁ hg hg_pos h
    (fun L hL ↦ (hh_psd L hL).isHermitian)
    (fun L hL R hR x hx ↦ by
      have hpsd : ((g R) ^ (-(1 / 2 : ℝ)) * h L * (g R) ^ (-(1 / 2 : ℝ))).PosSemidef := by
        simpa [((hg_pos R hR).rpow_isHermitian _).eq] using
          (hh_psd L hL).conjTranspose_mul_mul_same ((g R) ^ (-(1 / 2 : ℝ)))
      exact spectrum_nonneg_of_nonneg hpsd.nonneg hx)
    hf (Set.mem_Ici.mpr le_rfl) hf0

/-! ### Standard operator monotone and operator convex functions on `[0, ∞)` -/

/-- `x ↦ x ^ p` is operator monotone on `[0, ∞)` for `p ∈ [0, 1]`. -/
theorem isOperatorMonotoneOn_rpow {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := by
  intro d A B hA hB hspA hspB hAB
  have hApsd : A.PosSemidef :=
    hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hspA (hA.eigenvalues_mem_spectrum_real i)
  have hBpsd : B.PosSemidef :=
    hB.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hspB (hB.eigenvalues_mem_spectrum_real i)
  rw [← CFC.rpow_eq_cfc_real hApsd.nonneg, ← CFC.rpow_eq_cfc_real hBpsd.nonneg]
  exact CFC.rpow_le_rpow hp hAB

/-- `x ↦ -(x ^ p)` is operator anti-monotone on `[0, ∞)` for `p ∈ [0, 1]`. -/
theorem isOperatorAntitoneOn_neg_rpow {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsOperatorAntitoneOn (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ -(x ^ p)) := by
  rw [isOperatorAntitoneOn_iff_neg]
  simpa only [neg_neg] using isOperatorMonotoneOn_rpow hp

/-- `x ↦ x ^ p` is operator convex on `[0, ∞)` for `p ∈ [1, 2]`. -/
theorem isOperatorConvexOn_rpow {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := by
  intro d A B hA hB hspA hspB t ht
  have hApsd : A.PosSemidef :=
    hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hspA (hA.eigenvalues_mem_spectrum_real i)
  have hBpsd : B.PosSemidef :=
    hB.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hspB (hB.eigenvalues_mem_spectrum_real i)
  have hCpsd : (t • A + (1 - t) • B).PosSemidef :=
    (hApsd.smul ht.1).add (hBpsd.smul (sub_nonneg.mpr ht.2))
  rw [← CFC.rpow_eq_cfc_real hCpsd.nonneg, ← CFC.rpow_eq_cfc_real hApsd.nonneg,
    ← CFC.rpow_eq_cfc_real hBpsd.nonneg]
  exact (CFC.convexOn_rpow hp).2 hApsd.nonneg hBpsd.nonneg ht.1 (sub_nonneg.mpr ht.2) (by linarith)

/-- `x ↦ x * log x` (with `0 * log 0 = 0`) is operator convex on `[0, ∞)`. -/
theorem isOperatorConvexOn_mul_log :
    IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x * Real.log x) := by
  intro d A B hA hB hspA hspB t ht
  have hApsd : A.PosSemidef :=
    hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hspA (hA.eigenvalues_mem_spectrum_real i)
  have hBpsd : B.PosSemidef :=
    hB.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hspB (hB.eigenvalues_mem_spectrum_real i)
  have hCpsd : (t • A + (1 - t) • B).PosSemidef :=
    (hApsd.smul ht.1).add (hBpsd.smul (sub_nonneg.mpr ht.2))
  have hslope (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun p : ℝ ↦ (p - 1)⁻¹ * (x ^ p - x)) (𝓝[>] 1) (𝓝 (x * Real.log x)) := by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · have heq :
          (fun p : ℝ ↦ (p - 1)⁻¹ * ((0 : ℝ) ^ p - 0)) =ᶠ[𝓝[>] 1] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with p hp
        have hp' : 1 < p := hp
        simp [Real.zero_rpow (by linarith : p ≠ 0)]
      simpa using tendsto_const_nhds.congr' heq.symm
    · have hd := (hasDerivAt_id (1 : ℝ)).const_rpow hxpos
      have hlim := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (1 : ℝ))
      unfold slope at hlim
      simpa only [id_eq, vsub_eq_sub, Real.rpow_one, smul_eq_mul, one_mul, mul_one, mul_comm] using
        hlim
  have hmat (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) :
      Tendsto (fun p : ℝ ↦ (p - 1)⁻¹ • (M ^ p - M)) (𝓝[>] 1)
        (𝓝 (cfc (fun x : ℝ ↦ x * Real.log x) M)) := by
    let F : ℝ → ℝ → ℝ := fun p x ↦ (p - 1)⁻¹ * (x ^ p - x)
    have hunif : TendstoUniformlyOn F (fun x ↦ x * Real.log x) (𝓝[>] 1) (spectrum ℝ M) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      apply M.finite_real_spectrum.eventually_all.mpr
      intro x hx
      simpa only [F, dist_comm] using Metric.tendsto_nhds.mp
        (hslope x (spectrum_nonneg_of_nonneg hM.nonneg hx)) ε hε
    have hcfc := tendsto_cfc_fun hunif
      (Filter.Eventually.of_forall fun p ↦ M.finite_real_spectrum.continuousOn (F p))
    have hF (p : ℝ) : cfc (F p) M = (p - 1)⁻¹ • (M ^ p - M) := by
      simp only [F, ← smul_eq_mul]
      rw [cfc_smul _ (hf := M.finite_real_spectrum.continuousOn _),
        cfc_sub _ _ (hf := M.finite_real_spectrum.continuousOn _)
          (hg := M.finite_real_spectrum.continuousOn _),
        CFC.rpow_eq_cfc_real hM.nonneg, show (fun x : ℝ ↦ x) = id from rfl,
        cfc_id ℝ M hM.isHermitian.isSelfAdjoint]
    simpa only [hF] using hcfc
  have hlhs := hmat (t • A + (1 - t) • B) hCpsd
  have hrhs := ((hmat A hApsd).const_smul t).add ((hmat B hBpsd).const_smul (1 - t))
  have hle : ∀ᶠ p : ℝ in 𝓝[>] 1,
      (p - 1)⁻¹ • ((t • A + (1 - t) • B) ^ p - (t • A + (1 - t) • B)) ≤
        t • ((p - 1)⁻¹ • (A ^ p - A)) + (1 - t) • ((p - 1)⁻¹ • (B ^ p - B)) := by
    filter_upwards [(nhdsGT_basis (1 : ℝ)).mem_of_mem (by norm_num : (1 : ℝ) < 2)] with p hp
    have hpow := (CFC.convexOn_rpow (A := Matrix (Fin d) (Fin d) ℂ) ⟨hp.1.le, hp.2.le⟩).2
      (Set.mem_Ici.mpr hApsd.nonneg) (Set.mem_Ici.mpr hBpsd.nonneg)
      ht.1 (sub_nonneg.mpr ht.2) (by linarith)
    have hsub : (t • A + (1 - t) • B) ^ p - (t • A + (1 - t) • B) ≤
        t • (A ^ p - A) + (1 - t) • (B ^ p - B) := by
      have hEq : t • (A ^ p - A) + (1 - t) • (B ^ p - B) =
          (t • A ^ p + (1 - t) • B ^ p) - (t • A + (1 - t) • B) := by
        simp only [smul_sub]; abel
      rw [hEq]
      exact sub_le_sub_right hpow _
    have hinv : (0 : ℝ) ≤ (p - 1)⁻¹ := inv_nonneg.mpr (by linarith [hp.1])
    have hsc := smul_le_smul_of_nonneg_left hsub hinv
    simpa only [smul_add, smul_comm (p - 1)⁻¹] using hsc
  exact le_of_tendsto_of_tendsto hlhs hrhs hle

/-! ### Wolf Corollary 5.4(2, 3) -/

/-- **Wolf Corollary 5.4(2):** for `α, β, γ ∈ [0, 1]`, the map
`(L, R) ↦ R^{β/2} (R^{-β/2} L^γ R^{-β/2})^α R^{β/2}` is jointly operator concave on
`{L ≥ 0} × {R > 0}`. -/
theorem concaveOn_rpow_conj_rpow_rpow {n : Type*} [Fintype n] [DecidableEq n]
    {α β γ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ ({L : Matrix n n ℂ | L.PosSemidef} ×ˢ {R : Matrix n n ℂ | R.PosDef})
      (fun p ↦ p.2 ^ (β / 2) *
        (p.2 ^ (-(β / 2)) * p.1 ^ γ * p.2 ^ (-(β / 2))) ^ α * p.2 ^ (β / 2)) := by
  have hD₁ : Convex ℝ {L : Matrix n n ℂ | L.PosSemidef} := fun A hA B hB a b ha hb _ ↦
    (hA.smul ha).add (hB.smul hb)
  have hD₂ : Convex ℝ {R : Matrix n n ℂ | R.PosDef} := by
    rw [convex_iff_forall_pos]
    intro A hA B hB a b ha hb _
    exact (hA.smul ha).add (hB.smul hb)
  have hg : ConcaveOn ℝ {R : Matrix n n ℂ | R.PosDef} (fun R : Matrix n n ℂ ↦ R ^ β) :=
    ⟨hD₂, fun A hA B hB a b ha hb hab ↦
      (CFC.concaveOn_rpow hβ).2 hA.posSemidef.nonneg hB.posSemidef.nonneg ha hb hab⟩
  have hh : ConcaveOn ℝ {L : Matrix n n ℂ | L.PosSemidef} (fun L : Matrix n n ℂ ↦ L ^ γ) :=
    ⟨hD₁, fun A hA B hB a b ha hb hab ↦
      (CFC.concaveOn_rpow hγ).2 hA.nonneg hB.nonneg ha hb hab⟩
  have hconv := convexOn_operatorPerspective_of_antitoneOn_Ici
    hg (fun R hR ↦ hR.rpow β)
    hh (fun L _ ↦ nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := L) (y := γ)))
    (isOperatorAntitoneOn_neg_rpow hα) (by
      have : (0 : ℝ) ≤ (0 : ℝ) ^ α := Real.rpow_nonneg le_rfl α
      linarith)
  have hconc :
      ConcaveOn ℝ ({L : Matrix n n ℂ | L.PosSemidef} ×ˢ {R : Matrix n n ℂ | R.PosDef})
        (fun p ↦ -operatorPerspective
          (fun x : ℝ ↦ -(x ^ α)) (fun R ↦ R ^ β) (fun L ↦ L ^ γ) p) :=
    hconv.neg
  refine ⟨hconc.1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hEq (p : Matrix n n ℂ × Matrix n n ℂ)
      (hp : p ∈ {L : Matrix n n ℂ | L.PosSemidef} ×ˢ {R : Matrix n n ℂ | R.PosDef}) :
      -operatorPerspective (fun x : ℝ ↦ -(x ^ α)) (fun R ↦ R ^ β) (fun L ↦ L ^ γ) p =
        p.2 ^ (β / 2) * (p.2 ^ (-(β / 2)) * p.1 ^ γ * p.2 ^ (-(β / 2))) ^ α *
          p.2 ^ (β / 2) := by
    have hR : p.2.PosDef := hp.2
    have h1 : (p.2 ^ β) ^ (1 / 2 : ℝ) = p.2 ^ (β / 2) := by
      rw [hR.rpow_rpow]; ring_nf
    have h2 : (p.2 ^ β) ^ (-(1 / 2 : ℝ)) = p.2 ^ (-(β / 2)) := by
      rw [hR.rpow_rpow]; ring_nf
    have hmid : (p.2 ^ (-(β / 2)) * p.1 ^ γ * p.2 ^ (-(β / 2))).PosSemidef := by
      have hLγ : (p.1 ^ γ).PosSemidef := nonneg_iff_posSemidef.mp (CFC.rpow_nonneg)
      simpa [(hR.rpow_isHermitian _).eq] using
        hLγ.conjTranspose_mul_mul_same (p.2 ^ (-(β / 2)))
    simp only [operatorPerspective, h1, h2, cfc_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      ← CFC.rpow_eq_cfc_real hmid.nonneg]
  have hcomb : a • p₁ + b • p₂ ∈
      {L : Matrix n n ℂ | L.PosSemidef} ×ˢ {R : Matrix n n ℂ | R.PosDef} :=
    hconc.1 hp₁ hp₂ ha hb hab
  have hstep := hconc.2 hp₁ hp₂ ha hb hab
  dsimp only at hstep
  rwa [hEq p₁ hp₁, hEq p₂ hp₂, hEq _ hcomb] at hstep

/-- **Wolf Corollary 5.4(3):** for `β ∈ [0, 1]`, any finite family of positive semidefinite
matrices `L : ι → Matrix n n ℂ`, positive definite `R`, and operator-convex `f` on `[0, ∞)`
with `f 0 ≤ 0`, the map
`(L, R) ↦ R^{β/2} cfc f (∑ i, R^{-β/2} L_i R^{-β/2}) R^{β/2}` is jointly operator convex. -/
theorem convexOn_rpow_conj_sum_cfc {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : IsOperatorConvexOn (Set.Ici (0 : ℝ)) f) (hf0 : f 0 ≤ 0) :
    ConvexOn ℝ
      ({L : ι → Matrix n n ℂ | ∀ i, (L i).PosSemidef} ×ˢ {R : Matrix n n ℂ | R.PosDef})
      (fun p ↦ p.2 ^ (β / 2) *
        cfc f (∑ i : ι, p.2 ^ (-(β / 2)) * p.1 i * p.2 ^ (-(β / 2))) * p.2 ^ (β / 2)) := by
  have hD₁ : Convex ℝ {L : ι → Matrix n n ℂ | ∀ i, (L i).PosSemidef} :=
    fun A hA B hB a b ha hb _ i ↦ ((hA i).smul ha).add ((hB i).smul hb)
  have hD₂ : Convex ℝ {R : Matrix n n ℂ | R.PosDef} := by
    rw [convex_iff_forall_pos]
    intro A hA B hB a b ha hb _
    exact (hA.smul ha).add (hB.smul hb)
  have hg : ConcaveOn ℝ {R : Matrix n n ℂ | R.PosDef} (fun R : Matrix n n ℂ ↦ R ^ β) :=
    ⟨hD₂, fun A hA B hB a b ha hb hab ↦
      (CFC.concaveOn_rpow hβ).2 hA.posSemidef.nonneg hB.posSemidef.nonneg ha hb hab⟩
  let hLin : (ι → Matrix n n ℂ) →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun L ↦ ∑ i : ι, L i
      map_add' := fun L₁ L₂ ↦ Finset.sum_add_distrib
      map_smul' := fun c L ↦ by simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply] }
  have hconv := convexOn_operatorPerspective_of_convexOn_Ici hD₁ hg (fun R hR ↦ hR.rpow β)
    hLin.toAffineMap (fun L hL ↦ posSemidef_sum Finset.univ fun i _ ↦ hL i) hf hf0
  refine ⟨hconv.1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hEq (p : (ι → Matrix n n ℂ) × Matrix n n ℂ)
      (hp : p ∈ {L : ι → Matrix n n ℂ | ∀ i, (L i).PosSemidef} ×ˢ
        {R : Matrix n n ℂ | R.PosDef}) :
      operatorPerspective f (fun R ↦ R ^ β) hLin.toAffineMap p =
        p.2 ^ (β / 2) *
          cfc f (∑ i : ι, p.2 ^ (-(β / 2)) * p.1 i * p.2 ^ (-(β / 2))) * p.2 ^ (β / 2) := by
    have hR : p.2.PosDef := hp.2
    have h1 : (p.2 ^ β) ^ (1 / 2 : ℝ) = p.2 ^ (β / 2) := by
      rw [hR.rpow_rpow]; ring_nf
    have h2 : (p.2 ^ β) ^ (-(1 / 2 : ℝ)) = p.2 ^ (-(β / 2)) := by
      rw [hR.rpow_rpow]; ring_nf
    simp only [operatorPerspective, h1, h2, LinearMap.coe_toAffineMap, hLin, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mul_sum, Matrix.sum_mul]
  have hcomb := hconv.1 hp₁ hp₂ ha hb hab
  have hstep := hconv.2 hp₁ hp₂ ha hb hab
  rwa [hEq p₁ hp₁, hEq p₂ hp₂, hEq _ hcomb] at hstep

/-! ### Wolf Corollary 5.5(2) (arbitrary multi-factor tensor-power joint concavity) -/

private lemma tendsto_rpow_add_pos_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.PosSemidef) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun k : ℕ ↦ (B + ((1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ))) ^ y)
      atTop (𝓝 (B ^ y)) := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · have hconst (k : ℕ) :
        (B + ((1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ))) ^ (0 : ℝ) = B ^ (0 : ℝ) := by
      have hpsd : (B + ((1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ))).PosSemidef :=
        hB.add (PosSemidef.one.smul (by positivity))
      rw [CFC.rpow_zero _ hpsd.nonneg, CFC.rpow_zero _ hB.nonneg]
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have hEq (k : ℕ) :
        (B + ((1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ))) ^ y =
          cfc (fun x : ℝ ↦ x ^ y) (B + ((1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ))) :=
      CFC.rpow_eq_cfc_real (hB.add (PosSemidef.one.smul (by positivity))).nonneg
    simp_rw [hEq, CFC.rpow_eq_cfc_real hB.nonneg]
    exact tendsto_cfc_add_inv_nat (Real.continuous_rpow_const hypos.le).continuousOn hB

/-- General-dimension two-factor tensor-power joint operator concavity (Wolf Corollary 5.5(1)
for arbitrary finite index types `m` and `n`): for `x, y ≥ 0` with `x + y ≤ 1`,
`(A, B) ↦ A ^ x ⊗ₖ B ^ y` is jointly operator concave on positive semidefinite pairs. -/
theorem rpow_kronecker_rpow_concave_general {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1)
    {A₁ A₂ : Matrix m m ℂ} {B₁ B₂ : Matrix n n ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • ((A₁ ^ x) ⊗ₖ (B₁ ^ y)) + (1 - t) • ((A₂ ^ x) ⊗ₖ (B₂ ^ y)) ≤
      ((t • A₁ + (1 - t) • A₂) ^ x) ⊗ₖ ((t • B₁ + (1 - t) • B₂) ^ y) := by
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hA : (t • A₁ + (1 - t) • A₂).PosSemidef := (hA₁.smul ht.1).add (hA₂.smul h1mt)
  have hB : (t • B₁ + (1 - t) • B₂).PosSemidef := (hB₁.smul ht.1).add (hB₂.smul h1mt)
  -- First handle `x = 1` (forcing `y = 0`).
  rcases eq_or_lt_of_le (show x ≤ 1 by linarith) with rfl | hxlt
  · have hy0 : y = 0 := by linarith
    subst hy0
    rw [CFC.rpow_one _ hA₁.nonneg, CFC.rpow_one _ hA₂.nonneg, CFC.rpow_one _ hA.nonneg,
      CFC.rpow_zero _ hB₁.nonneg, CFC.rpow_zero _ hB₂.nonneg, CFC.rpow_zero _ hB.nonneg,
      Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker]
  -- Now `x < 1`, so `β := y / (1 - x) ∈ [0, 1]`. First prove for positive definite `B₁, B₂`.
  have hpd_case : ∀ {C₁ C₂ : Matrix n n ℂ}, C₁.PosDef → C₂.PosDef →
      t • ((A₁ ^ x) ⊗ₖ (C₁ ^ y)) + (1 - t) • ((A₂ ^ x) ⊗ₖ (C₂ ^ y)) ≤
        ((t • A₁ + (1 - t) • A₂) ^ x) ⊗ₖ ((t • C₁ + (1 - t) • C₂) ^ y) := by
    intro C₁ C₂ hC₁ hC₂
    have h1mx : 0 < 1 - x := sub_pos.mpr hxlt
    set β : ℝ := y / (1 - x)
    have hβ : β ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hy h1mx.le, (div_le_one h1mx).mpr (by linarith)⟩
    have hconc := concaveOn_rpow_conj_rpow_rpow (n := m × n) ⟨hx, hxlt.le⟩ hβ
      ⟨zero_le_one, le_rfl⟩
    let L₁ : Matrix (m × n) (m × n) ℂ := A₁ ⊗ₖ 1
    let L₂ : Matrix (m × n) (m × n) ℂ := A₂ ⊗ₖ 1
    let R₁ : Matrix (m × n) (m × n) ℂ := 1 ⊗ₖ C₁
    let R₂ : Matrix (m × n) (m × n) ℂ := 1 ⊗ₖ C₂
    have hR₁ : R₁.PosDef := PosDef.one.kronecker hC₁
    have hR₂ : R₂.PosDef := PosDef.one.kronecker hC₂
    have hL₁ : L₁.PosSemidef := hA₁.kronecker PosSemidef.one
    have hL₂ : L₂.PosSemidef := hA₂.kronecker PosSemidef.one
    have hstep :=
      hconc.2 (x := (L₁, R₁)) ⟨hL₁, hR₁⟩ (y := (L₂, R₂)) ⟨hL₂, hR₂⟩
        ht.1 h1mt (by linarith)
    have hsimp (A : Matrix m m ℂ) (hA' : A.PosSemidef) (C : Matrix n n ℂ) (hC' : C.PosDef) :
        ((1 : Matrix m m ℂ) ⊗ₖ C) ^ (β / 2) *
          (((1 : Matrix m m ℂ) ⊗ₖ C) ^ (-(β / 2)) *
            (A ⊗ₖ (1 : Matrix n n ℂ)) ^ (1 : ℝ) *
            ((1 : Matrix m m ℂ) ⊗ₖ C) ^ (-(β / 2))) ^ x *
          ((1 : Matrix m m ℂ) ⊗ₖ C) ^ (β / 2) = (A ^ x) ⊗ₖ (C ^ y) := by
      have hA1 : (A ⊗ₖ (1 : Matrix n n ℂ)) ^ (1 : ℝ) = A ⊗ₖ 1 :=
        CFC.rpow_one _ (hA'.kronecker PosSemidef.one).nonneg
      have hRpow (r : ℝ) :
          ((1 : Matrix m m ℂ) ⊗ₖ C) ^ r = (1 : Matrix m m ℂ) ⊗ₖ (C ^ r) := by
        rw [PosSemidef.rpow_kronecker PosSemidef.one hC'.posSemidef r, CFC.one_rpow]
      rw [hA1, hRpow (β / 2), hRpow (-(β / 2)),
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hC'.rpow_mul_rpow,
        show -(β / 2) + -(β / 2) = -β by ring,
        PosSemidef.rpow_kronecker hA' (hC'.rpow (-β)).posSemidef x,
        hC'.rpow_rpow,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, hC'.rpow_mul_rpow, hC'.rpow_mul_rpow]
      congr 2
      simp only [β]
      field_simp [h1mx.ne']
      ring
    have hC : (t • C₁ + (1 - t) • C₂).PosDef := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · have : (1 - (0 : ℝ)) = 1 := by norm_num
        simpa [this] using hC₂
      · exact (hC₁.smul htpos).add_posSemidef (hC₂.posSemidef.smul h1mt)
    have hLcomb : t • L₁ + (1 - t) • L₂ = (t • A₁ + (1 - t) • A₂) ⊗ₖ 1 := by
      simp only [L₁, L₂, Matrix.add_kronecker, Matrix.smul_kronecker]
    have hRcomb : t • R₁ + (1 - t) • R₂ = 1 ⊗ₖ (t • C₁ + (1 - t) • C₂) := by
      simp only [R₁, R₂, Matrix.kronecker_add, Matrix.kronecker_smul]
    dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hstep
    rw [hLcomb, hRcomb, hsimp A₁ hA₁ C₁ hC₁, hsimp A₂ hA₂ C₂ hC₂,
      hsimp _ hA _ hC] at hstep
    exact hstep
  -- Pass from positive definite `B_i + (1/(k+1)) • 1` to positive semidefinite `B_i`.
  have hstep (k : ℕ) :
      t • ((A₁ ^ x) ⊗ₖ ((B₁ + ((1 / ((k : ℝ) + 1)) • 1)) ^ y)) +
        (1 - t) • ((A₂ ^ x) ⊗ₖ ((B₂ + ((1 / ((k : ℝ) + 1)) • 1)) ^ y)) ≤
      ((t • A₁ + (1 - t) • A₂) ^ x) ⊗ₖ
        (((t • B₁ + (1 - t) • B₂) + ((1 / ((k : ℝ) + 1)) • 1)) ^ y) := by
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hcomb : t • (B₁ + ε • (1 : Matrix n n ℂ)) + (1 - t) • (B₂ + ε • 1) =
        (t • B₁ + (1 - t) • B₂) + ε • 1 := by
      simp only [smul_add, smul_smul]
      have : t * ε + (1 - t) * ε = ε := by ring
      have hrearr :
          t • B₁ + (t * ε) • (1 : Matrix n n ℂ) +
              ((1 - t) • B₂ + ((1 - t) * ε) • 1) =
            (t • B₁ + (1 - t) • B₂) + ((t * ε) • 1 + ((1 - t) * ε) • 1) := by abel
      rw [hrearr, ← add_smul, this]
    rw [← hcomb]
    have hB₁e : (B₁ + ε • 1).PosDef := by
      rw [add_comm]; exact (PosDef.one.smul hε).add_posSemidef hB₁
    have hB₂e : (B₂ + ε • 1).PosDef := by
      rw [add_comm]; exact (PosDef.one.smul hε).add_posSemidef hB₂
    exact hpd_case hB₁e hB₂e
  have hkr_cont (P : Matrix m m ℂ) : Continuous (fun Q : Matrix n n ℂ ↦ P ⊗ₖ Q) := by
    let φ : Matrix n n ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ :=
      { toFun := fun Q ↦ P ⊗ₖ Q
        map_add' := fun Q₁ Q₂ ↦ Matrix.kronecker_add P Q₁ Q₂
        map_smul' := fun c Q ↦ by simp [Matrix.kronecker_smul] }
    exact φ.continuous_of_finiteDimensional
  have hlhs_t : Tendsto
      (fun k : ℕ ↦ t • ((A₁ ^ x) ⊗ₖ ((B₁ + ((1 / ((k : ℝ) + 1)) • 1)) ^ y)) +
        (1 - t) • ((A₂ ^ x) ⊗ₖ ((B₂ + ((1 / ((k : ℝ) + 1)) • 1)) ^ y)))
      atTop
      (𝓝 (t • ((A₁ ^ x) ⊗ₖ (B₁ ^ y)) + (1 - t) • ((A₂ ^ x) ⊗ₖ (B₂ ^ y)))) :=
    ((((hkr_cont (A₁ ^ x)).tendsto _).comp
      (tendsto_rpow_add_pos_smul_one hB₁ hy)).const_smul t).add
      ((((hkr_cont (A₂ ^ x)).tendsto _).comp
        (tendsto_rpow_add_pos_smul_one hB₂ hy)).const_smul (1 - t))
  have hrhs_t : Tendsto
      (fun k : ℕ ↦ ((t • A₁ + (1 - t) • A₂) ^ x) ⊗ₖ
        (((t • B₁ + (1 - t) • B₂) + ((1 / ((k : ℝ) + 1)) • 1)) ^ y))
      atTop
      (𝓝 (((t • A₁ + (1 - t) • A₂) ^ x) ⊗ₖ ((t • B₁ + (1 - t) • B₂) ^ y))) :=
    ((hkr_cont _).tendsto _).comp (tendsto_rpow_add_pos_smul_one hB hy)
  exact le_of_tendsto_of_tendsto hlhs_t hrhs_t (Filter.Eventually.of_forall hstep)

private lemma posSemidef_rpow_rpow {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {a b : ℝ} :
    (A ^ a) ^ b = A ^ (a * b) := by
  have hAa : (A ^ a).PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  rw [CFC.rpow_eq_cfc_real hAa.nonneg, CFC.rpow_eq_cfc_real hA.nonneg,
    CFC.rpow_eq_cfc_real hA.nonneg,
    ← cfc_comp' (fun x : ℝ ↦ x ^ b) (fun x : ℝ ↦ x ^ a) A
      ((A.finite_real_spectrum.image _).continuousOn _)
      (A.finite_real_spectrum.continuousOn _) hA.isHermitian.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  have hxnn : 0 ≤ x := spectrum_nonneg_of_nonneg hA.nonneg hx
  exact (Real.rpow_mul hxnn a b).symm

/-- **Wolf Corollary 5.5(2):** for any finite number `N` of factors with possibly different finite
dimensions `I i`, and exponents `x : Fin N → ℝ` with `x i ≥ 0` and `∑ i, x i ≤ 1`, the map
`A ↦ ⨂_{i : Fin N} (A i) ^ (x i)` is jointly operator concave on positive semidefinite
tuples. -/
theorem concaveOn_piKronecker_rpow {N : ℕ} {I : Fin N → Type*}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i ≤ 1) :
    ConcaveOn ℝ {A : (i : Fin N) → Matrix (I i) (I i) ℂ | ∀ i, (A i).PosSemidef}
      (fun A ↦ piKronecker (fun i ↦ (A i) ^ (x i))) := by
  induction N with
  | zero =>
    refine ⟨fun A _ B _ a b _ _ _ i ↦ Fin.elim0 i, fun A _ B _ a b _ _ hab ↦ ?_⟩
    have hconst (M : (i : Fin 0) → Matrix (I i) (I i) ℂ) :
        piKronecker (fun i ↦ (M i) ^ (x i)) = 1 := by
      ext u v
      have huv : u = v := Subsingleton.elim u v
      subst huv
      simp
    dsimp only
    rw [hconst, hconst, hconst, ← add_smul, hab, one_smul]
  | succ N ih =>
    have hD :
        Convex ℝ {A : (i : Fin (N + 1)) → Matrix (I i) (I i) ℂ | ∀ i, (A i).PosSemidef} :=
      fun A hA B hB a b ha hb _ i ↦ ((hA i).smul ha).add ((hB i).smul hb)
    refine ⟨hD, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    have ha1 : a ≤ 1 := by linarith
    subst hb_eq
    set e := Fin.consEquiv I
    -- Reindex via `Fin.consEquiv I` to split factor `0` from `Fin.tail`.
    suffices hre :
        (a • piKronecker (fun i ↦ (A₁ i) ^ (x i)) +
          (1 - a) • piKronecker (fun i ↦ (A₂ i) ^ (x i))).submatrix e e ≤
        (piKronecker (fun i ↦ ((a • A₁ + (1 - a) • A₂) i) ^ (x i))).submatrix e e by
      rw [Matrix.le_iff] at hre ⊢
      exact (Matrix.posSemidef_submatrix_equiv e).mp hre
    have hsub_eq (M : (i : Fin (N + 1)) → Matrix (I i) (I i) ℂ) :
        (piKronecker (fun i ↦ (M i) ^ (x i))).submatrix e e =
          ((M 0) ^ (x 0)) ⊗ₖ piKronecker (fun j : Fin N ↦ (M j.succ) ^ (x j.succ)) :=
      piKronecker_submatrix_cons (fun i ↦ (M i) ^ (x i))
    have hsum_split : x 0 + ∑ j : Fin N, x j.succ ≤ 1 := by
      rwa [Fin.sum_univ_succ] at hsum
    set s : ℝ := ∑ j : Fin N, x j.succ with hs_def
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ hx j.succ
    have hs_le1 : s ≤ 1 := by linarith [hx 0]
    have hadd_sub :
        (a • piKronecker (fun i ↦ (A₁ i) ^ (x i)) +
          (1 - a) • piKronecker (fun i ↦ (A₂ i) ^ (x i))).submatrix e e =
        a • (((A₁ 0) ^ (x 0)) ⊗ₖ
            piKronecker (fun j : Fin N ↦ (A₁ j.succ) ^ (x j.succ))) +
          (1 - a) • (((A₂ 0) ^ (x 0)) ⊗ₖ
            piKronecker (fun j : Fin N ↦ (A₂ j.succ) ^ (x j.succ))) := by
      rw [← hsub_eq A₁, ← hsub_eq A₂]
      ext u v; simp
    rw [hadd_sub, hsub_eq (a • A₁ + (1 - a) • A₂)]
    rcases eq_or_lt_of_le hs_nn with hs0 | hspos
    · have hxj0 : ∀ j : Fin N, x j.succ = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hx k.succ).mp hs0.symm j (Finset.mem_univ j)
      have htail1 (M : (i : Fin (N + 1)) → Matrix (I i) (I i) ℂ)
          (hM : ∀ i, (M i).PosSemidef) :
          piKronecker (fun j : Fin N ↦ (M j.succ) ^ (x j.succ)) = 1 := by
        have : (fun j : Fin N ↦ (M j.succ) ^ (x j.succ)) = fun _ ↦ 1 := by
          funext j
          rw [hxj0 j, CFC.rpow_zero _ (hM j.succ).nonneg]
        rw [this, piKronecker_one]
      have hAcomb : ∀ i, ((a • A₁ + (1 - a) • A₂) i).PosSemidef := fun i ↦
        ((hA₁ i).smul ha).add ((hA₂ i).smul hb)
      rw [htail1 A₁ hA₁, htail1 A₂ hA₂, htail1 _ hAcomb]
      have hx01 : x 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hx 0, by linarith⟩
      have hconc0 := (CFC.concaveOn_rpow (A := Matrix (I 0) (I 0) ℂ) hx01).2
        (Set.mem_Ici.mpr (hA₁ 0).nonneg) (Set.mem_Ici.mpr (hA₂ 0).nonneg) ha hb (by linarith)
      rw [← Matrix.smul_kronecker, ← Matrix.smul_kronecker, ← Matrix.add_kronecker,
        Matrix.le_iff]
      have hsub_kr :
          ((a • A₁ 0 + (1 - a) • A₂ 0) ^ (x 0)) ⊗ₖ
              (1 : Matrix (∀ j : Fin N, I j.succ) (∀ j : Fin N, I j.succ) ℂ) -
            (a • (A₁ 0) ^ (x 0) + (1 - a) • (A₂ 0) ^ (x 0)) ⊗ₖ
              (1 : Matrix (∀ j : Fin N, I j.succ) (∀ j : Fin N, I j.succ) ℂ) =
          ((a • A₁ 0 + (1 - a) • A₂ 0) ^ (x 0) -
            (a • (A₁ 0) ^ (x 0) + (1 - a) • (A₂ 0) ^ (x 0))) ⊗ₖ
              (1 : Matrix (∀ j : Fin N, I j.succ) (∀ j : Fin N, I j.succ) ℂ) := by
        ext p q; simp [sub_mul]
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [hsub_kr]
      exact (Matrix.le_iff.mp hconc0).kronecker PosSemidef.one
    · let y : Fin N → ℝ := fun j ↦ x j.succ / s
      have hy_nn : ∀ j, 0 ≤ y j := fun j ↦ div_nonneg (hx j.succ) hspos.le
      have hy_sum : ∑ j : Fin N, y j ≤ 1 := by
        rw [show ∑ j : Fin N, x j.succ / s = (∑ j : Fin N, x j.succ) / s from
          (Finset.sum_div _ _ _).symm, ← hs_def, div_self hspos.ne']
      have hIH := ih (I := fun j ↦ I j.succ) hy_nn hy_sum
      let H₁ := piKronecker (fun j : Fin N ↦ (A₁ j.succ) ^ (y j))
      let H₂ := piKronecker (fun j : Fin N ↦ (A₂ j.succ) ^ (y j))
      let H := piKronecker (fun j : Fin N ↦ ((a • A₁ + (1 - a) • A₂) j.succ) ^ (y j))
      have hH₁ : H₁.PosSemidef := piKronecker_posSemidef _ fun j ↦
        nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A₁ j.succ) (y := y j))
      have hH₂ : H₂.PosSemidef := piKronecker_posSemidef _ fun j ↦
        nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A₂ j.succ) (y := y j))
      have hH_comb : a • H₁ + (1 - a) • H₂ ≤ H :=
        hIH.2 (x := Fin.tail A₁) (fun j ↦ hA₁ j.succ) (y := Fin.tail A₂)
          (fun j ↦ hA₂ j.succ) ha hb (by linarith)
      have hPow (M : (i : Fin (N + 1)) → Matrix (I i) (I i) ℂ) (hM : ∀ i, (M i).PosSemidef) :
          (piKronecker (fun j : Fin N ↦ (M j.succ) ^ (y j))) ^ s =
            piKronecker (fun j : Fin N ↦ (M j.succ) ^ (x j.succ)) := by
        have hpsd_j : ∀ j : Fin N, ((M j.succ) ^ (y j)).PosSemidef := fun j ↦
          nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := M j.succ) (y := y j))
        rw [rpow_piKronecker (fun j : Fin N ↦ (M j.succ) ^ (y j)) hpsd_j s]
        congr 1; funext j
        rw [posSemidef_rpow_rpow (hM j.succ), div_mul_cancel₀ _ hspos.ne']
      have hAcomb : ∀ i, ((a • A₁ + (1 - a) • A₂) i).PosSemidef := fun i ↦
        ((hA₁ i).smul ha).add ((hA₂ i).smul hb)
      rw [← hPow A₁ hA₁, ← hPow A₂ hA₂, ← hPow _ hAcomb]
      have h2 := rpow_kronecker_rpow_concave_general (hx 0) hs_nn hsum_split
        (hA₁ 0) (hA₂ 0) hH₁ hH₂ ⟨ha, ha1⟩
      have hHs : (a • H₁ + (1 - a) • H₂) ^ s ≤ H ^ s :=
        CFC.rpow_le_rpow ⟨hs_nn, hs_le1⟩ hH_comb
      have hmono_kr :
          ((a • A₁ 0 + (1 - a) • A₂ 0) ^ (x 0)) ⊗ₖ
              ((a • H₁ + (1 - a) • H₂) ^ s) ≤
            ((a • A₁ 0 + (1 - a) • A₂ 0) ^ (x 0)) ⊗ₖ (H ^ s) := by
        rw [Matrix.le_iff]
        have hsub_kr :
            ((a • A₁ 0 + (1 - a) • A₂ 0) ^ (x 0)) ⊗ₖ (H ^ s) -
              ((a • A₁ 0 + (1 - a) • A₂ 0) ^ (x 0)) ⊗ₖ
                ((a • H₁ + (1 - a) • H₂) ^ s) =
            ((a • A₁ 0 + (1 - a) • A₂ 0) ^ (x 0)) ⊗ₖ
              (H ^ s - (a • H₁ + (1 - a) • H₂) ^ s) := by
          ext p q; simp [mul_sub]
        rw [hsub_kr]
        exact (nonneg_iff_posSemidef.mp
          (CFC.rpow_nonneg (a := a • A₁ 0 + (1 - a) • A₂ 0) (y := x 0))).kronecker
          (Matrix.le_iff.mp hHs)
      exact h2.trans hmono_kr

end Matrix
