/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.OperatorPerspective
import QICLean.Analysis.Order.SuperoperatorResolvent
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Counterexamples to the printed domains in Wolf Chapter 5

This module collects one-dimensional (`1 × 1`) counterexamples isolating three domain errors in
Wolf's *Quantum Channels & Operations*, Chapter 5:

* `Matrix.not_jensen_subunital_operatorMonotoneOn_Icc`: Wolf Theorem 5.13 (Equation (5.34)) fails
  on every bounded interval `[0, a]` (`a > 0`), witnessed by `f(x) = (2a - x)⁻¹ - (2a)⁻¹`,
  `T(X) = (1/2) • X`, and `A = a • 1`.
* `Matrix.not_jensen_subunital_operatorMonotoneOn_Iic`: Wolf Corollary 5.3(1) (Equation (5.37))
  fails on the negative half-line `(-∞, 0]`, witnessed by `f(x) = (1 - x)⁻¹ - 1`,
  `T(X) = (1/2) • X`, and `A = -1`.
* `Matrix.not_convexOn_operatorPerspective_antitoneOn_Iic`: Wolf Theorem 5.14(1) (Equation (5.41))
  fails on `(-∞, 0]` as printed (concave `h ≤ 0`, operator anti-monotone `f`, `f 0 ≤ 0`),
  witnessed by `g(R) = 1`, `h(L) = -L`, and `f(x) = 1 - (1 - x)⁻¹`.

See `docs/paper-gaps/wolf_ch5_thm513_and_perspective_domain.tex`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

private lemma posDef_const_smul_one_sub {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) {c : ℝ} (hpos : ∀ x ∈ spectrum ℝ M, x < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℂ) - M).PosDef := by
  have hEq : c • (1 : Matrix (Fin d) (Fin d) ℂ) - M =
      hM.eigenvectorUnitary.val *
        diagonal (fun j ↦ ((c - hM.eigenvalues j : ℝ) : ℂ)) *
        star hM.eigenvectorUnitary.val := by
    have hs := hM.spectral_form
    have hUU : hM.eigenvectorUnitary.val * star hM.eigenvectorUnitary.val = 1 :=
      Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.prop
    have h1 : c • (1 : Matrix (Fin d) (Fin d) ℂ) =
        hM.eigenvectorUnitary.val * diagonal (fun _ ↦ (c : ℂ)) *
          star hM.eigenvectorUnitary.val := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← Matrix.smul_one_eq_diagonal (c : ℂ),
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
      rfl
    conv_lhs => rw [h1]; rhs; rw [hs]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext r s; by_cases hrs : r = s <;> simp [hrs]
  rw [hEq, Matrix.star_eq_conjTranspose]
  have hdiag : (diagonal (fun j ↦ ((c - hM.eigenvalues j : ℝ) : ℂ))).PosDef :=
    PosDef.diagonal fun j ↦
      RCLike.pos_iff.mpr ⟨sub_pos.mpr (hpos _ (hM.eigenvalues_mem_spectrum_real j)), rfl⟩
  have hinj : Function.Injective hM.eigenvectorUnitary.valᴴ.mulVec := by
    intro u v huv
    have h := congrArg hM.eigenvectorUnitary.val.mulVec huv
    have hUU : hM.eigenvectorUnitary.val * hM.eigenvectorUnitary.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.prop
    simpa [Matrix.mulVec_mulVec, hUU] using h
  simpa [conjTranspose_conjTranspose] using hdiag.conjTranspose_mul_mul_same hinj

private lemma cfc_inv_sub_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian)
    {c : ℝ} (hpos : ∀ x ∈ spectrum ℝ M, x < c) :
    cfc (fun x : ℝ ↦ (c - x)⁻¹) M = (c • (1 : Matrix (Fin d) (Fin d) ℂ) - M)⁻¹ := by
  symm
  apply inv_eq_left_inv
  have h1 : c • (1 : Matrix (Fin d) (Fin d) ℂ) - M = cfc (fun x : ℝ ↦ c - x) M := by
    rw [cfc_sub (fun _ ↦ c) (fun x : ℝ ↦ x) M (M.finite_real_spectrum.continuousOn _)
      (M.finite_real_spectrum.continuousOn _),
      cfc_const (r := c) (a := M) (ha := hM.isSelfAdjoint),
      Algebra.algebraMap_eq_smul_one, show (fun x : ℝ ↦ x) = id from rfl,
      cfc_id ℝ M hM.isSelfAdjoint]
  rw [h1, ← cfc_mul _ _ M (M.finite_real_spectrum.continuousOn _)
    (M.finite_real_spectrum.continuousOn _), ← cfc_one ℝ M (ha := hM.isSelfAdjoint)]
  refine cfc_congr fun x hx ↦ ?_
  exact inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt (hpos x hx)))

private lemma isOperatorMonotoneOn_inv_sub_const {I : Set ℝ} {c : ℝ}
    (hc : ∀ x ∈ I, x < c) (b : ℝ) :
    IsOperatorMonotoneOn I (fun x : ℝ ↦ (c - x)⁻¹ - b) := by
  intro d X Y hX hY hspX hspY hXY
  have hXlt : ∀ x ∈ spectrum ℝ X, x < c := fun x hx ↦ hc x (hspX hx)
  have hYlt : ∀ x ∈ spectrum ℝ Y, x < c := fun x hx ↦ hc x (hspY hx)
  have hcfc (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : Z.IsHermitian)
      (hZlt : ∀ x ∈ spectrum ℝ Z, x < c) :
      cfc (fun x : ℝ ↦ (c - x)⁻¹ - b) Z =
        (c • (1 : Matrix (Fin d) (Fin d) ℂ) - Z)⁻¹ - b • 1 := by
    rw [cfc_sub (fun x ↦ (c - x)⁻¹) (fun _ ↦ b) Z
      (Z.finite_real_spectrum.continuousOn _) (Z.finite_real_spectrum.continuousOn _),
      cfc_inv_sub_eq hZ hZlt, cfc_const (r := b) (a := Z) (ha := hZ.isSelfAdjoint),
      Algebra.algebraMap_eq_smul_one]
  rw [hcfc X hX hXlt, hcfc Y hY hYlt]
  exact sub_le_sub_right (PosDef.inv_le_inv_of_le (posDef_const_smul_one_sub hY hYlt)
    (posDef_const_smul_one_sub hX hXlt) (sub_le_sub_left hXY _)) _

private lemma halfMap_props :
    let T : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ :=
      ((1 / 2 : ℝ) : ℂ) • LinearMap.id
    IsPositiveMap T ∧ T 1 ≤ 1 ∧
      ∀ r : ℝ,
        T (diagonal (fun _ ↦ (r : ℂ))) = diagonal (fun _ ↦ ((r / 2 : ℝ) : ℂ)) := by
  intro T
  refine ⟨fun X hX ↦ by
      simpa [T, Complex.coe_smul] using hX.smul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ?_, fun r ↦ ?_⟩
  · rw [Matrix.le_iff]
    have hEq : (1 : Matrix (Fin 1) (Fin 1) ℂ) - T 1 = (1 / 2 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp [T, Complex.real_smul]; ring
    rw [hEq]
    exact PosSemidef.one.smul (by norm_num)
  · ext i j; fin_cases i; fin_cases j; simp [T]; ring

/-- **Counterexample to Wolf Theorem 5.13 on every bounded interval `[0, a]` (`a > 0`).**
The smooth function `f(x) = (2a - x)⁻¹ - (2a)⁻¹` is operator monotone on `[0, a]` and vanishes
at `0`, yet the positive subunital map `T(X) = (1/2) • X` on `M₁(ℂ)` and `A = a • 1` satisfy
`T (cfc f A) = (1 / (4a)) • 1 > (1 / (6a)) • 1 = cfc f (T A)`. -/
theorem not_jensen_subunital_operatorMonotoneOn_Icc {a : ℝ} (ha : 0 < a) :
    ∃ (f : ℝ → ℝ) (T : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ)
      (A : Matrix (Fin 1) (Fin 1) ℂ),
      IsOperatorMonotoneOn (Set.Icc (0 : ℝ) a) f ∧
      0 ≤ f 0 ∧
      IsPositiveMap T ∧ T 1 ≤ 1 ∧
      A.IsHermitian ∧ spectrum ℝ A ⊆ Set.Icc (0 : ℝ) a ∧
      ¬ (T (cfc f A) ≤ cfc f (T A)) := by
  let f : ℝ → ℝ := fun x ↦ (2 * a - x)⁻¹ - (2 * a)⁻¹
  let T : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • LinearMap.id
  let A : Matrix (Fin 1) (Fin 1) ℂ := diagonal (fun _ ↦ (a : ℂ))
  obtain ⟨hTpos, hTsub, hTdiag⟩ := halfMap_props
  refine ⟨f, T, A,
    isOperatorMonotoneOn_inv_sub_const (fun x hx ↦ by linarith [hx.2]) (2 * a)⁻¹,
    by simp [f], hTpos, hTsub, isHermitian_diagonal_ofReal _, ?_, ?_⟩
  · rw [spectrum_real_diagonal_ofReal]; rintro _ ⟨_, rfl⟩; exact ⟨ha.le, le_rfl⟩
  · intro hle
    have hcfcA : cfc f A = diagonal (fun _ ↦ ((f a : ℝ) : ℂ)) :=
      cfc_diagonal (fun _ ↦ a) f ((Set.finite_range _).continuousOn f)
    have hcfcTA : cfc f (T A) = diagonal (fun _ ↦ ((f (a / 2) : ℝ) : ℂ)) := by
      rw [hTdiag a]; exact cfc_diagonal (fun _ ↦ a / 2) f ((Set.finite_range _).continuousOn f)
    rw [hcfcA, hcfcTA, hTdiag (f a)] at hle
    have hq := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℂ))
    have hval : star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
        ((diagonal (fun _ ↦ ((f (a / 2) : ℝ) : ℂ)) -
            diagonal (fun _ ↦ ((f a / 2 : ℝ) : ℂ))) *ᵥ
          fun _ ↦ (1 : ℂ)) = ((f (a / 2) - f a / 2 : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec]
    rw [hval, Complex.le_def] at hq
    have hre : f a / 2 ≤ f (a / 2) := by
      linarith [show (0 : ℝ) ≤ f (a / 2) - f a / 2 from by simpa using hq.1]
    have hfa : f a = (2 * a)⁻¹ := by simp only [f]; field_simp [ha.ne']; ring
    have hfa2 : f (a / 2) = (6 * a)⁻¹ := by simp only [f]; field_simp [ha.ne']; ring
    rw [hfa, hfa2] at hre
    have hcontra : (6 * a)⁻¹ < (2 * a)⁻¹ / 2 := by
      have h1 : (2 * a)⁻¹ / 2 = (4 * a)⁻¹ := by field_simp [ha.ne']; ring
      rw [h1]; exact inv_strictAnti₀ (by positivity) (by linarith)
    linarith

/-- **Counterexample to Wolf Corollary 5.3(1) on the negative half-line `(-∞, 0]`.**
The function `f(x) = (1 - x)⁻¹ - 1 = x / (1 - x)` is operator monotone on `(-∞, 0]` with
`f 0 = 0`, yet for `T(X) = (1/2) • X` on `M₁(ℂ)` and `A = -1`,
`T (cfc f A) = (-1/4) • 1 > (-1/3) • 1 = cfc f (T A)`. -/
theorem not_jensen_subunital_operatorMonotoneOn_Iic :
    ∃ (f : ℝ → ℝ) (T : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ)
      (A : Matrix (Fin 1) (Fin 1) ℂ),
      IsOperatorMonotoneOn (Set.Iic (0 : ℝ)) f ∧
      0 ≤ f 0 ∧
      IsPositiveMap T ∧ T 1 ≤ 1 ∧
      A.IsHermitian ∧ spectrum ℝ A ⊆ Set.Iic (0 : ℝ) ∧
      ¬ (T (cfc f A) ≤ cfc f (T A)) := by
  let f : ℝ → ℝ := fun x ↦ (1 - x)⁻¹ - 1
  let T : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • LinearMap.id
  let A : Matrix (Fin 1) (Fin 1) ℂ := diagonal (fun _ ↦ ((-1 : ℝ) : ℂ))
  obtain ⟨hTpos, hTsub, hTdiag⟩ := halfMap_props
  refine ⟨f, T, A,
    isOperatorMonotoneOn_inv_sub_const (fun x hx ↦ by linarith [show x ≤ 0 from hx]) 1,
    by norm_num [f], hTpos, hTsub, isHermitian_diagonal_ofReal _, ?_, ?_⟩
  · rw [spectrum_real_diagonal_ofReal]; rintro _ ⟨_, rfl⟩; norm_num
  · intro hle
    have hcfcA : cfc f A = diagonal (fun _ ↦ ((f (-1) : ℝ) : ℂ)) :=
      cfc_diagonal (fun _ ↦ -1) f ((Set.finite_range _).continuousOn f)
    have hcfcTA : cfc f (T A) = diagonal (fun _ ↦ ((f (-1 / 2) : ℝ) : ℂ)) := by
      rw [hTdiag (-1)]
      exact cfc_diagonal (fun _ ↦ -1 / 2) f ((Set.finite_range _).continuousOn f)
    rw [hcfcA, hcfcTA, hTdiag (f (-1))] at hle
    have hq := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℂ))
    have hval : star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
        ((diagonal (fun _ ↦ ((f (-1 / 2) : ℝ) : ℂ)) -
            diagonal (fun _ ↦ ((f (-1) / 2 : ℝ) : ℂ)))
          *ᵥ fun _ ↦ (1 : ℂ)) = ((f (-1 / 2) - f (-1) / 2 : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec]
    rw [hval, Complex.le_def] at hq
    have hre : f (-1) / 2 ≤ f (-1 / 2) := by
      linarith [show (0 : ℝ) ≤ f (-1 / 2) - f (-1) / 2 from by simpa using hq.1]
    norm_num [f] at hre

/-- **Counterexample to the printed negative-half-line case of Wolf Theorem 5.14(1).**
For `d = 1`, `g(R) = 1` (concave, positive definite), `h(L) = -L` (concave, negative
semidefinite on `{L ≥ 0}`), and `f(x) = 1 - (1 - x)⁻¹` (operator anti-monotone on `(-∞, 0]`,
`f 0 = 0`), the perspective `F(L, R) = 1 - (1 + L)⁻¹` is strictly concave rather than convex,
violating convexity at `L₁ = 0`, `L₂ = 2`, `t = 1/2`. -/
theorem not_convexOn_operatorPerspective_antitoneOn_Iic :
    ∃ (f : ℝ → ℝ)
      (g : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ)
      (h : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ),
      ConcaveOn ℝ {R : Matrix (Fin 1) (Fin 1) ℂ | R.PosDef} g ∧
      (∀ R ∈ {R : Matrix (Fin 1) (Fin 1) ℂ | R.PosDef}, (g R).PosDef) ∧
      ConcaveOn ℝ {L : Matrix (Fin 1) (Fin 1) ℂ | L.PosSemidef} h ∧
      (∀ L ∈ {L : Matrix (Fin 1) (Fin 1) ℂ | L.PosSemidef}, (-h L).PosSemidef) ∧
      IsOperatorAntitoneOn (Set.Iic (0 : ℝ)) f ∧
      f 0 ≤ 0 ∧
      ¬ ConvexOn ℝ
        ({L : Matrix (Fin 1) (Fin 1) ℂ | L.PosSemidef} ×ˢ
          {R : Matrix (Fin 1) (Fin 1) ℂ | R.PosDef})
        (operatorPerspective f g h) := by
  let f : ℝ → ℝ := fun x ↦ 1 - (1 - x)⁻¹
  let g : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let h : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun L ↦ -L
  have hD₁ : Convex ℝ {L : Matrix (Fin 1) (Fin 1) ℂ | L.PosSemidef} :=
    fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb)
  have hD₂ : Convex ℝ {R : Matrix (Fin 1) (Fin 1) ℂ | R.PosDef} := by
    rw [convex_iff_forall_pos]
    intro A hA B hB a b ha hb _
    exact (hA.smul ha).add (hB.smul hb)
  refine ⟨f, g, h, ?_, fun _ _ ↦ PosDef.one, ?_, fun _ hL ↦ by simpa [h] using hL, ?_,
    by norm_num [f], ?_⟩
  · refine ⟨hD₂, fun _ _ _ _ a b _ _ hab ↦ ?_⟩
    simp only [g, ← add_smul, hab, one_smul, le_refl]
  · refine ⟨hD₁, fun _ _ _ _ a b _ _ _ ↦ ?_⟩
    simp only [h, smul_neg, neg_add, le_refl]
  · rw [isOperatorAntitoneOn_iff_neg]
    have hEq : (fun x : ℝ ↦ -f x) = fun x : ℝ ↦ (1 - x)⁻¹ - 1 := by ext x; simp [f]
    rw [hEq]
    exact isOperatorMonotoneOn_inv_sub_const (fun x hx ↦ by linarith [show x ≤ 0 from hx]) 1
  · intro hconv
    let L₁ : Matrix (Fin 1) (Fin 1) ℂ := 0
    let L₂ : Matrix (Fin 1) (Fin 1) ℂ := diagonal (fun _ ↦ (2 : ℂ))
    let R : Matrix (Fin 1) (Fin 1) ℂ := 1
    have hL₁ : L₁.PosSemidef := PosSemidef.zero
    have hL₂ : L₂.PosSemidef := PosSemidef.diagonal fun _ ↦ by norm_num
    have hR : R.PosDef := PosDef.one
    have hp₁ : (L₁, R) ∈ {L : Matrix (Fin 1) (Fin 1) ℂ | L.PosSemidef} ×ˢ
        {R : Matrix (Fin 1) (Fin 1) ℂ | R.PosDef} := ⟨hL₁, hR⟩
    have hp₂ : (L₂, R) ∈ {L : Matrix (Fin 1) (Fin 1) ℂ | L.PosSemidef} ×ˢ
        {R : Matrix (Fin 1) (Fin 1) ℂ | R.PosDef} := ⟨hL₂, hR⟩
    have hstep := hconv.2 hp₁ hp₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hF (c : ℝ) : operatorPerspective f g h (diagonal (fun _ ↦ (c : ℂ)), R) =
        diagonal (fun _ ↦ ((f (-c) : ℝ) : ℂ)) := by
      simp only [operatorPerspective, g, h, CFC.one_rpow, Matrix.one_mul, Matrix.mul_one]
      have hneg :
          -(diagonal (fun _ : Fin 1 ↦ (c : ℂ))) = diagonal (fun _ ↦ ((-c : ℝ) : ℂ)) := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [hneg]
      exact cfc_diagonal (fun _ ↦ -c) f ((Set.finite_range _).continuousOn f)
    have hL₁_eq : L₁ = diagonal (fun _ ↦ ((0 : ℝ) : ℂ)) := by ext i j; simp [L₁]
    have hL₂_eq : L₂ = diagonal (fun _ ↦ ((2 : ℝ) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [L₂]
    have hmid : (1 / 2 : ℝ) • (L₁, R) + (1 / 2 : ℝ) • (L₂, R) =
        (diagonal (fun _ ↦ ((1 : ℝ) : ℂ)), R) := by
      ext i j
      · fin_cases i; fin_cases j; simp [L₁, L₂, Complex.real_smul]
      · fin_cases i; fin_cases j; simp [R, Complex.real_smul]; norm_num
    rw [hmid, hL₁_eq, hL₂_eq, hF 1, hF 0, hF 2] at hstep
    have hq := (Matrix.le_iff.mp hstep).dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℂ))
    have hval : star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
        (((1 / 2 : ℝ) • diagonal (fun _ ↦ ((f (-0) : ℝ) : ℂ)) +
          (1 / 2 : ℝ) • diagonal (fun _ ↦ ((f (-2) : ℝ) : ℂ)) -
          diagonal (fun _ ↦ ((f (-1) : ℝ) : ℂ))) *ᵥ fun _ ↦ (1 : ℂ)) =
        (((1 / 2 : ℝ) * f (-0) + (1 / 2 : ℝ) * f (-2) - f (-1) : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Complex.real_smul]
    rw [hval, Complex.le_def] at hq
    have hre : f (-1) ≤ (1 / 2 : ℝ) * f (-0) + (1 / 2 : ℝ) * f (-2) := by
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * f (-0) + (1 / 2 : ℝ) * f (-2) - f (-1) from
        by simpa using hq.1]
    norm_num [f] at hre

end Matrix
