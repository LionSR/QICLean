/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Projection.PosSemidefSupport
import QICLean.Channel.Convexity.OperatorConvexJensen
import QICLean.Channel.KrausMap.ConditionNumberInterpolation
import Mathlib.Analysis.Convex.Continuous

/-!
# General operator monotonicity and positive-map Jensen inequalities

This module formalizes Wolf's *Quantum Channels & Operations*, Theorem 5.13 and Corollary 5.3(1)
(Section 5.4, Equations (5.34)--(5.37)) on the true half-line domain `[0, ∞)`, together with the
anti-monotone dual and negative half-line counterpart. The one-dimensional counterexamples
refuting the printed bounded-interval and negative half-line domains live in
`QICLean.Channel.Convexity.OperatorConvexCounterexamples`.

## Main results

* `Matrix.IsOperatorMonotoneOn.jensen_contraction_add_eps`: Wolf Equation (5.36) via the unitary
  dilation of Equation (5.35), with the corrected defect factor `1 - Xᴴ * X` and no continuity
  assumption on `f`.
* `Matrix.IsOperatorMonotoneOn.concaveOn_Ioi` and `Matrix.IsOperatorMonotoneOn.continuousOn_Ioi`:
  every operator-monotone function on `[0, ∞)` is automatically concave and continuous on
  `(0, ∞)`.
* `Matrix.IsOperatorMonotoneOn.jensen_subunital`: Wolf Theorem 5.13 on `[0, ∞)` with `f 0 ≥ 0`
  and no extra continuity assumption.
* `Matrix.IsOperatorAntitoneOn.jensen_subunital` and
  `Matrix.IsOperatorMonotoneOn.jensen_subunital_Iic`: anti-monotone dual on `[0, ∞)` and
  symmetric negative half-line counterpart on `(-∞, 0]`.
* `Matrix.IsOperatorMonotoneOn.jensen_sum_subunital`,
  `Matrix.IsOperatorAntitoneOn.jensen_sum_subunital`,
  `Matrix.IsOperatorMonotoneOn.jensen_sum_subunital_Iic`: Wolf Corollary 5.3(1) (Equation (5.37))
  on `[0, ∞)`, its anti-monotone dual, and its negative half-line counterpart.

**Corrected (false-source, half-line domain):** Wolf Theorem 5.13 is printed for `I = [0, a]` and
Corollary 5.3(1) for an arbitrary interval `I ∋ 0`. Both fail on every bounded `[0, a]` (`a > 0`),
and Corollary 5.3(1) also fails on `(-∞, 0]`. The true domain is `[0, ∞)`. See
`docs/paper-gaps/wolf_ch5_thm513_and_perspective_domain.tex`.
-/

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

noncomputable section

namespace Matrix

/-! ### Local order and spectral lemmas -/

private lemma posSemidef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  have hh : (fromBlocks A 0 0 B).IsHermitian := by
    simp [IsHermitian, fromBlocks_conjTranspose, hA.isHermitian.eq, hB.isHermitian.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hh fun v ↦ ?_
  have hEq : star v ⬝ᵥ (fromBlocks A 0 0 B *ᵥ v) =
      star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) +
        star (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.star_apply, Function.comp_apply]
  rw [hEq]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

private lemma spectrum_subset_Ici_zero_iff_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    spectrum ℝ A ⊆ Set.Ici (0 : ℝ) ↔ A.PosSemidef := by
  constructor
  · intro hsp
    rw [hA.posSemidef_iff_eigenvalues_nonneg]
    exact fun i ↦ hsp (hA.eigenvalues_mem_spectrum_real i)
  · intro hpsd x hx
    exact spectrum_nonneg_of_nonneg hpsd.nonneg hx

private lemma spectrum_subset_Iic_zero_iff_neg_posSemidef {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    spectrum ℝ A ⊆ Set.Iic (0 : ℝ) ↔ (-A).PosSemidef := by
  have hneg : spectrum ℝ (-A) = Neg.neg '' spectrum ℝ A := by
    ext x
    simp only [Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    constructor
    · intro hx
      refine ⟨-x, ?_, neg_neg x⟩
      have hEq : (-x) • (1 : Matrix n n ℂ) - A = -(x • 1 - (-A)) := by simp [neg_smul]; abel
      rwa [hEq, IsUnit.neg_iff]
    · rintro ⟨y, hy, rfl⟩
      have hEq : (-y) • (1 : Matrix n n ℂ) - (-A) = -(y • 1 - A) := by simp [neg_smul]; abel
      rwa [hEq, IsUnit.neg_iff]
  rw [← spectrum_subset_Ici_zero_iff_posSemidef hA.neg, hneg]
  constructor
  · rintro h _ ⟨y, hy, rfl⟩
    exact neg_nonneg.mpr (show y ≤ 0 from h hy)
  · intro h y hy
    exact neg_nonneg.mp (show 0 ≤ -y from h (Set.mem_image_of_mem Neg.neg hy))

private lemma contraction_mul_conjTranspose_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : Xᴴ * X ≤ 1) : X * Xᴴ ≤ 1 := by
  change X * star X ≤ 1
  have h' : star X * X ≤ 1 := by simpa [Matrix.star_eq_conjTranspose] using hX
  have h_norm_sq : ‖X‖₊ * ‖X‖₊ ≤ 1 := by
    simpa only [mul_self_le_one_iff, CStarRing.nnNorm_star_mul_self] using
      (CStarAlgebra.nnNorm_le_one_iff_of_nonneg _ (star_mul_self_nonneg X)).2 h'
  have h_norm_mul_star : ‖X * star X‖₊ ≤ 1 := by
    rw [show X * star X = star (star X) * star X from by rw [star_star],
      CStarRing.nnNorm_star_mul_self]
    simpa only [nnNorm_star, mul_self_le_one_iff] using h_norm_sq
  exact (CStarAlgebra.nnNorm_le_one_iff_of_nonneg _ (mul_star_self_nonneg X)).1 h_norm_mul_star

private lemma scalar_monotoneOn_of_isOperatorMonotoneOn {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f) :
    MonotoneOn f (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  let A : Matrix (Fin 1) (Fin 1) ℂ := diagonal (fun _ ↦ (a : ℂ))
  let B : Matrix (Fin 1) (Fin 1) ℂ := diagonal (fun _ ↦ (b : ℂ))
  have hA : A.PosSemidef := PosSemidef.diagonal fun _ ↦ Complex.le_def.mpr ⟨ha, rfl⟩
  have hB : B.PosSemidef := PosSemidef.diagonal fun _ ↦ Complex.le_def.mpr ⟨hb, rfl⟩
  have hAB : A ≤ B := by
    rw [Matrix.le_iff]
    have hEq : B - A = diagonal (fun _ ↦ ((b - a : ℝ) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [A, B]
    rw [hEq]
    exact PosSemidef.diagonal fun _ ↦ Complex.le_def.mpr ⟨sub_nonneg.mpr hab, rfl⟩
  have h := hf 1 A B hA.isHermitian hB.isHermitian
    ((spectrum_subset_Ici_zero_iff_posSemidef hA.isHermitian).mpr hA)
    ((spectrum_subset_Ici_zero_iff_posSemidef hB.isHermitian).mpr hB) hAB
  rw [cfc_diagonal _ f ((Set.finite_range _).continuousOn f),
    cfc_diagonal _ f ((Set.finite_range _).continuousOn f)] at h
  have hq := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℂ))
  have hval : star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
      ((diagonal (fun _ ↦ (f b : ℂ)) - diagonal (fun _ ↦ (f a : ℂ))) *ᵥ
        fun _ ↦ (1 : ℂ)) =
      ((f b - f a : ℝ) : ℂ) := by
    simp [dotProduct, Matrix.mulVec]
  rw [hval, Complex.le_def] at hq
  simpa using hq.1

/-- Composition of the real continuous functional calculus with negation on a Hermitian matrix. -/
theorem cfc_comp_neg_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (f : ℝ → ℝ) :
    cfc (fun x : ℝ ↦ f (-x)) Z = cfc f (-Z) := by
  have hcomp := cfc_comp' f (fun x : ℝ ↦ -x) Z
    ((Z.finite_real_spectrum.image _).continuousOn f)
    (Z.finite_real_spectrum.continuousOn _) hZ.isSelfAdjoint
  have hneg : cfc (fun x : ℝ ↦ -x) Z = -Z := by
    rw [cfc_neg (fun x : ℝ ↦ x) Z, show (fun x : ℝ ↦ x) = id from rfl,
      cfc_id ℝ Z hZ.isSelfAdjoint]
  rw [hneg] at hcomp
  exact hcomp

/-! ### Wolf Theorem 5.13 on `[0, ∞)` -/

/-- **Wolf Equation (5.36) via the unitary dilation of Equation (5.35):**
for any operator-monotone `f` on `[0, ∞)`, square contraction `X` (`Xᴴ * X ≤ 1`), `A ≥ 0`,
and `ε > 0`, `Xᴴ * cfc f A * X + f 0 • (1 - Xᴴ * X) ≤ cfc f (Xᴴ * A * X + ε • 1)`.
No continuity assumption on `f` is needed. -/
theorem IsOperatorMonotoneOn.jensen_contraction_add_eps {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f)
    {n : Type*} [Fintype n] [DecidableEq n]
    {X A : Matrix n n ℂ} (hX : Xᴴ * X ≤ 1) (hA : A.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    Xᴴ * cfc f A * X + f 0 • (1 - Xᴴ * X) ≤ cfc f (Xᴴ * A * X + ε • 1) := by
  have hXX : X * Xᴴ ≤ 1 := contraction_mul_conjTranspose_le_one X hX
  have h1XX : (1 - X * Xᴴ).PosSemidef := Matrix.le_iff.mp hXX
  have h1XhX : (1 - Xᴴ * X).PosSemidef := Matrix.le_iff.mp hX
  let DL : Matrix n n ℂ := CFC.sqrt (1 - X * Xᴴ)
  let DR : Matrix n n ℂ := CFC.sqrt (1 - Xᴴ * X)
  have hDLh : DL.IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg _).isSelfAdjoint
  have hDRh : DR.IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg _).isSelfAdjoint
  have hDLsq : DL * DL = 1 - X * Xᴴ := CFC.sqrt_mul_sqrt_self _ h1XX.nonneg
  have hDRsq : DR * DR = 1 - Xᴴ * X := CFC.sqrt_mul_sqrt_self _ h1XhX.nonneg
  have hDR_Xh : DR * Xᴴ = Xᴴ * DL := by
    have hint : (1 - Xᴴ * X) * Xᴴ = Xᴴ * (1 - X * Xᴴ) := by
      simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    have hcfc := ConditionalMovement.QuantumSSA.cfc_intertwine h1XhX.isHermitian
      h1XX.isHermitian Xᴴ hint Real.sqrt
    change CFC.sqrt (1 - Xᴴ * X) * Xᴴ = Xᴴ * CFC.sqrt (1 - X * Xᴴ)
    rw [CFC.sqrt_eq_real_sqrt _ h1XhX.nonneg, CFC.sqrt_eq_real_sqrt _ h1XX.nonneg,
      cfcₙ_eq_cfc (hf0 := Real.sqrt_zero), cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
    exact hcfc
  have hX_DR : X * DR = DL * X := by
    have := congrArg Matrix.conjTranspose hDR_Xh
    simpa only [conjTranspose_mul, hDRh.eq, hDLh.eq, conjTranspose_conjTranspose] using this
  let U : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks X DL DR (-Xᴴ)
  have hUh : Uᴴ = fromBlocks Xᴴ DR DL (-X) := by
    rw [fromBlocks_conjTranspose, hDLh.eq, hDRh.eq, conjTranspose_neg,
      conjTranspose_conjTranspose]
  have hUhU : Uᴴ * U = 1 := by
    rw [hUh, fromBlocks_multiply, hDRsq, hDLsq, Matrix.mul_neg, Matrix.neg_mul,
      hDR_Xh, neg_mul_neg, add_sub_cancel, add_neg_cancel, sub_add_cancel]
    have h21 : DL * X + -(X * DR) = 0 := by rw [hX_DR, add_neg_cancel]
    rw [h21]
    ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
  have hUUh : U * Uᴴ = 1 := by
    rw [hUh, fromBlocks_multiply, hDLsq, hDRsq, Matrix.mul_neg, Matrix.neg_mul,
      ← hX_DR, neg_mul_neg, add_sub_cancel, add_neg_cancel, sub_add_cancel]
    have h21 : DR * Xᴴ + -(Xᴴ * DL) = 0 := by rw [hDR_Xh, add_neg_cancel]
    rw [h21]
    ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
  have hUmem : U ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    exact ⟨hUhU, hUUh⟩
  let Uu : unitary (Matrix (n ⊕ n) (n ⊕ n) ℂ) := ⟨U, hUmem⟩
  let A0 : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks A 0 0 0
  have hA0psd : A0.PosSemidef := posSemidef_fromBlocks_diag hA PosSemidef.zero
  let B : Matrix (n ⊕ n) (n ⊕ n) ℂ := star U * A0 * U
  have hBpsd : B.PosSemidef := by
    simpa [B, Matrix.star_eq_conjTranspose] using hA0psd.conjTranspose_mul_mul_same U
  have hB_blocks : B = fromBlocks (Xᴴ * A * X) (Xᴴ * A * DL) (DL * A * X) (DL * A * DL) := by
    change Uᴴ * A0 * U = _
    rw [hUh]
    simp [A0, U, fromBlocks_multiply]
  let Q : Matrix n n ℂ := DL * A * DL + ε⁻¹ • (DL * A * X * (Xᴴ * A * DL))
  have hQ_psd : Q.PosSemidef := by
    have h1 : (DL * A * DL).PosSemidef := by
      simpa [hDLh.eq] using hA.conjTranspose_mul_mul_same DL
    have h2 : (DL * A * X * (Xᴴ * A * DL)).PosSemidef := by
      have hEq : DL * A * X * (Xᴴ * A * DL) = (Xᴴ * A * DL)ᴴ * (Xᴴ * A * DL) := by
        simp [conjTranspose_mul, hDLh.eq, hA.isHermitian.eq, Matrix.mul_assoc]
      rw [hEq]
      exact posSemidef_conjTranspose_mul_self _
    exact h1.add (h2.smul (inv_nonneg.mpr hε.le))
  let δ : ℝ := ‖Q‖ + 1
  have hδpos : 0 < δ := by positivity
  let R : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks (Xᴴ * A * X + ε • 1) 0 0 (δ • 1)
  have hR11psd : (Xᴴ * A * X + ε • 1).PosSemidef :=
    (hA.conjTranspose_mul_mul_same X).add (PosSemidef.one.smul hε.le)
  have hR22psd : (δ • (1 : Matrix n n ℂ)).PosSemidef := PosSemidef.one.smul hδpos.le
  have hRpsd : R.PosSemidef := posSemidef_fromBlocks_diag hR11psd hR22psd
  have hBR : B ≤ R := by
    rw [Matrix.le_iff, hB_blocks]
    have hdiff : R - fromBlocks (Xᴴ * A * X) (Xᴴ * A * DL) (DL * A * X) (DL * A * DL) =
        fromBlocks (ε • 1) (-(Xᴴ * A * DL)) (-(DL * A * X)) (δ • 1 - DL * A * DL) := by
      ext i j; cases i <;> cases j <;> simp [R]
    rw [hdiff]
    have hε1 : (ε • (1 : Matrix n n ℂ)).PosDef := PosDef.one.smul hε
    let := hε1.isUnit.invertible
    have hinv : (ε • (1 : Matrix n n ℂ))⁻¹ = ε⁻¹ • (1 : Matrix n n ℂ) := by
      apply inv_eq_left_inv
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hε.ne', one_smul, Matrix.mul_one]
    have hconj_eq : (-(Xᴴ * A * DL))ᴴ = -(DL * A * X) := by
      simp [conjTranspose_neg, conjTranspose_mul, hDLh.eq, hA.isHermitian.eq, Matrix.mul_assoc]
    rw [← hconj_eq]
    refine (PosDef.fromBlocks₁₁ (B := -(Xᴴ * A * DL))
      (D := δ • 1 - DL * A * DL) hε1).mpr ?_
    have hschur : δ • 1 - DL * A * DL - (-(Xᴴ * A * DL))ᴴ *
        (ε • (1 : Matrix n n ℂ))⁻¹ * (-(Xᴴ * A * DL)) = δ • 1 - Q := by
      rw [hconj_eq, hinv]
      simp only [Q, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc, smul_neg]
      abel
    rw [hschur, ← Matrix.le_iff]
    exact hQ_psd.isHermitian.le_norm_smul_one.trans
      (smul_le_smul_of_nonneg_right (by linarith : ‖Q‖ ≤ δ) PosSemidef.one.nonneg)
  have hmono := hf.apply hBpsd.isHermitian hRpsd.isHermitian
    ((spectrum_subset_Ici_zero_iff_posSemidef hBpsd.isHermitian).mpr hBpsd)
    ((spectrum_subset_Ici_zero_iff_posSemidef hRpsd.isHermitian).mpr hRpsd) hBR
  have hcfcB : cfc f B = star U * fromBlocks (cfc f A) 0 0 (f 0 • 1) * U := by
    have hcfc0 : cfc f (0 : Matrix n n ℂ) = f 0 • (1 : Matrix n n ℂ) := by
      rw [show (0 : Matrix n n ℂ) = diagonal (fun _ ↦ ((0 : ℝ) : ℂ)) from
          diagonal_zero.symm,
        cfc_diagonal _ f ((Set.finite_range _).continuousOn f),
        RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_one_eq_diagonal]
      rfl
    have hcfcA0 : cfc f A0 = fromBlocks (cfc f A) 0 0 (f 0 • 1) := by
      rw [cfc_fromBlocks_diag hA.isHermitian isHermitian_zero f, hcfc0]
    have hUstar : (star Uu : unitary (Matrix (n ⊕ n) (n ⊕ n) ℂ)) = ⟨star U, by
      rw [Unitary.mem_iff, star_star, Matrix.star_eq_conjTranspose]
      exact ⟨hUUh, hUhU⟩⟩ := rfl
    have hconj := cfc_conj_unitary hA0psd.isHermitian f (star Uu)
    simp only [hUstar, star_star] at hconj
    rw [← hcfcA0]
    exact hconj
  have hcfcR : cfc f R =
      fromBlocks (cfc f (Xᴴ * A * X + ε • 1)) 0 0 (cfc f (δ • (1 : Matrix n n ℂ))) :=
    cfc_fromBlocks_diag hR11psd.isHermitian hR22psd.isHermitian f
  rw [hcfcB, hcfcR, Matrix.le_iff] at hmono
  have h11 := hmono.submatrix Sum.inl
  rw [Matrix.le_iff]
  have h11eq :
      (fromBlocks (cfc f (Xᴴ * A * X + ε • 1)) 0 0 (cfc f (δ • (1 : Matrix n n ℂ))) -
        star U * fromBlocks (cfc f A) 0 0 (f 0 • 1) * U).submatrix Sum.inl Sum.inl =
      cfc f (Xᴴ * A * X + ε • 1) - (Xᴴ * cfc f A * X + f 0 • (1 - Xᴴ * X)) := by
    have hprod : star U * fromBlocks (cfc f A) 0 0 (f 0 • 1) * U =
        fromBlocks (Xᴴ * cfc f A * X + DR * (f 0 • 1) * DR)
          (Xᴴ * cfc f A * DL + DR * (f 0 • 1) * (-Xᴴ))
          (DL * cfc f A * X + (-X) * (f 0 • 1) * DR)
          (DL * cfc f A * DL + (-X) * (f 0 • 1) * (-Xᴴ)) := by
      simp only [Matrix.star_eq_conjTranspose, hUh, U, fromBlocks_multiply,
        Matrix.mul_zero, add_zero, zero_add]
    rw [hprod]
    ext i j
    simp only [Matrix.sub_apply, submatrix_apply, fromBlocks_apply₁₁, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hDRsq]
  rwa [h11eq] at h11

/-- Every operator-monotone function `f` on `[0, ∞)` is automatically concave on `(0, ∞)`. -/
theorem IsOperatorMonotoneOn.concaveOn_Ioi {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) f := by
  have hmono_scalar := scalar_monotoneOn_of_isOperatorMonotoneOn hf
  have hmid_eps : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {ε : ℝ}, 0 < ε → t * f x + (1 - t) * f y ≤ f (t * x + (1 - t) * y + ε) := by
    intro x y hx hy t ht ε hε
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal (fun i : Fin 2 ↦ (![x, y] i : ℂ))
    have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by
      fin_cases i
      · exact Complex.le_def.mpr ⟨hx, rfl⟩
      · exact Complex.le_def.mpr ⟨hy, rfl⟩
    let X : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(Real.sqrt t : ℂ), 0], ![(Real.sqrt (1 - t) : ℂ), 0]]
    have ht1 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.1
    have ht2 : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t :=
      Real.mul_self_sqrt (sub_nonneg.mpr ht.2)
    have hsq1 : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by exact_mod_cast ht1
    have hsq2 : (Real.sqrt (1 - t) : ℂ) * (Real.sqrt (1 - t) : ℂ) = ((1 - t : ℝ) : ℂ) := by
      exact_mod_cast ht2
    have hXhX : Xᴴ * X = diagonal ![(1 : ℂ), 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Fin.sum_univ_two, hsq1, hsq2]
    have hXle : Xᴴ * X ≤ 1 := by
      rw [Matrix.le_iff, hXhX]
      have hEq : (1 : Matrix (Fin 2) (Fin 2) ℂ) - diagonal ![(1 : ℂ), 0] =
          diagonal ![(0 : ℂ), 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hEq]
      exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
    have hstep := hf.jensen_contraction_add_eps hXle hA hε
    have hcfcA : cfc f A = diagonal (fun i : Fin 2 ↦ (f (![x, y] i) : ℂ)) :=
      cfc_diagonal ![x, y] f ((Set.finite_range _).continuousOn f)
    have hXAX : Xᴴ * A * X + ε • 1 =
        diagonal (fun i : Fin 2 ↦ (![t * x + (1 - t) * y + ε, ε] i : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j
      · change (Xᴴ * A * X + ε • 1) 0 0 = ((t * x + (1 - t) * y + ε : ℝ) : ℂ)
        have h00 : (Xᴴ * A * X + ε • 1) 0 0 =
            (Real.sqrt t : ℂ) * (x : ℂ) * (Real.sqrt t : ℂ) +
              (Real.sqrt (1 - t) : ℂ) * (y : ℂ) * (Real.sqrt (1 - t) : ℂ) + (ε : ℂ) := by
          simp [X, A, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
        rw [h00]
        calc (Real.sqrt t : ℂ) * (x : ℂ) * (Real.sqrt t : ℂ) +
                (Real.sqrt (1 - t) : ℂ) * (y : ℂ) * (Real.sqrt (1 - t) : ℂ) + (ε : ℂ)
            = ((Real.sqrt t * Real.sqrt t * x +
                Real.sqrt (1 - t) * Real.sqrt (1 - t) * y + ε : ℝ) : ℂ) := by push_cast; ring
          _ = ((t * x + (1 - t) * y + ε : ℝ) : ℂ) := by rw [ht1, ht2]
      · simp [X, A, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [X, A, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [X, A, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    have hcfcR : cfc f (diagonal (fun i : Fin 2 ↦ (![t * x + (1 - t) * y + ε, ε] i : ℂ))) =
        diagonal (fun i : Fin 2 ↦ (f (![t * x + (1 - t) * y + ε, ε] i) : ℂ)) :=
      cfc_diagonal ![t * x + (1 - t) * y + ε, ε] f ((Set.finite_range _).continuousOn f)
    rw [hXAX, hcfcA, hcfcR] at hstep
    have hq := (Matrix.le_iff.mp hstep).dotProduct_mulVec_nonneg ![1, 0]
    have hzero : star (![(1 : ℂ), 0]) ⬝ᵥ
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) - Xᴴ * X) *ᵥ ![1, 0]) = 0 := by
      rw [hXhX]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hleft : star (![(1 : ℂ), 0]) ⬝ᵥ
        ((Xᴴ * diagonal (fun i : Fin 2 ↦ (f (![x, y] i) : ℂ)) * X) *ᵥ ![1, 0]) =
        ((t * f x + (1 - t) * f y : ℝ) : ℂ) := by
      simp only [X, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Fin.isValue, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        diagonal_apply, Pi.star_apply, Complex.star_def, map_one, map_zero,
        Complex.conj_ofReal, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, ite_true,
        ite_false, zero_ne_one, one_ne_zero]
      calc (Real.sqrt t : ℂ) * (f x : ℂ) * (Real.sqrt t : ℂ) +
              (Real.sqrt (1 - t) : ℂ) * (f y : ℂ) * (Real.sqrt (1 - t) : ℂ)
          = (((Real.sqrt t * Real.sqrt t) * f x +
              (Real.sqrt (1 - t) * Real.sqrt (1 - t)) * f y : ℝ) : ℂ) := by push_cast; ring
        _ = ((t * f x + (1 - t) * f y : ℝ) : ℂ) := by rw [ht1, ht2]
    have hright : star (![(1 : ℂ), 0]) ⬝ᵥ
        (diagonal (fun i : Fin 2 ↦ (f (![t * x + (1 - t) * y + ε, ε] i) : ℂ)) *ᵥ ![1, 0]) =
        (f (t * x + (1 - t) * y + ε) : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hsplit : star (![(1 : ℂ), 0]) ⬝ᵥ
        ((diagonal (fun i : Fin 2 ↦ (f (![t * x + (1 - t) * y + ε, ε] i) : ℂ)) -
          (Xᴴ * diagonal (fun i : Fin 2 ↦ (f (![x, y] i) : ℂ)) * X +
            f 0 • (1 - Xᴴ * X))) *ᵥ ![1, 0]) =
        ((f (t * x + (1 - t) * y + ε) - (t * f x + (1 - t) * f y) : ℝ) : ℂ) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.sub_mulVec, Matrix.add_mulVec,
        dotProduct_sub, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hzero, hleft, hright, mul_zero, add_zero]
      push_cast; ring
    rw [hsplit, Complex.le_def] at hq
    simpa using hq.1
  let fp : ℝ → ℝ := fun u ↦ sInf (f '' Set.Ioi u)
  have hbdd (u : ℝ) (hu : 0 ≤ u) : BddBelow (f '' Set.Ioi u) :=
    ⟨f u, by
      rintro _ ⟨v, hv, rfl⟩
      exact hmono_scalar hu (hu.trans (le_of_lt hv)) (le_of_lt hv)⟩
  have hle_fp (u : ℝ) (hu : 0 ≤ u) : f u ≤ fp u :=
    le_csInf ⟨f (u + 1), ⟨u + 1, by simp, rfl⟩⟩
      (by rintro _ ⟨v, hv, rfl⟩; exact hmono_scalar hu (hu.trans (le_of_lt hv)) (le_of_lt hv))
  have hfp_le (u : ℝ) (hu : 0 ≤ u) {v : ℝ} (huv : u < v) : fp u ≤ f v :=
    csInf_le (hbdd u hu) ⟨v, huv, rfl⟩
  have hfp_concave : ConcaveOn ℝ (Set.Ici (0 : ℝ)) fp := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : 0 ≤ x := hx
    have hy' : 0 ≤ y := hy
    have ha1 : a ≤ 1 := by linarith
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    simp only [smul_eq_mul]
    refine le_csInf
      ⟨f (a * x + (1 - a) * y + 1), ⟨a * x + (1 - a) * y + 1, by simp, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' : a * x + (1 - a) * y < z := hz
    set ε := z - (a * x + (1 - a) * y) with hε_def
    have hε : 0 < ε := sub_pos.mpr hz'
    have h1 : fp x ≤ f (x + ε / 2) := hfp_le x hx' (by linarith)
    have h2 : fp y ≤ f (y + ε / 2) := hfp_le y hy' (by linarith)
    have h3 := hmid_eps (by linarith : 0 ≤ x + ε / 2) (by linarith : 0 ≤ y + ε / 2)
      ⟨ha, ha1⟩ (by linarith : 0 < ε / 2)
    have hsum : a * (x + ε / 2) + (1 - a) * (y + ε / 2) + ε / 2 = z := by
      rw [hε_def]; ring
    rw [hsum] at h3
    calc a * fp x + (1 - a) * fp y
        ≤ a * f (x + ε / 2) + (1 - a) * f (y + ε / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha)
            (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha1))
      _ ≤ f z := h3
  have hfp_cont : ContinuousOn fp (Set.Ioi (0 : ℝ)) := by
    simpa only [interior_Ici] using hfp_concave.continuousOn_interior
  have hfp_eq : ∀ u ∈ Set.Ioi (0 : ℝ), fp u = f u := by
    intro u hu
    have hu' : 0 < u := hu
    refine le_antisymm ?_ (hle_fp u hu'.le)
    have hlim : Tendsto (fun n : ℕ ↦ fp (u - u / (n + 2 : ℝ))) atTop (𝓝 (fp u)) := by
      have harg : Tendsto (fun n : ℕ ↦ u - u / (n + 2 : ℝ)) atTop (𝓝 u) := by
        have h0 : Tendsto (fun n : ℕ ↦ u / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      exact (hfp_cont.continuousAt (Ioi_mem_nhds hu')).tendsto.comp harg
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hlt : u - u / (n + 2 : ℝ) < u := by
      have : 0 < u / (n + 2 : ℝ) := div_pos hu' hn
      linarith
    have hnn : 0 ≤ u - u / (n + 2 : ℝ) := by
      have hge1 : (1 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have : u / (n + 2 : ℝ) ≤ u := div_le_self hu'.le hge1
      linarith
    exact hfp_le _ hnn hlt
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Set.Ioi (0 : ℝ) := convex_Ioi 0 hx hy ha hb hab
  rw [← hfp_eq x hx, ← hfp_eq y hy, ← hfp_eq _ hxy]
  exact hfp_concave.2 (show (0 : ℝ) ≤ x from le_of_lt hx)
    (show (0 : ℝ) ≤ y from le_of_lt hy) ha hb hab

/-- Every operator-monotone function `f` on `[0, ∞)` is automatically continuous on `(0, ∞)`. -/
theorem IsOperatorMonotoneOn.continuousOn_Ioi {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f) :
    ContinuousOn f (Set.Ioi (0 : ℝ)) := by
  simpa only [interior_Ioi] using hf.concaveOn_Ioi.continuousOn_interior

/-- Continuity of `cfc h (Z + (k + 1)⁻¹ • 1) → cfc h Z` for `h` continuous on `[0, ∞)` and
positive semidefinite `Z`. -/
theorem tendsto_cfc_add_inv_nat {n : Type*} [Fintype n] [DecidableEq n]
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Ici (0 : ℝ)))
    {Z : Matrix n n ℂ} (hZ : Z.PosSemidef) :
    Tendsto (fun k : ℕ ↦ cfc h (Z + ((1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ))))
      atTop (𝓝 (cfc h Z)) := by
  let ev := hZ.isHermitian.eigenvalues
  let U : Matrix n n ℂ := hZ.isHermitian.eigenvectorUnitary.val
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hZ.isHermitian.eigenvectorUnitary.prop
  have hform (k : ℕ) : cfc h (Z + ((1 / ((k : ℝ) + 1)) • (1 : Matrix n n ℂ))) =
      U * diagonal (fun i ↦ (h (ev i + 1 / ((k : ℝ) + 1)) : ℂ)) * star U := by
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hZeq : Z + ε • 1 = U * diagonal (fun i ↦ ((ev i + ε : ℝ) : ℂ)) * star U := by
      have hs := hZ.isHermitian.spectral_form
      have h1 : ε • (1 : Matrix n n ℂ) = U * diagonal (fun _ ↦ (ε : ℂ)) * star U := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← Matrix.smul_one_eq_diagonal (ε : ℂ),
          Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
        rfl
      rw [hs, h1, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
      congr 2; ext i; push_cast; rfl
    rw [hZeq, cfc_conj_unitary (isHermitian_diagonal_ofReal _) h hZ.isHermitian.eigenvectorUnitary,
      cfc_diagonal _ h ((Set.finite_range _).continuousOn h)]
  have hZcfc : cfc h Z = U * diagonal (fun i ↦ (h (ev i) : ℂ)) * star U := by
    rw [hZ.isHermitian.cfc_eq, hZ.isHermitian.cfc_form]
  rw [hZcfc]
  simp_rw [hform]
  let diagLM : (n → ℂ) →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := diagonal
      map_add' := fun u v ↦ (diagonal_add u v).symm
      map_smul' := fun c u ↦ by ext i j; by_cases hij : i = j <;> simp [hij] }
  have hdiag_t :
      Tendsto (fun k : ℕ ↦ diagonal (fun i ↦ (h (ev i + 1 / ((k : ℝ) + 1)) : ℂ)))
        atTop (𝓝 (diagonal (fun i ↦ (h (ev i) : ℂ)))) := by
    refine (diagLM.continuous_of_finiteDimensional.tendsto _).comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    have hev_nn : 0 ≤ ev i := hZ.eigenvalues_nonneg i
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have harg :
        Tendsto (fun k : ℕ ↦ ev i + 1 / ((k : ℝ) + 1)) atTop (𝓝[Set.Ici 0] (ev i)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [add_zero] using tendsto_const_nhds.add h0)
        (Filter.Eventually.of_forall fun k ↦
          show (0 : ℝ) ≤ ev i + 1 / ((k : ℝ) + 1) by positivity)
    exact (Complex.continuous_ofReal.tendsto _).comp ((hh (ev i) hev_nn).tendsto.comp harg)
  exact ((continuous_mul_const (star U)).comp (continuous_const_mul U)).tendsto _ |>.comp hdiag_t

private lemma cfc_decomp_posSemidef {k : Type*} [Fintype k] [DecidableEq k]
    {f : ℝ → ℝ} (c0 : ℝ) {M : Matrix k k ℂ} (hM : M.PosSemidef) :
    cfc f M = cfc (fun x ↦ if 0 < x then f x - c0 else 0) M + f 0 • 1 +
      (c0 - f 0) • hM.isHermitian.supportProj := by
  have hsupp :
      hM.isHermitian.supportProj = cfc (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) M := by
    rw [hM.isHermitian.cfc_eq, hM.isHermitian.cfc_form]
    change hM.isHermitian.eigenvectorUnitary.val *
      diagonal (fun i ↦ if hM.isHermitian.eigenvalues i ≠ 0 then (1 : ℂ) else 0) *
      star hM.isHermitian.eigenvectorUnitary.val = _
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      have hnn := hM.eigenvalues_nonneg i
      by_cases hi : hM.isHermitian.eigenvalues i = 0
      · simp [hi]
      · have hpos : 0 < hM.isHermitian.eigenvalues i := lt_of_le_of_ne hnn (Ne.symm hi)
        simp [hi, hpos]
    · simp [diagonal_apply_ne _ hij]
  rw [hsupp, ← Algebra.algebraMap_eq_smul_one (f 0),
    ← cfc_const (r := f 0) (a := M) (ha := hM.isHermitian.isSelfAdjoint),
    ← cfc_smul (c0 - f 0) _ M (M.finite_real_spectrum.continuousOn _),
    ← cfc_add (f := fun x ↦ if 0 < x then f x - c0 else 0) (g := fun _ ↦ f 0) M
      (M.finite_real_spectrum.continuousOn _) (M.finite_real_spectrum.continuousOn _),
    ← cfc_add (f := fun x ↦ (if 0 < x then f x - c0 else 0) + f 0)
      (g := fun x ↦ (c0 - f 0) • if 0 < x then 1 else 0) M
      (M.finite_real_spectrum.continuousOn _) (M.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x hx ↦ ?_
  rcases eq_or_lt_of_le (spectrum_nonneg_of_nonneg hM.nonneg hx) with rfl | hxpos
  · simp
  · simp [hxpos]

/-- Support-projection step of Wolf Theorem 5.13: a positive subunital map sends the support
projection of a positive semidefinite `A` below the support projection of `T A`. -/
private theorem map_supportProj_le_supportProj_map
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    T hA.isHermitian.supportProj ≤ (hT A hA).isHermitian.supportProj := by
  set PA := hA.isHermitian.supportProj
  set PTA := (hT A hA).isHermitian.supportProj
  have hPA_psd : PA.PosSemidef := by
    have hEq : PA = PAᴴ * PA := by
      rw [hA.isHermitian.supportProj_isHermitian.eq, hA.isHermitian.supportProj_idem]
    rw [hEq]
    exact posSemidef_conjTranspose_mul_self PA
  have hPA_le_one : PA ≤ 1 := by
    rw [Matrix.le_iff]
    have hQ := hA.isHermitian.one_sub_supportProj_isHermitian
    have hQQ := hA.isHermitian.one_sub_supportProj_idem
    have hEq : 1 - PA = (1 - PA)ᴴ * (1 - PA) := by rw [hQ.eq, hQQ]
    rw [hEq]
    exact posSemidef_conjTranspose_mul_self _
  have hTPA_le_one : T PA ≤ 1 :=
    (Matrix.le_iff.mpr (by rw [← map_sub]; exact hT _ (Matrix.le_iff.mp hPA_le_one))).trans hSub
  have hTPA_psd : (T PA).PosSemidef := hT _ hPA_psd
  have hker : ∀ v, (T A) *ᵥ v = 0 → (T PA) *ᵥ v = 0 := by
    intro v hv
    have hPA_le_cA : ∃ c : ℝ, 0 < c ∧ PA ≤ c • A := by
      let s := Finset.univ.filter fun i : m ↦ hA.isHermitian.eigenvalues i ≠ 0
      by_cases hs : s.Nonempty
      · let μmin := s.inf' hs fun i ↦ hA.isHermitian.eigenvalues i
        have hμpos : 0 < μmin := by
          rw [Finset.lt_inf'_iff]
          intro i hi
          exact lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm (Finset.mem_filter.mp hi).2)
        refine ⟨μmin⁻¹, inv_pos.mpr hμpos, ?_⟩
        rw [Matrix.le_iff]
        have hEq : μmin⁻¹ • A - PA = hA.isHermitian.eigenvectorUnitary.val *
            diagonal (fun i ↦ ((μmin⁻¹ * hA.isHermitian.eigenvalues i -
              if hA.isHermitian.eigenvalues i ≠ 0 then 1 else 0 : ℝ) : ℂ)) *
            star hA.isHermitian.eigenvectorUnitary.val := by
          have hA_part : μmin⁻¹ • A = hA.isHermitian.eigenvectorUnitary.val *
              (μmin⁻¹ • diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ))) *
              star hA.isHermitian.eigenvectorUnitary.val := by
            conv_lhs => rw [hA.isHermitian.spectral_form]
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
          have hPA_part : PA = hA.isHermitian.eigenvectorUnitary.val *
              diagonal (fun i ↦ if hA.isHermitian.eigenvalues i ≠ 0 then (1 : ℂ) else 0) *
              star hA.isHermitian.eigenvectorUnitary.val := rfl
          rw [hA_part, hPA_part, ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [hi, Complex.real_smul]
          · simp [diagonal_apply_ne _ hij]
        rw [hEq, Matrix.star_eq_conjTranspose]
        have hd_psd : (diagonal (fun i ↦ ((μmin⁻¹ * hA.isHermitian.eigenvalues i -
            if hA.isHermitian.eigenvalues i ≠ 0 then 1 else 0 : ℝ) : ℂ))).PosSemidef := by
          refine PosSemidef.diagonal fun i ↦ Complex.le_def.mpr ⟨?_, rfl⟩
          by_cases hi : hA.isHermitian.eigenvalues i = 0
          · simp [hi]
          · have hge : μmin ≤ hA.isHermitian.eigenvalues i :=
              Finset.inf'_le (f := fun j ↦ hA.isHermitian.eigenvalues j)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
            have hnn : 0 ≤ μmin⁻¹ * hA.isHermitian.eigenvalues i - 1 := by
              rw [sub_nonneg, inv_mul_eq_div, one_le_div hμpos]
              exact hge
            simpa [hi] using hnn
        simpa [conjTranspose_conjTranspose] using
          hd_psd.conjTranspose_mul_mul_same hA.isHermitian.eigenvectorUnitary.valᴴ
      · refine ⟨1, zero_lt_one, ?_⟩
        have hPA0 : PA = 0 := by
          have hall : ∀ i, hA.isHermitian.eigenvalues i = 0 := by
            intro i; by_contra hi
            exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          change hA.isHermitian.eigenvectorUnitary.val *
            diagonal (fun i ↦ if hA.isHermitian.eigenvalues i ≠ 0 then (1 : ℂ) else 0) *
            star hA.isHermitian.eigenvectorUnitary.val = 0
          simp [hall]
        rw [hPA0, one_smul]
        exact hA.nonneg
    obtain ⟨c, _, hPAcA⟩ := hPA_le_cA
    have hTPA_le : T PA ≤ c • T A := by
      rw [Matrix.le_iff, ← T.map_smul_of_tower, ← map_sub]
      exact hT _ (Matrix.le_iff.mp hPAcA)
    have hq : star v ⬝ᵥ (T PA *ᵥ v) = 0 := by
      have hle := (Matrix.le_iff.mp hTPA_le).dotProduct_mulVec_nonneg v
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, hv, smul_zero, dotProduct_zero,
        zero_sub, Complex.le_def] at hle
      have hge := hTPA_psd.dotProduct_mulVec_nonneg v
      rw [Complex.le_def] at hge
      have hre : (star v ⬝ᵥ T PA *ᵥ v).re = 0 := by
        have h1 := hle.1; have h2 := hge.1
        simp only [Complex.zero_re, Complex.neg_re] at h1 h2
        linarith
      have him : (star v ⬝ᵥ T PA *ᵥ v).im = 0 := by
        have h2 := hge.2
        simp only [Complex.zero_im] at h2
        exact h2.symm
      exact Complex.ext hre him
    exact hTPA_psd.dotProduct_mulVec_zero_iff.mp hq
  have hmul_PTA : T PA * PTA = T PA :=
    (hT A hA).isHermitian.mul_supportProj_eq_self_of_mulVec_kernel_le hker
  have hPTA_mul : PTA * T PA = T PA := by
    have := congrArg Matrix.conjTranspose hmul_PTA
    rwa [conjTranspose_mul, hTPA_psd.isHermitian.eq,
      (hT A hA).isHermitian.supportProj_isHermitian.eq] at this
  have hTPA_PTA : PTA * T PA * PTA = T PA := by rw [hPTA_mul, hmul_PTA]
  rw [← hTPA_PTA, Matrix.le_iff]
  have hconj := (Matrix.le_iff.mp hTPA_le_one).conjTranspose_mul_mul_same PTA
  rwa [(hT A hA).isHermitian.supportProj_isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, (hT A hA).isHermitian.supportProj_idem] at hconj

/-- **Wolf Theorem 5.13 (corrected domain `[0, ∞)`, Equation (5.34)).**
For any operator-monotone function `f` on `[0, ∞)` with `f 0 ≥ 0` (without any extra continuity
assumption), any positive subunital map `T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ`, and any
positive semidefinite `A`, `T (cfc f A) ≤ cfc f (T A)`. -/
theorem IsOperatorMonotoneOn.jensen_subunital {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f) (hf0 : 0 ≤ f 0)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    T (cfc f A) ≤ cfc f (T A) := by
  have hmono_scalar := scalar_monotoneOn_of_isOperatorMonotoneOn hf
  let c0 : ℝ := sInf (f '' Set.Ioi (0 : ℝ))
  have hbdd : BddBelow (f '' Set.Ioi (0 : ℝ)) :=
    ⟨f 0, by
      rintro _ ⟨v, hv, rfl⟩
      have hv' : 0 < v := hv
      exact hmono_scalar (show (0 : ℝ) ≤ 0 from le_rfl) hv'.le hv'.le⟩
  have hf0_le_c0 : f 0 ≤ c0 :=
    le_csInf ⟨f 1, ⟨1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩⟩ (by
      rintro _ ⟨v, hv, rfl⟩
      have hv' : 0 < v := hv
      exact hmono_scalar (show (0 : ℝ) ≤ 0 from le_rfl) hv'.le hv'.le)
  let h : ℝ → ℝ := fun x ↦ if 0 < x then f x - c0 else 0
  have hh_cont : ContinuousOn h (Set.Ici (0 : ℝ)) := by
    intro x hx
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
    · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hex : ∃ y ∈ f '' Set.Ioi (0 : ℝ), y < c0 + ε :=
        exists_lt_of_csInf_lt ⟨f 1, ⟨1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩⟩ (by linarith)
      rcases hex with ⟨_, ⟨δ, hδpos, rfl⟩, hfδ⟩
      refine ⟨δ, hδpos, fun y hy hydist ↦ ?_⟩
      simp only [h, lt_self_iff_false, ↓reduceIte, Real.dist_eq, sub_zero]
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ y from hy) with rfl | hypos
      · simpa using hε
      · simp only [hypos, ↓reduceIte]
        have hδ' : 0 < δ := hδpos
        have hy_lt_δ : y < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hypos] at hydist
          exact hydist
        have h1 : c0 ≤ f y := csInf_le hbdd ⟨y, hypos, rfl⟩
        have h2 : f y ≤ f δ := hmono_scalar hypos.le hδ'.le hy_lt_δ.le
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith
    · have hcont_at : ContinuousAt (fun t ↦ f t - c0) x :=
        (hf.continuousOn_Ioi.continuousAt (Ioi_mem_nhds hxpos)).sub continuousAt_const
      have hev : h =ᶠ[𝓝 x] (fun t ↦ f t - c0) := by
        filter_upwards [Ioi_mem_nhds hxpos] with t ht
        have ht' : 0 < t := ht
        simp [h, ht']
      exact (hcont_at.congr hev.symm).continuousWithinAt
  have hh_mono : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h := by
    intro d M N hM hN hspM hspN hMN
    have hMpsd : M.PosSemidef := (spectrum_subset_Ici_zero_iff_posSemidef hM).mp hspM
    have hNpsd : N.PosSemidef := (spectrum_subset_Ici_zero_iff_posSemidef hN).mp hspN
    have hstep (k : ℕ) :
        cfc h (M + ((1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℂ))) ≤
          cfc h (N + ((1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℂ))) := by
      set ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hMe : (M + ε • 1).PosDef := by
        rw [add_comm]; exact (PosDef.one.smul hε).add_posSemidef hMpsd
      have hNe : (N + ε • 1).PosDef := by
        rw [add_comm]; exact (PosDef.one.smul hε).add_posSemidef hNpsd
      have hshift (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : Z.PosDef) :
          cfc h Z = cfc f Z - c0 • 1 := by
        rw [← Algebra.algebraMap_eq_smul_one c0,
          ← cfc_const (r := c0) (a := Z) (ha := hZ.isHermitian.isSelfAdjoint),
          ← cfc_sub f (fun _ ↦ c0) Z (Z.finite_real_spectrum.continuousOn _)
            (Z.finite_real_spectrum.continuousOn _)]
        refine cfc_congr fun x hx ↦ ?_
        have hxpos : 0 < x := by
          obtain ⟨i, rfl⟩ := hZ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
          exact hZ.eigenvalues_pos i
        simp [h, hxpos]
      rw [hshift _ hMe, hshift _ hNe]
      exact sub_le_sub_right (hf d _ _ hMe.isHermitian hNe.isHermitian
        ((spectrum_subset_Ici_zero_iff_posSemidef hMe.isHermitian).mpr hMe.posSemidef)
        ((spectrum_subset_Ici_zero_iff_posSemidef hNe.isHermitian).mpr hNe.posSemidef)
        (add_le_add_left hMN _)) _
    exact le_of_tendsto_of_tendsto (tendsto_cfc_add_inv_nat hh_cont hMpsd)
      (tendsto_cfc_add_inv_nat hh_cont hNpsd) (Filter.Eventually.of_forall hstep)
  have hh_jensen : T (cfc h A) ≤ cfc h (T A) := by
    obtain ⟨W, d, hW, hd, hTA, hTcfc⟩ :=
      exists_subunital_spectral_dilation hT hSub hA.isHermitian
    let k := (m × n) ⊕ n
    let D : Matrix k k ℂ := diagonal (fun x ↦ (d x : ℂ))
    have hDpsd : D.PosSemidef := PosSemidef.diagonal fun x ↦ Complex.le_def.mpr ⟨by
      rcases hd x with hx | hx
      · exact spectrum_nonneg_of_nonneg hA.nonneg hx
      · simp [hx], rfl⟩
    let X : Matrix (k ⊕ n) (k ⊕ n) ℂ := fromBlocks 0 W 0 0
    have hXhX : Xᴴ * X = fromBlocks 0 0 0 (1 : Matrix n n ℂ) := by
      simp only [X, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, hW]
    have hXle : Xᴴ * X ≤ 1 := by
      rw [Matrix.le_iff, hXhX]
      have hEq :
          (1 : Matrix (k ⊕ n) (k ⊕ n) ℂ) - fromBlocks 0 0 0 1 = fromBlocks 1 0 0 0 := by
        ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
      rw [hEq]
      exact posSemidef_fromBlocks_diag PosSemidef.one PosSemidef.zero
    let D0 : Matrix (k ⊕ n) (k ⊕ n) ℂ := fromBlocks D 0 0 0
    have hD0psd : D0.PosSemidef := posSemidef_fromBlocks_diag hDpsd PosSemidef.zero
    have hstep_eps (j : ℕ) :
        T (cfc h A) ≤ cfc h (T A + ((1 / ((j : ℝ) + 1)) • (1 : Matrix n n ℂ))) := by
      set ε : ℝ := 1 / ((j : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have h1 := hh_mono.jensen_contraction_add_eps hXle hD0psd hε
      have hh0 : h 0 = 0 := by simp [h]
      have hcfc0 : cfc h (0 : Matrix n n ℂ) = 0 := by
        rw [show (0 : Matrix n n ℂ) = diagonal (fun _ ↦ ((0 : ℝ) : ℂ)) from
            diagonal_zero.symm,
          cfc_diagonal _ h ((Set.finite_range _).continuousOn h), hh0]
      rw [hh0, zero_smul, add_zero, cfc_fromBlocks_diag hDpsd.isHermitian isHermitian_zero h,
        hcfc0] at h1
      have hXDX : Xᴴ * D0 * X = fromBlocks 0 0 0 (T A) := by
        simp only [X, D0, D, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
          Matrix.zero_mul, Matrix.mul_zero, add_zero]
        rw [hTA]
      have hXcfcX : Xᴴ * fromBlocks (cfc h D) 0 0 0 * X = fromBlocks 0 0 0 (T (cfc h A)) := by
        have hTcfc' := hTcfc h
        rw [hh0, zero_smul, add_zero] at hTcfc'
        simp only [X, D, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
          Matrix.zero_mul, Matrix.mul_zero, add_zero]
        rw [hTcfc']
      have hadd : Xᴴ * D0 * X + ε • 1 = fromBlocks (ε • 1) 0 0 (T A + ε • 1) := by
        rw [hXDX]
        ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
      rw [hXcfcX, hadd, cfc_fromBlocks_diag (PosSemidef.one.smul hε.le).isHermitian
        ((hT A hA).add (PosSemidef.one.smul hε.le)).isHermitian h, Matrix.le_iff] at h1
      rw [Matrix.le_iff]
      exact h1.submatrix Sum.inr
    exact ge_of_tendsto (tendsto_cfc_add_inv_nat hh_cont (hT A hA))
      (Filter.Eventually.of_forall hstep_eps)
  have hsupp_le : T hA.isHermitian.supportProj ≤ (hT A hA).isHermitian.supportProj :=
    map_supportProj_le_supportProj_map hT hSub hA
  rw [cfc_decomp_posSemidef c0 hA, cfc_decomp_posSemidef c0 (hT A hA), map_add, map_add,
    T.map_smul_of_tower, T.map_smul_of_tower]
  exact add_le_add
    (add_le_add hh_jensen (smul_le_smul_of_nonneg_left hSub hf0))
    (smul_le_smul_of_nonneg_left hsupp_le (sub_nonneg.mpr hf0_le_c0))

/-- Dual of Wolf Theorem 5.13 for operator anti-monotone `f` on `[0, ∞)` with `f 0 ≤ 0`:
`cfc f (T A) ≤ T (cfc f A)` for every positive subunital `T` and `A ≥ 0`. -/
theorem IsOperatorAntitoneOn.jensen_subunital {f : ℝ → ℝ}
    (hf : IsOperatorAntitoneOn (Set.Ici (0 : ℝ)) f) (hf0 : f 0 ≤ 0)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    cfc f (T A) ≤ T (cfc f A) := by
  have h := ((isOperatorAntitoneOn_iff_neg _ _).mp hf).jensen_subunital
    (neg_nonneg.mpr hf0) hT hSub hA
  rw [cfc_neg, cfc_neg, map_neg] at h
  exact le_of_neg_le_neg h

/-- Symmetric counterpart of Wolf Theorem 5.13 on the negative half-line `(-∞, 0]`:
if `f` is operator monotone on `(-∞, 0]` with `f 0 ≤ 0`, then `cfc f (T A) ≤ T (cfc f A)`
for every positive subunital `T` and negative semidefinite `A` (`(-A).PosSemidef`). -/
theorem IsOperatorMonotoneOn.jensen_subunital_Iic {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Iic (0 : ℝ)) f) (hf0 : f 0 ≤ 0)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsPositiveMap T) (hSub : T 1 ≤ 1)
    {A : Matrix m m ℂ} (hA : (-A).PosSemidef) :
    cfc f (T A) ≤ T (cfc f A) := by
  let g : ℝ → ℝ := fun x ↦ -f (-x)
  have hg : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) g := by
    intro d X Y hX hY hspX hspY hXY
    have hspX' : spectrum ℝ (-X) ⊆ Set.Iic 0 :=
      (spectrum_subset_Iic_zero_iff_neg_posSemidef hX.neg).mpr (by
        simpa [neg_neg] using (spectrum_subset_Ici_zero_iff_posSemidef hX).mp hspX)
    have hspY' : spectrum ℝ (-Y) ⊆ Set.Iic 0 :=
      (spectrum_subset_Iic_zero_iff_neg_posSemidef hY.neg).mpr (by
        simpa [neg_neg] using (spectrum_subset_Ici_zero_iff_posSemidef hY).mp hspY)
    have hstep := hf d (-Y) (-X) hY.neg hX.neg hspY' hspX' (neg_le_neg hXY)
    have hcfc_eq (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : Z.IsHermitian) : cfc g Z = -cfc f (-Z) := by
      rw [← cfc_comp_neg_eq hZ f]
      exact cfc_neg (fun x ↦ f (-x)) Z
    rw [hcfc_eq X hX, hcfc_eq Y hY]
    exact neg_le_neg hstep
  have hg0 : 0 ≤ g 0 := by simp [g, hf0]
  have h := hg.jensen_subunital hg0 hT hSub hA
  have hcfc_A : cfc g (-A) = -cfc f A := by
    have h1 := cfc_comp_neg_eq hA.isHermitian f
    rw [neg_neg] at h1
    rw [← h1]
    exact cfc_neg (fun x ↦ f (-x)) (-A)
  have hcfc_TA : cfc g (T (-A)) = -cfc f (T A) := by
    have hTAneg : (-T A).IsHermitian := by simpa [map_neg] using (hT _ hA).isHermitian
    rw [map_neg]
    have h1 := cfc_comp_neg_eq hTAneg f
    rw [neg_neg] at h1
    rw [← h1]
    exact cfc_neg (fun x ↦ f (-x)) (-T A)
  rw [hcfc_A, hcfc_TA, map_neg] at h
  exact le_of_neg_le_neg h

/-! ### Wolf Corollary 5.3(1) (finite-family monotone Jensen) -/

/-- **Wolf Corollary 5.3(1) (corrected domain `[0, ∞)`, Equation (5.37)).**
For operator-monotone `f` on `[0, ∞)` with `f 0 ≥ 0`, positive `T_i` with `∑ i, T i 1 ≤ 1`,
and `A_i ≥ 0`, `∑ i, T i (cfc f (A i)) ≤ cfc f (∑ i, T i (A i))`. -/
theorem IsOperatorMonotoneOn.jensen_sum_subunital {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) f) (hf0 : 0 ≤ f 0)
    {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : ∀ i, IsPositiveMap (T i)) (hSub : ∑ i, T i 1 ≤ 1)
    {A : ι → Matrix m m ℂ} (hA : ∀ i, (A i).PosSemidef) :
    ∑ i, T i (cfc f (A i)) ≤ cfc f (∑ i, T i (A i)) := by
  classical
  have h := hf.jensen_subunital hf0 (sumBlockMap_isPositive hT)
    (by rwa [sumBlockMap_one]) ((posSemidef_blockDiagonal_iff A).mpr hA)
  rwa [cfc_blockDiagonal (fun i ↦ (hA i).isHermitian) f,
    sumBlockMap_blockDiagonal, sumBlockMap_blockDiagonal] at h

/-- Dual of Wolf Corollary 5.3(1) for operator anti-monotone `f` on `[0, ∞)` with `f 0 ≤ 0`:
`cfc f (∑ i, T i (A i)) ≤ ∑ i, T i (cfc f (A i))`. -/
theorem IsOperatorAntitoneOn.jensen_sum_subunital {f : ℝ → ℝ}
    (hf : IsOperatorAntitoneOn (Set.Ici (0 : ℝ)) f) (hf0 : f 0 ≤ 0)
    {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : ∀ i, IsPositiveMap (T i)) (hSub : ∑ i, T i 1 ≤ 1)
    {A : ι → Matrix m m ℂ} (hA : ∀ i, (A i).PosSemidef) :
    cfc f (∑ i, T i (A i)) ≤ ∑ i, T i (cfc f (A i)) := by
  classical
  have h := hf.jensen_subunital hf0 (sumBlockMap_isPositive hT)
    (by rwa [sumBlockMap_one]) ((posSemidef_blockDiagonal_iff A).mpr hA)
  rwa [cfc_blockDiagonal (fun i ↦ (hA i).isHermitian) f,
    sumBlockMap_blockDiagonal, sumBlockMap_blockDiagonal] at h

/-- Companion of Wolf Corollary 5.3(1) on `(-∞, 0]` for operator-monotone `f` with `f 0 ≤ 0`:
`cfc f (∑ i, T i (A i)) ≤ ∑ i, T i (cfc f (A i))` whenever `-A i ≥ 0` for all `i`. -/
theorem IsOperatorMonotoneOn.jensen_sum_subunital_Iic {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Iic (0 : ℝ)) f) (hf0 : f 0 ≤ 0)
    {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : ∀ i, IsPositiveMap (T i)) (hSub : ∑ i, T i 1 ≤ 1)
    {A : ι → Matrix m m ℂ} (hA : ∀ i, (-A i).PosSemidef) :
    cfc f (∑ i, T i (A i)) ≤ ∑ i, T i (cfc f (A i)) := by
  classical
  have hneg : (-Matrix.blockDiagonal A).PosSemidef := by
    rw [← Matrix.blockDiagonal_neg]
    exact (posSemidef_blockDiagonal_iff (fun i ↦ -A i)).mpr hA
  have h := hf.jensen_subunital_Iic hf0 (sumBlockMap_isPositive hT)
    (by rwa [sumBlockMap_one]) hneg
  rwa [cfc_blockDiagonal (fun i ↦ by simpa using (hA i).isHermitian.neg) f,
    sumBlockMap_blockDiagonal, sumBlockMap_blockDiagonal] at h

end Matrix
