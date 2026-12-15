/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.LorentzNormalForm.Basic
import QICLean.Channel.LorentzNormalForm.Infimum
import QICLean.Analysis.Support.MarginalSupport

/-!
# Lorentz normal form: the generic normal form for CP maps

This module proves the two generic normal-form propositions of Wolf Chapter 2
(`Notes/WolfNoteTexSource/ch02_representations.tex`, lines 894–929).  First, a
positive-definite operator on `ℂ^{d₂} ⊗ ℂ^{d₁}` has a trace-minimizing
representative under determinant-one local filtering whose two partial traces
are scalar.  The Choi--Jamiolkowski correspondence then gives the corresponding
normal form for a completely positive map with full Kraus rank.  The square and
rectangular CP-map forms are both given; the square form is the equal-dimension
specialization.

## Main results

* `Wolf.exists_normal_form_generic_tau` — the positive-definite operator normal
  form, Wolf Proposition 2.8
* `Wolf.exists_normal_form_generic` — the generic normal form for
  `T : M_D(ℂ) → M_D(ℂ)`
* `Wolf.exists_normal_form_generic_rect` — the generic normal form for
  `T : M_{d₁}(ℂ) → M_{d₂}(ℂ)` with independent dimensions

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 2.4,
  Propositions 2.8--2.9][Wolf2012QChannels]
-/

open scoped Matrix BigOperators ComplexOrder Kronecker
open Matrix Finset
open ChoiRectangular (choiMatrix choiMatrix_apply)

namespace Wolf

/-! ### Positive-definite operator normal form (Wolf Proposition 2.8) -/

section PositiveDefiniteOperatorNormalForm

variable {d₁ d₂ : ℕ}

-- Source: Notes/WolfNoteTexSource/ch02_representations.tex lines 894–919 (Wolf Proposition 2.8).
/-- **Wolf Proposition 2.8: normal form for a generic positive-definite operator.**

Let `τ` be a positive-definite operator on `ℂ^{d₂} ⊗ ℂ^{d₁}`.  There are
matrices `Sᵢ ∈ SL(dᵢ, ℂ)` attaining the infimum in Wolf Equation (2.36) such
that, for
`τ' = (S₂ ⊗ₖ S₁) * τ * (S₂ ⊗ₖ S₁)ᴴ`, both partial traces of `τ'` are
proportional to the identity.

The proof follows Wolf's order at source lines 901--919.  First choose a global
minimizer using `infimum_is_attained`.  Holding either local filtering fixed,
the other partial trace minimizes `tr(S M Sᴴ)` over `det S = 1`; the
trace--determinant AM--GM equality criterion `posDef_orbit_min_isScalar` then
forces that marginal to be scalar. -/
theorem exists_normal_form_generic_tau [NeZero d₁] [NeZero d₂]
    {τ : Matrix (Fin d₂ × Fin d₁) (Fin d₂ × Fin d₁) ℂ}
    (hτ : τ.PosDef) :
    ∃ (S₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (S₂ : Matrix (Fin d₂) (Fin d₂) ℂ),
      S₁.det = 1 ∧ S₂.det = 1 ∧
      (∀ (T₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
          (T₂ : Matrix (Fin d₂) (Fin d₂) ℂ),
        T₁.det = 1 → T₂.det = 1 →
        (Matrix.trace ((T₂ ⊗ₖ T₁) * τ * (T₂ ⊗ₖ T₁)ᴴ)).re ≥
          (Matrix.trace ((S₂ ⊗ₖ S₁) * τ * (S₂ ⊗ₖ S₁)ᴴ)).re) ∧
      (∃ κ₁ : ℂ,
        Matrix.partialTraceLeft ((S₂ ⊗ₖ S₁) * τ * (S₂ ⊗ₖ S₁)ᴴ) = κ₁ • 1) ∧
      (∃ κ₂ : ℂ,
        Matrix.partialTraceRight ((S₂ ⊗ₖ S₁) * τ * (S₂ ⊗ₖ S₁)ᴴ) = κ₂ • 1) := by
  classical
  obtain ⟨S₁, S₂, hS₁det, hS₂det, hmin⟩ := infimum_is_attained hτ
  have hU2 : IsUnit (S₂ ⊗ₖ (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) := by
    simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker, hS₂det]
  have hU1 : IsUnit ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₖ S₁) := by
    simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker, hS₁det]
  set ρ₂ := (S₂ ⊗ₖ (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) * τ *
    (S₂ ⊗ₖ (1 : Matrix (Fin d₁) (Fin d₁) ℂ))ᴴ with hρ₂
  set ρ₁ := ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₖ S₁) * τ *
    ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₖ S₁)ᴴ with hρ₁
  have hρ₂pd : ρ₂.PosDef :=
    hτ.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hU2)
  have hρ₁pd : ρ₁.PosDef :=
    hτ.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hU1)
  have hX : ∀ X : Matrix (Fin d₁) (Fin d₁) ℂ,
      Matrix.partialTraceLeft ((S₂ ⊗ₖ X) * τ * (S₂ ⊗ₖ X)ᴴ)
        = X * Matrix.partialTraceLeft ρ₂ * Xᴴ := by
    intro X
    have hfactor : (S₂ ⊗ₖ X) =
        ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₖ X) *
          (S₂ ⊗ₖ (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hsplit : (S₂ ⊗ₖ X) * τ * (S₂ ⊗ₖ X)ᴴ
        = ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₖ X) * ρ₂ *
            ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₖ X)ᴴ := by
      rw [hρ₂, hfactor, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hsplit, traceLeft_one_kron_conj]
  have hY : ∀ X : Matrix (Fin d₂) (Fin d₂) ℂ,
      Matrix.partialTraceRight ((X ⊗ₖ S₁) * τ * (X ⊗ₖ S₁)ᴴ)
        = X * Matrix.partialTraceRight ρ₁ * Xᴴ := by
    intro X
    have hfactor : (X ⊗ₖ S₁) =
        (X ⊗ₖ (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) *
          ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₖ S₁) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hsplit : (X ⊗ₖ S₁) * τ * (X ⊗ₖ S₁)ᴴ
        = (X ⊗ₖ (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) * ρ₁ *
            (X ⊗ₖ (1 : Matrix (Fin d₁) (Fin d₁) ℂ))ᴴ := by
      rw [hρ₁, hfactor, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hsplit, traceRight_kron_one_conj]
  have hM₁pd : (Matrix.partialTraceLeft ρ₂).PosDef := hρ₂pd.partialTraceLeft
  have hM₂pd : (Matrix.partialTraceRight ρ₁).PosDef := hρ₁pd.partialTraceRight
  have hN₂ : ∃ κ₂ : ℂ,
      Matrix.partialTraceRight ((S₂ ⊗ₖ S₁) * τ * (S₂ ⊗ₖ S₁)ᴴ) = κ₂ • 1 := by
    exact posDef_orbit_min_isScalar hM₂pd
      (by
        simpa only [hY S₂] using hM₂pd.posSemidef.mul_mul_conjTranspose_same S₂)
      (by
        simp [hY S₂, Matrix.det_mul, hS₂det])
      (by
        intro S hS
        simpa only [Matrix.trace_partialTraceRight, ← hY S] using
          hmin S₁ S hS₁det hS)
  have hN₁ : ∃ κ₁ : ℂ,
      Matrix.partialTraceLeft ((S₂ ⊗ₖ S₁) * τ * (S₂ ⊗ₖ S₁)ᴴ) = κ₁ • 1 := by
    exact posDef_orbit_min_isScalar hM₁pd
      (by
        simpa only [hX S₁] using hM₁pd.posSemidef.mul_mul_conjTranspose_same S₁)
      (by
        simp [hX S₁, Matrix.det_mul, hS₁det])
      (by
        intro S hS
        simpa only [Matrix.trace_partialTraceLeft, ← hX S] using
          hmin S S₂ hS hS₂det)
  exact ⟨S₁, S₂, hS₁det, hS₂det, hmin, hN₁, hN₂⟩

end PositiveDefiniteOperatorNormalForm

/-! ### Generic normal form (Wolf Proposition 2.9) -/

section GenericNormalForm

variable {D : ℕ}

-- Source: Notes/WolfNoteTexSource/ch02_representations.tex lines 923–929 (Wolf Proposition 2.9).
/-- **Wolf Proposition 2.9: generic normal form for CP maps with full Kraus rank.**

Let `T : M_D(ℂ) → M_D(ℂ)` be a completely positive map with full Kraus rank
(equivalently, its Choi matrix is positive-definite).  Then there exist
SL(D, ℂ)-filterings Φ₁, Φ₂ such that `Φ₂ ∘ T ∘ Φ₁` is doubly-stochastic.

This is the CP-map version (Wolf Proposition 2.9), the corollary of the τ-level
statement Wolf Proposition 2.8.  The Lorentz normal form for qubit channels
(Wolf Proposition 2.11) is the D = 2 specialisation with the complete
classification of the possible doubly-stochastic normal forms.

**Scope restriction (square case):** this is the equal-dimension case
`T : Mₚ(ℂ) → Mₚ(ℂ)` (here `D × D → D × D`) of Wolf Proposition 2.9; the source
(Wolf, *Quantum Channels & Operations*, Section 2.4) states it for a general
`T : M_{d₁}(ℂ) → M_{d₂}(ℂ)` with separate filterings on each factor.  Documented
in `docs/paper-gaps/wolf_prop28_square_case.tex`. -/
theorem exists_normal_form_generic
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (_hCP : IsCPMap T)
    (_hFullRank : (choiMatrix T).PosDef) :
    ∃ (Φ₁ Φ₂ : SLFiltering D),
      DoublyStochasticRect (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) := by
  classical
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · subst hD0
    exact ⟨SLFiltering.id 0, SLFiltering.id 0,
      ⟨0, Subsingleton.elim _ _⟩, ⟨0, Subsingleton.elim _ _⟩⟩
  have : NeZero D := ⟨hDpos.ne'⟩
  obtain ⟨S₁, S₂, hS₁det, hS₂det, hmin⟩ :=
    infimum_is_attained (τ := choiMatrix T) _hFullRank
  let Φ₁ : SLFiltering D :=
    { S := S₁ᵀ
      det_eq_one := by rw [Matrix.det_transpose, hS₁det]
      map := unitaryConjLM S₁ᵀ
      map_eq := rfl
      cp := unitaryConjLM_isCPMap S₁ᵀ }
  let Φ₂ : SLFiltering D :=
    { S := S₂
      det_eq_one := hS₂det
      map := unitaryConjLM S₂
      map_eq := rfl
      cp := unitaryConjLM_isCPMap S₂ }
  -- The Choi matrix of the filtered channel is the minimised matrix.
  have hC : choiMatrix (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map)
      = (S₂ ⊗ₖ S₁) * choiMatrix T * (S₂ ⊗ₖ S₁)ᴴ := by
    change choiMatrix (unitaryConjLM S₂ ∘ₗ (T ∘ₗ unitaryConjLM S₁ᵀ)) = _
    rw [choiMatrix_unitaryConj_comp, choiMatrix_comp_unitaryConj, Matrix.transpose_transpose,
      show (S₂ ⊗ₖ S₁) = (S₂ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) *
          ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ S₁) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  -- Invertibility of the kronecker factors.
  have hU2 : IsUnit (S₂ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker, hS₂det, Matrix.det_one]; simp
  have hU1 : IsUnit ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ S₁) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker, hS₁det, Matrix.det_one]; simp
  -- The two reduced matrices and their key properties.
  set ρ₂ := (S₂ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) * choiMatrix T *
    (S₂ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ))ᴴ with hρ₂
  set ρ₁ := ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ S₁) * choiMatrix T *
    ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ S₁)ᴴ with hρ₁
  have hρ₂pd : ρ₂.PosDef :=
    _hFullRank.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hU2)
  have hρ₁pd : ρ₁.PosDef :=
    _hFullRank.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hU1)
  -- Conjugation/partial-trace reductions.
  have hX : ∀ X : Matrix (Fin D) (Fin D) ℂ,
      Matrix.partialTraceLeft ((S₂ ⊗ₖ X) * choiMatrix T * (S₂ ⊗ₖ X)ᴴ)
        = X * Matrix.partialTraceLeft ρ₂ * Xᴴ := by
    intro X
    have hsplit : (S₂ ⊗ₖ X) * choiMatrix T * (S₂ ⊗ₖ X)ᴴ
        = ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ X) * ρ₂ *
            ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ X)ᴴ := by
      rw [hρ₂, show (S₂ ⊗ₖ X) = ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ X) *
          (S₂ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
        Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hsplit, traceLeft_one_kron_conj]
  have hY : ∀ X : Matrix (Fin D) (Fin D) ℂ,
      Matrix.partialTraceRight ((X ⊗ₖ S₁) * choiMatrix T * (X ⊗ₖ S₁)ᴴ)
        = X * Matrix.partialTraceRight ρ₁ * Xᴴ := by
    intro X
    have hsplit : (X ⊗ₖ S₁) * choiMatrix T * (X ⊗ₖ S₁)ᴴ
        = (X ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) * ρ₁ *
            (X ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ))ᴴ := by
      rw [hρ₁, show (X ⊗ₖ S₁) = (X ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) *
          ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ S₁) by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
        Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hsplit, traceRight_kron_one_conj]
  have hM₁pd : (Matrix.partialTraceLeft ρ₂).PosDef := Matrix.PosDef.partialTraceLeft hρ₂pd
  have hM₂pd : (Matrix.partialTraceRight ρ₁).PosDef := Matrix.PosDef.partialTraceRight hρ₁pd
  refine ⟨Φ₁, Φ₂, ?_, ?_⟩
  · -- Clause 1: (Φ₂ ∘ T ∘ Φ₁)(1) ∝ 1.
    have hN₂ : ∃ κ : ℂ,
        Matrix.partialTraceRight (choiMatrix (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map)) = κ • 1 := by
      apply posDef_orbit_min_isScalar hM₂pd
      · rw [hC]; exact Matrix.PosSemidef.partialTraceRight
          (_hFullRank.posSemidef.mul_mul_conjTranspose_same _)
      · rw [hC, hY S₂, Matrix.det_mul, Matrix.det_mul, hS₂det, Matrix.det_conjTranspose,
          hS₂det]; simp
      · intro S hS
        have e1 : (Matrix.trace (Matrix.partialTraceRight (choiMatrix
            (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map)))).re
            = (Matrix.trace ((S₂ ⊗ₖ S₁) * choiMatrix T * (S₂ ⊗ₖ S₁)ᴴ)).re := by
          rw [hC, Matrix.trace_partialTraceRight]
        have e2 : (Matrix.trace (S * Matrix.partialTraceRight ρ₁ * Sᴴ)).re
            = (Matrix.trace ((S ⊗ₖ S₁) * choiMatrix T * (S ⊗ₖ S₁)ᴴ)).re := by
          rw [← hY S, Matrix.trace_partialTraceRight]
        rw [e1, e2]
        exact hmin S₁ S hS₁det hS
    obtain ⟨κ, hκ⟩ := hN₂
    rw [traceRight_choiMatrix] at hκ
    set cc : ℂ := ((1 : ℂ) / ((D : ℝ).sqrt : ℂ)) *
    star ((1 : ℂ) / ((D : ℝ).sqrt : ℂ)) with hcc
    have hcc_ne : cc ≠ 0 := by rw [hcc]; exact omega_coeff_ne_zero hDpos
    refine ⟨cc⁻¹ * κ, ?_⟩
    have h := congrArg (fun M => cc⁻¹ • M) hκ
    simp only [smul_smul, inv_mul_cancel₀ hcc_ne, one_smul] at h
    exact h
  · -- Clause 2: (Φ₂ ∘ T ∘ Φ₁)*(1) ∝ 1, via Choi partial trace tr_A(choi(Φ₂ ∘ T ∘ Φ₁)) ∝ 1.
    have hN₁ : ∃ κ : ℂ,
        Matrix.partialTraceLeft (choiMatrix (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map)) = κ • 1 := by
      apply posDef_orbit_min_isScalar hM₁pd
      · rw [hC, hX S₁]
        exact (hM₁pd.posSemidef.mul_mul_conjTranspose_same S₁)
      · rw [hC, hX S₁, Matrix.det_mul, Matrix.det_mul, hS₁det, Matrix.det_conjTranspose,
          hS₁det]; simp
      · intro S hS
        have e1 : (Matrix.trace (Matrix.partialTraceLeft (choiMatrix
            (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map)))).re
            = (Matrix.trace ((S₂ ⊗ₖ S₁) * choiMatrix T * (S₂ ⊗ₖ S₁)ᴴ)).re := by
          rw [hC, Matrix.trace_partialTraceLeft]
        have e2 : (Matrix.trace (S * Matrix.partialTraceLeft ρ₂ * Sᴴ)).re
            = (Matrix.trace ((S₂ ⊗ₖ S) * choiMatrix T * (S₂ ⊗ₖ S)ᴴ)).re := by
          rw [← hX S, Matrix.trace_partialTraceLeft]
        rw [e1, e2]
        exact hmin S S₂ hS hS₂det
    obtain ⟨κ, hκ⟩ := hN₁
    rw [ChoiRectangular.traceLeft_choiMatrix] at hκ
    have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
    refine ⟨(D : ℂ) * κ, ?_⟩
    have hT : (Matrix.traceAdjointMap (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1).transpose =
        ((D : ℂ) * κ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      have hmul := congrArg (fun M => (D : ℂ) • M) hκ
      simpa [smul_smul, mul_one_div_cancel hDne] using hmul
    calc Matrix.traceAdjointMap (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1
        = (((D : ℂ) * κ) • (1 : Matrix (Fin D) (Fin D) ℂ)).transpose := by
          rw [← Matrix.transpose_transpose
            (Matrix.traceAdjointMap (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1), hT]
      _ = ((D : ℂ) * κ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
          rw [Matrix.transpose_smul, Matrix.transpose_one]

end GenericNormalForm

/-! ### Generic normal form for rectangular CP maps (Wolf Proposition 2.9) -/

section RectangularNormalForm

variable {d₁ d₂ : ℕ}

-- Source: Notes/WolfNoteTexSource/ch02_representations.tex lines 923–929 (Wolf Proposition 2.9).
/-- **Wolf Proposition 2.9: generic normal form for rectangular CP maps.**

Let `T : M_{d₁}(ℂ) → M_{d₂}(ℂ)` be a completely positive map with full Kraus
rank (equivalently, its Choi matrix is positive-definite).  Then there exist
SL-filterings Φ₁ on `M_{d₁}(ℂ)` and Φ₂ on `M_{d₂}(ℂ)` — invertible CP maps of
Kraus rank one — such that `Φ₂ ∘ T ∘ Φ₁` is doubly-stochastic: both
`(Φ₂TΦ₁)(𝟙)` and `(Φ₂TΦ₁)*(𝟙)` are proportional to the identity matrix.

The proof applies `exists_normal_form_generic_tau`, Wolf's preceding operator
normal form, to the rectangular Choi matrix of `T`.  The Choi transformation
rule identifies its minimizing local filters with `Φ₂ ∘ T ∘ Φ₁`, and the two
scalar partial-trace identities are exactly the two clauses of
`DoublyStochasticRect`.  The square case `d₁ = d₂` is
`exists_normal_form_generic` above. -/
theorem exists_normal_form_generic_rect [NeZero d₁] [NeZero d₂]
    (T : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ)
    (_hCP : IsKrausCP T)
    (_hFullRank : (ChoiRectangular.choiMatrix T).PosDef) :
    ∃ (Φ₁ : SLFiltering d₁) (Φ₂ : SLFiltering d₂),
      DoublyStochasticRect (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) := by
  classical
  obtain ⟨S₁, S₂, hS₁det, hS₂det, _, hτN₁, hτN₂⟩ :=
    exists_normal_form_generic_tau _hFullRank
  let Φ₁ : SLFiltering d₁ :=
    { S := S₁ᵀ
      det_eq_one := by rw [Matrix.det_transpose, hS₁det]
      map := unitaryConjLM S₁ᵀ
      map_eq := rfl
      cp := unitaryConjLM_isCPMap S₁ᵀ }
  let Φ₂ : SLFiltering d₂ :=
    { S := S₂
      det_eq_one := hS₂det
      map := unitaryConjLM S₂
      map_eq := rfl
      cp := unitaryConjLM_isCPMap S₂ }
  -- The Choi matrix of the filtered map is the minimised operator.
  have hC : ChoiRectangular.choiMatrix (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map)
      = (S₂ ⊗ₖ S₁) * ChoiRectangular.choiMatrix T * (S₂ ⊗ₖ S₁)ᴴ := by
    change ChoiRectangular.choiMatrix (unitaryConjLM S₂ ∘ₗ (T ∘ₗ unitaryConjLM S₁ᵀ))
        = _
    rw [choiMatrixRect_unitaryConj_comp, choiMatrixRect_comp_unitaryConj,
      Matrix.transpose_transpose,
      show (S₂ ⊗ₖ S₁) = (S₂ ⊗ₖ (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) *
          ((1 : Matrix (Fin d₂) (Fin d₂) ℂ) ⊗ₖ S₁) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hd₁ : (d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d₁)
  refine ⟨Φ₁, Φ₂, ?_, ?_⟩
  · -- Clause 1: `(Φ₂ ∘ T ∘ Φ₁)(𝟙) ∝ 𝟙`, from the input-side minimisation.
    obtain ⟨κ, hκ⟩ := hτN₂
    rw [← hC, ChoiRectangular.traceRight_choiMatrix] at hκ
    refine ⟨(d₁ : ℂ) * κ, ?_⟩
    calc (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1
        = (1 : ℂ) • ((Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1) := by rw [one_smul]
      _ = ((d₁ : ℂ) * (1 / (d₁ : ℂ))) • ((Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1) := by
            rw [mul_one_div_cancel hd₁]
      _ = (d₁ : ℂ) • ((1 / (d₁ : ℂ)) • ((Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1)) :=
            (smul_smul _ _ _).symm
      _ = (d₁ : ℂ) • (κ • (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) := by rw [← hκ]
      _ = ((d₁ : ℂ) * κ) • (1 : Matrix (Fin d₂) (Fin d₂) ℂ) := smul_smul _ _ _
  · -- Clause 2: `(Φ₂ ∘ T ∘ Φ₁)*(𝟙) ∝ 𝟙`, from the output-side minimisation.
    obtain ⟨κ, hκ⟩ := hτN₁
    rw [← hC, ChoiRectangular.traceLeft_choiMatrix] at hκ
    refine ⟨(d₁ : ℂ) * κ, ?_⟩
    have hT : (Matrix.traceAdjointMap (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1).transpose =
        ((d₁ : ℂ) * κ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
      calc (Matrix.traceAdjointMap (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1).transpose
          = (1 : ℂ) •
              (Matrix.traceAdjointMap (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1).transpose := by
            rw [one_smul]
        _ = ((d₁ : ℂ) * (1 / (d₁ : ℂ))) •
              (Matrix.traceAdjointMap (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1).transpose := by
            rw [mul_one_div_cancel hd₁]
        _ = (d₁ : ℂ) • ((1 / (d₁ : ℂ)) •
              (Matrix.traceAdjointMap (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1).transpose) :=
              (smul_smul _ _ _).symm
        _ = (d₁ : ℂ) • (κ • (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) := by rw [← hκ]
        _ = ((d₁ : ℂ) * κ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := smul_smul _ _ _
    calc Matrix.traceAdjointMap (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1
        = (((d₁ : ℂ) * κ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ)).transpose := by
          rw [← Matrix.transpose_transpose
            (Matrix.traceAdjointMap (Φ₂.map ∘ₗ T ∘ₗ Φ₁.map) 1), hT]
      _ = ((d₁ : ℂ) * κ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
          rw [Matrix.transpose_smul, Matrix.transpose_one]

end RectangularNormalForm

end Wolf
