/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QICLean.Channel.POVM.Basic
import QICLean.Entropy.Relative.TensorAdditivity

/-!
# Hiai–Petz pinching inequality

This module formalizes Wolf, *Quantum Channels & Operations*, Theorem
"Hiai–Petz", Equations (8.46)–(8.49),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 597–626.

Given a Hermitian matrix `A`, the spectral pinching channel
`Matrix.spectralPinch hA` maps `X` to `∑ μ ∈ distinctEigenvalues hA, P_μ X P_μ`,
where `P_μ = cfc (fun x ↦ if x = μ then 1 else 0) A` is the orthogonal
projection onto the `μ`-eigenspace of `A`. For density matrices `ρ, σ` on a
`d`-dimensional space with `ker σ ⊆ ker ρ` and any `n : ℕ`, let `T_n` be the
spectral pinching channel of `σ^{⊗n}`. Then:

* `D(T_n(ρ^{⊗n}) ‖ σ^{⊗n}) ≤ n D(ρ ‖ σ)` by CPTP data processing and additivity,
* `n D(ρ ‖ σ) ≤ D(T_n(ρ^{⊗n}) ‖ σ^{⊗n}) + d log(n + 1)` by the projective
  pinching inequality `projectivePOVM_pinching`, operator monotonicity of the
  logarithm `CFC.log_le_log` (regularized for singular `ρ`), conditional
  expectation, and the distinct-eigenvalue bound `k ≤ (n + 1)^d`,
* `(1 / n) D(T_n(ρ^{⊗n}) ‖ σ^{⊗n}) → D(ρ ‖ σ)` as `n → ∞`
  (`Matrix.tendsto_hiai_petz`, Wolf Equation (8.49)).

## Scope and support conventions

**Scope restriction (finite support domain):** `quantumRelativeEntropy` uses
the totalized logarithm `log 0 = 0`, which equals the Umegaki relative entropy
`S(ρ | σ)` precisely when `ker σ ⊆ ker ρ` (otherwise `S(ρ | σ) = +∞`, where
Equation (8.46) reads `+∞ ≤ +∞ ≤ +∞`). All relative-entropy statements assume
`ker σ ⊆ ker ρ`, with no invertibility assumption on `ρ` or `σ`. See
`docs/paper-gaps/wolf_ch8_petz_reverse_and_stein_domain.tex`.

## Main definitions

* `Matrix.distinctEigenvalues` — finite set of distinct real eigenvalues of a
  Hermitian matrix.
* `Matrix.spectralProj` — orthogonal projection onto the `μ`-eigenspace of a
  Hermitian matrix.
* `Matrix.spectralPinch` — spectral pinching CPTP map `X ↦ ∑_μ P_μ X P_μ`.

## Main results

* `Matrix.spectralPinch_isKrausCPTP`, `Matrix.spectralPinch_self`,
  `Matrix.spectralPinch_commute_self`, `Matrix.spectralPinch_pinching_le`,
  `Matrix.card_distinctEigenvalues_piKronecker_le` — structural and
  combinatorial properties of `spectralPinch`.
* `Matrix.quantumRelativeEntropy_spectralPinch_le`,
  `Matrix.quantumRelativeEntropy_le_spectralPinch_add_log` — general one-shot
  lower and upper pinching bounds for relative entropy.
* `Matrix.hiai_petz` — Wolf Equation (8.46).
* `Matrix.tendsto_hiai_petz` — Wolf Equation (8.49).

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 8,
  Theorem "Hiai–Petz", Equations (8.46)–(8.49),
  `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 597–626.
-/

open scoped Matrix Kronecker ComplexOrder MatrixOrder Topology Matrix.Norms.L2Operator
open Filter Matrix

noncomputable section

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-! ### Spectral pinching channel -/

/-- The finite set of distinct real eigenvalues of a Hermitian matrix `A`. -/
def distinctEigenvalues {A : Matrix m m ℂ} (hA : A.IsHermitian) : Finset ℝ :=
  Finset.univ.image hA.eigenvalues

/-- The orthogonal projection onto the `μ`-eigenspace of a Hermitian matrix `A`. -/
def spectralProj (A : Matrix m m ℂ) (μ : ℝ) : Matrix m m ℂ :=
  cfc (fun x : ℝ ↦ if x = μ then (1 : ℝ) else 0) A

/-- The spectral pinching channel `T_A(X) = ∑_{μ ∈ spec(A)} P_μ X P_μ`
associated to a Hermitian matrix `A`.

Wolf, Theorem "Hiai–Petz", `Notes/WolfNoteTexSource/ch08_distance_measures.tex`,
lines 597–605. -/
def spectralPinch {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := ∑ μ ∈ distinctEigenvalues hA, spectralProj A μ * X * spectralProj A μ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]

private lemma cfc_eq_of_eigenvalues_local {A : Matrix m m ℂ} (hA : A.IsHermitian)
    {f g : ℝ → ℝ} (hfg : ∀ i : m, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    cfc f A = cfc g A := by
  rw [hA.cfc_eq, hA.cfc_eq, hA.cfc_form f, hA.cfc_form g]
  congr 2
  ext i j
  simp [diagonal_apply, hfg]

private lemma spectralProj_isHermitian {A : Matrix m m ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    (spectralProj A μ).IsHermitian := by
  unfold spectralProj
  rw [hA.cfc_eq, hA.cfc_form]
  let d : m → ℝ := fun i ↦ if hA.eigenvalues i = μ then 1 else 0
  have hd : (diagonal (fun i ↦ (d i : ℂ))).IsHermitian :=
    isHermitian_diagonal_iff.mpr fun i ↦ by
      rw [IsSelfAdjoint, Complex.star_def]; exact Complex.conj_ofReal (d i)
  change ((hA.eigenvectorUnitary : Matrix m m ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix m m ℂ))ᴴ = _
  rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hd.eq, Matrix.mul_assoc]

private lemma spectralProj_mul_spectralProj {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (μ ν : ℝ) :
    spectralProj A μ * spectralProj A ν = if μ = ν then spectralProj A μ else 0 := by
  unfold spectralProj
  rw [← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  by_cases h : μ = ν
  · subst h
    simp only [↓reduceIte]
    refine cfc_eq_of_eigenvalues_local hA fun i ↦ ?_
    by_cases hi : hA.eigenvalues i = μ <;> simp [hi]
  · simp only [h, ↓reduceIte]
    rw [cfc_eq_of_eigenvalues_local hA (g := fun _ ↦ 0) fun i ↦ by
        by_cases hi : hA.eigenvalues i = μ <;> simp [hi, h],
      cfc_const_zero ℝ A]

private lemma cfc_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (A : Matrix m m ℂ) :
    ∑ i ∈ s, cfc (f i) A = cfc (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cfc_const_zero ℝ A]
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    rw [ih, ← cfc_add (f := f a) (g := fun x ↦ ∑ i ∈ s, f i x) (a := A)
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]

private lemma sum_spectralProj {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ∑ μ ∈ distinctEigenvalues hA, spectralProj A μ = 1 := by
  unfold spectralProj
  rw [cfc_finset_sum]
  rw [cfc_eq_of_eigenvalues_local hA (g := fun _ ↦ 1) fun i ↦ by
      have hmem : hA.eigenvalues i ∈ distinctEigenvalues hA :=
        Finset.mem_image_of_mem hA.eigenvalues (Finset.mem_univ i)
      rw [Finset.sum_eq_single (hA.eigenvalues i)]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · intro h
        exact absurd hmem h,
    cfc_const_one ℝ A]

/-- The spectral pinching map is a Kraus CPTP channel. -/
theorem spectralPinch_isKrausCPTP {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    IsKrausCPTP (spectralPinch hA) := by
  let e : (distinctEigenvalues hA) ≃ Fin (distinctEigenvalues hA).card :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))
  let K : Fin (distinctEigenvalues hA).card → Matrix m m ℂ :=
    fun k ↦ spectralProj A (e.symm k).1
  refine ⟨(distinctEigenvalues hA).card, K, fun X ↦ ?_, ?_⟩
  · simp only [spectralPinch, LinearMap.coe_mk, AddHom.coe_mk, K]
    have hKh : ∀ k, (spectralProj A (e.symm k).1)ᴴ = spectralProj A (e.symm k).1 :=
      fun k ↦ (spectralProj_isHermitian hA _).eq
    simp_rw [hKh]
    rw [← Finset.sum_attach (distinctEigenvalues hA)]
    exact (Equiv.sum_comp e.symm
      (fun x : distinctEigenvalues hA ↦
        spectralProj A x.1 * X * spectralProj A x.1)).symm
  · simp only [K]
    have hsq : ∀ k, (spectralProj A (e.symm k).1)ᴴ * spectralProj A (e.symm k).1 =
        spectralProj A (e.symm k).1 := fun k ↦ by
      rw [(spectralProj_isHermitian hA _).eq, spectralProj_mul_spectralProj hA]
      simp
    simp_rw [hsq]
    have heq := Equiv.sum_comp e.symm (fun x : distinctEigenvalues hA ↦ spectralProj A x.1)
    rw [heq, Finset.sum_coe_sort (distinctEigenvalues hA) (fun μ ↦ spectralProj A μ),
      sum_spectralProj hA]

private lemma spectralPinch_cfc_fixed {A : Matrix m m ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    spectralPinch hA (cfc f A) = cfc f A := by
  simp only [spectralPinch, LinearMap.coe_mk, AddHom.coe_mk]
  have hcomm : ∀ μ, spectralProj A μ * cfc f A * spectralProj A μ =
      cfc f A * spectralProj A μ := fun μ ↦ by
    unfold spectralProj
    rw [← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _),
      ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _),
      ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _)]
    refine cfc_eq_of_eigenvalues_local hA fun i ↦ ?_
    by_cases hi : hA.eigenvalues i = μ <;> simp [hi]
  simp_rw [hcomm, ← Finset.mul_sum, sum_spectralProj hA, Matrix.mul_one]

/-- The spectral pinching map fixes `A`. -/
theorem spectralPinch_self {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    spectralPinch hA A = A := by
  have hid : cfc (id : ℝ → ℝ) A = A := cfc_id ℝ A (isSelfAdjoint_iff.mpr hA)
  have h := spectralPinch_cfc_fixed hA id
  rwa [hid] at h

private lemma spectralPinch_commute_spectralProj {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (X : Matrix m m ℂ) (μ : ℝ) (hμ : μ ∈ distinctEigenvalues hA) :
    Commute (spectralPinch hA X) (spectralProj A μ) := by
  unfold Commute SemiconjBy
  simp only [spectralPinch, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  have hL : ∑ ν ∈ distinctEigenvalues hA,
      spectralProj A ν * X * spectralProj A ν * spectralProj A μ =
      spectralProj A μ * X * spectralProj A μ := by
    rw [Finset.sum_eq_single μ]
    · simp only [Matrix.mul_assoc, spectralProj_mul_spectralProj hA, ↓reduceIte]
    · intro ν _ hν
      simp only [Matrix.mul_assoc, spectralProj_mul_spectralProj hA, hν, ↓reduceIte,
        Matrix.mul_zero]
    · intro h; exact absurd hμ h
  have hR : ∑ ν ∈ distinctEigenvalues hA,
      spectralProj A μ * (spectralProj A ν * X * spectralProj A ν) =
      spectralProj A μ * X * spectralProj A μ := by
    rw [Finset.sum_eq_single μ]
    · simp only [← Matrix.mul_assoc, spectralProj_mul_spectralProj hA, ↓reduceIte]
    · intro ν _ hν
      simp only [← Matrix.mul_assoc, spectralProj_mul_spectralProj hA, hν.symm, ↓reduceIte,
        Matrix.zero_mul]
    · intro h; exact absurd hμ h
  rw [hL, hR]

/-- The pinched matrix `spectralPinch hA X` commutes with `A`. -/
theorem spectralPinch_commute_self {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (X : Matrix m m ℂ) :
    Commute (spectralPinch hA X) A := by
  have hA_sum : A = ∑ μ ∈ distinctEigenvalues hA, μ • spectralProj A μ := by
    have hsmul : ∀ μ : ℝ, μ • spectralProj A μ =
        cfc (fun x : ℝ ↦ μ * (if x = μ then (1 : ℝ) else 0)) A := fun μ ↦ by
      unfold spectralProj
      rw [← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
      rfl
    simp_rw [hsmul, cfc_finset_sum]
    rw [cfc_eq_of_eigenvalues_local hA (g := id) fun i ↦ by
        have hmem : hA.eigenvalues i ∈ distinctEigenvalues hA :=
          Finset.mem_image_of_mem hA.eigenvalues (Finset.mem_univ i)
        rw [Finset.sum_eq_single (hA.eigenvalues i)]
        · simp
        · intro b _ hb
          simp [hb.symm]
        · intro h
          exact absurd hmem h,
      cfc_id ℝ A (isSelfAdjoint_iff.mpr hA)]
  have hcomm : Commute (spectralPinch hA X)
      (∑ μ ∈ distinctEigenvalues hA, μ • spectralProj A μ) :=
    Commute.sum_right _ _ _ fun μ hμ ↦
      (spectralPinch_commute_spectralProj hA X μ hμ).smul_right μ
  rwa [← hA_sum] at hcomm

/-- Trace pairing invariance under spectral pinching: if `spectralPinch hA Y = Y`,
then `tr(X Y) = tr(T_A(X) Y)`. -/
theorem spectralPinch_trace_fixed {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (X Y : Matrix m m ℂ) (hY : spectralPinch hA Y = Y) :
    (X * Y).trace = (spectralPinch hA X * Y).trace := by
  have h1 : ∀ M N : Matrix m m ℂ,
      (M * spectralPinch hA N).trace = (spectralPinch hA M * N).trace := fun M N ↦ by
    simp only [spectralPinch, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul,
      trace_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    calc (M * (spectralProj A μ * N * spectralProj A μ)).trace
        = ((M * (spectralProj A μ * N)) * spectralProj A μ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (spectralProj A μ * (M * (spectralProj A μ * N))).trace :=
          Matrix.trace_mul_comm ..
      _ = (spectralProj A μ * M * spectralProj A μ * N).trace := by
          simp only [Matrix.mul_assoc]
  calc (X * Y).trace = (X * spectralPinch hA Y).trace := by rw [hY]
    _ = (spectralPinch hA X * Y).trace := h1 X Y

/-- Any matrix commuting with every spectral projection of `A` is fixed by
`spectralPinch hA`. -/
theorem spectralPinch_fixed_of_commute {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (Y : Matrix m m ℂ) (hY : ∀ μ ∈ distinctEigenvalues hA, Commute Y (spectralProj A μ)) :
    spectralPinch hA Y = Y := by
  simp only [spectralPinch, LinearMap.coe_mk, AddHom.coe_mk]
  have hterm : ∀ μ ∈ distinctEigenvalues hA,
      spectralProj A μ * Y * spectralProj A μ = Y * spectralProj A μ := fun μ hμ ↦ by
    rw [← (hY μ hμ).eq, Matrix.mul_assoc, spectralProj_mul_spectralProj hA]
    simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_spectralProj hA, Matrix.mul_one]

/-- **Pinching inequality for `spectralPinch` on arbitrary positive semidefinite
matrices.** Derived from `projectivePOVM_pinching` (Wolf Equation (8.56)). -/
theorem spectralPinch_pinching_le {A : Matrix m m ℂ} (hA : A.IsHermitian)
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    ρ ≤ ((distinctEigenvalues hA).card : ℝ) • spectralPinch hA ρ := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    simp
  have htr_pos : 0 < ρ.trace.re := by
    have hnn := hρ.trace_nonneg
    have hne : ρ.trace ≠ 0 := by
      intro h0
      have hsqrt := hρ.cfc_sqrt_mul_self
      have hsq0 :
          ((hρ.isHermitian.cfc Real.sqrt)ᴴ * hρ.isHermitian.cfc Real.sqrt).trace = 0 := by
        rw [hρ.cfc_sqrt_isHermitian.eq, hsqrt, h0]
      have hR0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hsq0
      exact hρ0 (by rw [← hsqrt, hR0, Matrix.zero_mul])
    have him : ρ.trace.im = 0 := (Complex.le_def.mp hnn).2.symm
    have hre_nn : 0 ≤ ρ.trace.re := (Complex.le_def.mp hnn).1
    refine lt_of_le_of_ne hre_nn fun hre0 ↦ hne ?_
    exact Complex.ext hre0.symm him
  have htr_coe : (ρ.trace.re : ℂ) = ρ.trace := by
    have him : ρ.trace.im = 0 := (Complex.le_def.mp hρ.trace_nonneg).2.symm
    exact Complex.ext rfl him.symm
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let eS : (distinctEigenvalues hA) ≃ Fin (distinctEigenvalues hA).card :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))
  let ρ₁ : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) ℂ :=
    ((ρ.trace.re)⁻¹ : ℝ) • ρ.submatrix e.symm e.symm
  have hρ₁_dm : ρ₁ ∈ densityMatrices (Fintype.card m) := by
    refine ⟨(hρ.submatrix e.symm).smul (inv_nonneg.mpr htr_pos.le), ?_⟩
    rw [trace_smul, trace_submatrix_equiv, Complex.real_smul, ← htr_coe,
      ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_cancel₀ htr_pos.ne', Complex.ofReal_one]
  let P : Fin (distinctEigenvalues hA).card →
      Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) ℂ :=
    fun k ↦ (spectralProj A (eS.symm k).1).submatrix e.symm e.symm
  have hPproj : ∀ k, IsOrthogonalProjection (P k) := fun k ↦ by
    refine ⟨?_, ?_⟩
    · change ((spectralProj A (eS.symm k).1).submatrix e.symm e.symm)ᴴ = _
      rw [conjTranspose_submatrix, (spectralProj_isHermitian hA _).eq]
    · dsimp only [P]
      rw [submatrix_mul_equiv, spectralProj_mul_spectralProj hA]
      simp
  have hPsum : ∑ k, P k = 1 := by
    have hsub : ∑ k, P k = (∑ μ ∈ distinctEigenvalues hA, spectralProj A μ).submatrix
        e.symm e.symm := by
      ext i j
      simp only [Matrix.sum_apply, submatrix_apply, P]
      rw [← Finset.sum_attach (distinctEigenvalues hA)]
      exact Equiv.sum_comp eS.symm (fun x : distinctEigenvalues hA ↦
        spectralProj A x.1 (e.symm i) (e.symm j))
    rw [hsub, sum_spectralProj hA]
    ext i j
    simp [Matrix.one_apply]
  have hpinch := projectivePOVM_pinching ρ₁ hρ₁_dm P hPproj hPsum
  have hsub_sum : ∑ k, P k * ρ₁ * P k =
      ((ρ.trace.re)⁻¹ : ℝ) • (spectralPinch hA ρ).submatrix e.symm e.symm := by
    simp only [P, ρ₁, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
    congr 1
    simp only [submatrix_mul_equiv]
    ext i j
    simp only [spectralPinch, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, submatrix_apply]
    rw [← Finset.sum_attach (distinctEigenvalues hA)]
    exact Equiv.sum_comp eS.symm (fun x : distinctEigenvalues hA ↦
      (spectralProj A x.1 * ρ * spectralProj A x.1) (e.symm i) (e.symm j))
  rw [hsub_sum] at hpinch
  have hdiff_sub : (((distinctEigenvalues hA).card : ℝ) • spectralPinch hA ρ - ρ).submatrix
      e.symm e.symm =
      ρ.trace.re • (((distinctEigenvalues hA).card : ℂ) •
        (((ρ.trace.re)⁻¹ : ℝ) •
          (spectralPinch hA ρ).submatrix e.symm e.symm) - ρ₁) := by
    rw [smul_sub, ← Complex.coe_smul, smul_comm (ρ.trace.re : ℝ),
      smul_smul, mul_inv_cancel₀ htr_pos.ne', one_smul]
    simp only [ρ₁, smul_smul, mul_inv_cancel₀ htr_pos.ne', one_smul]
    ext i j
    simp
  rw [Matrix.le_iff]
  have hpsd_sub : ((((distinctEigenvalues hA).card : ℝ) • spectralPinch hA ρ - ρ).submatrix
      e.symm e.symm).PosSemidef := by
    rw [hdiff_sub]
    exact (Matrix.le_iff.mp hpinch).smul htr_pos.le
  have hback := hpsd_sub.submatrix e
  rwa [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at hback

/-- **Combinatorial distinct-eigenvalue bound for tensor powers.**
The number of distinct eigenvalues of `σ^{⊗n}` on a `d`-dimensional space is at
most `(n + 1)^d`.

Wolf, proof of Theorem "Hiai–Petz", `ch08_distance_measures.tex`, line 620. -/
theorem card_distinctEigenvalues_piKronecker_le {σ : Matrix m m ℂ}
    (hσ : σ.PosSemidef) (n : ℕ) :
    (distinctEigenvalues (piKronecker_posSemidef (fun _ : Fin n ↦ σ)
      (fun _ ↦ hσ)).isHermitian).card ≤ (n + 1) ^ Fintype.card m := by
  let σn := piKronecker (fun _ : Fin n ↦ σ)
  have hσn_h : σn.IsHermitian :=
    (piKronecker_posSemidef (fun _ : Fin n ↦ σ) (fun _ ↦ hσ)).isHermitian
  let U : Matrix m m ℂ := hσ.isHermitian.eigenvectorUnitary
  let Un : Matrix (Fin n → m) (Fin n → m) ℂ := piKronecker (fun _ : Fin n ↦ U)
  have hU_l : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hσ.isHermitian.eigenvectorUnitary.property
  have hU_r : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hσ.isHermitian.eigenvectorUnitary.property
  have hUn_conj : Unᴴ = piKronecker (fun _ : Fin n ↦ Uᴴ) := by
    ext x y
    simp only [Un, conjTranspose_apply, piKronecker_apply, star_prod]
  have hUn_l : Unᴴ * Un = 1 := by
    rw [hUn_conj, piKronecker_mul]
    simp_rw [hU_l]
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [piKronecker_apply]
    · simp only [piKronecker_apply, Matrix.one_apply, hxy, ↓reduceIte]
      have ⟨t, ht⟩ : ∃ t, x t ≠ y t := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  have hUn_r : Un * Unᴴ = 1 := by
    rw [hUn_conj, piKronecker_mul]
    simp_rw [hU_r]
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [piKronecker_apply]
    · simp only [piKronecker_apply, Matrix.one_apply, hxy, ↓reduceIte]
      have ⟨t, ht⟩ : ∃ t, x t ≠ y t := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  let Λ : (Fin n → m) → ℝ := fun ω ↦ ∏ t : Fin n, hσ.isHermitian.eigenvalues (ω t)
  have hdiag : σn = Un * diagonal (fun ω ↦ (Λ ω : ℂ)) * Unᴴ := by
    have h1 : σ = U * diagonal (fun i ↦ (hσ.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
      conv_lhs => rw [hσ.isHermitian.spectral_theorem]
      rfl
    have hσn_eq : σn = piKronecker (fun _ : Fin n ↦
        U * diagonal (fun i ↦ (hσ.isHermitian.eigenvalues i : ℂ)) * Uᴴ) := by
      simp only [σn]; congr 1; funext _; exact h1
    rw [hσn_eq, ← piKronecker_mul, ← piKronecker_mul, ← hUn_conj]
    congr 2
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [piKronecker_apply, Λ]
    · simp only [piKronecker_apply, diagonal_apply, hxy, ↓reduceIte]
      have ⟨t, ht⟩ : ∃ t, x t ≠ y t := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  have hsub_Λ : distinctEigenvalues hσn_h ⊆ Finset.univ.image Λ := by
    intro μ hμ
    obtain ⟨ω₀, _, rfl⟩ := Finset.mem_image.mp hμ
    let v : (Fin n → m) → ℂ := hσn_h.eigenvectorBasis ω₀
    have hv_ne : v ≠ 0 := by
      have hnorm : star v ⬝ᵥ v = 1 := by
        have h := hσn_h.eigenvectorBasis.orthonormal.1 ω₀
        rw [EuclideanSpace.norm_eq] at h
        have h1 : ∑ x, ‖v x‖ ^ 2 = 1 := by
          have := congrArg (· ^ 2) h
          simpa [Real.sq_sqrt (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)] using this
        have hsum : star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
        rw [hsum, h1, Complex.ofReal_one]
      intro h0
      simp [h0] at hnorm
    let w : (Fin n → m) → ℂ := Unᴴ *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hv_ne
      calc v = (Un * Unᴴ) *ᵥ v := by rw [hUn_r, one_mulVec]
        _ = Un *ᵥ w := by rw [← mulVec_mulVec]
        _ = 0 := by rw [h0, mulVec_zero]
    obtain ⟨ω, hω⟩ : ∃ ω, w ω ≠ 0 := Function.ne_iff.mp hw_ne
    have heig_v : σn *ᵥ v = (hσn_h.eigenvalues ω₀ : ℂ) • v := by
      simpa [v, Complex.real_smul] using hσn_h.mulVec_eigenvectorBasis ω₀
    have hdw :
        diagonal (fun x ↦ (Λ x : ℂ)) *ᵥ w = (hσn_h.eigenvalues ω₀ : ℂ) • w := by
      calc diagonal (fun x ↦ (Λ x : ℂ)) *ᵥ w
          = (Unᴴ * Un * diagonal (fun x ↦ (Λ x : ℂ)) * Unᴴ) *ᵥ v := by
            rw [hUn_l, Matrix.one_mul, ← mulVec_mulVec]
        _ = Unᴴ *ᵥ (σn *ᵥ v) := by
            rw [hdiag, mulVec_mulVec]; simp only [Matrix.mul_assoc]
        _ = (hσn_h.eigenvalues ω₀ : ℂ) • w := by
            rw [heig_v, mulVec_smul]
    have hcoord := congrFun hdw ω
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
    have heq_c : (Λ ω : ℂ) = (hσn_h.eigenvalues ω₀ : ℂ) := mul_right_cancel₀ hω hcoord
    exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, Complex.ofReal_injective heq_c⟩
  let count : (Fin n → m) → (m → Fin (n + 1)) := fun ω j ↦
    ⟨(Finset.univ.filter fun t : Fin n ↦ ω t = j).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  let val : (m → Fin (n + 1)) → ℝ :=
    fun c ↦ ∏ j : m, hσ.isHermitian.eigenvalues j ^ (c j : ℕ)
  have hfactor : ∀ ω : Fin n → m, Λ ω = val (count ω) := fun ω ↦ by
    simp only [Λ, val, count]
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := ω)
      (fun t _ ↦ Finset.mem_univ (ω t))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcongr : ∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ ω t = j),
        hσ.isHermitian.eigenvalues (ω t) =
        ∏ _t ∈ Finset.univ.filter (fun t : Fin n ↦ ω t = j),
          hσ.isHermitian.eigenvalues j :=
      Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    rw [hcongr, Finset.prod_const]
  have hsub_val : Finset.univ.image Λ ⊆ Finset.univ.image val := by
    intro μ hμ
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hμ
    exact Finset.mem_image.mpr ⟨count ω, Finset.mem_univ _, (hfactor ω).symm⟩
  calc (distinctEigenvalues hσn_h).card
      ≤ (Finset.univ.image val).card := Finset.card_le_card (hsub_Λ.trans hsub_val)
    _ ≤ (Finset.univ : Finset (m → Fin (n + 1))).card := Finset.card_image_le
    _ = (n + 1) ^ Fintype.card m := by simp

/-! ### One-shot pinching bounds and Hiai–Petz theorem (Wolf Eqs. 8.46, 8.49) -/

/-- Lower pinching bound: spectral pinching does not increase relative entropy
against `A`. -/
theorem quantumRelativeEntropy_spectralPinch_le [Nonempty m]
    {A ρ : Matrix m m ℂ} (hA : A.PosSemidef) (hρ : ρ.PosSemidef)
    (hsupp : ∀ v : m → ℂ, A *ᵥ v = 0 → ρ *ᵥ v = 0) :
    quantumRelativeEntropy (spectralPinch hA.isHermitian ρ) A ≤
      quantumRelativeEntropy ρ A := by
  have hdp := quantumRelativeEntropy_map_le_of_ker_le (spectralPinch_isKrausCPTP hA.isHermitian)
    hρ hA hsupp
  rwa [spectralPinch_self hA.isHermitian] at hdp

private lemma tendsto_re_trace_mul_log_add_smul_one {X : Matrix m m ℂ} (hX : X.PosSemidef) :
    Tendsto (fun ε : ℝ ↦ (X * CFC.log (X + ε • (1 : Matrix m m ℂ))).trace.re)
      (𝓝[>] 0) (𝓝 ((X * CFC.log X).trace.re)) := by
  let Uu := hX.isHermitian.eigenvectorUnitary
  let U : Matrix m m ℂ := Uu
  let ev : m → ℝ := hX.isHermitian.eigenvalues
  have hUl : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem Uu.property
  have hUr : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.mul_star_self_of_mem Uu.property
  have hspec : X = U * diagonal (fun i ↦ (ev i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hX.isHermitian.spectral_theorem]
    rfl
  have heval : ∀ ε : ℝ,
      (X * CFC.log (X + ε • (1 : Matrix m m ℂ))).trace.re =
        ∑ i : m, ev i * Real.log (ev i + ε) := by
    intro ε
    have hdiag_const :
        diagonal (fun _ : m ↦ (ε : ℂ)) = (ε : ℂ) • (1 : Matrix m m ℂ) := by
      ext i j; simp [diagonal_apply, Matrix.one_apply]
    have hXε : X + ε • (1 : Matrix m m ℂ) =
        U * diagonal (fun i ↦ ((ev i + ε : ℝ) : ℂ)) * Uᴴ := by
      have hε_eq : ε • (1 : Matrix m m ℂ) = U * diagonal (fun _ ↦ (ε : ℂ)) * Uᴴ := by
        rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUr, Complex.coe_smul]
      rw [hspec, hε_eq, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
      congr 2; ext i; simp
    have hlog_eq : CFC.log (X + ε • (1 : Matrix m m ℂ)) =
        U * diagonal (fun i ↦ (Real.log (ev i + ε) : ℂ)) * Uᴴ := by
      have hd_h : (diagonal (fun i ↦ ((ev i + ε : ℝ) : ℂ))).IsHermitian :=
        isHermitian_diagonal_iff.mpr fun i ↦ Complex.conj_ofReal _
      rw [hXε, CFC.log, ← star_eq_conjTranspose, cfc_conj_unitary hd_h Real.log Uu,
        star_eq_conjTranspose, cfc_diagonal (fun i ↦ ev i + ε) Real.log
          ((Set.finite_range _).continuousOn _)]
    rw [hlog_eq]
    conv_lhs => rw [hspec]
    have hcyc : (U * diagonal (fun i ↦ (ev i : ℂ)) * Uᴴ *
        (U * diagonal (fun i ↦ (Real.log (ev i + ε) : ℂ)) * Uᴴ)).trace =
        (diagonal (fun i ↦ ((ev i * Real.log (ev i + ε) : ℝ) : ℂ))).trace := by
      calc _ = (U * (diagonal (fun i ↦ (ev i : ℂ)) * (Uᴴ * U) *
              diagonal (fun i ↦ (Real.log (ev i + ε) : ℂ))) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (diagonal (fun i ↦ (ev i : ℂ)) *
              diagonal (fun i ↦ (Real.log (ev i + ε) : ℂ))).trace := by
            rw [trace_mul_cycle, hUl, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by
            rw [diagonal_mul_diagonal]
            congr 1; ext i j; simp [diagonal_apply]
    rw [hcyc, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  simp_rw [heval]
  have hlim0 : (X * CFC.log X).trace.re = ∑ i : m, ev i * Real.log (ev i) := by
    have h := vonNeumannEntropy_eq_neg_trace_mul_log hX.isHermitian
    rw [vonNeumannEntropy] at h
    simp only [Real.negMulLog, Finset.sum_neg_distrib, neg_mul] at h
    linarith
  rw [hlim0]
  have hsum : ∀ s : Finset m,
      Tendsto (fun ε : ℝ ↦ ∑ i ∈ s, ev i * Real.log (ev i + ε))
        (𝓝[>] 0) (𝓝 (∑ i ∈ s, ev i * Real.log (ev i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      refine Filter.Tendsto.add ?_ ih
      rcases (hX.eigenvalues_nonneg k).eq_or_lt with hk0 | hkpos
      · simp [ev, ← hk0]
      · have hcont : ContinuousAt (fun ε : ℝ ↦ ev k * Real.log (ev k + ε)) 0 := by
          refine continuousAt_const.mul ((Real.continuousAt_log ?_).comp
            (continuousAt_const.add continuousAt_id))
          simpa [ev] using hkpos.ne'
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hsum Finset.univ

/-- Upper pinching bound for relative entropy against any Hermitian `A` and
positive semidefinite `ρ`:
`D(ρ ‖ A) ≤ D(T_A(ρ) ‖ A) + log |spec(A)| · Re tr(ρ)`. -/
theorem quantumRelativeEntropy_le_spectralPinch_add_log [Nonempty m]
    {A ρ : Matrix m m ℂ} (hA : A.IsHermitian) (hρ : ρ.PosSemidef) :
    quantumRelativeEntropy ρ A ≤
      quantumRelativeEntropy (spectralPinch hA ρ) A +
        Real.log ((distinctEigenvalues hA).card : ℝ) * ρ.trace.re := by
  let T := spectralPinch hA
  let k : ℕ := (distinctEigenvalues hA).card
  have hk_pos : 0 < k := Finset.card_pos.mpr (Finset.univ_nonempty.image _)
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hTρ_psd : (T ρ).PosSemidef := (spectralPinch_isKrausCPTP hA).map_posSemidef hρ
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      (ρ * CFC.log (ρ + ε • (1 : Matrix m m ℂ))).trace.re ≤
        (T ρ * CFC.log (T ρ + ε • (1 : Matrix m m ℂ))).trace.re +
          Real.log (k : ℝ) * ρ.trace.re := by
    intro ε hε
    have hρ_le := spectralPinch_pinching_le hA hρ
    have hpd_L : (ρ + ε • (1 : Matrix m m ℂ)).PosDef := by
      have h := (PosDef.one.smul hε).add_posSemidef hρ
      rwa [add_comm] at h
    have hpd_R : (T ρ + ε • (1 : Matrix m m ℂ)).PosDef := by
      have h := (PosDef.one.smul hε).add_posSemidef hTρ_psd
      rwa [add_comm] at h
    have hle : ρ + ε • (1 : Matrix m m ℂ) ≤
        (k : ℝ) • (T ρ + ε • (1 : Matrix m m ℂ)) := by
      rw [smul_add, Matrix.le_iff]
      have hdiff : (k : ℝ) • T ρ + (k : ℝ) • (ε • (1 : Matrix m m ℂ)) -
          (ρ + ε • (1 : Matrix m m ℂ)) =
          ((k : ℝ) • T ρ - ρ) + (((k : ℝ) - 1) * ε) • (1 : Matrix m m ℂ) := by
        rw [smul_smul, sub_mul, one_mul, sub_smul]
        abel
      rw [hdiff]
      exact (Matrix.le_iff.mp hρ_le).add
        (PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr hk_ge_one) hε.le))
    have hlog_le : CFC.log (ρ + ε • (1 : Matrix m m ℂ)) ≤
        CFC.log ((k : ℝ) • (T ρ + ε • (1 : Matrix m m ℂ))) :=
      CFC.log_le_log hle hpd_L.isStrictlyPositive
    have hlog_smul : CFC.log ((k : ℝ) • (T ρ + ε • (1 : Matrix m m ℂ))) =
        CFC.log (T ρ + ε • (1 : Matrix m m ℂ)) +
          Real.log (k : ℝ) • (1 : Matrix m m ℂ) := by
      have hfact : (k : ℝ) • (T ρ + ε • (1 : Matrix m m ℂ)) =
          (T ρ + ε • (1 : Matrix m m ℂ)) * ((k : ℝ) • (1 : Matrix m m ℂ)) := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      have hcomm :
          Commute (T ρ + ε • (1 : Matrix m m ℂ)) ((k : ℝ) • (1 : Matrix m m ℂ)) :=
        (Commute.one_right _).smul_right _
      have hk_pd : ((k : ℝ) • (1 : Matrix m m ℂ)).PosDef :=
        PosDef.one.smul (by positivity)
      rw [hfact, PosDef.cfc_log_mul hpd_R hk_pd hcomm]
      congr 1
      have hdiag :
          (k : ℝ) • (1 : Matrix m m ℂ) = diagonal (fun _ : m ↦ ((k : ℝ) : ℂ)) := by
        ext i j; simp [Matrix.one_apply, diagonal_apply]
      rw [hdiag, CFC.log, cfc_diagonal (fun _ : m ↦ (k : ℝ)) Real.log
        ((Set.finite_range _).continuousOn _)]
      ext i j; simp [Matrix.one_apply, diagonal_apply]
    rw [hlog_smul] at hlog_le
    have hpair : 0 ≤ (ρ * (CFC.log (T ρ + ε • (1 : Matrix m m ℂ)) +
        Real.log (k : ℝ) • (1 : Matrix m m ℂ) -
          CFC.log (ρ + ε • (1 : Matrix m m ℂ)))).trace.re :=
      (Complex.le_def.mp (hρ.trace_mul_nonneg (Matrix.le_iff.mp hlog_le))).1
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_add,
      trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul] at hpair
    have hcomm_proj : ∀ μ ∈ distinctEigenvalues hA,
        Commute (CFC.log (T ρ + ε • (1 : Matrix m m ℂ))) (spectralProj A μ) :=
      fun μ hμ ↦ by
      have hc : Commute (T ρ + ε • (1 : Matrix m m ℂ)) (spectralProj A μ) :=
        (spectralPinch_commute_spectralProj hA ρ μ hμ).add_left
          ((Commute.one_left _).smul_left ε)
      exact Commute.cfc_real hc Real.log
    have hfix := spectralPinch_fixed_of_commute hA _ hcomm_proj
    have htr_eq := spectralPinch_trace_fixed hA ρ _ hfix
    rw [congrArg Complex.re htr_eq] at hpair
    linarith
  have hlog_ineq : (ρ * CFC.log ρ).trace.re ≤
      (T ρ * CFC.log (T ρ)).trace.re + Real.log (k : ℝ) * ρ.trace.re := by
    have hlhs := tendsto_re_trace_mul_log_add_smul_one hρ
    have hrhs := (tendsto_re_trace_mul_log_add_smul_one hTρ_psd).add_const
      (Real.log (k : ℝ) * ρ.trace.re)
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hε_bound ε hε
  have hlogA_fix : T (CFC.log A) = CFC.log A := by
    rw [CFC.log]
    exact spectralPinch_cfc_fixed hA Real.log
  have htr_logA : (ρ * CFC.log A).trace.re = (T ρ * CFC.log A).trace.re :=
    congrArg Complex.re (spectralPinch_trace_fixed hA ρ (CFC.log A) hlogA_fix)
  rw [quantumRelativeEntropy_eq_trace_mul_log_sub, quantumRelativeEntropy_eq_trace_mul_log_sub,
    htr_logA]
  linarith

/-- **Hiai–Petz inequality (Wolf, Equation (8.46)).** For density matrices
`ρ, σ` on a finite space `m` with `ker σ ⊆ ker ρ`, any `n : ℕ`, and the
spectral pinching channel `T_n = spectralPinch hσn` of `σ^{⊗n}`,
`D(T_n(ρ^{⊗n}) ‖ σ^{⊗n}) ≤ n D(ρ ‖ σ)` and
`n D(ρ ‖ σ) ≤ D(T_n(ρ^{⊗n}) ‖ σ^{⊗n}) + d log(n + 1)`.

Wolf, Theorem "Hiai–Petz", Equation (8.46),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 597–621. -/
theorem hiai_petz {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (_hσ1 : σ.trace = 1)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) (n : ℕ) :
    let ρn := piKronecker (fun _ : Fin n ↦ ρ)
    let σn := piKronecker (fun _ : Fin n ↦ σ)
    let hσn := (piKronecker_posSemidef (fun _ : Fin n ↦ σ) (fun _ ↦ hσ)).isHermitian
    quantumRelativeEntropy (spectralPinch hσn ρn) σn ≤
      (n : ℝ) * quantumRelativeEntropy ρ σ ∧
      (n : ℝ) * quantumRelativeEntropy ρ σ ≤
        quantumRelativeEntropy (spectralPinch hσn ρn) σn +
          (Fintype.card m : ℝ) * Real.log ((n : ℝ) + 1) := by
  intro ρn σn hσn
  have : Nonempty m := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Matrix.trace, Finset.univ_eq_empty] at hρ1
  have hρn : ρn.PosSemidef := piKronecker_posSemidef (fun _ : Fin n ↦ ρ) (fun _ ↦ hρ)
  have hσn_psd : σn.PosSemidef := piKronecker_posSemidef (fun _ : Fin n ↦ σ) (fun _ ↦ hσ)
  have hsuppn := ker_piKronecker_le hρ hσ hsupp n
  have hadd := quantumRelativeEntropy_piKronecker_of_ker_le hρ hρ1 hσ hsupp n
  refine ⟨?_, ?_⟩
  · rw [← hadd]
    exact quantumRelativeEntropy_spectralPinch_le hσn_psd hρn hsuppn
  · rw [← hadd]
    have hub := quantumRelativeEntropy_le_spectralPinch_add_log hσn hρn
    have htr1 : ρn.trace.re = 1 := by simp [ρn, trace_piKronecker, hρ1]
    rw [htr1, mul_one] at hub
    have hk_pos : (0 : ℝ) < ((distinctEigenvalues hσn).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.univ_nonempty.image _))
    have hk_le : ((distinctEigenvalues hσn).card : ℝ) ≤ ((n : ℝ) + 1) ^ Fintype.card m := by
      exact_mod_cast card_distinctEigenvalues_piKronecker_le hσ n
    have hlog_le : Real.log ((distinctEigenvalues hσn).card : ℝ) ≤
        (Fintype.card m : ℝ) * Real.log ((n : ℝ) + 1) := by
      calc Real.log ((distinctEigenvalues hσn).card : ℝ)
          ≤ Real.log (((n : ℝ) + 1) ^ Fintype.card m) := Real.log_le_log hk_pos hk_le
        _ = (Fintype.card m : ℝ) * Real.log ((n : ℝ) + 1) := Real.log_pow _ _
    linarith

/-- **Asymptotic Hiai–Petz limit (Wolf, Equation (8.49)).**
`(1 / n) D(T_n(ρ^{⊗n}) ‖ σ^{⊗n}) → D(ρ ‖ σ)` as `n → ∞`.

Wolf, Equation (8.49), `Notes/WolfNoteTexSource/ch08_distance_measures.tex`,
lines 623–626. -/
theorem tendsto_hiai_petz {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      quantumRelativeEntropy
        (spectralPinch (piKronecker_posSemidef (fun _ : Fin n ↦ σ) (fun _ ↦ hσ)).isHermitian
          (piKronecker (fun _ : Fin n ↦ ρ)))
        (piKronecker (fun _ : Fin n ↦ σ)))
      atTop (𝓝 (quantumRelativeEntropy ρ σ)) := by
  have hlog_div :
      Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hcomp := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift
    refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right]
  have hlow : Tendsto (fun n : ℕ ↦
      quantumRelativeEntropy ρ σ -
        (Fintype.card m : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)))
      atTop (𝓝 (quantumRelativeEntropy ρ σ)) := by
    simpa using tendsto_const_nhds.sub (hlog_div.const_mul (Fintype.card m : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have h := (hiai_petz hρ hρ1 hσ hσ1 hsupp n).2
    have hdiv := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn_pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hdiv
    have hrearr : (n : ℝ)⁻¹ * ((Fintype.card m : ℝ) * Real.log ((n : ℝ) + 1)) =
        (Fintype.card m : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by ring
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have h := (hiai_petz hρ hρ1 hσ hσ1 hsupp n).1
    have hdiv := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hdiv

end Matrix
