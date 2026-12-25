/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QICLean.Analysis.FunctionalCalculus.OrthogonalResolution
public import QICLean.Algebra.Kronecker.KroneckerFactorPositivity
public import QICLean.Entropy.VonNeumann.Entropy
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import QICLean.Channel.POVM.Basic
import QICLean.Entropy.Relative.TensorAdditivity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.MatrixPowers
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Analysis.Norm.MatrixOperatorSpace

/-!
# Hiai–Petz pinching inequality

This module formalizes Wolf, *Quantum Channels & Operations*, Theorem
"Hiai–Petz", Equations (8.46)–(8.49),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 597–626.

Given a Hermitian matrix `A`, the spectral pinching channel
`Matrix.spectralPinch hA` maps `X` to `∑ μ ∈ hA.eigenvalueSet, P_μ X P_μ`,
where `P_μ = hA.spectralProj μ` is the orthogonal projection onto the
`μ`-eigenspace of `A` (`QICLean.Analysis.FunctionalCalculus.OrthogonalResolution`).
For density matrices `ρ, σ` on a `d`-dimensional space with `ker σ ⊆ ker ρ`
and any `n : ℕ`, let `T_n` be the spectral pinching channel of `σ^{⊗n}`. Then:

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

* `Matrix.spectralPinch` — spectral pinching CPTP map `X ↦ ∑_μ P_μ X P_μ`.

## Main results

* `Matrix.spectralPinch_isChannel`, `Matrix.spectralPinch_self`,
  `Matrix.spectralPinch_commute_self`, `Matrix.spectralPinch_pinching_le`,
  `Matrix.card_eigenvalueSet_piKronecker_le` — structural and combinatorial
  properties of `spectralPinch`.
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

@[expose] public section

open scoped Matrix Kronecker ComplexOrder MatrixOrder Topology Matrix.Norms.L2Operator
open Filter Matrix

noncomputable section

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-! ### Spectral pinching channel -/

/-- The spectral pinching channel `T_A(X) = ∑_{μ ∈ spec(A)} P_μ X P_μ`
associated to a Hermitian matrix `A`, built on `IsHermitian.eigenvalueSet` and
`IsHermitian.spectralProj`.

Wolf, Theorem "Hiai–Petz", `Notes/WolfNoteTexSource/ch08_distance_measures.tex`,
lines 597–605. -/
def spectralPinch {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := ∑ μ ∈ hA.eigenvalueSet, hA.spectralProj μ * X * hA.spectralProj μ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]

private lemma spectralPinch_apply {A : Matrix m m ℂ} (hA : A.IsHermitian) (X : Matrix m m ℂ) :
    spectralPinch hA X = ∑ u : hA.eigenvalueSet, hA.spectralProj u * X * hA.spectralProj u :=
  (Finset.sum_coe_sort hA.eigenvalueSet fun μ ↦ hA.spectralProj μ * X * hA.spectralProj μ).symm

private lemma spectralProj_mul {A : Matrix m m ℂ} (hA : A.IsHermitian) (u v : hA.eigenvalueSet) :
    hA.spectralProj u * hA.spectralProj v = if u = v then hA.spectralProj u else 0 :=
  hA.isOrthogonalResolution_spectralProj.mul_eq u v

/-- The spectral pinching map is a quantum channel. -/
theorem spectralPinch_isChannel {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    IsChannel (spectralPinch hA) := by
  rw [isChannel_iff_exists_kraus_normalized]
  let e := Fintype.equivFin hA.eigenvalueSet
  refine ⟨_, fun k ↦ hA.spectralProj (e.symm k), fun X ↦ ?_, ?_⟩
  · simp only [(hA.isHermitian_spectralProj _).eq, spectralPinch_apply]
    exact (Equiv.sum_comp e.symm fun u ↦ hA.spectralProj u * X * hA.spectralProj u).symm
  · simp only [(hA.isHermitian_spectralProj _).eq, spectralProj_mul, ↓reduceIte]
    exact (Equiv.sum_comp e.symm fun u ↦ hA.spectralProj u).trans
      hA.isOrthogonalResolution_spectralProj.sum_eq

/-- Any matrix commuting with every spectral projection of `A` is fixed by
`spectralPinch hA`. -/
theorem spectralPinch_fixed_of_commute {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (Y : Matrix m m ℂ) (hY : ∀ μ ∈ hA.eigenvalueSet, Commute Y (hA.spectralProj μ)) :
    spectralPinch hA Y = Y := by
  have hterm (u : hA.eigenvalueSet) :
      hA.spectralProj u * Y * hA.spectralProj u = Y * hA.spectralProj u := by
    rw [← (hY u u.property).eq, Matrix.mul_assoc, spectralProj_mul, ite_eq_left rfl]
  rw [spectralPinch_apply, Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.mul_sum,
    hA.isOrthogonalResolution_spectralProj.sum_eq, Matrix.mul_one]

private lemma spectralPinch_cfc_fixed {A : Matrix m m ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    spectralPinch hA (cfc f A) = cfc f A :=
  spectralPinch_fixed_of_commute hA (cfc f A) fun μ _ ↦
    (hA.commute_spectralProj (Commute.refl A) μ).symm.cfc_real f

/-- The spectral pinching map fixes `A`. -/
theorem spectralPinch_self {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    spectralPinch hA A = A := by
  have hid : cfc (id : ℝ → ℝ) A = A := cfc_id ℝ A (isSelfAdjoint_iff.mpr hA)
  have h := spectralPinch_cfc_fixed hA id
  rwa [hid] at h

private lemma spectralPinch_commute_spectralProj {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (X : Matrix m m ℂ) (μ : ℝ) (hμ : μ ∈ hA.eigenvalueSet) :
    Commute (spectralPinch hA X) (hA.spectralProj μ) := by
  lift μ to hA.eigenvalueSet using hμ
  have hl : spectralPinch hA X * hA.spectralProj μ =
      hA.spectralProj μ * X * hA.spectralProj μ := by
    simp [spectralPinch_apply, Finset.sum_mul, Matrix.mul_assoc, spectralProj_mul]
  have hr : hA.spectralProj μ * spectralPinch hA X =
      hA.spectralProj μ * X * hA.spectralProj μ := by
    simp [spectralPinch_apply, Finset.mul_sum, ← Matrix.mul_assoc, spectralProj_mul]
  exact hl.trans hr.symm

/-- The pinched matrix `spectralPinch hA X` commutes with `A`. -/
theorem spectralPinch_commute_self {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (X : Matrix m m ℂ) :
    Commute (spectralPinch hA X) A := by
  have hcomm : Commute (spectralPinch hA X)
      (∑ u : hA.eigenvalueSet, ((u : ℝ) : ℂ) • hA.spectralProj u) :=
    Commute.sum_right _ _ _ fun u _ ↦
      (spectralPinch_commute_spectralProj hA X u.val u.property).smul_right (u.val : ℂ)
  rwa [← hA.isOrthogonalResolution_spectralProj.hom_apply, ← hA.eq_hom] at hcomm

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
    calc (M * (hA.spectralProj μ * N * hA.spectralProj μ)).trace
        = ((M * (hA.spectralProj μ * N)) * hA.spectralProj μ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (hA.spectralProj μ * (M * (hA.spectralProj μ * N))).trace :=
          Matrix.trace_mul_comm ..
      _ = (hA.spectralProj μ * M * hA.spectralProj μ * N).trace := by
          simp only [Matrix.mul_assoc]
  calc (X * Y).trace = (X * spectralPinch hA Y).trace := by rw [hY]
    _ = (spectralPinch hA X * Y).trace := h1 X Y

/-- **Pinching inequality for `spectralPinch` on arbitrary positive semidefinite
matrices.** This is the case of the spectral projections in
`Matrix.PosSemidef.le_card_smul_sum_mul_mul` (Wolf Equation (8.56)). -/
theorem spectralPinch_pinching_le {A : Matrix m m ℂ} (hA : A.IsHermitian)
    {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    ρ ≤ (hA.eigenvalueSet.card : ℝ) • spectralPinch hA ρ := by
  rw [spectralPinch_apply, ← Complex.coe_smul, Complex.ofReal_natCast, ← Fintype.card_coe]
  exact hρ.le_card_smul_sum_mul_mul (fun u ↦ hA.isHermitian_spectralProj u)
    hA.isOrthogonalResolution_spectralProj.sum_eq

/-- **Combinatorial distinct-eigenvalue bound for tensor powers.**
The number of distinct eigenvalues of `σ^{⊗n}` on a `d`-dimensional space is at
most `(n + 1)^d`.

Wolf, proof of Theorem "Hiai–Petz", `ch08_distance_measures.tex`, line 620. -/
theorem card_eigenvalueSet_piKronecker_le {σ : Matrix m m ℂ}
    (hσ : σ.PosSemidef) (n : ℕ) :
    (piKronecker_posSemidef (fun _ : Fin n ↦ σ)
      (fun _ ↦ hσ)).isHermitian.eigenvalueSet.card ≤ (n + 1) ^ Fintype.card m := by
  set hσn := (piKronecker_posSemidef (fun _ : Fin n ↦ σ) (fun _ ↦ hσ)).isHermitian
  let U := hσ.isHermitian.eigenvectorUnitary
  let Un : unitaryGroup (Fin n → m) ℂ :=
    ⟨piKronecker fun _ ↦ (U : Matrix m m ℂ), piKronecker_mem_unitaryGroup fun _ ↦ U.property⟩
  let Λ : (Fin n → m) → ℝ := fun ω ↦ ∏ t : Fin n, hσ.isHermitian.eigenvalues (ω t)
  have hdiag : piKronecker (fun _ : Fin n ↦ σ) =
      Un * diagonal (fun ω ↦ (Λ ω : ℂ)) * star (Un : Matrix (Fin n → m) (Fin n → m) ℂ) := by
    have h1 : σ = U * diagonal (fun i ↦ (hσ.isHermitian.eigenvalues i : ℂ)) *
        (U : Matrix m m ℂ)ᴴ := by
      conv_lhs => rw [hσ.isHermitian.spectral_theorem]
      rfl
    simp only [Λ, Complex.ofReal_prod]
    rw [← piKronecker_diagonal fun _ i ↦ (hσ.isHermitian.eigenvalues i : ℂ)]
    change _ = piKronecker _ * _ * (piKronecker _)ᴴ
    rw [conjTranspose_piKronecker, piKronecker_mul, piKronecker_mul, ← h1]
  have hsub_Λ : hσn.eigenvalueSet ⊆ Finset.univ.image Λ := by
    intro μ hμ
    obtain ⟨ω₀, _, rfl⟩ := Finset.mem_image.mp hμ
    have h := spectrum.algebraMap_mem ℂ (hσn.eigenvalues_mem_spectrum_real ω₀)
    generalize hσn.eigenvalues ω₀ = μ at h ⊢
    rw [hdiag, Unitary.spectrum_star_right_conjugate, spectrum_diagonal] at h
    obtain ⟨ω, hω⟩ := h
    exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, Complex.ofReal_injective hω⟩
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
  calc hσn.eigenvalueSet.card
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
  have hdp := quantumRelativeEntropy_map_le_of_ker_le (spectralPinch_isChannel hA.isHermitian)
    hρ hA hsupp
  rwa [spectralPinch_self hA.isHermitian] at hdp

private lemma tendsto_re_trace_mul_log_add_smul_one {X : Matrix m m ℂ} (hX : X.PosSemidef) :
    Tendsto (fun ε : ℝ ↦ (X * CFC.log (X + ε • (1 : Matrix m m ℂ))).trace.re)
      (𝓝[>] 0) (𝓝 ((X * CFC.log X).trace.re)) := by
  have hsum (ε : ℝ) : (X * CFC.log (X + ε • (1 : Matrix m m ℂ))).trace.re =
      ∑ i, hX.isHermitian.eigenvalues i * Real.log (hX.isHermitian.eigenvalues i + ε) := by
    have hX' := hX.isHermitian.isSelfAdjoint
    have hfin (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ X) := X.finite_real_spectrum.continuousOn f
    have hshift : X + ε • (1 : Matrix m m ℂ) = cfc (fun x : ℝ ↦ x + ε) X := by
      rw [cfc_add_const ε (fun x : ℝ ↦ x) X (hfin _) hX', cfc_id' ℝ X,
        Algebra.algebraMap_eq_smul_one]
    rw [hshift, CFC.log, ← cfc_comp' Real.log (fun x : ℝ ↦ x + ε) X
      ((X.finite_real_spectrum.image _).continuousOn _) (hfin _) hX']
    nth_rewrite 1 [← cfc_id' ℝ X]
    rw [← cfc_mul _ _ X (hfin _) (hfin _)]
    exact hX.isHermitian.re_trace_cfc _
  simp_rw [hsum]
  have h0 : (X * CFC.log X).trace.re =
      ∑ i, hX.isHermitian.eigenvalues i * Real.log (hX.isHermitian.eigenvalues i) := by
    simpa using hsum 0
  rw [h0]
  refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
  rcases (hX.eigenvalues_nonneg k).eq_or_lt with hk0 | hkpos
  · simp [← hk0]
  · have hcont : ContinuousAt (fun ε : ℝ ↦ hX.isHermitian.eigenvalues k *
        Real.log (hX.isHermitian.eigenvalues k + ε)) 0 := by
      refine continuousAt_const.mul ((Real.continuousAt_log ?_).comp
        (continuousAt_const.add continuousAt_id))
      simpa using hkpos.ne'
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Upper pinching bound for relative entropy against any Hermitian `A` and
positive semidefinite `ρ`:
`D(ρ ‖ A) ≤ D(T_A(ρ) ‖ A) + log |spec(A)| · Re tr(ρ)`. -/
theorem quantumRelativeEntropy_le_spectralPinch_add_log [Nonempty m]
    {A ρ : Matrix m m ℂ} (hA : A.IsHermitian) (hρ : ρ.PosSemidef) :
    quantumRelativeEntropy ρ A ≤
      quantumRelativeEntropy (spectralPinch hA ρ) A +
        Real.log (hA.eigenvalueSet.card : ℝ) * ρ.trace.re := by
  let T := spectralPinch hA
  let k : ℕ := hA.eigenvalueSet.card
  have hk_pos : 0 < k := Finset.card_pos.mpr (Finset.univ_nonempty.image _)
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hTρ_psd : (T ρ).PosSemidef := (spectralPinch_isChannel hA).map_posSemidef hρ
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
      rw [CFC.log_smul' _ (by positivity) hpd_R.isStrictlyPositive, add_comm,
        Algebra.algebraMap_eq_smul_one]
    rw [hlog_smul] at hlog_le
    have hpair : 0 ≤ (ρ * (CFC.log (T ρ + ε • (1 : Matrix m m ℂ)) +
        Real.log (k : ℝ) • (1 : Matrix m m ℂ) -
          CFC.log (ρ + ε • (1 : Matrix m m ℂ)))).trace.re :=
      (Complex.le_def.mp (hρ.trace_mul_nonneg (Matrix.le_iff.mp hlog_le))).1
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_add,
      trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul] at hpair
    have hcomm_proj : ∀ μ ∈ hA.eigenvalueSet,
        Commute (CFC.log (T ρ + ε • (1 : Matrix m m ℂ))) (hA.spectralProj μ) :=
      fun μ hμ ↦ by
      have hc : Commute (T ρ + ε • (1 : Matrix m m ℂ)) (hA.spectralProj μ) :=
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
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef)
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
    have hk_pos : (0 : ℝ) < (hσn.eigenvalueSet.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.univ_nonempty.image _))
    have hk_le : (hσn.eigenvalueSet.card : ℝ) ≤ ((n : ℝ) + 1) ^ Fintype.card m := by
      exact_mod_cast card_eigenvalueSet_piKronecker_le hσ n
    have hlog_le : Real.log (hσn.eigenvalueSet.card : ℝ) ≤
        (Fintype.card m : ℝ) * Real.log ((n : ℝ) + 1) := by
      calc Real.log (hσn.eigenvalueSet.card : ℝ)
          ≤ Real.log (((n : ℝ) + 1) ^ Fintype.card m) := Real.log_le_log hk_pos hk_le
        _ = (Fintype.card m : ℝ) * Real.log ((n : ℝ) + 1) := Real.log_pow _ _
    linarith

/-- **Asymptotic Hiai–Petz limit (Wolf, Equation (8.49)).**
`(1 / n) D(T_n(ρ^{⊗n}) ‖ σ^{⊗n}) → D(ρ ‖ σ)` as `n → ∞`.

Wolf, Equation (8.49), `Notes/WolfNoteTexSource/ch08_distance_measures.tex`,
lines 623–626. -/
theorem tendsto_hiai_petz {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef)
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
  have hhp := fun n ↦ hiai_petz hρ hρ1 hσ hsupp n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hdiv := mul_le_mul_of_nonneg_left (hhp n).2 (inv_nonneg.mpr hn_pos.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hdiv
    have hrearr : (n : ℝ)⁻¹ * ((Fintype.card m : ℝ) * Real.log ((n : ℝ) + 1)) =
        (Fintype.card m : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by ring
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hdiv := mul_le_mul_of_nonneg_left (hhp n).1 (inv_nonneg.mpr hn_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hdiv

end Matrix
