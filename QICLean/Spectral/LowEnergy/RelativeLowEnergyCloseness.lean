/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import QICLean.Analysis.Order.LowEnergyPerturbation
import QICLean.Analysis.Order.WeylMonotonicity

/-!
# Closeness of actual spectral subspaces above their own ground energies

For two actual ordered Hermitian matrices, restricted perturbation bounds on
both closed low-energy spaces give ground-energy comparison and closeness in
both directions. The canonical ground energies and eigenbases are derived from
the matrices. No ground energy, eigenbasis, or spectral comparison is supplied.

**Local fix (window count):** The enlargement uses the actual finite window
count from ALVV, arXiv:1602.08828v2, proof of Lemma 4.5 (`lem:hard-trunc`),
`local_alg_arxiv_v2.tex`, lines 955–968, as corrected in
`docs/paper-gaps/alvv16_hard_truncation_windows.tex`. This is a generic
finite-dimensional consequence of actual restricted residual bounds, not a
construction of a physical hard-truncation residual or a uniform small-cutoff
claim. The original and truncated spaces use their own actual ground energies.

Also includes the merged declarations for:
How many low-energy orthonormal states a gapped Hamiltonian admits.
-/

@[expose] public section

section RelativeLowEnergyClosenessSection

open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

/-- An explicit enlargement satisfies the finite spectral-window budget,
including a ground-energy displacement at most the residual scale. -/
private theorem relative_low_energy_window_budget (E E' η ξ δ : ℝ)
    (hξ : 0 ≤ ξ) (hδ : 0 < δ) (hE : E ≤ E' + ξ) :
    let N : ℕ := ⌈η / (2 * ξ)⌉₊
    let η' := η + ξ + 2 * ξ * Real.sqrt ((N : ℝ) / δ)
    E + η ≤ E' + η' ∧
      (N : ℝ) * (ξ + ξ) ^ 2 ≤ δ * ((E' + η') - (E + η) + ξ) ^ 2 := by
  intro N η'
  have hratio : 0 ≤ (N : ℝ) / δ := div_nonneg (Nat.cast_nonneg N) hδ.le
  have hw : 0 ≤ 2 * ξ * Real.sqrt ((N : ℝ) / δ) := by positivity
  have hsep : E + η ≤ E' + η' := by dsimp only [η']; linarith
  have hden : 2 * ξ * Real.sqrt ((N : ℝ) / δ) ≤
      (E' + η') - (E + η) + ξ := by dsimp only [η']; linarith
  have hsquare := pow_le_pow_left₀ hw hden 2
  have hid : δ * (2 * ξ * Real.sqrt ((N : ℝ) / δ)) ^ 2 =
      (N : ℝ) * (ξ + ξ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hratio]
    field_simp [hδ.ne']
    ring
  exact ⟨hsep, hid.symm.trans_le (mul_le_mul_of_nonneg_left hsquare hδ.le)⟩

namespace Matrix.IsHermitian

/-- Actual closed low-energy spectral spaces are close in both directions after
an explicit enlargement of the relative energy cutoff. The last canonically
ordered eigenvalues give the actual ground energies internally; all bases are
canonical bases of the given matrices. Repeated eigenvalues are allowed.

Source: ALVV, arXiv:1602.08828v2, `lem:hard-trunc`, lines 955–968; this is the
relative-ground-energy consequence with the corrected finite window count.
The actual physical residual estimates remain separate hypotheses. -/
theorem groundEnergy_compare_and_isCloseTo_spectralSpanLE_of_norm_domRestrict_le
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H F : Matrix n n ℂ} (hH : H.IsHermitian) (hF : F.IsHermitian)
    (hFH : F ≤ H) (η ξ δ : ℝ) (hη : 0 < η) (hξ : 0 < ξ) (hδ : 0 < δ) :
    let jmin : Fin (Fintype.card n) :=
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos (by decide)⟩
    let bH := (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
      finrank_euclideanSpace
    let bF := (isSymmetric_toEuclideanLin_iff.mpr hF).eigenvectorBasis
      finrank_euclideanSpace
    let E := hH.eigenvalues₀ jmin
    let E' := hF.eigenvalues₀ jmin
    let η' := η + ξ + 2 * ξ * Real.sqrt ((⌈η / (2 * ξ)⌉₊ : ℝ) / δ)
    ‖((toEuclideanCLM (n := n) (𝕜 := ℂ)) H -
        (toEuclideanCLM (n := n) (𝕜 := ℂ)) F).domRestrict
      (Submodule.spectralSpanLE bH hH.eigenvalues₀ (E + η))‖ ≤ ξ →
    ‖((toEuclideanCLM (n := n) (𝕜 := ℂ)) H -
        (toEuclideanCLM (n := n) (𝕜 := ℂ)) F).domRestrict
      (Submodule.spectralSpanLE bF hF.eigenvalues₀ (E + η))‖ ≤ ξ →
    E' ≤ E ∧ E ≤ E' + ξ ∧
      Submodule.IsCloseTo δ
        (Submodule.spectralSpanLE bF hF.eigenvalues₀ (E' + η'))
        (Submodule.spectralSpanLE bH hH.eigenvalues₀ (E + η)) ∧
      Submodule.IsCloseTo δ
        (Submodule.spectralSpanLE bH hH.eigenvalues₀ (E + η'))
        (Submodule.spectralSpanLE bF hF.eigenvalues₀ (E' + η)) := by
  intro jmin bH bF E E' η' hresH hresF
  classical
  let D : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    (toEuclideanCLM (n := n) (𝕜 := ℂ)) H - (toEuclideanCLM (n := n) (𝕜 := ℂ)) F
  have hj (j : Fin (Fintype.card n)) : j ≤ jmin := by
    change j.val ≤ Fintype.card n - 1
    omega
  have hE (j : Fin (Fintype.card n)) : E ≤ hH.eigenvalues₀ j :=
    hH.eigenvalues₀_antitone (hj j)
  have hE' (j : Fin (Fintype.card n)) : E' ≤ hF.eigenvalues₀ j :=
    hF.eigenvalues₀_antitone (hj j)
  have hgroundLower : E' ≤ E := hF.eigenvalues₀_mono hH hFH jmin
  have hgroundUpper : E ≤ E' + ξ :=
    hH.eigenvalues₀_le_add_of_norm_domRestrict_low_le hF (E + η) ξ hresF jmin
      (by change E' ≤ E + η; linarith)
  have hdiagH (j : Fin (Fintype.card n)) :
      toEuclideanLin H (bH j) = (hH.eigenvalues₀ j : ℂ) • bH j :=
    (isSymmetric_toEuclideanLin_iff.mpr hH).apply_eigenvectorBasis
      finrank_euclideanSpace j
  have hdiagF (j : Fin (Fintype.card n)) :
      toEuclideanLin F (bF j) = (hF.eigenvalues₀ j : ℂ) • bF j :=
    (isSymmetric_toEuclideanLin_iff.mpr hF).apply_eigenvectorBasis
      finrank_euclideanSpace j
  have hpertH (v : EuclideanSpace ℂ n)
      (hv : v ∈ Submodule.spectralSpanLE bH hH.eigenvalues₀ (E + η)) :
      ‖toEuclideanLin H v - toEuclideanLin F v‖ ≤ ξ * ‖v‖ := by
    have h := (D.domRestrict
      (Submodule.spectralSpanLE bH hH.eigenvalues₀ (E + η))).le_opNorm ⟨v, hv⟩
    exact h.trans (mul_le_mul_of_nonneg_right hresH (norm_nonneg v))
  have hpertF (v : EuclideanSpace ℂ n)
      (hv : v ∈ Submodule.spectralSpanLE bF hF.eigenvalues₀ (E' + η)) :
      ‖toEuclideanLin F v - toEuclideanLin H v‖ ≤ ξ * ‖v‖ := by
    have hsubset : Submodule.spectralSpanLE bF hF.eigenvalues₀ (E' + η) ≤
        Submodule.spectralSpanLE bF hF.eigenvalues₀ (E + η) := by
      apply Submodule.span_mono
      rintro _ ⟨j, hj', rfl⟩
      exact ⟨j, le_trans (show hF.eigenvalues₀ j ≤ E' + η from hj')
        (by linarith : E' + η ≤ E + η), rfl⟩
    have h := (D.domRestrict
      (Submodule.spectralSpanLE bF hF.eigenvalues₀ (E + η))).le_opNorm
        ⟨v, hsubset hv⟩
    rw [norm_sub_rev]
    exact h.trans (mul_le_mul_of_nonneg_right hresF (norm_nonneg v))
  obtain ⟨hsep, hbudget⟩ := relative_low_energy_window_budget E E' η ξ δ hξ.le hδ hgroundUpper
  obtain ⟨hsep', hbudget'⟩ := relative_low_energy_window_budget E' E η ξ δ hξ.le hδ
    (hgroundLower.trans (le_add_of_nonneg_right hξ.le))
  have hcount : (E + η - E) / (2 * ξ) = η / (2 * ξ) := by ring
  have hcount' : (E' + η - E') / (2 * ξ) = η / (2 * ξ) := by ring
  refine ⟨hgroundLower, hgroundUpper, ?_, ?_⟩
  · exact Submodule.isCloseTo_spectralSpanLE_of_perturbation
      bH bF hH.eigenvalues₀ hF.eigenvalues₀ hdiagH hdiagF hpertH hξ
      (fun j _ ↦ hE j) (by linarith) hsep (by simpa only [hcount] using hbudget)
  · exact Submodule.isCloseTo_spectralSpanLE_of_perturbation
      bF bH hF.eigenvalues₀ hH.eigenvalues₀ hdiagF hdiagH hpertF hξ
      (fun j _ ↦ hE' j) (by linarith) hsep' (by simpa only [hcount'] using hbudget')

end Matrix.IsHermitian

end RelativeLowEnergyClosenessSection

section StateCountSection

open Matrix
open scoped InnerProductSpace

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "T" => toEuclideanCLM (𝕜 := ℂ)

/-- For an orthogonal projection `P`, `⟨v, P v⟩` is real and equal to `‖P v‖²`. -/
theorem inner_toEuclideanCLM_eq_inner_self {P : Matrix ι ι ℂ} (hP : IsStarProjection P)
    (v : EuclideanSpace ℂ ι) : ⟪v, T P v⟫_ℂ = ⟪T P v, T P v⟫_ℂ := by
  have h := hP.map (toEuclideanCLM (n := ι) (𝕜 := ℂ))
  calc ⟪v, T P v⟫_ℂ = ⟪v, (T P * T P) v⟫_ℂ := by rw [h.isIdempotentElem.eq]
    _ = ⟪ContinuousLinearMap.adjoint (T P) v, T P v⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    _ = ⟪T P v, T P v⟫_ℂ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, h.isSelfAdjoint.star_eq]

/-- For an orthogonal projection `P`, `re ⟨v, P v⟩ = ‖P v‖²`. -/
theorem re_inner_toEuclideanCLM_eq_norm_sq {P : Matrix ι ι ℂ} (hP : IsStarProjection P)
    (v : EuclideanSpace ℂ ι) : (⟪v, T P v⟫_ℂ).re = ‖T P v‖ ^ 2 := by
  rw [inner_toEuclideanCLM_eq_inner_self hP, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **Bessel's inequality against a projection.** For an orthogonal projection `P` and an
orthonormal family `φ`, `∑_{k ∈ s} ‖P φ_k‖² ≤ re tr P`. -/
theorem sum_norm_sq_le_re_trace {P : Matrix ι ι ℂ} (hP : IsStarProjection P) {κ : Type*}
    {φ : κ → EuclideanSpace ℂ ι} (hφ : Orthonormal ℂ φ) (s : Finset κ) :
    ∑ k ∈ s, ‖T P (φ k)‖ ^ 2 ≤ (trace P).re := by
  have h := hP.map (toEuclideanCLM (n := ι) (𝕜 := ℂ))
  set e : ι → EuclideanSpace ℂ ι := fun j ↦ EuclideanSpace.single j 1
  -- The `j`-th coordinate of `P φ_k` is `⟨P e_j, φ_k⟩`.
  have hcoord : ∀ k j, ‖(T P (φ k)) j‖ = ‖⟪φ k, T P (e j)⟫_ℂ‖ := fun k j ↦ by
    have : (T P (φ k)) j = ⟪e j, T P (φ k)⟫_ℂ := by
      simp [e, EuclideanSpace.inner_single_left]
    rw [this, norm_inner_symm, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, h.isSelfAdjoint.star_eq, norm_inner_symm]
  have hdiag : ∀ j, ‖T P (e j)‖ ^ 2 = (P j j).re := fun j ↦ by
    rw [← re_inner_toEuclideanCLM_eq_norm_sq hP, EuclideanSpace.inner_single_left,
      ofLp_toEuclideanCLM]
    simp [e, Matrix.mulVec_single]
  calc ∑ k ∈ s, ‖T P (φ k)‖ ^ 2
      = ∑ k ∈ s, ∑ j, ‖⟪φ k, T P (e j)⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoord]
    _ = ∑ j, ∑ k ∈ s, ‖⟪φ k, T P (e j)⟫_ℂ‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, ‖T P (e j)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ Orthonormal.sum_inner_products_le _ hφ
    _ = (trace P).re := by
        simp only [hdiag, trace, diag_apply, Complex.re_sum]

/-- **Low-energy orthonormal states and the ground projection.** Let `P` be an orthogonal
projection and `H` a matrix with `H − E₀ ≥ ΔE (1 − P)` for some `ΔE > 0`, in the form
`ΔE (‖v‖² − re⟨v, P v⟩) ≤ re⟨v, H v⟩ − E₀ ‖v‖²` for every `v`. If `φ` is an orthonormal family
whose members `φ_k`, `k ∈ s`, have energy `re⟨φ_k, H φ_k⟩ ≤ E₀ + θ ΔE`, then
`(1 − θ) · #s ≤ re tr P`. Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 722–730,
for the energy under `H`; documented in `docs/paper-gaps/hastings05_final_state_count.tex`. -/
theorem one_sub_mul_card_le_re_trace {H P : Matrix ι ι ℂ} (hP : IsStarProjection P)
    {E₀ ΔE θ : ℝ} (hΔ : 0 < ΔE)
    (hgap : ∀ v : EuclideanSpace ℂ ι,
      ΔE * (‖v‖ ^ 2 - (⟪v, T P v⟫_ℂ).re) ≤ (⟪v, T H v⟫_ℂ).re - E₀ * ‖v‖ ^ 2)
    {κ : Type*} {φ : κ → EuclideanSpace ℂ ι} (hφ : Orthonormal ℂ φ) (s : Finset κ)
    (hE : ∀ k ∈ s, (⟪φ k, T H (φ k)⟫_ℂ).re ≤ E₀ + θ * ΔE) :
    (1 - θ) * s.card ≤ (trace P).re := by
  have hk : ∀ k ∈ s, 1 - θ ≤ ‖T P (φ k)‖ ^ 2 := fun k hks ↦ by
    have h1 := hgap (φ k)
    rw [hφ.1 k, re_inner_toEuclideanCLM_eq_norm_sq hP] at h1
    have h2 := hE k hks
    have : ΔE * (1 - θ) ≤ ΔE * ‖T P (φ k)‖ ^ 2 := by linarith
    exact le_of_mul_le_mul_left this hΔ
  calc (1 - θ) * s.card = ∑ _k ∈ s, (1 - θ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ s, ‖T P (φ k)‖ ^ 2 := Finset.sum_le_sum hk
    _ ≤ (trace P).re := sum_norm_sq_le_re_trace hP hφ s

/-- **At most `2n` final states.** Under the gap hypothesis of `one_sub_mul_card_le_re_trace`,
an orthonormal family of states of energy at most `E₀ + ΔE/2` has at most `2 re tr P`
members, twice the number of ground states. Hastings, arXiv:cond-mat/0508554v3,
`proj3new.tex`, lines 722–730. -/
theorem card_le_two_mul_re_trace {H P : Matrix ι ι ℂ} (hP : IsStarProjection P)
    {E₀ ΔE : ℝ} (hΔ : 0 < ΔE)
    (hgap : ∀ v : EuclideanSpace ℂ ι,
      ΔE * (‖v‖ ^ 2 - (⟪v, T P v⟫_ℂ).re) ≤ (⟪v, T H v⟫_ℂ).re - E₀ * ‖v‖ ^ 2)
    {κ : Type*} {φ : κ → EuclideanSpace ℂ ι} (hφ : Orthonormal ℂ φ) (s : Finset κ)
    (hE : ∀ k ∈ s, (⟪φ k, T H (φ k)⟫_ℂ).re ≤ E₀ + ΔE / 2) :
    (s.card : ℝ) ≤ 2 * (trace P).re := by
  have := one_sub_mul_card_le_re_trace hP hΔ hgap hφ s (θ := 1 / 2)
    fun k hk ↦ by linarith [hE k hk]
  linarith

end Matrix

end StateCountSection
