/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.Spectral.Gap.IntervalGap

/-!
# From one open chain to every sufficiently long periodic chain

A single two-site positive contraction defines both the open and the periodic chain.
The spectrum of its Hamiltonian on `m + 1` open sites suffices to test a uniform gap on all
rings of at least `m + 1` sites. The interaction may have any finite site dimension.

Placing an open-chain Hamiltonian in a larger ring is a unital algebra homomorphism, so
the spectrum of the placed operator is contained in the original spectrum.
-/

@[expose] public section

open Matrix ProjectionGeometry
open scoped MatrixOrder ComplexOrder InnerProductSpace

namespace ManyBody.Interaction

variable {α : Type*} [Fintype α] [DecidableEq α] {N m : ℕ} [NeZero N]

private theorem spectrum_term_subset {R : ℕ} (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hR : R ≤ N) (i : Fin N) :
    spectrum ℂ ((translationInvariant N h).term i) ⊆ spectrum ℂ h := by
  rw [translationInvariant_term_of_le h hR]
  exact AlgHom.spectrum_apply_subset (R := ℂ)
    (placeAlongHom (X := fun _ : Fin N ↦ α) (ringWindow hR i)) h

private theorem form_le_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A ≤ 1) (v : EuclideanSpace ℂ ι) :
    IntervalGap.form (toEuclideanLin A) v v ≤ ‖v‖ ^ 2 := by
  have he := (isPositive_toEuclideanLin_iff.mpr
    (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hA))).re_inner_nonneg_left v
  have hone : toEuclideanLin (1 : Matrix ι ι ℂ) = 1 :=
    map_one (toLpLinAlgEquiv (R := ℂ) (n := ι) 2)
  rw [map_sub, hone, LinearMap.sub_apply, one_apply_eq_self, inner_sub_left,
    map_sub, inner_self_eq_norm_sq] at he
  exact sub_nonneg.mp he

/-- Nearest-neighbor translates of a positive contraction satisfy the hypotheses of the
interval criterion, including commutation across the cut of the ring. -/
theorem isChain_translationInvariant {h : Matrix (Fin 2 → α) (Fin 2 → α) ℂ}
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (hN : 2 ≤ N) :
    IntervalGap.IsChain (fun s : ZMod N ↦
      toEuclideanLin ((translationInvariant N h).term ((ZMod.finEquiv N).symm s))) := by
  refine ⟨fun _ ↦ isPositive_toEuclideanLin_iff.mpr
    (nonneg_iff_posSemidef.mp (translationInvariant_term_nonneg h₀ _)), ?_, ?_⟩
  · intro s v
    apply form_le_norm_sq
    exact (translationInvariant_term_mono h₁ _).trans_eq (translationInvariant_term_one hN _)
  · intro d hd hd' s
    exact (commute_translationInvariant_term_finEquiv_symm_add_of_le h h hd hd' s).map
      (toLpLinAlgEquiv 2)

/-- **Open-to-periodic spectral gap.** The only spectral hypothesis is on the open
`m + 1`-site Hamiltonian. When `γ > intervalGapThreshold m`, all periodic Hamiltonians of
length `N ≥ m + 1` have a uniform positive lower bound above zero. -/
theorem gap_translationInvariant_of_chainTranslates {h : Matrix (Fin 2 → α) (Fin 2 → α) ℂ}
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (hm : 1 ≤ m) (hN : m < N) {γ : ℝ}
    (hg : ∀ μ ∈ spectrum ℂ (chainTranslates 2 (m + 1) h).hamiltonian,
      μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∀ μ ∈ spectrum ℂ (translationInvariant N h).hamiltonian,
      μ = 0 ∨ (intervalGapBound m γ : ℂ) ≤ μ := by
  intro μ hμ
  have hc := isChain_translationInvariant h₀ h₁ (N := N) (by omega)
  refine cyclic_gap_of_window_gaps hc hm hN ?_ μ ?_
  · intro s z hz
    rw [cyclicWindowSum_toEuclideanLin_translationInvariant_term h (by decide) (by omega),
      hasEigenvalue_toEuclideanLin_iff_mem_spectrum] at hz
    apply hg
    exact spectrum_term_subset (chainTranslates 2 (m + 1) h).hamiltonian
      (N := N) (by omega) ((ZMod.finEquiv N).symm s) hz
  · rw [sum_toEuclideanLin_translationInvariant_term_finEquiv_symm,
      hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
    exact hμ

/-- Gap in the library's ground-space formulation. A common kernel vector on the
ring ensures that zero really is its ground energy. -/
theorem isGapped_translationInvariant_of_chainTranslates
    {h : Matrix (Fin 2 → α) (Fin 2 → α) ℂ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1)
    (hm : 1 ≤ m) (hN : m < N) (hff : (translationInvariant N h).zeroSpace ≠ ⊥) {γ : ℝ}
    (hg : IsGapped (chainTranslates 2 (m + 1) h).hamiltonian 0 γ) :
    IsGapped (translationInvariant N h).hamiltonian 0 (intervalGapBound m γ) := by
  rw [isGapped_iff_spectrum] at hg ⊢
  rw [zeroSpace_eq_groundSpace
    (fun i ↦ nonneg_iff_posSemidef.mp (translationInvariant_term_nonneg h₀ i))] at hff
  refine ⟨hff, ?_⟩
  simp only [Complex.ofReal_zero, zero_add] at hg ⊢
  exact gap_translationInvariant_of_chainTranslates h₀ h₁ hm hN hg.2

end ManyBody.Interaction
