/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import QICLean.Algebra.Cohomology.PermutationCochains
import Mathlib.Tactic.TypeStar

/-!
# Finite-group permutation two-cocycles

This file proves the finite-group power-trivialization lemma `lemma:G_cocycle` of
arXiv:2502.20257 (lines 5931--5948) directly on Mathlib's
`groupCohomology.cocycles₂ (PermutationCochains.representation G X ℂˣ)`,
`groupCohomology.d₁₂`, and `groupCohomology.H2`.

For a permutation two-cocycle `F ∈ groupCohomology.cocycles₂ (representation G X ℂˣ)`
attached to an action of a finite group `G` on a set `X` of labels, with label coordinates
`Ωˣ_{g,h} = twoCochainEquiv.symm F x g h`, it constructs the regular-action matrices

`Xˣ_g |k⟩ = Ω^{k⁻¹ • x}_{g,k} |gk⟩`

and uses their determinants to prove that `|G| • F = d₁₂ (determinantCochain F)`, hence
`|G| • H2π _ F = 0` in `H²(G, X → ℂˣ)`. No transitivity or finiteness assumption is imposed
on `X`.

**Local fix (determinant numerator):** The determinant display in the source repeats
`det Xˣ_g`. Taking determinants of the preceding operator identity gives
`det X^{h • x}_g det Xˣ_h`. See
`docs/paper-gaps/fbc25_generalized_cocycle_determinant_typo.tex`.

## Main definitions

* `PermutationCochains.regularMatrix`: the regular-action matrix `Xˣ_g`.
* `PermutationCochains.determinantCochain`: the permutation one-cochain `χˣ_g = det Xˣ_g`.

## Main results

* `PermutationCochains.regularMatrix_mul`: `X^{h • x}_g Xˣ_h = Ωˣ_{g,h} Xˣ_{gh}`.
* `PermutationCochains.nsmul_card_eq_d₁₂_apply`,
  `PermutationCochains.nsmul_card_eq_d₁₂`: `|G| • F = d₁₂ (determinantCochain F)`.
* `PermutationCochains.card_nsmul_H2π_eq_zero`: `|G| • H2π _ F = 0` in
  `groupCohomology.H2 (representation G X ℂˣ)`.
-/

@[expose] public section

namespace PermutationCochains

variable {G : Type} {X : Type*} [Group G] [MulAction G X]

/-- The regular-action matrix from arXiv:2502.20257, `lemma:G_cocycle`:

`Xˣ_g |k⟩ = Ω^{k⁻¹ • x}_{g,k} |gk⟩`.

Rows and columns are indexed by `G`; thus the entry in row `i` and column `k` is nonzero
exactly when `i = gk`. -/
noncomputable def regularMatrix (F : G × G → representation G X ℂˣ) (g : G) (x : X) :
    Matrix G G ℂ := by
  classical
  exact fun i k ↦ if i = g * k then ((twoCochainEquiv.symm F (k⁻¹ • x) g k : ℂˣ) : ℂ) else 0

/-- The nonzero entry of a permutation-cocycle regular-action matrix. -/
theorem regularMatrix_apply_of_eq (F : G × G → representation G X ℂˣ) (g i k : G) (x : X)
    (hi : i = g * k) :
    regularMatrix F g x i k = ((twoCochainEquiv.symm F (k⁻¹ • x) g k : ℂˣ) : ℂ) := by
  classical
  simp [regularMatrix, hi]

/-- Every other entry of a permutation-cocycle regular-action matrix vanishes. -/
theorem regularMatrix_apply_of_ne (F : G × G → representation G X ℂˣ) (g i k : G) (x : X)
    (hi : i ≠ g * k) : regularMatrix F g x i k = 0 := by
  classical
  simp [regularMatrix, hi]

/-- The permutation factor in the regular-action matrix. The inverse is forced by Mathlib's
row-to-column convention for permutation matrices. -/
noncomputable def regularPermutationMatrix (g : G) : Matrix G G ℂ := by
  classical
  exact Equiv.Perm.permMatrix ℂ (Equiv.mulLeft g⁻¹)

/-- The diagonal coefficient factor in the regular-action matrix. -/
noncomputable def regularDiagonal (F : G × G → representation G X ℂˣ) (g : G) (x : X) :
    Matrix G G ℂ := by
  classical
  exact Matrix.diagonal (fun k ↦ ((twoCochainEquiv.symm F (k⁻¹ • x) g k : ℂˣ) : ℂ))

/-- The regular-action matrix is a permutation matrix times its diagonal coefficient
matrix. -/
theorem regularMatrix_eq_permutation_mul_diagonal [Fintype G]
    (F : G × G → representation G X ℂˣ) (g : G) (x : X) :
    regularMatrix F g x = regularPermutationMatrix g * regularDiagonal F g x := by
  classical
  ext i k
  by_cases hi : i = g * k
  · subst i
    simp [regularMatrix, regularPermutationMatrix, regularDiagonal, Matrix.mul_apply]
  · have hi' : g⁻¹ * i ≠ k := by
      intro hik
      apply hi
      calc
        i = g * (g⁻¹ * i) := by simp
        _ = g * k := by rw [hik]
    simp [regularMatrix, regularPermutationMatrix, regularDiagonal, Matrix.mul_apply, hi, hi']

/-- The two-cocycle equation gives the projective multiplication law for the regular-action
matrices:

`X^{h • x}_g Xˣ_h = Ωˣ_{g,h} Xˣ_{gh}`.

This is arXiv:2502.20257, `lemma:G_cocycle`, lines 5941--5943. -/
theorem regularMatrix_mul [Fintype G] {F : G × G → representation G X ℂˣ}
    (hF : F ∈ groupCohomology.cocycles₂ (representation G X ℂˣ)) (x : X) (g h : G) :
    regularMatrix F g (h • x) * regularMatrix F h x =
      ((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ) • regularMatrix F (g * h) x := by
  classical
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_eq_single (h * k)]
  · rw [regularMatrix_apply_of_eq F h (h * k) k x rfl]
    change regularMatrix F g (h • x) i (h * k) *
        ((twoCochainEquiv.symm F (k⁻¹ • x) h k : ℂˣ) : ℂ) =
      ((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ) * regularMatrix F (g * h) x i k
    by_cases hi : i = g * (h * k)
    · rw [regularMatrix_apply_of_eq F g i (h * k) (h • x) hi,
        regularMatrix_apply_of_eq F (g * h) i k x (by simpa only [mul_assoc] using hi)]
      have hcocycle := congrArg Units.val ((mem_cocycles₂_iff_label F).1 hF (k⁻¹ • x) g h k)
      push_cast at hcocycle
      simpa [mul_inv_rev, mul_smul] using hcocycle
    · rw [regularMatrix_apply_of_ne F g i (h * k) (h • x) hi,
        regularMatrix_apply_of_ne F (g * h) i k x (by simpa only [mul_assoc] using hi)]
      simp
  · intro j hj
    rw [regularMatrix_apply_of_ne F h j k x hj]
    simp

/-- The determinant of a regular-action matrix, defined without exposing a choice of decidable
equality on `G`. -/
noncomputable def regularDeterminant [Fintype G] (F : G × G → representation G X ℂˣ)
    (g : G) (x : X) : ℂ := by
  classical
  exact (regularMatrix F g x).det

/-- Every regular-action matrix has nonzero determinant. The proof uses the
permutation-times-diagonal factorization from the source construction. -/
theorem regularDeterminant_ne_zero [Fintype G] (F : G × G → representation G X ℂˣ)
    (g : G) (x : X) : regularDeterminant F g x ≠ 0 := by
  classical
  change (regularMatrix F g x).det ≠ 0
  rw [regularMatrix_eq_permutation_mul_diagonal, Matrix.det_mul]
  simp only [regularPermutationMatrix, regularDiagonal, Matrix.det_permutation,
    Matrix.det_diagonal]
  apply mul_ne_zero
  · exact_mod_cast Units.ne_zero (Equiv.Perm.sign (Equiv.mulLeft g⁻¹))
  · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦
      Units.ne_zero (twoCochainEquiv.symm F (k⁻¹ • x) g k)

/-- The permutation determinant one-cochain from arXiv:2502.20257, `lemma:G_cocycle`:
`χˣ_g = det Xˣ_g`. -/
noncomputable def determinantCochain [Fintype G] (F : G × G → representation G X ℂˣ) :
    G → representation G X ℂˣ :=
  oneCochainEquiv (fun g x ↦
    Units.mk0 (regularDeterminant F g x) (regularDeterminant_ne_zero F g x))

/-- Apply form of finite-group power trivialization:

`(Ωˣ_{g,h})^|G| = (d₁₂ χ)ˣ_{g,h}` for `χˣ_g = det Xˣ_g`.

This is arXiv:2502.20257, `lemma:G_cocycle`. The determinant numerator is the locally
corrected `det X^{h • x}_g det Xˣ_h`. -/
theorem nsmul_card_eq_d₁₂_apply [Fintype G] {F : G × G → representation G X ℂˣ}
    (hF : F ∈ groupCohomology.cocycles₂ (representation G X ℂˣ)) (x : X) (g h : G) :
    twoCochainEquiv.symm F x g h ^ Fintype.card G =
      twoCochainEquiv.symm
        (groupCohomology.d₁₂ (representation G X ℂˣ) (determinantCochain F)) x g h := by
  classical
  rw [twoCochainEquiv_symm_d₁₂]
  simp only [determinantCochain, Equiv.symm_apply_apply]
  apply Units.ext
  change ((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ) ^ Fintype.card G =
    (regularDeterminant F g (h • x) * regularDeterminant F h x) /
      regularDeterminant F (g * h) x
  have hdet := congrArg Matrix.det (regularMatrix_mul hF x g h)
  rw [Matrix.det_mul, Matrix.det_smul] at hdet
  change regularDeterminant F g (h • x) * regularDeterminant F h x =
    ((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ) ^ Fintype.card G *
      regularDeterminant F (g * h) x at hdet
  apply (eq_div_iff (regularDeterminant_ne_zero F (g * h) x)).2
  exact hdet.symm

/-- For a finite group, the `|G|`-multiple of every permutation two-cocycle is the coboundary
of its determinant one-cochain: `|G| • F = d₁₂ (determinantCochain F)`.

This is arXiv:2502.20257, `lemma:G_cocycle`. -/
theorem nsmul_card_eq_d₁₂ [Fintype G] {F : G × G → representation G X ℂˣ}
    (hF : F ∈ groupCohomology.cocycles₂ (representation G X ℂˣ)) :
    Fintype.card G • F =
      groupCohomology.d₁₂ (representation G X ℂˣ) (determinantCochain F) := by
  apply twoCochainEquiv.symm.injective
  funext x g h
  rw [twoCochainEquiv_symm_nsmul]
  exact nsmul_card_eq_d₁₂_apply hF x g h

/-- In Mathlib's `H²(G, X → ℂˣ)`, the `|G|`-multiple of every class vanishes for a finite
group (`nsmul_card_eq_d₁₂`). -/
theorem card_nsmul_H2π_eq_zero [Fintype G] {X : Type} [MulAction G X]
    (F : groupCohomology.cocycles₂ (representation G X ℂˣ)) :
    Fintype.card G • groupCohomology.H2π (representation G X ℂˣ) F = 0 := by
  rw [← map_nsmul, groupCohomology.H2π_eq_zero_iff]
  exact ⟨determinantCochain F.val, (nsmul_card_eq_d₁₂ F.property).symm⟩

end PermutationCochains
