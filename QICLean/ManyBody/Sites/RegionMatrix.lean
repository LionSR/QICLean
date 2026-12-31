/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Config
public import QICLean.Algebra.PartialTrace
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Regional matrices of a system of sites

A finite family of local basis types describes a finite tensor product in its
product basis. The regional matrix of an operator on a region is the ordinary partial trace after
splitting a configuration into its restrictions to the region and its complement.
Local dimensions may vary, and empty regions are allowed.

The coordinate construction uses `Equiv.piEquivPiSubtypeProd`. All positivity and
normalization properties follow from the existing matrix partial trace.

## Main results

* `ManyBody.regionMatrix_posSemidef`, `ManyBody.trace_regionMatrix`.
* `ManyBody.sum_cutEquiv` — a sum over configurations, split along a cut.
* `ManyBody.regionMatrix_add`, `ManyBody.regionMatrix_smul`,
  `ManyBody.regionMatrix_conjTranspose`.
* `ManyBody.sum_piecewise_eq_trace`, `ManyBody.eq_zero_of_regionMatrix_eq` — exchanging two
  configurations on a region, and the algebraic core of the no-cloning argument.

## References

* Wolf, *Quantum Channels & Operations*, Chapter 1, partial traces.
* OpenAI, *A two-dimensional area law from a global spectral gap* (2026),
  Lemma 11.1 (`geometry:cancellation`). The finite-product constructions and
  proofs here are independently written; no OpenAI Lean code is copied.

The section `Linear` is moved from FTQCLean, `FTQCLean/Quantum/Register/RegionMatrix.lean` and
`Quantum/Code/Singleton.lean` at commit `951350f2a7` (Apache-2.0); the lemmas of
`Singleton.lean` move from the namespace `QCode` to `ManyBody`, and `piecewise_cut_symm` is
renamed `piecewise_cutEquiv_symm`.
-/

@[expose] public section

/-
Source: September 24, 2026.
Independently formalized; no upstream Lean proof text reused.
Manuscript: preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/
build/sections/10-geometry.tex
Labels: geometry:cancellation.
-/

open scoped BigOperators Matrix ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (β : V → Type*)

omit [Fintype V] in
/-- The sites outside a region split into a disjoint second region and the sites outside
their union. -/
def complementUnionEquiv (R T : Finset V) (h : Disjoint R T) :
    ComplConfig β R ≃ RegionConfig β T × ComplConfig β (R ∪ T) where
  toFun x := (fun v ↦ x ⟨v, fun hv ↦ Finset.disjoint_left.mp h hv v.property⟩,
    fun v ↦ x ⟨v, fun hv ↦ v.property (Finset.mem_union_left T hv)⟩)
  invFun x v := if hv : (v : V) ∈ T then x.1 ⟨v, hv⟩ else
    x.2 ⟨v, by simpa only [Finset.mem_union, not_or] using And.intro v.property hv⟩
  left_inv x := by funext v; dsimp; split <;> rfl
  right_inv x := by
    rcases x with ⟨x, y⟩
    apply Prod.ext
    · funext v
      simp only [dite_eq_left v.property]
    · funext v
      have hv : (v : V) ∉ T := fun hv ↦ v.property (Finset.mem_union_right R hv)
      simp only [dite_eq_right hv]

/-- Equal regions have canonically identified configuration spaces. -/
def configurationCongr {R T : Finset V} (h : R = T) :
    RegionConfig β R ≃ RegionConfig β T := h ▸ Equiv.refl _

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem configurationCongr_apply {R T : Finset V} (h : R = T)
    (x : RegionConfig β R) (v : T) :
    configurationCongr β h x v = x ⟨v, h.symm ▸ v.property⟩ := by
  subst T
  rfl

omit [Fintype V] in
/-- Reassociation of the restrictions of a configuration to disjoint regions. -/
theorem split_union_symm (R T : Finset V) (h : Disjoint R T)
    (a : RegionConfig β R) (b : RegionConfig β T)
    (c : ComplConfig β (R ∪ T)) :
    (cutEquiv β (R ∪ T)).symm ((regionUnionEquiv (β := β) h).symm (a, b), c) =
      (cutEquiv β R).symm (a, (complementUnionEquiv β R T h).symm (b, c)) := by
  funext v
  by_cases hvR : v ∈ R
  · simp [Equiv.piEquivPiSubtypeProd, regionUnionEquiv, hvR]
  · by_cases hvT : v ∈ T
    · simp [Equiv.piEquivPiSubtypeProd, regionUnionEquiv, complementUnionEquiv, hvR, hvT]
    · simp [Equiv.piEquivPiSubtypeProd, regionUnionEquiv, complementUnionEquiv, hvR, hvT]

variable [∀ v, Fintype (β v)]

variable {β} in
/-- The regional matrix of `ρ` on `R`: the partial trace over the configurations outside `R`. -/
noncomputable def regionMatrix (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    (R : Finset V) : Matrix (RegionConfig β R) (RegionConfig β R) ℂ :=
  Matrix.partialTraceRight
      (ρ.submatrix (cutEquiv β R).symm (cutEquiv β R).symm)

@[simp]
theorem regionMatrix_apply (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    (R : Finset V) (a b : RegionConfig β R) :
    regionMatrix ρ R a b = ∑ c : ComplConfig β R,
      ρ ((cutEquiv β R).symm (a, c)) ((cutEquiv β R).symm (b, c)) := rfl

/-- A regional partial trace of a positive matrix is positive. -/
theorem regionMatrix_posSemidef
    {ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ} (hρ : ρ.PosSemidef)
    (R : Finset V) : (regionMatrix ρ R).PosSemidef :=
  (hρ.submatrix (cutEquiv β R).symm).partialTraceRight

/-- Regional reduction preserves the full complex trace. -/
@[simp]
theorem trace_regionMatrix (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    (R : Finset V) : (regionMatrix ρ R).trace = ρ.trace := by
  rw [regionMatrix, Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv]

/-- Reducing a disjoint union and then tracing its second region gives the
same matrix as reducing directly to the first region. -/
theorem partialTraceRight_regionMatrix_union
    (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    (R T : Finset V) (h : Disjoint R T) :
    Matrix.partialTraceRight ((regionMatrix ρ (R ∪ T)).submatrix
        (regionUnionEquiv (β := β) h).symm (regionUnionEquiv (β := β) h).symm) =
      regionMatrix ρ R := by
  ext a a'
  simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, regionMatrix_apply]
  simp_rw [split_union_symm]
  simpa only [Fintype.sum_prod_type] using
    (complementUnionEquiv β R T h).symm.sum_comp
      (fun c ↦ ρ ((cutEquiv β R).symm (a, c)) ((cutEquiv β R).symm (a', c)))

omit [Fintype V] [∀ v, Fintype (β v)] in
/-- Swapping two disjoint regions swaps the factors of their union coordinates. -/
theorem regionUnionEquiv_symm_swap (R T : Finset V) (h : Disjoint R T)
    (a : RegionConfig β R) (b : RegionConfig β T) :
    configurationCongr β (Finset.union_comm R T)
        ((regionUnionEquiv (β := β) h).symm (a, b)) =
      (regionUnionEquiv (β := β) h.symm).symm (b, a) := by
  funext v
  by_cases hvR : (v : V) ∈ R
  · have hvT : (v : V) ∉ T := fun hvT ↦ Finset.disjoint_left.mp h hvR hvT
    simp [configurationCongr_apply, regionUnionEquiv, hvR, hvT]
  · have hvT : (v : V) ∈ T := (Finset.mem_union.mp v.property).resolve_right hvR
    simp [configurationCongr_apply, regionUnionEquiv, hvR, hvT]

omit [Fintype V] [∀ v, Fintype (β v)] in
/-- Reassociating three disjoint regions reassociates their union coordinates. -/
theorem regionUnionEquiv_symm_assoc (X Z C : Finset V)
    (hXZ : Disjoint X Z) (hXC : Disjoint X C) (hZC : Disjoint Z C)
    (x : RegionConfig β X) (z : RegionConfig β Z)
        (c : RegionConfig β C) :
    configurationCongr β (Finset.union_assoc X Z C)
      ((regionUnionEquiv (β := β) (Finset.disjoint_union_left.mpr ⟨hXC, hZC⟩)).symm
        ((regionUnionEquiv (β := β) hXZ).symm (x, z), c)) =
      (regionUnionEquiv (β := β) (Finset.disjoint_union_right.mpr ⟨hXZ, hXC⟩)).symm
        (x, (regionUnionEquiv (β := β) hZC).symm (z, c)) := by
  funext v
  by_cases hx : (v : V) ∈ X
  · simp [configurationCongr_apply, regionUnionEquiv, hx]
  · by_cases hz : (v : V) ∈ Z
    · simp [configurationCongr_apply, regionUnionEquiv, hx, hz]
    · simp [configurationCongr_apply, regionUnionEquiv, hx, hz]

/-- Rewriting the region only reindexes its reduced matrix. -/
theorem regionMatrix_congr_region
    (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    {R T : Finset V} (h : R = T) :
    (regionMatrix ρ T).submatrix (configurationCongr β h)
        (configurationCongr β h) =
      regionMatrix ρ R := by
  subst T
  rfl

/-- The left marginal of a reduced disjoint union is its second regional reduction. -/
theorem partialTraceLeft_regionMatrix_union
    (ρ : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    (R T : Finset V) (h : Disjoint R T) :
    Matrix.partialTraceLeft ((regionMatrix ρ (R ∪ T)).submatrix
        (regionUnionEquiv (β := β) h).symm (regionUnionEquiv (β := β) h).symm) =
      regionMatrix ρ T := by
  have hswap :
      (regionMatrix ρ (R ∪ T)).submatrix
          (regionUnionEquiv (β := β) h).symm (regionUnionEquiv (β := β) h).symm =
        ((regionMatrix ρ (T ∪ R)).submatrix
          (regionUnionEquiv (β := β) h.symm).symm (regionUnionEquiv (β := β) h.symm).symm).submatrix
            Prod.swap Prod.swap := by
    rw [← regionMatrix_congr_region β ρ (Finset.union_comm R T)]
    ext ⟨a, a'⟩ ⟨b, b'⟩
    simp only [Matrix.submatrix_apply, regionUnionEquiv_symm_swap, Prod.swap_prod_mk]
  rw [hswap]
  exact partialTraceRight_regionMatrix_union β ρ T R h.symm

/-! ### Linearity, adjoints and exchanged configurations -/

section Linear

variable {β}

/-- A sum over configurations, split along the cut by `D`: first over the part on `D`, then over
the part off `D`. -/
theorem sum_cutEquiv (D : Finset V) (f : ((v : V) → β v) → ℂ) :
    ∑ σ, f σ = ∑ a : RegionConfig β D, ∑ y : ComplConfig β D, f ((cutEquiv β D).symm (a, y)) := by
  rw [← Fintype.sum_prod_type', Equiv.sum_comp (cutEquiv β D).symm f]

/-- The regional matrix is additive. -/
theorem regionMatrix_add (A B : Matrix ((v : V) → β v) ((v : V) → β v) ℂ) (D : Finset V) :
    regionMatrix (A + B) D = regionMatrix A D + regionMatrix B D := by
  ext a b
  simp [Finset.sum_add_distrib]

/-- The regional matrix is homogeneous. -/
theorem regionMatrix_smul (c : ℂ) (A : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    (D : Finset V) : regionMatrix (c • A) D = c • regionMatrix A D := by
  ext a b
  simp [Finset.mul_sum]

/-- The regional matrix commutes with the conjugate transpose. -/
theorem regionMatrix_conjTranspose (A : Matrix ((v : V) → β v) ((v : V) → β v) ℂ)
    (D : Finset V) : (regionMatrix A D)ᴴ = regionMatrix Aᴴ D := by
  ext a b
  simp [Matrix.conjTranspose_apply]

omit [Fintype V] [∀ v, Fintype (β v)] in
/-- The configuration equal to `(a, y)` on `S` and to `(b, z)` off `S` is `(a, z)`. -/
theorem piecewise_cutEquiv_symm (S : Finset V) (a b : RegionConfig β S)
    (y z : ComplConfig β S) :
    S.piecewise ((cutEquiv β S).symm (a, y)) ((cutEquiv β S).symm (b, z)) =
      (cutEquiv β S).symm (a, z) := by
  funext i
  by_cases hi : i ∈ S
  · simp [Finset.piecewise, hi]
  · simp [Finset.piecewise, hi]

/-- A sum of products of four vectors in which two configurations are exchanged on the sites of
`S` is the trace of the product of two regional matrices on `S`. -/
theorem sum_piecewise_eq_trace (S : Finset V) (φ₁ ψ₁ φ₂ ψ₂ : ((v : V) → β v) → ℂ) :
    ∑ σ, ∑ τ, φ₁ σ * star (ψ₁ (S.piecewise τ σ)) * (φ₂ τ * star (ψ₂ (S.piecewise σ τ))) =
      (regionMatrix (Matrix.vecMulVec φ₁ (star ψ₁)) S *
        regionMatrix (Matrix.vecMulVec φ₂ (star ψ₂)) S).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, regionMatrix_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul_sum, sum_cutEquiv S,
    piecewise_cutEquiv_symm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

/-- If the regional matrix on `S` of `φ ψ†` vanishes and `φ`, `ψ` have the same regional
matrix on the complement of `S`, then `φ = 0`. This is the algebraic core of the no-cloning
argument. -/
theorem eq_zero_of_regionMatrix_eq (S : Finset V) {φ ψ : ((v : V) → β v) → ℂ}
    (h₁ : regionMatrix (Matrix.vecMulVec φ (star ψ)) S = 0)
    (h₂ : regionMatrix (Matrix.vecMulVec φ (star φ)) Sᶜ =
      regionMatrix (Matrix.vecMulVec ψ (star ψ)) Sᶜ) :
    φ = 0 := by
  set G := regionMatrix (Matrix.vecMulVec φ (star φ)) Sᶜ with hGdef
  have hG : Gᴴ = G := by
    rw [hGdef, regionMatrix_conjTranspose, Matrix.conjTranspose_vecMulVec, star_star]
  have key : (Gᴴ * G).trace = 0 := by
    conv_lhs => rw [hG]; arg 1; arg 2; rw [h₂]
    rw [hGdef, ← sum_piecewise_eq_trace]
    have h0 := sum_piecewise_eq_trace S φ ψ ψ φ
    rw [h₁, Matrix.zero_mul, Matrix.trace_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.piecewise_compl, Finset.piecewise_compl]
    ring
  rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at key
  have htr := congrArg Matrix.trace key
  rw [hGdef, trace_regionMatrix, Matrix.trace_vecMulVec, Matrix.trace_zero] at htr
  rw [dotProduct_comm] at htr
  exact dotProduct_star_self_eq_zero.mp htr

end Linear

end ManyBody
