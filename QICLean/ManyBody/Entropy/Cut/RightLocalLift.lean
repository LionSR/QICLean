/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Surprisal.FilterMoment
public import QICLean.ManyBody.Sites.RegionState
public import QICLean.ManyBody.Entropy.SupportedMarginalTails
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import QICLean.ManyBody.Entropy.Cut.CutEnvironment
public import QICLean.ManyBody.Entropy.Cut.RegionRank

/-!
# Operators on the complementary cut factor

In the coordinates of a bipartition, an operator of the form `1 ⊗ R` is supported
on the complementary region. This follows by identifying it with the existing
local lift on that region. No configuration or local dimension is assumed nonempty.

This support fact is used in the product replacement argument of
arXiv:0705.0292v2, the footnote at lines 436–470 of `paper_v2.tex`.

## Main results

* `ManyBody.IsSupportedOn.exists_posSemidef_localLift_norm_le`: positive native matrices for
  supported positive operators.

Also includes the merged declarations for:
A cut inside a region with its whole outside environment.
-/

@[expose] public section

section RightLocalLiftSection

open Matrix

section RightLocalLift

open scoped Kronecker

namespace Entropy

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

/-- An operator on the right cut factor is a local lift on the complement. -/
private theorem rightCut_eq_localLift_compl (D : Finset V)
    (R : Matrix ((v : {v : V // v ∉ D}) → Fin (n v))
      ((v : {v : V // v ∉ D}) → Fin (n v)) ℂ) :
    reindex (ManyBody.cutEquiv (fun v ↦ Fin (n v)) D).symm
        (ManyBody.cutEquiv (fun v ↦ Fin (n v)) D).symm
      ((1 : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) D)
          (ManyBody.RegionConfig (fun v ↦ Fin (n v)) D) ℂ) ⊗ₖ R) =
    ManyBody.place Dᶜ
      (R.reindex (ManyBody.complementEquiv (fun v ↦ Fin (n v)) D)
        (ManyBody.complementEquiv (fun v ↦ Fin (n v)) D)) := by
  classical
  ext σ τ
  simp [ManyBody.place, ManyBody.place, ManyBody.cutEquiv, Equiv.piEquivPiSubtypeProd,
    ManyBody.complementEquiv, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, funext_iff, Subtype.forall, mul_comm]

/-- An operator on the right cut factor is supported on the complementary sites. -/
theorem isSupportedOn_rightCut (D : Finset V)
    (R : Matrix ((v : {v : V // v ∉ D}) → Fin (n v))
      ((v : {v : V // v ∉ D}) → Fin (n v)) ℂ) :
    ManyBody.IsSupportedOn
      (reindex (ManyBody.cutEquiv (fun v ↦ Fin (n v)) D).symm
          (ManyBody.cutEquiv (fun v ↦ Fin (n v)) D).symm
        ((1 : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) D)
            (ManyBody.RegionConfig (fun v ↦ Fin (n v)) D) ℂ) ⊗ₖ R)) Dᶜ := by
  rw [rightCut_eq_localLift_compl]
  exact ManyBody.place_mem_supportedOperators _

end Entropy

end RightLocalLift

section PositiveLocalLift

/-!
## Positive native matrices for supported positive operators

A positive matrix supported on a region is the identity extension of
an actual positive matrix on that region, with the same upper norm cap.
The proof restricts to a fixed complementary configuration and uses
scalar order bounds. Empty configuration spaces are included.
This is a finite-dimensional auxiliary for regional energy estimates in
ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1631–1632.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Entropy

/-- A supported positive matrix has an actual native positive matrix
whose norm obeys the given upper cap. No native matrix is supplied.
The claim includes empty configuration spaces. Auxiliary to regional
energy estimation in ALVV, arXiv:1602.08828v2,
Figure `fig:algo1`, lines 1631–1632. -/
theorem _root_.ManyBody.IsSupportedOn.exists_posSemidef_localLift_norm_le
    {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ} {D : Finset V}
    {X : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} (hs : ManyBody.IsSupportedOn X D)
    (hX : X.PosSemidef) (M : ℝ) (hbound : ‖X‖ ≤ M) :
    ∃ K : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) D)
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) D) ℂ,
      K.PosSemidef ∧ ‖K‖ ≤ M ∧ X = ManyBody.place D K := by
  classical
  have hM : 0 ≤ M := (norm_nonneg X).trans hbound
  by_cases hc : Nonempty (∀ v, Fin (n v))
  · let σ0 := Classical.choice hc
    let y0 := ((ManyBody.cutEquiv (fun v ↦ Fin (n v)) D) σ0).2
    let g : (ManyBody.RegionConfig (fun v ↦ Fin (n v)) D) → (∀ v, Fin (n v)) := fun x ↦
        (ManyBody.cutEquiv (fun v ↦ Fin (n v)) D).symm (x, y0)
    have hginj : Function.Injective g := by
      intro x y heq
      exact congrArg Prod.fst ((ManyBody.cutEquiv (fun v ↦ Fin (n v)) D).symm.injective heq)
    let K := X.submatrix g g
    have hK : K.PosSemidef := hX.submatrix g
    have hcap : X ≤ M • 1 := by
      have hh := (CStarAlgebra.norm_le_iff_le_algebraMap X hM hX.nonneg).mp hbound
      simpa only [Algebra.algebraMap_eq_smul_one] using hh
    have hdiff := (le_iff.mp hcap).submatrix g
    change (M • (1 : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ).submatrix g g - K).PosSemidef
      at hdiff
    rw [submatrix_one g hginj] at hdiff
    have hKnorm : ‖K‖ ≤ M :=
      (CStarAlgebra.norm_le_iff_le_algebraMap K hM hK.nonneg).mpr
        (by simpa only [Algebra.algebraMap_eq_smul_one] using (le_iff.mpr hdiff))
    refine ⟨K, hK, hKnorm, ?_⟩
    obtain ⟨K', hXK'⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators hs
    have hKK' : K = K' := by
      ext x y
      change ManyBody.cutOperator D X (x, y0) (y, y0) = K' x y
      rw [hXK', ManyBody.cutOperator_place]
      simp
    rw [hKK']
    exact hXK'
  · have : IsEmpty (∀ v, Fin (n v)) := not_nonempty_iff.mp hc
    refine ⟨0, PosSemidef.zero, ?_, ?_⟩
    · simpa only [norm_zero] using hM
    · exact Subsingleton.elim _ _

end Entropy

end PositiveLocalLift

end RightLocalLiftSection

section SubregionCutSection

open Matrix
open scoped ComplexOrder

namespace Entropy

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The part of a global cut contained in a retained region. Supporting ALVV,
arXiv:1602.08828v2, `def:trimming`, lines 646–655. -/
def subregionCut (J A : Finset V) : Finset J :=
  Finset.univ.filter fun v ↦ v.val ∈ A

omit [Fintype V] in
@[simp]
lemma mem_subregionCut {J A : Finset V} {v : J} :
    v ∈ subregionCut J A ↔ v.val ∈ A := by
  simp [subregionCut]

/-- The same retained sites as a local or global subtype. Supporting ALVV,
arXiv:1602.08828v2, `def:trimming`, lines 646–655. -/
def subregionCutSubtypeEquiv {J A : Finset V} (hAJ : A ⊆ J) :
    {v : J // v ∈ subregionCut J A} ≃ A where
  toFun v := ⟨v.val.val, mem_subregionCut.mp v.property⟩
  invFun v := ⟨⟨v.val, hAJ v.property⟩, mem_subregionCut.mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The complete complement of a global cut consists of the remainder of
its retained region and the exterior of that region. Supporting ALVV,
arXiv:1602.08828v2, `lem:trimming`, lines 660–697. -/
def subregionRestSubtypeEquiv {J A : Finset V} (hAJ : A ⊆ J) :
    {v : J // v ∉ subregionCut J A} ⊕ {v : V // v ∉ J} ≃ {v : V // v ∉ A} where
  toFun := Sum.elim
    (fun v ↦ ⟨v.val.val, fun h ↦ v.property (mem_subregionCut.mpr h)⟩)
    (fun v ↦ ⟨v.val, fun h ↦ v.property (hAJ h)⟩)
  invFun v :=
    if h : v.val ∈ J then
      Sum.inl ⟨⟨v.val, h⟩, fun h' ↦ v.property (mem_subregionCut.mp h')⟩
    else Sum.inr ⟨v.val, h⟩
  left_inv v := by
    rcases v with v | v
    · simp [v.val.property]
    · simp [v.property]
  right_inv v := by
    by_cases h : v.val ∈ J <;> simp [h]

/-- The actual region/exterior configuration split as a linear isometry.
Supporting ALVV, arXiv:1602.08828v2, Definition `d:vs`, lines 433–440. -/
noncomputable def regionConfigurationSplit (q : ℕ) (J : Finset V) :
    EuclideanSpace ℂ (V → Fin q) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((J → Fin q) × ({v // v ∉ J} → Fin q)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (ManyBody.cutEquiv (fun _ : V ↦ Fin q) J)

/-- A cut inside a retained region, with its full exterior kept as an
environment, has exactly the original global regional rank. Auxiliary to
ALVV, arXiv:1602.08828v2, `lem:trimming`, lines 660–697. -/
lemma schmidtRank_cutEnvVector_regionConfigurationSplit
    {J A : Finset V} (hAJ : A ⊆ J) (psi : EuclideanSpace ℂ (V → Fin q)) :
    Matrix.schmidtRank (WithLp.ofLp
      (cutEnvVector (n := fun _ : J ↦ q) (subregionCut J A)
        (regionConfigurationSplit q J psi))) =
      (ManyBody.regionState (X := fun _ ↦ Fin q) psi A).rank := by
  classical
  rw [Matrix.schmidtRank]
  have hcoef : schmidtCoeffMatrix (WithLp.ofLp
      (cutEnvVector (n := fun _ : J ↦ q) (subregionCut J A)
        (regionConfigurationSplit q J psi))) =
      (schmidtCoeffMatrix (WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q) A psi))).submatrix
        ((subregionCutSubtypeEquiv hAJ).arrowCongr (Equiv.refl (Fin q)))
        ((Equiv.sumArrowEquivProdArrow _ _ (Fin q)).symm.trans
          ((subregionRestSubtypeEquiv hAJ).arrowCongr (Equiv.refl (Fin q)))) := by
    ext x ⟨y, b⟩
    simp only [schmidtCoeffMatrix_apply, cutEnvVector_apply, regionConfigurationSplit,
      LinearIsometryEquiv.piLpCongrLeft_apply, submatrix_apply]
    refine congrArg (fun c : V → Fin q ↦ psi c) (funext fun v ↦ ?_)
    by_cases hvA : v ∈ A
    · have hvJ : v ∈ J := hAJ hvA
      rw [ManyBody.cutEquiv_symm_apply_mem _ _ hvJ,
        ManyBody.cutEquiv_symm_apply_mem _ _ (mem_subregionCut.mpr hvA),
        ManyBody.cutEquiv_symm_apply_mem _ _ hvA]
      rfl
    · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hvA]
      by_cases hvJ : v ∈ J
      · rw [ManyBody.cutEquiv_symm_apply_mem _ _ hvJ,
          ManyBody.cutEquiv_symm_apply_not_mem _ _ (fun h ↦ hvA (mem_subregionCut.mp h))]
        simp [subregionRestSubtypeEquiv, hvJ, Equiv.sumArrowEquivProdArrow]
      · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hvJ]
        simp [subregionRestSubtypeEquiv, hvJ, Equiv.sumArrowEquivProdArrow]
  rw [hcoef, rank_submatrix]
  rw [ManyBody.regionState_eq_partialTraceRight_cutVector, Matrix.partialTraceRight_vecMulVec_eq]
  exact (Matrix.rank_self_mul_conjTranspose _).symm

end Entropy

end SubregionCutSection
