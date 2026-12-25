/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.MatrixAlgebra.BlockPermutation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import QICLean.Algebra.Hermitian.CornerCompression
public import Mathlib.RingTheory.SimpleRing.Matrix
import QICLean.Algebra.Unitary.MatrixGramUnitary
import QICLean.Algebra.MatrixAlgebra.SkolemNoether
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Central.Matrix

/-!
# Unitary Skolem--Noether theorem for complex matrices

A star-algebra automorphism of a nonzero full complex matrix algebra is
conjugation by a unitary matrix.  This is the simple-summand implementation
step used in CPSV16, arXiv:1606.00608, Appendix C.4, line 1997, following
Wolf--Perez-Garcia, arXiv:1005.4545, Theorem 8, source lines 322--324.

It also contains the following results.

* `Matrix.exists_partial_isometry_implementing_corner_linearEquiv`: spatial implementation of
  isomorphisms between matrix corners.
-/

@[expose] public section

open scoped Matrix ComplexOrder

section SkolemNoetherUnitary

open TwoSidedIdeal (blockIdeal blockComponentMap_bijective)

namespace Matrix

/-- A star-algebra automorphism of a nonzero full complex matrix algebra is
implemented by unitary conjugation.

Source: CPSV16, arXiv:1606.00608, Appendix C.4, line 1997; the argument cited
there is Wolf--Perez-Garcia, arXiv:1005.4545, Theorem 8, source lines
322--324. -/
theorem exists_unitary_conj_of_starAlgEquiv_matrix
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (f : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ) :
    ∃ U : Matrix.unitaryGroup n ℂ, ∀ M : Matrix n n ℂ,
      f M = (U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ := by
  classical
  obtain ⟨P, hP⟩ := skolemNoether_matrix f.toAlgEquiv
  have hPinvP :
      (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ) * (↑P : Matrix n n ℂ) = 1 :=
    congrArg Units.val (inv_mul_cancel P)
  have hPPinv :
      (↑P : Matrix n n ℂ) * (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ) = 1 :=
    congrArg Units.val (mul_inv_cancel P)
  have hstar_inner : ∀ X : Matrix n n ℂ,
      (↑P : Matrix n n ℂ) * Xᴴ * (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ) =
        (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ)ᴴ * Xᴴ * (↑P : Matrix n n ℂ)ᴴ := by
    intro X
    have h := map_star f X
    rw [Matrix.star_eq_conjTranspose,
      show f Xᴴ = (↑P : Matrix n n ℂ) * Xᴴ *
        (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ) from hP Xᴴ,
      show f X = (↑P : Matrix n n ℂ) * X *
        (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ) from hP X] at h
    simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.conjTranspose_mul] using h
  have hPstarPinvstar :
      (↑P : Matrix n n ℂ)ᴴ * (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hPinvP, Matrix.conjTranspose_one]
  have hP_star_comm : ∀ Y : Matrix n n ℂ,
      (↑P : Matrix n n ℂ)ᴴ * (↑P : Matrix n n ℂ) * Y =
        Y * ((↑P : Matrix n n ℂ)ᴴ * (↑P : Matrix n n ℂ)) := by
    intro Y
    specialize hstar_inner Yᴴ
    simp only [Matrix.conjTranspose_conjTranspose] at hstar_inner
    calc
      (↑P : Matrix n n ℂ)ᴴ * (↑P : Matrix n n ℂ) * Y
          = (↑P : Matrix n n ℂ)ᴴ *
              ((↑P : Matrix n n ℂ) * Y * (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ)) *
              (↑P : Matrix n n ℂ) := by
            simp only [Matrix.mul_assoc, hPinvP, Matrix.mul_one]
      _ = (↑P : Matrix n n ℂ)ᴴ *
            ((↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ)ᴴ * Y *
              (↑P : Matrix n n ℂ)ᴴ) *
            (↑P : Matrix n n ℂ) := by
            exact congrArg (fun Z : Matrix n n ℂ ↦
              (↑P : Matrix n n ℂ)ᴴ * Z * (↑P : Matrix n n ℂ)) hstar_inner
      _ = ((↑P : Matrix n n ℂ)ᴴ *
              (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ)ᴴ) * Y *
            ((↑P : Matrix n n ℂ)ᴴ * (↑P : Matrix n n ℂ)) := by
            simp only [Matrix.mul_assoc]
      _ = Y * ((↑P : Matrix n n ℂ)ᴴ * (↑P : Matrix n n ℂ)) := by
            rw [Matrix.mul_assoc, hPstarPinvstar, Matrix.one_mul]
  have hPHP_center :
      (↑P : Matrix n n ℂ)ᴴ * (↑P : Matrix n n ℂ) ∈
        Set.range (Matrix.scalar n : ℂ →+* Matrix n n ℂ) := by
    rw [← Matrix.center_eq_range, Semigroup.mem_center_iff]
    exact fun Y ↦ (hP_star_comm Y).symm
  obtain ⟨c, hc_eq⟩ := hPHP_center
  rw [Matrix.scalar_apply] at hc_eq
  have hPHP_smul :
      (↑P : Matrix n n ℂ)ᴴ * (↑P : Matrix n n ℂ) = c • (1 : Matrix n n ℂ) := by
    rw [← hc_eq, ← Matrix.smul_one_eq_diagonal]
  have hPHP_psd :
      ((↑P : Matrix n n ℂ)ᴴ * (↑P : Matrix n n ℂ)).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self _
  let i : n := Classical.choice (inferInstance : Nonempty n)
  have hc_nonneg : 0 ≤ c := by
    have hdiag :
        ((↑P : Matrix n n ℂ)ᴴ * (↑P : Matrix n n ℂ)) i i = c := by
      rw [hPHP_smul]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    simpa only [hdiag] using hPHP_psd.diag_nonneg (i := i)
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0 : (↑P : Matrix n n ℂ)ᴴ * (↑P : Matrix n n ℂ) = 0 := by
      rw [hPHP_smul, hc0, zero_smul]
    have hPH_zero : (↑P : Matrix n n ℂ)ᴴ = 0 := by
      have h := congrArg (· * (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ)) h0
      simp only [Matrix.zero_mul, Matrix.mul_assoc] at h
      rwa [hPPinv, Matrix.mul_one] at h
    have hP_zero : (↑P : Matrix n n ℂ) = 0 := by
      rw [← Matrix.conjTranspose_conjTranspose (↑P : Matrix n n ℂ),
        hPH_zero, Matrix.conjTranspose_zero]
    exact one_ne_zero (show (1 : Matrix n n ℂ) = 0 by
      rw [← hPPinv, hP_zero, Matrix.zero_mul])
  have hc_re_nonneg : 0 ≤ c.re := (RCLike.nonneg_iff.mp hc_nonneg).1
  have hc_im_zero : c.im = 0 := (RCLike.nonneg_iff.mp hc_nonneg).2
  have hc_re_pos : 0 < c.re := by
    rcases lt_or_eq_of_le hc_re_nonneg with h | h
    · exact h
    · exact absurd (Complex.ext h.symm (by simpa using hc_im_zero)) hc_ne
  have hc_eq_re : (c.re : ℂ) = c :=
    Complex.ext (Complex.ofReal_re _) (by simpa using hc_im_zero.symm)
  let V : Matrix n n ℂ := ((Real.sqrt c.re : ℂ))⁻¹ • (↑P : Matrix n n ℂ)
  have hV_mem : V ∈ Matrix.unitaryGroup n ℂ := by
    apply Matrix.smul_mem_unitaryGroup_of_conjTranspose_mul_self_eq_smul_one hc_re_pos
    rw [hc_eq_re, hPHP_smul]
  have hVHV : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hV_mem)
  have hr_ne : (Real.sqrt c.re : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_re_pos).ne'
  have hPm_eq :
      (↑P : Matrix n n ℂ) = (Real.sqrt c.re : ℂ) • V := by
    simp only [V, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
  have hVPinv :
      V * (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ) =
        (Real.sqrt c.re : ℂ)⁻¹ • (1 : Matrix n n ℂ) := by
    rw [show V = (Real.sqrt c.re : ℂ)⁻¹ • (↑P : Matrix n n ℂ) from rfl,
      smul_mul_assoc, hPPinv]
  have hPinvm_eq :
      (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ) =
        (Real.sqrt c.re : ℂ)⁻¹ • Vᴴ := by
    calc
      (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ)
          = 1 * (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ) :=
              (Matrix.one_mul _).symm
      _ = (Vᴴ * V) * (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ) := by rw [hVHV]
      _ = Vᴴ * (V * (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ)) := by
            rw [Matrix.mul_assoc]
      _ = Vᴴ * ((Real.sqrt c.re : ℂ)⁻¹ • (1 : Matrix n n ℂ)) := by
            rw [hVPinv]
      _ = (Real.sqrt c.re : ℂ)⁻¹ • Vᴴ := by
            rw [mul_smul_comm, Matrix.mul_one]
  refine ⟨⟨V, hV_mem⟩, fun M ↦ ?_⟩
  change f M = V * M * Vᴴ
  rw [show f M = (↑P : Matrix n n ℂ) * M *
      (↑(P⁻¹ : GL n ℂ) : Matrix n n ℂ) from hP M,
    hPm_eq, hPinvm_eq, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
    inv_mul_cancel₀ hr_ne, one_smul]

section PairedBlocks

variable {I J : Type*} [Finite I] [DecidableEq I] [Finite J] [DecidableEq J]
variable {d : I → ℕ} {e : J → ℕ}
variable [∀ i, NeZero (d i)] [∀ j, NeZero (e j)]

/-- The star-algebra equivalence obtained by restricting a product equivalence
to a supplied pair of simple matrix summands.

The supplied pairing is the relabeling fixed in arXiv:1606.00608,
Appendix C.4, line 1997. -/
noncomputable def blockComponentStarAlgEquiv
    (T : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃⋆ₐ[ℂ]
      (∀ j, Matrix (Fin (e j)) (Fin (e j)) ℂ))
    (sigma : I ≃ J)
    (hsigma : ∀ i, T.toRingEquiv.mapTwoSidedIdeal
      (blockIdeal (fun k ↦ Matrix (Fin (d k)) (Fin (d k)) ℂ) i) =
        blockIdeal (fun k ↦ Matrix (Fin (e k)) (Fin (e k)) ℂ) (sigma i))
    (i : I) :
    Matrix (Fin (d i)) (Fin (d i)) ℂ ≃⋆ₐ[ℂ]
      Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ := by
  classical
  let phi : Matrix (Fin (d i)) (Fin (d i)) ℂ →⋆ₙₐ[ℂ]
      Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ :=
    { toFun := fun M ↦ T (Pi.single i M) (sigma i)
      map_zero' := by simp only [Pi.single_zero, map_zero, Pi.zero_apply]
      map_add' := by
        intro M N
        simp only [Pi.single_add, map_add, Pi.add_apply]
      map_mul' := by
        intro M N
        simp only [Pi.single_mul, map_mul, Pi.mul_apply]
      map_smul' := by
        intro c M
        simp only [Pi.single_smul, map_smul, Pi.smul_apply, MonoidHom.id_apply]
      map_star' := by
        intro M
        rw [Pi.single_star, map_star, Pi.star_apply] }
  exact StarAlgEquiv.ofBijective phi
    (blockComponentMap_bijective T.toRingEquiv sigma hsigma i)

/-- The established name for `reindexStarAlgEquiv`, retained for downstream users. -/
noncomputable abbrev matrixReindexStarAlgEquiv
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (p : m ≃ n) : Matrix m m ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ :=
  reindexStarAlgEquiv ℂ ℂ p

/-- The restriction of a product star-algebra equivalence to each supplied
pair of equally sized simple matrix summands is implemented by a unitary.

This is the unitary implementation step in arXiv:1606.00608,
Appendix C.4, line 1997. The statement retains the supplied summand pairing
and dimension equalities rather than selecting new witnesses. -/
theorem exists_unitary_block_implementers_of_starAlgEquiv_pi_matrix
    (T : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃⋆ₐ[ℂ]
      (∀ j, Matrix (Fin (e j)) (Fin (e j)) ℂ))
    (sigma : I ≃ J)
    (hsigma : ∀ i, T.toRingEquiv.mapTwoSidedIdeal
      (blockIdeal (fun k ↦ Matrix (Fin (d k)) (Fin (d k)) ℂ) i) =
        blockIdeal (fun k ↦ Matrix (Fin (e k)) (Fin (e k)) ℂ) (sigma i))
    (hDim : ∀ i, d i = e (sigma i)) :
    ∃ U : ∀ i, Matrix.unitaryGroup (Fin (e (sigma i))) ℂ,
      ∀ (i : I) (M : Matrix (Fin (d i)) (Fin (d i)) ℂ),
        T (Pi.single i M) (sigma i) =
          (U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ) *
            Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) M *
              (U i : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ)ᴴ := by
  classical
  have hImplementer (i : I) :
      ∃ U : Matrix.unitaryGroup (Fin (e (sigma i))) ℂ,
        ∀ M : Matrix (Fin (d i)) (Fin (d i)) ℂ,
          T (Pi.single i M) (sigma i) =
            (U : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ) *
              Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) M *
                (U : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ)ᴴ := by
    let reindexEquiv := reindexStarAlgEquiv ℂ ℂ (finCongr (hDim i))
    let componentEquiv := blockComponentStarAlgEquiv T sigma hsigma i
    let automorphism := reindexEquiv.symm.trans componentEquiv
    obtain ⟨U, hU⟩ := exists_unitary_conj_of_starAlgEquiv_matrix automorphism
    refine ⟨U, fun M ↦ ?_⟩
    change componentEquiv M =
      (U : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ) *
        reindexEquiv M *
          (U : Matrix (Fin (e (sigma i))) (Fin (e (sigma i))) ℂ)ᴴ
    have hComponent : componentEquiv M = automorphism (reindexEquiv M) := by
      simp only [automorphism, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply]
    rw [hComponent, hU]
  exact ⟨fun i ↦ (hImplementer i).choose,
    fun i ↦ (hImplementer i).choose_spec⟩

end PairedBlocks

end Matrix

end SkolemNoetherUnitary

section CornerSkolemNoether

/-!
## Spatial implementation of isomorphisms between matrix corners

This file proves that a multiplicative, adjoint-preserving linear equivalence
between two corners of a full complex matrix algebra is implemented by an
ambient partial isometry.

### Main results

* `exists_partial_isometry_implementing_corner_linearEquiv`
-/

namespace Matrix

/-- A multiplicative, adjoint-preserving linear equivalence between two
corners of a full complex matrix algebra is implemented by an ambient partial
isometry whose initial and final projections are the corner units.

Source: arXiv:1708.00029, Appendix A, lines 985–1002. -/
theorem exists_partial_isometry_implementing_corner_linearEquiv
    {D : ℕ} (P Q : MatrixAlg D)
    (hP : IsOrthogonalProjection P) (hQ : IsOrthogonalProjection Q)
    (f : cornerSubmodule Q ≃ₗ[ℂ] cornerSubmodule P)
    (hMul : ∀ X Y : cornerSubmodule Q, (f ⟨X.val * Y.val, by
      have hQX : Q * X.val = X.val := by
        calc
          Q * X.val = Q * (Q * X.val * Q) := by rw [X.property]
          _ = (Q * Q) * X.val * Q := by simp only [Matrix.mul_assoc]
          _ = X.val := by rw [hQ.2, X.property]
      have hYQ : Y.val * Q = Y.val := by
        calc
          Y.val * Q = (Q * Y.val * Q) * Q := by rw [Y.property]
          _ = Q * Y.val * (Q * Q) := by simp only [Matrix.mul_assoc]
          _ = Y.val := by rw [hQ.2, Y.property]
      calc
        Q * (X.val * Y.val) * Q = (Q * X.val) * (Y.val * Q) := by
          simp only [Matrix.mul_assoc]
        _ = X.val * Y.val := by rw [hQX, hYQ]⟩).val = (f X).val * (f Y).val)
    (hStar : ∀ X : cornerSubmodule Q, (f ⟨X.valᴴ, by
      change Q * X.valᴴ * Q = X.valᴴ
      rw [Matrix.mul_assoc]
      simpa only [Matrix.conjTranspose_mul, hQ.1.eq,
        Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose X.property⟩).val =
          (f X).valᴴ) :
    ∃ U : MatrixAlg D,
      U = P * U * Q ∧
      Uᴴ * U = Q ∧
      U * Uᴴ = P ∧
      ∀ X : cornerSubmodule Q, (f X).val = U * X.val * Uᴴ := by
  obtain ⟨p, VP, hVP, hVPP⟩ := hP.exists_range_isometry
  obtain ⟨q, VQ, hVQ, hVQQ⟩ := hQ.exists_range_isometry
  let φP := cornerCompressionLinearEquiv VP hVP hVPP
  let φQ := cornerCompressionLinearEquiv VQ hVQ hVQQ
  let g : Matrix (Fin q) (Fin q) ℂ ≃ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ := φQ.trans (f.trans φP.symm)
  obtain rfl : q = p := by
    have h := g.finrank_eq
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h
    exact Nat.mul_self_inj.mp h
  have hφg (X : Matrix (Fin q) (Fin q) ℂ) : φP (g X) = f (φQ X) := φP.apply_symm_apply _
  let gStar : Matrix (Fin q) (Fin q) ℂ →⋆ₙₐ[ℂ] Matrix (Fin q) (Fin q) ℂ :=
    { toFun := g
      map_zero' := g.map_zero
      map_add' := g.map_add
      map_smul' := g.map_smul
      map_mul' := fun X Y ↦ φP.injective (Subtype.ext (by
        rw [cornerCompressionLinearEquiv_mul_coe, hφg, hφg, hφg, ← hMul]
        exact congrArg (fun Z ↦ (f Z).val)
          (Subtype.ext (cornerCompressionLinearEquiv_mul_coe VQ hVQ hVQQ X Y))))
      map_star' := fun X ↦ φP.injective (Subtype.ext (by
        rw [star_eq_conjTranspose, star_eq_conjTranspose,
          cornerCompressionLinearEquiv_conjTranspose_coe, hφg, hφg, ← hStar]
        exact congrArg (fun Z ↦ (f Z).val)
          (Subtype.ext (cornerCompressionLinearEquiv_conjTranspose_coe VQ hVQ hVQQ X)))) }
  obtain ⟨W, hW₁, hW₂, hW⟩ : ∃ W : Matrix (Fin q) (Fin q) ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ X, g X = W * X * Wᴴ := by
    rcases isEmpty_or_nonempty (Fin q) with _ | _
    · exact ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
    · obtain ⟨W, hW⟩ :=
        exists_unitary_conj_of_starAlgEquiv_matrix (StarAlgEquiv.ofBijective gStar g.bijective)
      exact ⟨W, mem_unitaryGroup_iff'.mp W.prop, mem_unitaryGroup_iff.mp W.prop, hW⟩
  refine ⟨VP * W * VQᴴ, ?_, ?_, ?_, fun X ↦ ?_⟩
  · calc
      VP * W * VQᴴ = VP * (VPᴴ * VP) * W * ((VQᴴ * VQ) * VQᴴ) := by
        rw [hVP, hVQ, Matrix.mul_one, Matrix.one_mul]
      _ = P * (VP * W * VQᴴ) * Q := by simp only [← hVPP, ← hVQQ, Matrix.mul_assoc]
  · calc
      (VP * W * VQᴴ)ᴴ * (VP * W * VQᴴ) =
          VQ * (Wᴴ * (VPᴴ * VP) * W) * VQᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Q := by rw [hVP, Matrix.mul_one, hW₁, Matrix.mul_one, hVQQ]
  · calc
      VP * W * VQᴴ * (VP * W * VQᴴ)ᴴ =
          VP * (W * (VQᴴ * VQ) * Wᴴ) * VPᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = P := by rw [hVQ, Matrix.mul_one, hW₂, Matrix.mul_one, hVPP]
  · calc
      (f X).val = (φP (g (φQ.symm X))).val := by rw [hφg, φQ.apply_symm_apply]
      _ = VP * (W * (VQᴴ * X.val * VQ) * Wᴴ) * VPᴴ := by
        rw [hW]; rfl
      _ = VP * W * VQᴴ * X.val * (VP * W * VQᴴ)ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end Matrix

end CornerSkolemNoether
