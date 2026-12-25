/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Hermitian.CornerCompression
public import Mathlib.RingTheory.Idempotents
public import QICLean.Analysis.Projection.PosSemidefSupport
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Complex-algebra and star structures on the idempotent corner

Mathlib's `IsIdempotentElem.Corner` already provides the `Semiring` / `Ring` structure on the
subsemigroup `Set.range (P * · * P)` for an idempotent `P`, with unit `P`. For the matrix
corners appearing in the support-projection route for Wolf Corollary 6.6 we additionally need:

* a `ℂ`-module and `ℂ`-algebra structure on the corner;
* star, `StarRing`, and `StarModule ℂ` structures when `P` is self-adjoint;
* a `ℂ`-linear equivalence with the repository's
  `cornerSubmodule P = {X | P * X * P = X}`.

This file supplies those instances for `P : Matrix (Fin D) (Fin D) ℂ` and the linear
equivalence `cornerSubmodule P ≃ₗ[ℂ] IsIdempotentElem.Corner hP`.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Corollary 6.6].
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators
open Matrix

namespace MatrixCorner

variable {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}

/-! ### `ℂ`-linear structure -/

instance instSMulComplexCorner (hP : IsIdempotentElem P) : SMul ℂ hP.Corner where
  smul c X := ⟨c • X.val, by
    obtain ⟨hL, hR⟩ := (Subsemigroup.mem_corner_iff hP).mp X.property
    refine (Subsemigroup.mem_corner_iff hP).mpr ⟨?_, ?_⟩
    · rw [Matrix.mul_smul, hL]
    · rw [smul_mul_assoc, hR]⟩

@[simp] lemma smul_val (hP : IsIdempotentElem P) (c : ℂ) (X : hP.Corner) :
    (c • X).val = c • X.val := rfl

instance instMulActionComplexCorner (hP : IsIdempotentElem P) : MulAction ℂ hP.Corner where
  one_smul X := Subtype.ext (one_smul ℂ X.val)
  mul_smul c d X := Subtype.ext (mul_smul c d X.val)

instance instDistribMulActionComplexCorner (hP : IsIdempotentElem P) :
    DistribMulAction ℂ hP.Corner where
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c X Y := Subtype.ext (smul_add c X.val Y.val)

instance instModuleComplexCorner (hP : IsIdempotentElem P) : Module ℂ hP.Corner where
  add_smul c d X := Subtype.ext (add_smul c d X.val)
  zero_smul X := Subtype.ext (zero_smul ℂ X.val)

/-- The algebra map `ℂ → hP.Corner` sending `c` to `c • P`. -/
noncomputable def cornerAlgebraMap (hP : IsIdempotentElem P) : ℂ →+* hP.Corner where
  toFun c := ⟨c • P, by
    refine (Subsemigroup.mem_corner_iff hP).mpr ⟨?_, ?_⟩
    · rw [Matrix.mul_smul, hP.eq]
    · rw [smul_mul_assoc, hP.eq]⟩
  map_one' := Subtype.ext (one_smul ℂ P)
  map_mul' c d := Subtype.ext <| by
    change (c * d) • P = (c • P) * (d • P)
    rw [smul_mul_smul_comm, hP.eq]
  map_zero' := Subtype.ext (zero_smul ℂ P)
  map_add' c d := Subtype.ext (add_smul c d P)

@[simp] lemma cornerAlgebraMap_apply_val (hP : IsIdempotentElem P) (c : ℂ) :
    (cornerAlgebraMap hP c).val = c • P := rfl

noncomputable instance instAlgebraComplexCorner (hP : IsIdempotentElem P) :
    Algebra ℂ hP.Corner where
  algebraMap := cornerAlgebraMap hP
  commutes' c X := by
    apply Subtype.ext
    obtain ⟨hL, hR⟩ := (Subsemigroup.mem_corner_iff hP).mp X.property
    change (c • P) * X.val = X.val * (c • P)
    rw [smul_mul_assoc, Matrix.mul_smul, hL, hR]
  smul_def' c X := by
    apply Subtype.ext
    obtain ⟨hL, _⟩ := (Subsemigroup.mem_corner_iff hP).mp X.property
    change c • X.val = (c • P) * X.val
    rw [smul_mul_assoc, hL]

/-! ### Star structure for a self-adjoint idempotent

The `Star`, `InvolutiveStar`, `StarMul`, `StarAddMonoid`, `StarRing`, and `StarModule ℂ` instances
on `hP.Corner` require the self-adjointness hypothesis `Pᴴ = P`. Because this hypothesis is
data-level, the structures below are given as `def`s rather than global `instance`s; callers
should introduce them locally with `letI` at each use site.
-/

section Star

variable (hP : IsIdempotentElem P) (hPstar : Pᴴ = P)

/-- Star on `hP.Corner` given self-adjointness of `P`. -/
@[reducible] noncomputable def cornerStar : Star hP.Corner where
  star X := ⟨X.valᴴ, by
    obtain ⟨hL, hR⟩ := (Subsemigroup.mem_corner_iff hP).mp X.property
    refine (Subsemigroup.mem_corner_iff hP).mpr ⟨?_, ?_⟩
    · calc P * X.valᴴ = Pᴴ * X.valᴴ := by rw [hPstar]
        _ = (X.val * P)ᴴ := by rw [← Matrix.conjTranspose_mul]
        _ = X.valᴴ := by rw [hR]
    · calc X.valᴴ * P = X.valᴴ * Pᴴ := by rw [hPstar]
        _ = (P * X.val)ᴴ := by rw [← Matrix.conjTranspose_mul]
        _ = X.valᴴ := by rw [hL]⟩

@[simp] lemma cornerStar_val
    (X : hP.Corner) :
    letI : Star hP.Corner := cornerStar hP hPstar
    (Star.star X).val = X.valᴴ := rfl

/-- `InvolutiveStar` structure on `hP.Corner` given self-adjointness of `P`. -/
@[reducible] noncomputable def cornerInvolutiveStar : InvolutiveStar hP.Corner :=
  letI : Star hP.Corner := cornerStar hP hPstar
  { star := Star.star
    star_involutive := fun X => Subtype.ext (Matrix.conjTranspose_conjTranspose X.val) }

/-- `StarMul` structure on `hP.Corner` given self-adjointness of `P`. -/
@[reducible] noncomputable def cornerStarMul : StarMul hP.Corner :=
  letI : InvolutiveStar hP.Corner := cornerInvolutiveStar hP hPstar
  { star_involutive := InvolutiveStar.star_involutive
    star_mul := fun X Y => Subtype.ext (Matrix.conjTranspose_mul X.val Y.val) }

/-- `StarAddMonoid` structure on `hP.Corner` given self-adjointness of `P`. -/
@[reducible] noncomputable def cornerStarAddMonoid : StarAddMonoid hP.Corner :=
  letI : InvolutiveStar hP.Corner := cornerInvolutiveStar hP hPstar
  { star_involutive := InvolutiveStar.star_involutive
    star_add := fun X Y => Subtype.ext (Matrix.conjTranspose_add X.val Y.val) }

/-- `StarRing` structure on `hP.Corner` given self-adjointness of `P`. -/
@[reducible] noncomputable def cornerStarRing : StarRing hP.Corner :=
  letI : StarMul hP.Corner := cornerStarMul hP hPstar
  letI : StarAddMonoid hP.Corner := cornerStarAddMonoid hP hPstar
  { star := Star.star
    star_involutive := InvolutiveStar.star_involutive
    star_mul := StarMul.star_mul
    star_add := StarAddMonoid.star_add }

/-- `StarModule ℂ` on `hP.Corner` given self-adjointness of `P`. -/
theorem cornerStarModuleComplex :
    letI : Star hP.Corner := cornerStar hP hPstar
    StarModule ℂ hP.Corner :=
  letI : Star hP.Corner := cornerStar hP hPstar
  { star_smul := fun c X => Subtype.ext <| by
      change (c • X.val)ᴴ = Star.star c • X.valᴴ
      exact Matrix.conjTranspose_smul c X.val }

end Star

/-! ### Identification with the repository's `cornerSubmodule` -/

section CornerSubmoduleIdentification

/-- For an idempotent `P`, `cornerSubmodule P = {X | P * X * P = X}` has the same underlying set
as `Subsemigroup.corner P = Set.range (P * · * P)`. -/
lemma cornerSubmodule_mem_iff_mem_corner
    (hP : IsIdempotentElem P) (X : Matrix (Fin D) (Fin D) ℂ) :
    X ∈ cornerSubmodule P ↔ X ∈ Subsemigroup.corner P := by
  constructor
  · intro h
    have h' : P * X * P = X := h
    exact ⟨X, by simp [h']⟩
  · intro h
    obtain ⟨hL, hR⟩ := (Subsemigroup.mem_corner_iff hP).mp h
    change P * X * P = X
    rw [Matrix.mul_assoc, hR, hL]

/-- The `ℂ`-linear equivalence `cornerSubmodule P ≃ₗ[ℂ] IsIdempotentElem.Corner hP` for an
idempotent matrix `P`, given by the identity on underlying matrices. -/
def cornerSubmoduleCornerEquiv (hP : IsIdempotentElem P) :
    cornerSubmodule P ≃ₗ[ℂ] hP.Corner where
  toFun X := ⟨X.val, (cornerSubmodule_mem_iff_mem_corner hP X.val).mp X.property⟩
  invFun X := ⟨X.val, (cornerSubmodule_mem_iff_mem_corner hP X.val).mpr X.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma cornerSubmoduleCornerEquiv_apply_val
    (hP : IsIdempotentElem P) (X : cornerSubmodule P) :
    (cornerSubmoduleCornerEquiv hP X).val = X.val := rfl

@[simp] lemma cornerSubmoduleCornerEquiv_symm_apply_val
    (hP : IsIdempotentElem P) (X : hP.Corner) :
    ((cornerSubmoduleCornerEquiv hP).symm X).val = X.val := rfl

end CornerSubmoduleIdentification

end MatrixCorner

namespace Matrix.PosSemidef

variable {D : ℕ} {ρ : Matrix (Fin D) (Fin D) ℂ}

theorem isIdempotentElem_supportProj (hρ : ρ.PosSemidef) : IsIdempotentElem hρ.supportProj :=
  hρ.supportProj_idem

/-- The corner algebra `Q M_D(ℂ) Q` of the support projection `Q` of `ρ`. -/
abbrev SupportCorner (hρ : ρ.PosSemidef) : Type :=
  hρ.isIdempotentElem_supportProj.Corner

noncomputable instance (hρ : ρ.PosSemidef) : StarRing hρ.SupportCorner :=
  MatrixCorner.cornerStarRing _ hρ.supportProj_isHermitian

instance (hρ : ρ.PosSemidef) : StarModule ℂ hρ.SupportCorner :=
  MatrixCorner.cornerStarModuleComplex _ hρ.supportProj_isHermitian

theorem supportProj_mul_val_mul_supportProj (hρ : ρ.PosSemidef) (Y : hρ.SupportCorner) :
    hρ.supportProj * Y.val * hρ.supportProj = Y.val :=
  (MatrixCorner.cornerSubmodule_mem_iff_mem_corner hρ.supportProj_idem _).2 Y.property

end Matrix.PosSemidef
