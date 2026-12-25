/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import QICLean.Channel.Determinant.Basic
public import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Channel.Determinant.HilbertSchmidt
import QICLean.Channel.KrausMap.KrausRepresentation
import QICLean.Algebra.MatrixAlgebra.SkolemNoetherUnitary

/-!
# Unitary characterization of determinant saturation

This file completes the CPTP half of Wolf Theorem 6.1(2): a channel on
$M_d(\mathbb{C})$ has determinant of modulus `1` if and only if it is unitary
conjugation.

The proof combines the Heisenberg-dual multiplicativity result with the
Skolem--Noether theorem: the Heisenberg dual is a star-automorphism, hence
conjugation by a unitary.

## Main statements

* `channelDet_unitary_eq_one` — every unitary channel has determinant `1`.
* `channelDet_norm_eq_one_of_unitaryChannel` — every unitary channel saturates
  the determinant bound.
* `channelDet_norm_eq_one_iff_exists_unitaryChannel` — Wolf Theorem 6.1(2) for
  CPTP maps.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Section 6.1.1][Wolf2012QChannels]

## Tags

quantum channel, determinant, unitary channel, Skolem-Noether
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators Kronecker Matrix.Norms.Frobenius
open Matrix

variable {d : ℕ}

section WolfStatements

variable {T : MatrixEnd d}

/-- **Wolf Theorem 6.1(2), forward direction.** -/
private theorem forward_det_one_implies_unitaryChannel [NeZero d]
    (hT : IsChannel T) (hdet : ‖channelDet T‖ = 1) :
    ∃ U : Matrix.unitaryGroup (Fin d) ℂ, T = singleKrausMap (U : MatrixAlg d) := by
  classical
  have hall := ChannelDeterminant.Internal.channel_all_eigenvalues_norm_one (d := d) hT hdet
  obtain ⟨r, K, hK⟩ := hT.cp
  have hK_tp : ∑ i : Fin r, (K i)ᴴ * K i = 1 :=
    kraus_sum_conjTranspose_mul_of_tp K T hK hT.tp
  -- The Heisenberg dual is a unital star homomorphism, hence a star automorphism.
  let Td : MatrixEnd d :=
    { toFun := fun X => ∑ i : Fin r, (K i)ᴴ * X * K i
      map_add' := fun X Y => by simp only [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X => by
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, RingHom.id_apply,
          Finset.smul_sum] }
  have hTd_def (X) : Td X = ∑ i : Fin r, (K i)ᴴ * X * K i := rfl
  have hTd_one : Td 1 = 1 := by simp only [hTd_def, mul_one, hK_tp]
  let φ : MatrixAlg d →⋆ₐ[ℂ] MatrixAlg d :=
    { AlgHom.ofLinearMap Td hTd_one
        (ChannelDeterminant.Internal.heisenberg_dual_multiplicative hdet K hK hK_tp Td hTd_def) with
      map_star' := fun X => by
        change Td Xᴴ = (Td X)ᴴ
        simp only [hTd_def, Matrix.mul_assoc, conjTranspose_sum, conjTranspose_mul,
          conjTranspose_conjTranspose] }
  have hinj : Function.Injective Td := (φ : MatrixAlg d →+* MatrixAlg d).injective
  obtain ⟨U, hU⟩ := Matrix.exists_unitary_conj_of_starAlgEquiv_matrix
    (StarAlgEquiv.ofBijective φ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)
  replace hU (X) : Td X = U * X * (U : MatrixAlg d)ᴴ := hU X
  -- Trace duality carries the implementing unitary back to `T`.
  refine ⟨star U, LinearMap.ext fun A => Matrix.ext_iff_trace_mul_right.2 fun B => ?_⟩
  have hAdj : trace (T A * B) = trace (A * Td B) := by
    simp only [hK, hTd_def, Finset.sum_mul, Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [Matrix.mul_assoc] using (Matrix.trace_mul_cycle A ((K i)ᴴ * B) (K i)).symm
  rw [hAdj, hU]
  change _ = trace ((U : MatrixAlg d)ᴴ * A * (U : MatrixAlg d)ᴴᴴ * B)
  rw [conjTranspose_conjTranspose]
  simpa only [Matrix.mul_assoc] using
    Matrix.trace_mul_cycle (A * (U : MatrixAlg d)) B (U : MatrixAlg d)ᴴ

/-- The determinant of a unitary channel equals `1`. -/
theorem channelDet_unitary_eq_one (U : Matrix.unitaryGroup (Fin d) ℂ) :
    channelDet (singleKrausMap (U : MatrixAlg d)) = 1 := by
  let e : MatrixAlg d ≃ₗ[ℂ] (Fin d × Fin d → ℂ) :=
    LinearEquiv.ofBijective
      { toFun := Matrix.vec
        map_add' := Matrix.vec_add
        map_smul' := Matrix.vec_smul }
      Matrix.vec_bijective
  let M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    ((U : MatrixAlg d).map star) ⊗ₖ (U : MatrixAlg d)
  have hvec : ∀ X : MatrixAlg d,
      e (singleKrausMap (U : MatrixAlg d) X) = Matrix.mulVecLin M (e X) := by
    intro X
    -- The equivalence `e` is the column-stacking vectorization used by `Matrix.vec`.
    change Matrix.vec (((U : MatrixAlg d) * X * (U : MatrixAlg d)ᴴ) : MatrixAlg d) =
      M.mulVec (Matrix.vec X)
    symm
    simpa only [M, RCLike.star_def, conjTranspose, ← Matrix.transpose_map] using
      (Matrix.kronecker_mulVec_vec (A := (U : MatrixAlg d)) (X := X)
        (B := (U : MatrixAlg d).map star))
  have hconj :
      ((e : MatrixAlg d →ₗ[ℂ] (Fin d × Fin d → ℂ)) ∘ₗ singleKrausMap (U : MatrixAlg d) ∘ₗ
          ((e.symm : (Fin d × Fin d → ℂ) ≃ₗ[ℂ] MatrixAlg d) :
            (Fin d × Fin d → ℂ) →ₗ[ℂ] MatrixAlg d)) =
        Matrix.mulVecLin M := by
    apply LinearMap.ext
    intro w
    ext ij
    simpa only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      mulVecLin_apply, LinearEquiv.apply_symm_apply] using congrFun (hvec (e.symm w)) ij
  have hdet_map_star :
      ((U : MatrixAlg d).map star).det = star (Matrix.det (U : MatrixAlg d)) := by
    simpa only [RCLike.star_def, RingHom.mapMatrix_apply] using
      (RingHom.map_det (starRingEnd ℂ) (U : MatrixAlg d)).symm
  have hdet_unitary :
      star (Matrix.det (U : MatrixAlg d)) * Matrix.det (U : MatrixAlg d) = 1 := by
    have hU : ((U : MatrixAlg d)ᴴ) * (U : MatrixAlg d) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U
    have h := congrArg Matrix.det hU
    simpa only [RCLike.star_def, det_mul, det_conjTranspose, det_one] using h
  calc
    channelDet (singleKrausMap (U : MatrixAlg d)) =
        LinearMap.det (singleKrausMap (U : MatrixAlg d)) :=
      channelDet_eq_linearMap_det (T := singleKrausMap (U : MatrixAlg d))
    _ = LinearMap.det
          (((e : MatrixAlg d →ₗ[ℂ] (Fin d × Fin d → ℂ)) ∘ₗ singleKrausMap (U : MatrixAlg d) ∘ₗ
            ((e.symm : (Fin d × Fin d → ℂ) ≃ₗ[ℂ] MatrixAlg d) :
              (Fin d × Fin d → ℂ) →ₗ[ℂ] MatrixAlg d))) :=
        (LinearMap.det_conj (f := singleKrausMap (U : MatrixAlg d)) (e := e)).symm
    _ = LinearMap.det (Matrix.mulVecLin M) := by rw [hconj]
    _ = Matrix.det M := by rw [Matrix.det_mulVecLin]
    _ = ((U : MatrixAlg d).map star).det ^ d * Matrix.det (U : MatrixAlg d) ^ d := by
          simpa only [RCLike.star_def, Fintype.card_fin, M] using
            (Matrix.det_kronecker (A := (U : MatrixAlg d).map star)
              (B := (U : MatrixAlg d)))
    _ = (star (Matrix.det (U : MatrixAlg d)) * Matrix.det (U : MatrixAlg d)) ^ d := by
          rw [hdet_map_star, mul_pow]
    _ = 1 := by rw [hdet_unitary, one_pow]

/-- Every unitary channel has determinant of modulus `1`. -/
theorem channelDet_norm_eq_one_of_unitaryChannel (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ‖channelDet (singleKrausMap (U : MatrixAlg d))‖ = 1 := by
  simp only [channelDet_unitary_eq_one, one_mem, CStarRing.norm_of_mem_unitary]

/-- Wolf Theorem 6.1(2) restricted to CPTP maps: `‖det T‖ = 1 ↔ ∃ U, T = singleKrausMap U`.

The transposition branch from Wolf's general Theorem 6.1(2) for positive TP maps does not
appear for CPTP maps since the transpose map is not completely positive. -/
theorem channelDet_norm_eq_one_iff_exists_unitaryChannel
    (hT : IsChannel T) :
    ‖channelDet T‖ = 1 ↔
      ∃ U : Matrix.unitaryGroup (Fin d) ℂ, T = singleKrausMap (U : MatrixAlg d) := by
  constructor
  · intro h
    by_cases hd : d = 0
    · subst hd; exact ⟨1, Subsingleton.elim _ _⟩
    · have : NeZero d := ⟨hd⟩
      exact forward_det_one_implies_unitaryChannel hT h
  · rintro ⟨U, rfl⟩
    exact channelDet_norm_eq_one_of_unitaryChannel U

end WolfStatements
