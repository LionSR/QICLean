/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.OperatorMean.Defs
import QICLean.Analysis.Isometry.CoisometricCompression
import QICLean.Channel.OperatorMean.MeanTreeDerivativeIntertwine
import QICLean.Channel.KrausMap.SingleKrausPositivity
import QICLean.Analysis.FunctionalCalculus.CfcConjugation

/-!
# Rectangular transport of the mean-tree states

The imaginary powers of intertwined positive definite roots intertwine.
Together with the trace-adjoint leaf-map identity, this gives the embedding
identity for the transport matrices defined in the area-law manuscript.

It also contains the following results.

* `Matrix.MeanTree.traceAdjoint_leafMap_intertwine`: trace-adjoint leaf maps along a rectangular
  intertwiner.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September
  24, 2026, 06-transport.tex, transport:states, lines 393–401, revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section LeafStateIntertwine

/-!
## Trace-adjoint leaf maps along a rectangular intertwiner

Compression of the normalized leaf maps gives the corresponding embedding
identity for their trace adjoints. The intertwiner may be rectangular, and
the matrix acted on may be arbitrary.

### References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September
  24, 2026, the trace-adjoint convention and transport states,
  06-transport.tex, transport:states, lines 393–401, revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a.

The embedding identity is auxiliary to the manuscript's state construction.
-/

namespace Matrix.MeanTree

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {ι : Type*} [DecidableEq ι]

/-- The trace adjoint of a normalized leaf map transports an embedded matrix.
Auxiliary to OpenAI's area-law manuscript, 06-transport.tex,
transport:states and the trace-adjoint convention, lines 393–401, revision
adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Repeated labels and zero terminal weights are included. -/
theorem traceAdjoint_leafMap_intertwine
    {A : ι → Matrix n n ℂ} {B : ι → Matrix m m ℂ}
    (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef)
    (J : Matrix n m ℂ) (hJ : ∀ i, A i * J = J * B i)
    (T : MeanTree ι) (j : ι) (ρ : Matrix m m ℂ) :
    traceAdjointMap (T.leafMap A j).toLinearMap (J * ρ * Jᴴ) =
      J * traceAdjointMap (T.leafMap B j).toLinearMap ρ * Jᴴ := by
  have hcomp : (singleKrausMap Jᴴ).comp (T.leafMap A j).toLinearMap =
      (T.leafMap B j).toLinearMap.comp (singleKrausMap Jᴴ) := by
    apply LinearMap.ext
    intro X
    simpa only [LinearMap.comp_apply, singleKrausMap_apply,
      conjTranspose_conjTranspose, ContinuousLinearMap.coe_coe] using
      leafMap_compress hA hB J hJ T j X
  simpa only [traceAdjointMap_comp, traceAdjointMap_singleKrausMap,
    conjTranspose_conjTranspose, LinearMap.comp_apply, singleKrausMap_apply] using
    LinearMap.congr_fun (congrArg traceAdjointMap hcomp) ρ

end Matrix.MeanTree

end LeafStateIntertwine

section Intertwine

namespace Matrix.Transport

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Imaginary powers of positive definite matrices respect a rectangular
intertwiner. Auxiliary to OpenAI's area-law manuscript, 06-transport.tex,
transport:states, lines 393–401, revision
adc7f1241b42e322a6451854ab7e4b4c146bf78a. -/
theorem imagPow_intertwine {M : Matrix n n ℂ} {N : Matrix m m ℂ}
    (hM : M.PosDef) (hN : N.PosDef) (J : Matrix n m ℂ)
    (hJ : M * J = J * N) (u : ℝ) : imagPow M u * J = J * imagPow N u := by
  have hlog : CFC.log M * J = J * CFC.log N := by
    simpa only [CFC.log] using
      ConditionalMovement.QuantumSSA.cfc_intertwine
        hM.isHermitian hN.isHermitian J hJ Real.log
  have hscaled : J * ((-u) • (Complex.I • CFC.log N)) =
      ((-u) • (Complex.I • CFC.log M)) * J := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using
      congrArg (fun X : Matrix n m ℂ ↦ (-u) • (Complex.I • X)) hlog.symm
  have hexp := mul_exp_eq_exp_mul_of_mul_eq J
    ((-u) • (Complex.I • CFC.log N)) ((-u) • (Complex.I • CFC.log M)) hscaled
  exact hexp.symm

/-- The manuscript's transport matrix respects the embedding of a root
vector along a common rectangular intertwiner. Auxiliary to OpenAI's
area-law manuscript, 06-transport.tex, transport:states, lines 393–401,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a.
The identity retains the same tree, labels and weights. -/
theorem transportState_intertwine {ι : Type*} [DecidableEq ι]
    {A : ι → Matrix n n ℂ} {B : ι → Matrix m m ℂ}
    (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef)
    (J : Matrix n m ℂ) (hJ : ∀ i, A i * J = J * B i)
    (T : MeanTree ι) (j : ι) (v : m → ℂ) (u : ℝ) :
    transportState T A (J *ᵥ v) j u = J * transportState T B v j u * Jᴴ := by
  dsimp only [transportState]
  have hvec : imagPow (T.eval A) u *ᵥ (J *ᵥ v) =
      J *ᵥ (imagPow (T.eval B) u *ᵥ v) := by
    simpa only [mulVec_mulVec] using
      congrArg (fun K : Matrix n m ℂ ↦ K *ᵥ v)
        (imagPow_intertwine (MeanTree.posDef_eval hA T)
          (MeanTree.posDef_eval hB T) J (MeanTree.eval_intertwine hA hB J hJ T) u)
  rw [hvec]
  simpa only [mul_vecMulVec, vecMulVec_mul, star_mulVec] using
    MeanTree.traceAdjoint_leafMap_intertwine hA hB J hJ T j
      (vecMulVec (imagPow (T.eval B) u *ᵥ v) (star (imagPow (T.eval B) u *ᵥ v)))

end Matrix.Transport

end Intertwine
