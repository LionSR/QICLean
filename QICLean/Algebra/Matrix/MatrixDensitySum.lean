/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Matrix.InvariantBlocks

/-!
# Mixed density matrices of finite weighted operator sums

Conjugating a matrix `ρ` by two finite weighted sums `∑ a, c a • K a` and `∑ b, d b • L b`
gives the double sum of the mixed terms `K a ρ (L b)ᴴ`, with the bra coefficients conjugated.

Source: September 24, 2026, polynomial-PEPS manuscript, 04-compression.tex,
eq:compression-subset-expansion.
Manuscript revision: openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Independently formalized from the manuscript; no upstream Lean proof text reused.

Moved from TNLean, `TNLean/Algebra/MatrixDensitySum.lean` at commit `49b78ed821` (Apache-2.0).

Also includes the merged declarations for: Congruences for finite block certificates.
-/

@[expose] public section

section MatrixDensitySumSection

open scoped Matrix ComplexConjugate

namespace Matrix

/-- A finite sum on each side of a rectangular input matrix gives the mixed
ket–bra sum with the bra coefficients conjugated. -/
theorem sum_smul_mul_mul_conjTranspose {α β m n p q : Type*}
    [Fintype α] [Fintype β] [Fintype n] [Fintype q]
    (c : α → ℂ) (d : β → ℂ) (K : α → Matrix m n ℂ)
    (L : β → Matrix p q ℂ) (ρ : Matrix n q ℂ) :
    (∑ a, c a • K a) * ρ * (∑ b, d b • L b)ᴴ =
      ∑ a, ∑ b, (c a * conj (d b)) • (K a * ρ * (L b)ᴴ) := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul, Complex.star_def]
  rw [Finset.sum_comm]
  simp only [mul_comm]

end Matrix

end MatrixDensitySumSection

section BlockCongruenceSection

open scoped Matrix ComplexOrder

namespace Matrix

/-- Prove positivity from representatives of the reached fibers. The index map for a
fiber need not be a bijection, and the factors in the diagonal congruence need not
be units. The key type may be infinite. -/
theorem posSemidef_of_weightBlocks {α κ τ R : Type*} [Finite α]
    [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    (key : α → κ) (M : Matrix α α R)
    (support : ∀ i j, key i ≠ key j → M i j = 0)
    (repIdx : κ → τ) (ι : τ → Type*) (B : ∀ t, Matrix (ι t) (ι t) R)
    (index : ∀ k, {i : α // key i = k} → ι (repIdx k))
    (scale : ∀ k, {i : α // key i = k} → R)
    (entry : ∀ k a b, M a.val b.val =
      scale k a * B (repIdx k) (index k a) (index k b) * star (scale k b))
    (positive : ∀ k ∈ Set.range key, (B (repIdx k)).PosSemidef) : M.PosSemidef := by
  classical
  let κ' := Set.range key
  let key' : α → κ' := fun i ↦ ⟨key i, ⟨i, rfl⟩⟩
  apply (Matrix.posSemidef_iff_forall_fiberBlock key' M ?_).mpr
  · intro k
    let I := {i : α // key' i = k}
    let lift : I → {i : α // key i = k.val} := fun i ↦ ⟨i.val, congrArg Subtype.val i.property⟩
    let : Fintype I := Fintype.ofFinite _
    let D : Matrix I I R := diagonal fun i ↦ scale k.val (lift i)
    let T := (B (repIdx k.val)).submatrix (index k.val ∘ lift) (index k.val ∘ lift)
    have hT : T.PosSemidef := (positive k.val k.property).submatrix _
    have hDT := hT.mul_mul_conjTranspose_same D
    convert hDT using 1
    ext a b
    change M a.val b.val = (D * T * Dᴴ) a b
    simpa only [D, T, Matrix.diagonal_mul, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diag_apply, Matrix.submatrix_apply, Function.comp_apply,
      Pi.star_apply] using entry k.val (lift a) (lift b)
  · intro i j h
    exact support i j (fun he ↦ h (Subtype.ext he))

/-- Remove a Gram lift on test columns paired nonsingularly with a known kernel.
The projector along the kernel need not be orthogonal. The rectangular matrices
may differ, for example when the kernel is expressed in rescaled coordinates. -/
theorem posSemidef_of_paired_kernel_lift {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    {M : Matrix α α ℂ} (U V : Matrix α β ℂ) {c t : ℂ} (hc : c ≠ 0)
    (hpair : Vᴴ * U = c • 1) (hker : M * U = 0) (ht : star t = t)
    (hpos : (M + t • (V * Vᴴ)).PosSemidef) : M.PosSemidef := by
  classical
  let P : Matrix α α ℂ := 1 - c⁻¹ • (U * Vᴴ)
  have hlift : (t • (V * Vᴴ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, ht, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hM : M.IsHermitian := by
    simpa only [add_sub_cancel_right] using hpos.isHermitian.sub hlift
  have hVP : Vᴴ * P = 0 := by
    simp only [P, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      hpair, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul, sub_self]
  have hMP : M * P = M := by
    simp only [P, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      hker, Matrix.zero_mul, smul_zero, sub_zero]
  have hPM : Pᴴ * M = M := by
    simpa only [Matrix.conjTranspose_mul, hM.eq] using congrArg Matrix.conjTranspose hMP
  have hcompress : Pᴴ * (M + t • (V * Vᴴ)) * P = M := by
    rw [Matrix.mul_assoc, Matrix.add_mul, hMP, Matrix.smul_mul, Matrix.mul_assoc,
      hVP, Matrix.mul_zero, smul_zero, add_zero, hPM]
  exact hcompress ▸ hpos.conjTranspose_mul_mul_same P

/-- The orthogonal case of removing a Gram lift along a known kernel. -/
theorem posSemidef_of_kernel_lift {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    {M : Matrix α α ℂ} (V : Matrix α β ℂ) {c t : ℂ} (hc : c ≠ 0)
    (hgram : Vᴴ * V = c • 1) (hker : M * V = 0) (ht : star t = t)
    (hpos : (M + t • (V * Vᴴ)).PosSemidef) : M.PosSemidef :=
  posSemidef_of_paired_kernel_lift V V hc hgram hker ht hpos

end Matrix

end BlockCongruenceSection
