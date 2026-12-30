/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.PPTSwitch
import Mathlib.Tactic.Module

/-!
# A reversible no-click filter

For a prescribed isometry `V`, the two effects are `I - 16 VV*/25`
and `16 VV*/25`. The first Kraus matrix has an explicit right inverse.
All scalars are rational so no auxiliary square root is needed.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

/-- Moving a scalar between the two filters of a branch leaves it unchanged. -/
theorem filteredBranch_smul_left (z : ℂ) (E : Mat a →ₗ[ℂ] Mat b)
    (V : Matrix (Fin d) (Fin b) ℂ) (R : Matrix (Fin a) (Fin d) ℂ) :
    filteredBranch E (z • V) R = filteredBranch E V (z • R) := by
  apply LinearMap.ext
  intro X
  simp only [filteredBranch_apply, singleKrausMap_apply, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, map_smul]

/-- A measurement of the range of `V` whose no-click outcome has a
right inverse. The measurement strength is `16/25`. -/
theorem exists_noClick_filter {V : Matrix (Fin d) (Fin b) ℂ} (hv : Vᴴ * V = 1) :
    ∃ D G : Mat d, D * G = 1 ∧ Dᴴ * D +
      ((4 / 5 : ℂ) • Vᴴ)ᴴ * ((4 / 5 : ℂ) • Vᴴ) = 1 := by
  let P := V * Vᴴ
  have hp : IsOrthogonalProjection P := isOrthogonalProjection_frame hv
  refine ⟨1 - (2 / 5 : ℂ) • P, 1 + (2 / 3 : ℂ) • P, ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hp.2, smul_smul]
    module
  · simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      conjTranspose_conjTranspose, star_div₀, star_ofNat, hp.1.eq]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hp.2, Matrix.smul_mul, Matrix.mul_smul]
    change 1 - (2 / 5 : ℂ) • P - ((2 / 5 : ℂ) • P - _ • _ • P) + _ • _ • P = 1
    module

/-- Projecting on an orthogonal sector eliminates the first branch.
A left inverse on the other sector recovers its unscaled output. -/
theorem compress_filtered_sum {m n : ℕ} {A : Mat m →ₗ[ℂ] Mat b}
    {B : Mat n →ₗ[ℂ] Mat c} {V : Matrix (Fin d) (Fin b) ℂ}
    {W : Matrix (Fin d) (Fin c) ℂ} {R : Matrix (Fin m) (Fin d) ℂ}
    {T : Matrix (Fin n) (Fin d) ℂ} {Z : Matrix (Fin c) (Fin d) ℂ}
    (hz : Z * V = 0) (hw : Z * W = 1) (X : Mat d) :
    singleKrausMap Z ((filteredBranch A V R + filteredBranch B W T) X) =
      B (singleKrausMap T X) := by
  rw [LinearMap.add_apply, map_add, filteredBranch_apply, filteredBranch_apply,
    singleKrausMap_disjoint hz, singleKrausMap_retract hw, zero_add]

end Matrix
