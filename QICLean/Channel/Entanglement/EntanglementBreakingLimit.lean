/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.SchmidtNumberClosed
public import QICLean.Channel.Entanglement.CopositiveClosure

/-!
# Pointwise closedness of entanglement breaking

In finite dimensions it suffices to test convergence on the matrix
units. We use this for small completely depolarizing perturbations
of fixed powers, and for limiting local filters.
-/

@[expose] public section

open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius Topology

namespace Matrix

variable {a b c d : ℕ}
local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ
variable {E : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
  {F : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ}

open ChoiRectangular

/-- A matrix-unit limit of entanglement-breaking maps is entanglement breaking. -/
theorem isEntanglementBreaking_of_tendsto_units {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → Mat a →ₗ[ℂ] Mat b}
    (ht : ∀ i j, Tendsto (fun k => T k (Matrix.single i j 1)) l (𝓝 (E (Matrix.single i j 1))))
    (he : ∀ᶠ k in l, IsEntanglementBreaking (T k)) : IsEntanglementBreaking E := by
  have hJ : Tendsto (fun k => choiMatrix (T k)) l (𝓝 (choiMatrix E)) := by
    refine tendsto_pi_nhds.mpr fun ⟨u, i⟩ => tendsto_pi_nhds.mpr fun ⟨v, j⟩ => ?_
    simp only [choiMatrix_apply_single]
    exact ((continuous_id.matrix_elem u v).tendsto _ |>.comp (ht i j)).const_mul _
  apply isEntanglementBreaking_iff_isSeparable_choiMatrix.mpr
  exact isClosed_setOf_isSeparable.mem_of_tendsto hJ (he.mono fun _ h =>
    isEntanglementBreaking_iff_isSeparable_choiMatrix.mp h)

/-- Failure of entanglement breaking survives every sufficiently small
perturbation along a pointwise convergent family. -/
theorem eventually_not_isEntanglementBreaking {ι : Type*} {l : Filter ι}
    {T : ι → Mat a →ₗ[ℂ] Mat b} (hn : ¬ IsEntanglementBreaking E)
    (ht : ∀ X, Tendsto (fun k => T k X) l (𝓝 (E X))) :
    ∀ᶠ k in l, ¬ IsEntanglementBreaking (T k) := by
  by_contra h
  have hf : ∃ᶠ k in l, IsEntanglementBreaking (T k) := h
  have : (l ⊓ 𝓟 {k | IsEntanglementBreaking (T k)}).NeBot :=
    frequently_iff_neBot.mp hf
  exact hn (isEntanglementBreaking_of_tendsto_units (T := T)
    (l := l ⊓ 𝓟 {k | IsEntanglementBreaking (T k)})
    (fun _ _ => (ht _).mono_left inf_le_left)
    (mem_inf_of_right (mem_principal.mpr Set.Subset.rfl)))

/-- Every fixed power varies continuously along an affine family. -/
theorem continuous_channelPower_line (S T : Module.End ℂ (Mat d)) (k : ℕ) (X : Mat d) :
    Continuous fun t : ℝ => ((S + (t : ℂ) • T) ^ k) X := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self]
    exact continuous_const
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply]
    exact (S.continuous_of_finiteDimensional.comp ih).add
      (Complex.continuous_ofReal.smul (T.continuous_of_finiteDimensional.comp ih))

/-- If a power fails to break entanglement, every sufficiently small
positive admixture in any fixed direction also fails at that power. -/
theorem eventually_not_isEntanglementBreaking_pow
    {S : Module.End ℂ (Mat d)} {k : ℕ} (hn : ¬ IsEntanglementBreaking (S ^ k))
    (T : Module.End ℂ (Mat d)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ IsEntanglementBreaking ((S + (t : ℂ) • T) ^ k) := by
  apply eventually_not_isEntanglementBreaking hn
  intro X
  simpa using (continuous_channelPower_line S T k X).continuousWithinAt
    (x := 0) (s := Set.Ioi 0) |>.tendsto

end Matrix
