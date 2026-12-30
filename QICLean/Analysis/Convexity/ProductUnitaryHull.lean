/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.Grothendieck.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Convex.Hull
import QICLean.Analysis.Convexity.ConvexHullCompact
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Convex decompositions into product unitaries

The linear dimension bound for functionals is dual to a bound on
the projective tensor norm. Finite-dimensional separation yields
an exact convex combination, with no closure or approximation error.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

namespace Matrix.Grothendieck

open scoped Kronecker

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The set of products of two local unitaries. -/
def unitaryProducts (n m : Type*) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    Set (Matrix (n × m) (n × m) ℂ) :=
  Set.range fun x : unitaryGroup n ℂ × unitaryGroup m ℂ ↦ x.1.val ⊗ₖ x.2.val

theorem isCompact_unitaryProducts : IsCompact (unitaryProducts n m) :=
  isCompact_range ((continuous_subtypeVal.comp continuous_fst).matrix_kronecker
    (continuous_subtypeVal.comp continuous_snd))

private theorem phase_align (z : ℂ) : ∃ c ∈ unitary ℂ, c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, one_mem _, by simp [hz]⟩
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  let c := conj z / ‖z‖
  have hc : ‖c‖ = 1 := by
    simp only [c, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg
      (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]
  have hs : star c * c = 1 := by
    rw [← starRingEnd_apply, Complex.conj_mul', hc]
    simp
  refine ⟨c, ⟨hs, (mul_comm _ _).trans hs⟩, ?_⟩
  rw [show c = conj z / ‖z‖ from rfl, div_mul_eq_mul_div, Complex.conj_mul', sq,
    mul_div_cancel_right₀ _ hn]

/-- A single product of unitaries witnesses the linear bound for
every input of the functional. The output phase can be taken real. -/
theorem exists_unitary_test (F : Matrix (n × m) (n × m) ℂ →ₗ[ℂ] ℂ) :
    ∃ U : unitaryGroup n ℂ, ∃ V : unitaryGroup m ℂ,
      ∀ Z, ‖F Z‖ ≤ (testCost (min (Fintype.card n) (Fintype.card m)) * ‖Z‖) *
        (F (U.val ⊗ₖ V.val)).re := by
  have hc := (F.continuous_of_finiteDimensional.norm).continuousOn
    (s := unitaryProducts n m)
  obtain ⟨W, ⟨⟨U, V⟩, rfl⟩, hmax⟩ := isCompact_unitaryProducts.exists_isMaxOn
    (Set.range_nonempty _) hc
  let z := F (U.val ⊗ₖ V.val)
  have hF : ∀ A : unitaryGroup n ℂ, ∀ B : unitaryGroup m ℂ,
      ‖F (A.val ⊗ₖ B.val)‖ ≤ ‖z‖ := fun A B ↦ hmax (show A.val ⊗ₖ B.val ∈
        unitaryProducts n m from ⟨(A, B), rfl⟩)
  obtain ⟨c, hc, he⟩ := phase_align z
  refine ⟨⟨c • U.val, Unitary.smul_mem_of_mem hc U.property⟩, V, fun Z ↦ ?_⟩
  change ‖F Z‖ ≤ _ * (F ((c • U.val) ⊗ₖ V.val)).re
  rw [smul_kronecker, map_smul, smul_eq_mul, he, Complex.ofReal_re, mul_right_comm]
  exact norm_map_le (norm_nonneg _) (norm_map_kronecker_le hF) Z

/-- **Exact decomposition into product unitaries.** A bipartite
operator of norm one is a convex average of product unitaries
multiplied by at most twice the smaller local dimension. -/
theorem exists_mem_convexHull_unitaryProducts (Z : Matrix (n × m) (n × m) ℂ) :
    ∃ W ∈ convexHull ℝ (unitaryProducts n m),
      Z = (testCost (min (Fintype.card n) (Fintype.card m)) * ‖Z‖) • W := by
  let R := testCost (min (Fintype.card n) (Fintype.card m)) * ‖Z‖
  let L := LinearMap.lsmul ℝ (Matrix (n × m) (n × m) ℂ) R
  let S := L '' convexHull ℝ (unitaryProducts n m)
  suffices Z ∈ S by
    obtain ⟨W, hW, he⟩ := this
    exact ⟨W, hW, he.symm⟩
  by_contra hn
  have hconv : Convex ℝ S := by
    unfold S
    rw [L.image_convexHull]
    apply convex_convexHull
  have hcl : IsClosed S :=
    (isCompact_unitaryProducts.convexHull.image L.continuous_of_finiteDimensional).isClosed
  obtain ⟨F, a, ha, hb⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv hcl hn
  obtain ⟨U, V, ht⟩ := exists_unitary_test F.toLinearMap
  have hmem : R • (U.val ⊗ₖ V.val) ∈ S :=
    ⟨_, subset_convexHull ℝ _ (show U.val ⊗ₖ V.val ∈ unitaryProducts n m from
      ⟨(U, V), rfl⟩), rfl⟩
  have hh : (F (R • (U.val ⊗ₖ V.val))).re < a := ha _ hmem
  rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul] at hh
  exact (hb.trans_le (Complex.re_le_norm (F Z))).not_ge ((ht Z).trans hh.le)

end Matrix.Grothendieck
