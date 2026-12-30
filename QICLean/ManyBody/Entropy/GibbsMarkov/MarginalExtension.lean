/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.ExpectedEntropy
public import QICLean.ManyBody.Sites.JointFluctuation

/-!
# Consistent marginals have a canonical Hermitian extension

The inclusion-exclusion extension on `ABC` has the given marginals,
trace one and zero joint fluctuation. It need not be positive.
The construction lets one pair a consistent pair against any split
Hamiltonian without assuming a joint state exists.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A B C : Finset V}
    {L R H ρ : Matrix (Config X) (Config X) ℂ}
local notation "Mat" D => Matrix (RegionConfig X D) (RegionConfig X D) ℂ
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Extend a regional matrix by maximally mixed noise. -/
noncomputable def marginalLift (D : Finset V) (M : Mat D) : Op :=
  (Fintype.card (ComplConfig X D) : ℂ)⁻¹ • place D M

omit [∀ v, Nonempty (X v)] in
/-- Normalized expectation is extension after reduction. -/
theorem marginalLift_regionMatrix (D : Finset V) (M : Op) :
    marginalLift D (regionMatrix M D) = regionExpectation D M := rfl

/-- Reduction after extension is the identity. -/
theorem regionMatrix_marginalLift (D : Finset V) (M : Mat D) :
    regionMatrix (marginalLift D M) D = M := by
  rw [marginalLift, regionMatrix_smul, regionMatrix_place, inv_smul_smul₀
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card (ComplConfig X D) : ℂ) ≠ 0)]

/-- A regional matrix is unchanged by the corresponding projection. -/
theorem regionMatrix_regionExpectation (D : Finset V) (M : Op) :
    regionMatrix (regionExpectation D M) D = regionMatrix M D :=
  regionMatrix_marginalLift D _

omit [∀ v, Nonempty (X v)] in
private theorem lift_mem (D : Finset V) (M : Mat D) :
    marginalLift D M ∈ supportedOperators X D :=
  Subalgebra.smul_mem (supportedOperators X D).toSubalgebra (place_mem_supportedOperators M) _

omit [∀ v, Nonempty (X v)] in
private theorem lift_hermitian {D : Finset V}
    {M : Matrix (RegionConfig X D) (RegionConfig X D) ℂ} (hM : M.IsHermitian) :
    (marginalLift D M).IsHermitian := by
  rw [marginalLift, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.coe_smul]
  exact (isHermitian_place hM).smul (IsSelfAdjoint.all _)

variable {U : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {W : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}

/-- **Hermitian marginal extension, with uniqueness in the sum of the
two regional algebras.** Positivity of this extension is not assumed. -/
theorem IsConsistentMarginals.existsUnique_extension (hp : IsTripartition A B C)
    (h : IsConsistentMarginals hp.disjoint_AB hp.disjoint_BC U W) :
    ∃! M : Matrix (Config X) (Config X) ℂ, M.IsHermitian ∧ M.trace = 1 ∧
      regionMatrix M (A ∪ B) = U ∧ regionMatrix M (B ∪ C) = W ∧
      jointFluctuation (A ∪ B) (B ∪ C) M = 0 := by
  let P := marginalLift (A ∪ B) U
  let Q := marginalLift (B ∪ C) W
  have hP : regionExpectation (A ∪ B) P = P :=
    regionExpectation_of_mem_supportedOperators (lift_mem _ _)
  have hQ : regionExpectation (B ∪ C) Q = Q :=
    regionExpectation_of_mem_supportedOperators (lift_mem _ _)
  have hpc : regionMatrix P B = restrictRight hp.disjoint_AB U := by
    rw [← partialTraceLeft_regionMatrix_union X P A B hp.disjoint_AB,
      show regionMatrix P (A ∪ B) = U from regionMatrix_marginalLift _ _]
    rfl
  have hqc : regionMatrix Q B = restrictLeft hp.disjoint_BC W := by
    rw [← partialTraceRight_regionMatrix_union X Q B C hp.disjoint_BC,
      show regionMatrix Q (B ∪ C) = W from regionMatrix_marginalLift _ _]
    rfl
  have he : regionExpectation (A ∪ B) Q = regionExpectation (B ∪ C) P := by
    conv_lhs => rw [← hQ, regionExpectation_inter, hp.inter]
    conv_rhs => rw [← hP, regionExpectation_inter, Finset.inter_comm, hp.inter]
    rw [← marginalLift_regionMatrix, ← marginalLift_regionMatrix, hqc, hpc, h.2.2]
  let M := P + Q - regionExpectation (B ∪ C) P
  have hmP : regionExpectation (A ∪ B) M = P := by
    unfold M
    rw [regionExpectation_sub, regionExpectation_add, hP,
      ← he, regionExpectation_regionExpectation, add_sub_cancel_right]
  have hmQ : regionExpectation (B ∪ C) M = Q := by
    unfold M
    rw [regionExpectation_sub, regionExpectation_add, hQ,
      regionExpectation_regionExpectation, add_sub_cancel_left]
  have hmu : regionMatrix M (A ∪ B) = U := by
    rw [← regionMatrix_regionExpectation, hmP]
    exact regionMatrix_marginalLift _ _
  have hmw : regionMatrix M (B ∪ C) = W := by
    rw [← regionMatrix_regionExpectation, hmQ]
    exact regionMatrix_marginalLift _ _
  have hzero (N : Op) (hu : regionMatrix N (A ∪ B) = U)
      (hw : regionMatrix N (B ∪ C) = W) :
      jointFluctuation (A ∪ B) (B ∪ C) N = N - M := by
    rw [jointFluctuation, Finset.inter_comm, ← regionExpectation_inter,
      ← marginalLift_regionMatrix (A ∪ B), ← marginalLift_regionMatrix (B ∪ C) N, hu, hw]
    change N - P - Q + regionExpectation (B ∪ C) P = N - (P + Q - _)
    abel
  have hph : P.IsHermitian := lift_hermitian h.1.1.isHermitian
  have hqh : Q.IsHermitian := lift_hermitian h.2.1.1.isHermitian
  refine ⟨M, ⟨(hph.add hqh).sub (isHermitian_regionExpectation hph), ?_, hmu, hmw,
    by rw [hzero M hmu hmw, sub_self]⟩, ?_⟩
  · rw [← trace_regionMatrix X M (A ∪ B), hmu, h.1.2]
  · rintro N ⟨_, _, hu, hw, hz⟩
    exact sub_eq_zero.mp ((hzero N hu hw).symm.trans hz)

end ManyBody.GlobalMarkov
