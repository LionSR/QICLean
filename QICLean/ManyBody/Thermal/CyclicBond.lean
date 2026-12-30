/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.ProjectionBond
import QICLean.ManyBody.Thermal.ClassicalMarkovField

/-!
# Finite two-level bonds with arbitrary degeneracy

Spins take values in a finite abelian group. A bond has energy `−1` if
the sum of its endpoints lies in a chosen set and `+1` otherwise.
Translating one endpoint proves uniformity of the marginal at either
side directly, including when there are spectator sites.
-/

@[expose] public section

open Matrix Finset ManyBody.GlobalMarkov
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.SumBond

variable {V G : Type*} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G]
    [DecidableEq G] {x y : V} {A : Finset V}

local notation "Spins" => fun _ : V ↦ G
local notation "Ω" => Config (fun _ : V ↦ G)

/-- The subspace of configurations whose endpoint sum is in `T`. -/
def projection (x y : V) (T : Finset G) : Matrix Ω Ω ℂ :=
  diagonal fun σ ↦ if σ x + σ y ∈ T then 1 else 0

/-- Two-level interaction of norm one. -/
noncomputable def bond (x y : V) (T : Finset G) : Matrix Ω Ω ℂ :=
  1 - (2 : ℝ) • projection x y T

omit [DecidableEq V] [Fintype G] in
/-- A classical sum constraint gives a Hermitian matrix. -/
theorem projection_isHermitian (x y : V) (T : Finset G) :
    (projection x y T).IsHermitian := by
  apply isHermitian_diagonal_of_self_adjoint
  ext σ
  split <;> simp_all

/-- The constraint is a projection. -/
theorem projection_mul_self (x y : V) (T : Finset G) :
    projection x y T * projection x y T = projection x y T := by
  unfold projection
  rw [diagonal_mul_diagonal]
  congr 1
  ext σ
  split <;> simp

omit [DecidableEq V] [Fintype G] in
/-- The interaction is a legitimate Hermitian two-site term. -/
theorem bond_isHermitian (x y : V) (T : Finset G) : (bond x y T).IsHermitian :=
  isHermitian_one.sub ((projection_isHermitian x y T).smul (IsSelfAdjoint.all (2 : ℝ)))

/-- Local support of the bond. -/
theorem bond_mem (x y : V) (T : Finset G) : bond x y T ∈ supportedOperators Spins {x, y} := by
  refine sub_mem (one_mem _) ?_
  rw [← Complex.coe_smul]
  apply SMulMemClass.smul_mem
  apply diagonal_mem_supportedOperators
  intro σ τ h
  rw [h x (by simp), h y (by simp)]

/-- The norm is independent of the group size and the multiplicity. -/
@[simp]
theorem norm_bond (x y : V) (T : Finset G) : ‖bond x y T‖ = 1 := by
  have h := bond_isHermitian x y T
  apply CStarRing.norm_of_mem_unitary
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, h.eq]
  unfold bond
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, projection_mul_self]
  module

omit [DecidableEq V] [Fintype G] in
/-- The two spins in the test can be exchanged. -/
theorem projection_comm (x y : V) (T : Finset G) :
    projection x y T = projection y x T := by
  simp only [projection, add_comm]

/-- Averaging out one endpoint leaves a scalar equal to the relative size of `T`. -/
theorem regionExpectation_projection (h : x ≠ y) (hx : x ∉ A) (T : Finset G) :
    regionExpectation A (projection x y T) =
      ((T.card : ℝ) / Fintype.card G) • (1 : Matrix Ω Ω ℂ) := by
  refine regionExpectation_eq_of_forall_trace ?_ ?_
  · rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ (one_mem _)
  intro C hC
  let f (σ : Ω) : ℂ := (if σ x + σ y ∈ T then 1 else 0) * C σ σ
  have ht (g : G) : ∑ σ, f σ =
      ∑ σ : Ω, (if g + (σ x + σ y) ∈ T then (1 : ℂ) else 0) * C σ σ := by
    let e : Ω ≃ Ω := Equiv.addRight (Pi.single x g)
    rw [← e.sum_comp f]
    refine sum_congr rfl fun σ _ ↦ ?_
    have he (z : V) (hz : z ∈ A) : e σ z = σ z := by
      simp [e, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hz hx)]
    have hc := hC.2 (e σ) (e σ) σ σ he he (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hy : e σ y = σ y := by simp [e, Pi.single_eq_of_ne h.symm]
    have he' : e σ x = σ x + g := by simp [e]
    unfold f
    rw [hc, hy, he', add_comm (σ x) g, add_assoc]
  have hs : (Fintype.card G : ℂ) * ∑ σ, f σ = (T.card : ℂ) * C.trace := by
    calc
      _ = ∑ g : G, ∑ σ : Ω, (if g + (σ x + σ y) ∈ T then (1 : ℂ) else 0) * C σ σ := by
        simp_rw [← ht]
        rw [sum_const, card_univ, nsmul_eq_mul]
      _ = _ := by
        rw [sum_comm, trace, mul_sum]
        refine sum_congr rfl fun σ _ ↦ ?_
        rw [← sum_mul]
        have he := Equiv.sum_comp (Equiv.addRight (σ x + σ y))
          (fun g ↦ if g ∈ T then (1 : ℂ) else 0)
        change (∑ g : G, if g + (σ x + σ y) ∈ T then (1 : ℂ) else 0) = _ at he
        rw [he]
        simp
  rw [projection, trace, Matrix.smul_mul, Matrix.one_mul, trace_smul, ← Complex.coe_smul,
    smul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp only [diag_apply, diagonal_mul]
  change (∑ σ, f σ) = _
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
  exact hs

/-- Exact mutual information of a crossing bond. The rank fraction can be
any ratio of integers between zero and one. -/
theorem stateMutualInformation_bond (hx : x ∈ A) (hy : y ∉ A) (T : Finset G) (β : ℝ) :
    stateMutualInformation (X := Spins) (gibbsState β (bond x y T))
      (gibbsState_isHermitian β (bond_isHermitian x y T)) A Aᶜ =
        Real.binaryTiltInformation (T.card / (Fintype.card G : ℝ)) (2 * β) := by
  have h := ne_of_mem_of_not_mem hx hy
  have hp : (T.card : ℝ) / Fintype.card G ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (Nat.cast_le.mpr T.card_le_univ)⟩
  apply stateMutualInformation_gibbsState_reflection
    (projection_isHermitian x y T) (projection_mul_self x y T) hp
  · rw [projection_comm, regionExpectation_projection h.symm hy]
  exact regionExpectation_projection h (by simpa using hx : x ∉ Aᶜ) T

end ManyBody.SumBond
