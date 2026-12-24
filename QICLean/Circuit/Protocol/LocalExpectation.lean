/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Model.UnitaryResources
public import QICLean.Circuit.Protocol.QubitAncillas
public import QICLean.ManyBody.Sites.Twirl

/-!
# Expectation values of local operators in states with ancilla qubits

An operator `O` on a system with ancilla qubits has the same expectation value in `x ⊗ |0 ⋯ 0⟩` as
the operator `⟨0 ⋯ 0| O |0 ⋯ 0⟩` of the system in `x`. The latter has norm at most `‖O‖`, and it is
supported on the system sites of the support of `O`.

## Main results

* `QuantumCircuit.exists_zeroExpectation` — the operator `⟨0 ⋯ 0| O |0 ⋯ 0⟩`.
* `QuantumCircuit.norm_expectation_sub_le` — expectation values in nearby states.
* `QuantumCircuit.expectation_apply_unitary` — the Heisenberg picture.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace QuantumCircuit

section Expectation

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem inner_apply_eq (M : Matrix n n ℂ) (y z : EuclideanSpace ℂ n) :
    ⟪y, toEuclideanCLM (𝕜 := ℂ) M z⟫_ℂ = ⟪toEuclideanCLM (𝕜 := ℂ) Mᴴ y, z⟫_ℂ := by
  rw [← star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

/-- Expectation values in two states of norm at most `1` differ by at most `2 ‖O‖ ‖x - y‖`. -/
theorem norm_expectation_sub_le (O : Matrix n n ℂ) {x y : EuclideanSpace ℂ n} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) : ‖⟪x, toEuclideanCLM (𝕜 := ℂ) O x⟫_ℂ - ⟪y, toEuclideanCLM (𝕜 := ℂ) O y⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x - y‖ := by
  have hO : ∀ z, ‖toEuclideanCLM (𝕜 := ℂ) O z‖ ≤ ‖O‖ * ‖z‖ := fun z ↦ by
    rw [← l2_opNorm_toEuclideanCLM]; exact ContinuousLinearMap.le_opNorm _ _
  have e : ⟪x, toEuclideanCLM (𝕜 := ℂ) O x⟫_ℂ - ⟪y, toEuclideanCLM (𝕜 := ℂ) O y⟫_ℂ =
      ⟪x, toEuclideanCLM (𝕜 := ℂ) O (x - y)⟫_ℂ + ⟪x - y, toEuclideanCLM (𝕜 := ℂ) O y⟫_ℂ := by
    rw [map_sub, inner_sub_right, inner_sub_left]; ring
  rw [e]
  calc _ ≤ ‖x‖ * (‖O‖ * ‖x - y‖) + ‖x - y‖ * (‖O‖ * ‖y‖) :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_inner_le_norm _ _).trans (by gcongr; exact hO _))
          ((norm_inner_le_norm _ _).trans (by gcongr; exact hO _)))
    _ ≤ 1 * (‖O‖ * ‖x - y‖) + ‖x - y‖ * (‖O‖ * 1) := by gcongr
    _ = _ := by ring

/-- A phase does not change expectation values. -/
theorem expectation_smul (O : Matrix n n ℂ) {μ : ℂ} (hμ : ‖μ‖ = 1) (x : EuclideanSpace ℂ n) :
    ⟪μ • x, toEuclideanCLM (𝕜 := ℂ) O (μ • x)⟫_ℂ = ⟪x, toEuclideanCLM (𝕜 := ℂ) O x⟫_ℂ := by
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, hμ]
  simp

/-- The expectation value of `O` in `U x` is that of `Uᴴ O U` in `x`. -/
theorem expectation_apply_unitary (O U : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪toEuclideanCLM (𝕜 := ℂ) U x, toEuclideanCLM (𝕜 := ℂ) O (toEuclideanCLM (𝕜 := ℂ) U x)⟫_ℂ =
      ⟪x, toEuclideanCLM (𝕜 := ℂ) (Uᴴ * O * U) x⟫_ℂ := by
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    ← star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

end Expectation

section Support

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- A unitary with support disjoint from that of `O` does not change `O`. -/
theorem conjTranspose_mul_mul_eq_self {U O : Matrix (Config X) (Config X) ℂ} {R D : Finset V}
    (hU : U ∈ unitaryGroup (Config X) ℂ) (hUR : U ∈ supportedOperators X R)
    (hO : O ∈ supportedOperators X D) (h : Disjoint R D) : Uᴴ * O * U = O := by
  have h1 : Commute U O := commute_of_mem_supportedOperators_of_disjoint hUR hO h
  rw [Matrix.mul_assoc, ← h1.eq, ← Matrix.mul_assoc]
  have h2 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  rw [h2, Matrix.one_mul]

theorem conjTranspose_mul_mul_mem_union {U O : Matrix (Config X) (Config X) ℂ} {R D : Finset V}
    (hU : U ∈ supportedOperators X R) (hO : O ∈ supportedOperators X D) :
    Uᴴ * O * U ∈ supportedOperators X (R ∪ D) := by
  have hU' := supportedOperators_mono (Finset.subset_union_left (s₂ := D)) hU
  exact mul_mem (mul_mem (star_mem hU') (supportedOperators_mono Finset.subset_union_right hO)) hU'

/-- The norm of `Uᴴ O U`. -/
theorem norm_conjTranspose_mul_mul_le {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (O : Matrix n n ℂ) : ‖Uᴴ * O * U‖ ≤ ‖O‖ := by
  cases isEmpty_or_nonempty n
  · rw [Subsingleton.elim (Uᴴ * O * U) O]
  · have h1 : ‖U‖ ≤ 1 := (CStarRing.norm_of_mem_unitary hU).le
    calc ‖Uᴴ * O * U‖ ≤ ‖Uᴴ‖ * ‖O‖ * ‖U‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 * ‖O‖ * 1 := by
          rw [l2_opNorm_conjTranspose]; gcongr
      _ = ‖O‖ := by ring

end Support

/-- The operator of a circuit inside `R` is supported on `R`. -/
theorem IsUnitaryCircuitWithin.mem_supportedOperators {V : Type} [Fintype V] [DecidableEq V]
    {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {Γ : Geometry V}
    {R : Finset V} {T K : ℕ} {U : Matrix (Config X) (Config X) ℂ}
    (h : IsUnitaryCircuitWithin Γ R T K U) :
    U ∈ supportedOperators X R := by
  obtain ⟨c, h1, -, -, rfl⟩ := h
  exact UnitaryCircuit.op_mem_supportedOperators h1

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {A : Type*} [Fintype A] [DecidableEq A]

/-- **The operator `⟨0 ⋯ 0| O |0 ⋯ 0⟩`.** For an operator `O` on the system sites `D` and any set of
qubits there is an operator on `D` with norm at most `‖O‖` and with the same expectation values in
the states with all qubits in `|0⟩`. -/
theorem exists_zeroExpectation {D : Finset V} {B : Finset A}
    {O : Matrix (Config (WithQubits X A)) (Config (WithQubits X A)) ℂ}
    (hO : O ∈ supportedOperators (WithQubits X A) (D.disjSum B)) :
    ∃ O' ∈ supportedOperators X D, ‖O'‖ ≤ ‖O‖ ∧ ∀ x : EuclideanSpace ℂ (Config X),
      ⟪addZeros X A x, toEuclideanCLM (𝕜 := ℂ) O (addZeros X A x)⟫_ℂ =
        ⟪x, toEuclideanCLM (𝕜 := ℂ) O' x⟫_ℂ := by
  let Z := (addZeros X A).toContinuousLinearMap
  let L : EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X) :=
    (ContinuousLinearMap.adjoint Z).comp ((toEuclideanCLM (𝕜 := ℂ) O).comp Z)
  let O' : Matrix (Config X) (Config X) ℂ := (toEuclideanCLM (𝕜 := ℂ)).symm L
  have hL : toEuclideanCLM (𝕜 := ℂ) O' = L := (toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply L
  have hin : ∀ y x, ⟪y, toEuclideanCLM (𝕜 := ℂ) O' x⟫_ℂ =
      ⟪addZeros X A y, toEuclideanCLM (𝕜 := ℂ) O (addZeros X A x)⟫_ℂ := fun y x ↦ by
    rw [hL]; exact ContinuousLinearMap.adjoint_inner_right Z _ _
  refine ⟨O', mem_supportedOperators_iff_forall_commute.mpr fun K hK ↦ ?_, ?_, fun x ↦
    (hin x x).symm⟩
  · have hc : Commute O (withIdentity A K) :=
      commute_of_mem_supportedOperators_of_disjoint hO (withIdentity_mem_supportedOperators hK) (by
        refine Finset.disjoint_left.mpr fun s h1 h2 ↦ ?_
        rcases s with v | a
        · exact Finset.mem_compl.mp (Finset.inl_mem_disjSum.mp h2) (Finset.inl_mem_disjSum.mp h1)
        · simp at h2)
    refine (toEuclideanCLM (𝕜 := ℂ)).injective (ContinuousLinearMap.ext fun x ↦
      ext_inner_left ℂ fun y ↦ ?_)
    rw [map_mul, map_mul]
    change ⟪y, toEuclideanCLM (𝕜 := ℂ) O' (toEuclideanCLM (𝕜 := ℂ) K x)⟫_ℂ =
      ⟪y, toEuclideanCLM (𝕜 := ℂ) K (toEuclideanCLM (𝕜 := ℂ) O' x)⟫_ℂ
    rw [hin, inner_apply_eq K, hin,
      ← withIdentity_addZeros, ← withIdentity_addZeros, ← conjTranspose_withIdentity,
      ← inner_apply_eq,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hc.eq]
  · rw [← l2_opNorm_toEuclideanCLM, hL, ← l2_opNorm_toEuclideanCLM O]
    have hZ : ‖Z‖ ≤ 1 := (addZeros X A).norm_toContinuousLinearMap_le
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖ContinuousLinearMap.adjoint Z‖ * ‖(toEuclideanCLM (𝕜 := ℂ) O).comp Z‖
        ≤ 1 * (‖toEuclideanCLM (𝕜 := ℂ) O‖ * 1) := by
          refine mul_le_mul ?_ ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr))
            (norm_nonneg _) zero_le_one
          rw [LinearIsometryEquiv.norm_map]; exact hZ
      _ = _ := by ring

end QuantumCircuit
