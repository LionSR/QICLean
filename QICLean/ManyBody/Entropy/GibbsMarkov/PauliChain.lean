/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.Anticommutation
public import QICLean.Algebra.SpinCover.Basic
public import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Three-spin witness for both sharp powers

Use the bonds `Zₓ Xᵧ` and `Zᵧ Z_z`. The same witness works with
arbitrarily many spectator spins in any of the three regions.
-/

@[expose] public section

open Matrix SpinCover
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {x y z : V} {A B C : Finset V}

local notation "Q" => fun _ : V ↦ Fin 2

/-- Single Pauli operator on a finite qubit system. Indices 0, 1, 2 label `X, Y, Z`. -/
noncomputable def pauliAt (x : V) (i : Fin 3) :=
  placeAt (X := Q) x (pauli i)

/-- A one-site Pauli observable is Hermitian. -/
theorem isHermitian_pauliAt (x : V) (i : Fin 3) : (pauliAt x i).IsHermitian := by
  apply isHermitian_placeAt
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [pauli]

/-- Each Pauli operator is a self-inverse observable. -/
@[simp]
theorem pauliAt_sq (x : V) (i : Fin 3) : pauliAt x i ^ 2 = 1 := by
  have h : pauli i * pauli i = 1 := by fin_cases i <;> rw [pauli_mul_eq]
  rw [pauliAt, sq, ← placeAt_mul, h, placeAt_one]

/-- Tensoring with arbitrary spectators preserves tracelessness. -/
@[simp]
theorem trace_pauliAt (x : V) (i : Fin 3) : (pauliAt x i).trace = 0 := by
  rw [pauliAt, ← place_siteEquiv_eq_placeAt, trace_place, trace_submatrix_equiv, trace_pauli,
    mul_zero]

/-- Single-site support. -/
theorem pauliAt_mem {D : Finset V} (hx : x ∈ D) (i : Fin 3) :
    pauliAt x i ∈ supportedOperators Q D :=
  supportedOperators_mono (X := Q) (Finset.singleton_subset_iff.mpr hx)
    (placeAt_mem_supportedOperators (X := Q) x (pauli i))

/-- Pauli operators at distinct sites commute. -/
theorem pauliAt_commute (h : x ≠ y) (i j : Fin 3) : Commute (pauliAt x i) (pauliAt y j) :=
  commute_of_mem_supportedOperators_of_disjoint
    (pauliAt_mem (Finset.mem_singleton_self x) i) (pauliAt_mem (Finset.mem_singleton_self y) j)
    (by simpa using h)

/-- Local anticommutation at the middle site of the chain. -/
theorem pauliAt_XZ (y : V) : pauliAt y 0 * pauliAt y 2 = -(pauliAt y 2 * pauliAt y 0) := by
  have h : pauli 0 * pauli 2 = -(pauli 2 * pauli 0) := by
    rw [pauli_mul_eq, pauli_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [pauliAt, pauliAt, ← placeAt_mul, ← placeAt_mul, h, placeAt_neg]

/-- A Pauli bond disappears upon averaging out its first site. -/
theorem regionExpectation_pauliAt_mul {D : Finset V} (hx : x ∉ D) (hy : y ∈ D)
    (i j : Fin 3) :
    regionExpectation D (pauliAt x i * pauliAt y j) = 0 := by
  have h := regionExpectation_of_disjoint (Finset.disjoint_singleton_left.mpr hx)
    (pauliAt_mem (Finset.mem_singleton_self x) i) (isHermitian_pauliAt x i)
  simp only [normTr, trace_pauliAt, Complex.zero_re, zero_div, zero_smul] at h
  have hh := regionExpectation_mul_mul (A := pauliAt x i)
    (one_mem (supportedOperators Q D)) (pauliAt_mem hy j)
  simpa only [one_mul, h, zero_mul] using hh

namespace GlobalMarkov

/-- Two Pauli bonds through a buffer realize the sharp quartic and sixth-order
bounds in `IsSpinPair.sharp` for every pair of normalized couplings. -/
theorem isSpinPair_pauliAt (hp : IsTripartition A B C) (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C) :
    IsSpinPair A B C (pauliAt x 2 * pauliAt y 0) (pauliAt z 2 * pauliAt y 2) := by
  have hxy := Finset.disjoint_left.mp hp.disjoint_AB hx
  have hxz := Finset.disjoint_left.mp hp.disjoint_AC hx
  have hzy := Finset.disjoint_left.mp hp.disjoint_BC.symm hz
  have hzx := Finset.disjoint_left.mp hp.disjoint_AC.symm hz
  have c₁ := pauliAt_commute (show x ≠ y by rintro rfl; contradiction) 2 0
  have c₂ := pauliAt_commute (show z ≠ y by rintro rfl; contradiction) 2 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_mul, (isHermitian_pauliAt _ _).eq,
      (isHermitian_pauliAt _ _).eq, c₁.eq]
  · rw [IsHermitian, conjTranspose_mul, (isHermitian_pauliAt _ _).eq,
      (isHermitian_pauliAt _ _).eq, c₂.eq]
  · rw [c₁.mul_pow, pauliAt_sq, pauliAt_sq, one_mul]
  · rw [c₂.mul_pow, pauliAt_sq, pauliAt_sq, one_mul]
  · have c₃ := pauliAt_commute (show x ≠ z by rintro rfl; contradiction) 2 2
    have c₄ := pauliAt_commute (show y ≠ z by rintro rfl; contradiction) 0 2
    have c₅ := pauliAt_commute (show y ≠ x by rintro rfl; contradiction) 2 2
    rw [← mul_assoc, c₄.right_comm, mul_assoc, pauliAt_XZ, mul_neg, c₃.eq,
      ← mul_assoc (pauliAt z 2 * pauliAt y 2), c₅.right_comm, mul_assoc (pauliAt z 2 * _)]
  · exact mul_mem (pauliAt_mem (Finset.mem_union_left B hx) _)
      (pauliAt_mem (Finset.mem_union_right A hy) _)
  · exact mul_mem (pauliAt_mem (Finset.mem_union_right B hz) _)
      (pauliAt_mem (Finset.mem_union_left C hy) _)
  · exact regionExpectation_pauliAt_mul (by simp [hxy, hxz]) (Finset.mem_union_left C hy) _ _
  exact regionExpectation_pauliAt_mul (by simp [hzx, hzy]) (Finset.mem_union_right A hy) _ _

open Filter Topology

/-- Uniform obstruction to improving the two powers. On every qubit
tripartition with three nonempty parts there is a norm-one Hamiltonian
attaining the two positive coefficients simultaneously. -/
theorem exists_sharp_pauli_chain (hp : IsTripartition A B C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    ∃ L ∈ supportedOperators Q (A ∪ B), ∃ R ∈ supportedOperators Q (B ∪ C),
      L.IsHermitian ∧ R.IsHermitian ∧ ‖L + R‖ = 1 ∧
      ∃ h : (L + R).IsHermitian,
        let Δ (β : ℝ) := optimalFreeEnergy β (L + R) -
          optimalMedFreeEnergy β L R hp.disjoint_AB hp.disjoint_BC
        let I (β : ℝ) := mixedCMI (gibbsState β (L + R)) (gibbsState_isHermitian β h) A B C
        Tendsto (fun β ↦ I β / β ^ 4) (𝓝[≠] 0) (𝓝 (1 / 24)) ∧
        Tendsto (fun β ↦ Δ β / β ^ 4) (𝓝[≠] 0) (𝓝 (1 / 24)) ∧
        Tendsto (fun β ↦ (Δ β - I β) / β ^ 6) (𝓝[≠] 0) (𝓝 (1 / 72)) := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  obtain ⟨z, hz⟩ := hC
  have s := isSpinPair_pauliAt hp hx hy hz
  let a : ℝ := Real.sqrt (1 / 2)
  have hs : a ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hab : a ^ 2 + a ^ 2 = 1 := by rw [hs]; norm_num
  refine ⟨a • (pauliAt x 2 * pauliAt y 0), ?_, a • (pauliAt z 2 * pauliAt y 2), ?_,
    s.left.smul (IsSelfAdjoint.all a), s.right.smul (IsSelfAdjoint.all a),
    s.norm_eq_one hab, s.hermitian a a, ?_⟩
  · rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ s.left_mem
  · rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ s.right_mem
  simpa only [show a ^ 2 * a ^ 2 / 6 = 1 / 24 by rw [hs]; norm_num,
    show a ^ 2 * a ^ 2 / 18 = 1 / 72 by rw [hs]; norm_num] using s.sharp hp hab

end GlobalMarkov

end ManyBody
