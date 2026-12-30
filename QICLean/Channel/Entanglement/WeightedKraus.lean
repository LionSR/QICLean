/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.WeightedPower
public import QICLean.Channel.KrausMap.KrausMap

/-!
# Integer certificates for a nonbreaking IPT square

An integer Kraus family prescribes a real positive Choi matrix.
The only additional tests are a linear system on its Gram entries,
two zero-weight masks and nonbreaking of their composition.
-/

@[expose] public section

open Matrix ChoiRectangular
open scoped Matrix ComplexOrder MatrixOrder

namespace Kraus

variable {ι α β : Type*} {a b d : ℕ}

/-- Integer matrices viewed as complex matrices. -/
def _root_.Matrix.complexOfInt (A : Matrix α β ℤ) : Matrix α β ℂ :=
  A.map (Int.castRingHom ℂ)

/-- The output-input Gram matrix before dividing by the input dimension. -/
def intChoi [Fintype ι] (K : ι → Matrix α β ℤ) : Matrix (α × β) (α × β) ℤ :=
  Matrix.of fun p q => ∑ l, K l p.1 p.2 * K l q.1 q.2

/-- Restrict Kraus entries to the cells on which the weight is zero. -/
def zeroMask {R : Type*} [Zero R] (w : α × β → ℕ) (A : Matrix α β R) : Matrix α β R :=
  Matrix.of fun i j => if w (i, j) = 0 then A i j else 0

variable [Fintype ι]

/-- A finite integer Kraus family acting on complex matrices. -/
noncomputable def intMap [Fintype β] (K : ι → Matrix α β ℤ) :
    Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ :=
  mapLM (complexOfInt ∘ K)

/-- Entrywise identity for the normalized Choi matrix. -/
theorem choiMatrix_intMap (K : ι → Matrix (Fin b) (Fin a) ℤ)
    (p q : Fin b × Fin a) :
    choiMatrix (intMap K) p q = (a : ℂ)⁻¹ * intChoi K p q := by
  obtain ⟨i, u⟩ := p
  obtain ⟨j, v⟩ := q
  rw [choiMatrix_apply_single, intMap, mapLM_apply, map_apply]
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, ite_and, complexOfInt, intChoi]

/-- Ordinary transpose symmetry follows from reality. -/
theorem transpose_choiMatrix_intMap (K : ι → Matrix (Fin b) (Fin a) ℤ) :
    (choiMatrix (intMap K))ᵀ = choiMatrix (intMap K) := by
  ext p q
  simp only [transpose_apply, choiMatrix_intMap, intChoi, of_apply, mul_comm]

/-- Transferring a compatibility certificate uses only entrywise equalities. -/
theorem weightCompatible_choiMatrix_intMap {K : ι → Matrix (Fin b) (Fin a) ℤ}
    {w : Fin b × Fin a → ℕ} (h : WeightCompatible w (intChoi K)) :
    WeightCompatible w (choiMatrix (intMap K)) := by
  intro i j u v hle
  rw [choiMatrix_intMap, choiMatrix_intMap, h _ _ _ _ hle]
  split <;> simp

/-- The principal mask on the Choi matrix is an entrywise mask on each
individual Kraus matrix, even when the family is redundant. -/
theorem weightedMap_zero_intMap (p : Fin d × Fin d → ℕ)
    (K : ι → Matrix (Fin d) (Fin d) ℤ) :
    weightedMap p 0 (choiMatrix (intMap K)) = intMap (zeroMask p ∘ K) := by
  apply choiMatrix_injective
  rw [weightedMap, choiMatrix_mapOfChoiMatrix]
  ext ⟨i, u⟩ ⟨j, v⟩
  rw [weightMatrix_zero, choiMatrix_intMap, choiMatrix_intMap]
  by_cases hi : p (i, u) = 0 <;> by_cases hj : p (j, v) = 0 <;>
    simp [intChoi, zeroMask, hi, hj]

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- A certificate over the integers suffices for a complex IPT map having
a positive definite Choi matrix and a nonbreaking square. -/
theorem exists_ipt_square_of_intChoi {K : ι → Matrix (Fin d) (Fin d) ℤ}
    {w p q : Fin d × Fin d → ℕ} {m n : Fin d → ℕ}
    (hw : WeightCompatible w (intChoi K))
    (h₁ : ∀ a i, w (a, i) = p (a, i) + m a)
    (h₂ : ∀ a i, w (a, i) + m i = q (a, i) + n a)
    (hn : ¬ IsEntanglementBreaking ((intMap (zeroMask q ∘ K)).comp (intMap (zeroMask p ∘ K)))) :
    ∃ T : Module.End ℂ Mat, (choiMatrix T).PosDef ∧ IsIPTMap T ∧
      ¬ IsEntanglementBreaking (T ^ 2) := by
  have hp := (isCPMap_iff_choiMatrix_posSemidef (intMap K)).mp (isCPMap_mapLM _)
  apply (weightCompatible_choiMatrix_intMap hw).exists_ipt_nonbreaking_square hp
    (transpose_choiMatrix_intMap K) h₁ h₂
  rwa [weightedMap_zero_intMap, weightedMap_zero_intMap]

end Kraus
