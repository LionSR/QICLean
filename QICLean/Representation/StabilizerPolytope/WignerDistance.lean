/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerPolytope.StabilizerState
public import Mathlib.Analysis.Convex.Combination

/-!
# The Wigner function of qubits and the distance to the stabilizer polytope

The Wigner function of a matrix `ρ` on the qubits `V` is `W_ρ(α) = 2^{-|V|} tr (ρ A_α)`, where
`α = (q, p)` and `A_α` is the product over the qubits of
`(1 + (-1)^p X + (-1)^{q+p} Y + (-1)^q Z) / 2`. This is the product construction of Wootters in the
convention of arXiv:2603.20792, Section "Discrete Phase Space and the Wigner Function". The Wigner
distance of `ρ` is the least `ℓ¹` distance of `W_ρ` to the Wigner functions of the convex hull of
the pure stabilizer states, and the robustness of `ρ` is the least `ℓ¹` weight of a real
decomposition of `ρ` into pure stabilizer states.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators

namespace StabilizerPolytope

/-- The phase point operator `(1 + (-1)^p X + (-1)^{q+p} Y + (-1)^q Z) / 2` of one qubit. -/
noncomputable def phasePoint (q p : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  ((1 / 2 : ℂ) • (1 + bitSign p • !![0, 1; 1, 0] +
    bitSign (q + p) • !![0, -Complex.I; Complex.I, 0] + bitSign q • !![1, 0; 0, -1]) :
    Matrix (Fin 2) (Fin 2) ℂ)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The phase point operator `A_α` of the qubits `V` at `α = (q, p)`. -/
noncomputable def phasePointOp (α : V → ZMod 2 × ZMod 2) :
    Matrix (V → ZMod 2) (V → ZMod 2) ℂ :=
  piKronecker fun v ↦ phasePoint (α v).1 (α v).2

/-- The Wigner function `W_ρ(α) = 2^{-n} tr (ρ A_α)` (arXiv:2603.20792, `eq:wigner_def`). -/
noncomputable def wigner (ρ : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) (α : V → ZMod 2 × ZMod 2) : ℝ :=
  ((ρ * phasePointOp α).trace).re / 2 ^ Fintype.card V

/-- The density matrices of the pure stabilizer states. -/
def pureStabilizerStates (V : Type*) [Fintype V] [DecidableEq V] :
    Set (Matrix (V → ZMod 2) (V → ZMod 2) ℂ) :=
  {σ | ∃ ψ, IsStabilizerState ψ ∧ σ = vecMulVec ψ (star ψ)}

/-- The `ℓ¹` distances of the Wigner function of `ρ` to the Wigner functions of the mixtures of pure
stabilizer states. -/
noncomputable def wignerDistances (ρ : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) : Set ℝ :=
  (fun σ ↦ ∑ α, |wigner ρ α - wigner σ α|) '' convexHull ℝ (pureStabilizerStates V)

/-- **The Wigner distance** `C(ρ)` to the stabilizer polytope (arXiv:2603.20792, Definition
`def:C`). -/
noncomputable def wignerDistance (ρ : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) : ℝ :=
  sInf (wignerDistances ρ)

/-- The `ℓ¹` weights of the real decompositions of `ρ` into pure stabilizer states. -/
def stabilizerWeights (ρ : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) : Set ℝ :=
  {r | ∃ (k : ℕ) (x : Fin k → ℝ) (σ : Fin k → Matrix (V → ZMod 2) (V → ZMod 2) ℂ),
    (∀ i, σ i ∈ pureStabilizerStates V) ∧ ρ = ∑ i, x i • σ i ∧ r = ∑ i, |x i|}

/-- **The robustness** `Γ(ρ)` with respect to the pure stabilizer states (arXiv:2603.20792,
`eq:Gamma`). -/
noncomputable def stabilizerRobustness (ρ : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) : ℝ :=
  sInf (stabilizerWeights ρ)

section Entries

theorem phasePoint_apply (q p s t : ZMod 2) : phasePoint q p s t =
    if s = t then (1 + bitSign q * bitSign s) / 2
    else bitSign p * (1 + bitSign q * bitSign t * Complex.I) / 2 := by
  have hd (y : ZMod 2) : y = 0 ∨ y = 1 := by revert y; decide
  rw [phasePoint, bitSign_add]
  rcases hd s with rfl | rfl <;> rcases hd t with rfl | rfl
  · change (1 / 2 : ℂ) * (1 + bitSign p * 0 + bitSign q * bitSign p * 0 + bitSign q * 1) = _
    simp; ring
  · change (1 / 2 : ℂ) * (0 + bitSign p * 1 + bitSign q * bitSign p * (-Complex.I) +
      bitSign q * 0) = _
    simp; ring
  · change (1 / 2 : ℂ) * (0 + bitSign p * 1 + bitSign q * bitSign p * Complex.I +
      bitSign q * 0) = _
    simp; ring
  · change (1 / 2 : ℂ) * (1 + bitSign p * 0 + bitSign q * bitSign p * 0 + bitSign q * (-1)) = _
    simp; ring

omit [DecidableEq V] in
theorem conjTranspose_phasePointOp (α : V → ZMod 2 × ZMod 2) :
    (phasePointOp α)ᴴ = phasePointOp α := by
  rw [phasePointOp, conjTranspose_piKronecker]
  congr 1
  funext v
  ext s t
  have hd (y : ZMod 2) : y = 0 ∨ y = 1 := by revert y; decide
  rw [conjTranspose_apply, phasePoint_apply, phasePoint_apply]
  generalize (α v).1 = q
  generalize (α v).2 = p
  rcases hd s with rfl | rfl <;> rcases hd t with rfl | rfl <;> rcases hd q with rfl | rfl <;>
    rcases hd p with rfl | rfl <;> simp

/-- The phase point operators of one qubit are orthogonal, in the form of a sum over the points. -/
theorem sum_phasePoint_mul (s t s' t' : ZMod 2) :
    ∑ α : ZMod 2 × ZMod 2, phasePoint α.1 α.2 s t * phasePoint α.1 α.2 s' t' =
      if s = t' ∧ t = s' then 2 else 0 := by
  have hd (y : ZMod 2) : y = 0 ∨ y = 1 := by revert y; decide
  have hu (f : ZMod 2 → ℂ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f
  rw [Fintype.sum_prod_type]
  simp only [hu, phasePoint_apply]
  rcases hd s with rfl | rfl <;> rcases hd t with rfl | rfl <;> rcases hd s' with rfl | rfl <;>
    rcases hd t' with rfl | rfl <;> simp <;> ring_nf <;> simp <;> norm_num

theorem sum_phasePointOp_mul (s t σ τ : V → ZMod 2) :
    ∑ α : V → ZMod 2 × ZMod 2, phasePointOp α s t * phasePointOp α σ τ =
      if s = τ ∧ t = σ then 2 ^ Fintype.card V else 0 := by
  simp only [phasePointOp, piKronecker_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun v (β : ZMod 2 × ZMod 2) ↦
    phasePoint β.1 β.2 (s v) (t v) * phasePoint β.1 β.2 (σ v) (τ v)]
  simp only [sum_phasePoint_mul]
  split_ifs with hst
  · simp [hst.1, hst.2]
  · rw [not_and_or] at hst
    rcases hst with h1 | h1
    · obtain ⟨v, hv⟩ := Function.ne_iff.mp h1
      exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun h2 ↦ hv h2.1)
    · obtain ⟨v, hv⟩ := Function.ne_iff.mp h1
      exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun h2 ↦ hv h2.2)

/-- A matrix is recovered from its traces with the phase point operators. -/
theorem sum_trace_mul_phasePointOp (M : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) (σ τ : V → ZMod 2) :
    ∑ α, (M * phasePointOp α).trace * phasePointOp α σ τ = 2 ^ Fintype.card V * M σ τ := by
  have h (α : V → ZMod 2 × ZMod 2) : (M * phasePointOp α).trace * phasePointOp α σ τ =
      ∑ s, ∑ t, M s t * (phasePointOp α t s * phasePointOp α σ τ) := by
    simp only [trace, diag_apply, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  simp only [h]
  rw [Finset.sum_comm]
  have h2 (s : V → ZMod 2) : ∑ α, ∑ t, M s t * (phasePointOp α t s * phasePointOp α σ τ) =
      ∑ t, M s t * if t = τ ∧ s = σ then 2 ^ Fintype.card V else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.mul_sum, sum_phasePointOp_mul]
  simp only [h2]
  rw [Finset.sum_eq_single σ, Finset.sum_eq_single τ]
  · simp [mul_comm]
  · intro t _ ht
    simp [ht]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

end Entries

end StabilizerPolytope
