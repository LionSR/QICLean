/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Real.ComplexSqrt
public import QICLean.Channel.KrausMap.KrausFamily

/-!
# Mixtures of operators as Kraus families

The mixture that applies the operator `Uᵢ` with weight `pᵢ` is the Kraus family of the operators
`√pᵢ Uᵢ`. For nonnegative weights its map is `ρ ↦ ∑ᵢ pᵢ Uᵢ ρ Uᵢᴴ`, and it is trace-preserving
when the weights form a probability distribution and every `Uᵢ` is an isometry.

## Main definitions

* `KrausFamily.mixture p U` — the operator `Uᵢ` with weight `pᵢ`.

## Main results

* `KrausFamily.map_mixture` — the map of a mixture with nonnegative weights.
* `KrausFamily.isTP_mixture` — a mixture of isometries with probability weights is
  trace-preserving (Wolf, *Quantum Channels & Operations*, §2.1).
-/

@[expose] public section

open Matrix

namespace KrausFamily

variable {α β κ : Type} [Fintype κ]

/-- The mixture that applies the operator `U i` with weight `p i`: the Kraus operators are
`√(p i) • U i`. -/
noncomputable def mixture (p : κ → ℝ) (U : κ → Matrix β α ℂ) : KrausFamily α β :=
  ⟨κ, fun i ↦ ((√(p i) : ℝ) : ℂ) • U i⟩

@[simp]
theorem mixture_op (p : κ → ℝ) (U : κ → Matrix β α ℂ) (i : (mixture p U).Index) :
    (mixture p U).op i = ((√(p i) : ℝ) : ℂ) • U i :=
  rfl

/-- The weighted conjugation by one operator of a mixture. -/
private theorem smul_mul_mul_conjTranspose_smul {p : ℝ} (hp : 0 ≤ p) {m n : Type}
    [Fintype n] (U : Matrix m n ℂ) (ρ : Matrix n n ℂ) :
    ((√p : ℝ) : ℂ) • U * ρ * (((√p : ℝ) : ℂ) • U)ᴴ = (p : ℂ) • (U * ρ * Uᴴ) := by
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← sq, Complex.ofReal_sqrt_sq p hp]

/-- The map of a mixture with nonnegative weights is `ρ ↦ ∑ᵢ pᵢ Uᵢ ρ Uᵢᴴ`. -/
theorem map_mixture [Fintype α] {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (U : κ → Matrix β α ℂ)
    (ρ : Matrix α α ℂ) : (mixture p U).map ρ = ∑ i, (p i : ℂ) • (U i * ρ * (U i)ᴴ) := by
  rw [map_apply]
  exact Finset.sum_congr rfl fun i _ ↦ smul_mul_mul_conjTranspose_smul (hp i) (U i) ρ

/-- A mixture of isometries whose weights form a probability distribution is trace-preserving
(Wolf, *Quantum Channels & Operations*, §2.1). -/
theorem isTP_mixture [Fintype β] [DecidableEq α] {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) {U : κ → Matrix β α ℂ} (hU : ∀ i, (U i)ᴴ * U i = 1) :
    (mixture p U).IsTP := by
  change ∑ i : κ, (((√(p i) : ℝ) : ℂ) • U i)ᴴ * (((√(p i) : ℝ) : ℂ) • U i) = 1
  have h : ∀ i : κ, (((√(p i) : ℝ) : ℂ) • U i)ᴴ * (((√(p i) : ℝ) : ℂ) • U i) =
      (p i : ℂ) • (1 : Matrix α α ℂ) := fun i ↦ by
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← sq, Complex.ofReal_sqrt_sq (p i) (hp i), hU i]
  rw [Finset.sum_congr rfl fun i _ ↦ h i, ← Finset.sum_smul, ← Complex.ofReal_sum, hsum,
    Complex.ofReal_one, one_smul]

end KrausFamily
