/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

/-!
# Generators of quantum dynamical semigroups

A continuous one-parameter semigroup of quantum channels on `D × D` matrices describes the
memoryless evolution of an open quantum system. The theorem of Gorini, Kossakowski and Sudarshan
and of Lindblad states that such semigroups are exactly the exponentials `exp (t L)` of the maps
`L ρ = -i [H, ρ] + ∑ⱼ (Aⱼ ρ Aⱼᴴ - ½ {Aⱼᴴ Aⱼ, ρ})` with `H` Hermitian.

Convergence and continuity refer to the topology of entrywise convergence of matrices, which in
finite dimension is the topology of every norm.

Sources:
* V. Gorini, A. Kossakowski, E. C. G. Sudarshan, *Completely positive dynamical semigroups of
  N-level systems*, J. Math. Phys. 17, 821 (1976).
* G. Lindblad, *On the generators of quantum dynamical semigroups*, Comm. Math. Phys. 48, 119
  (1976).
* M. M. Wolf, *Quantum Channels & Operations: Guided Tour* (2012), Proposition 7.1 and Theorem 7.1.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace GKSL

variable {D : ℕ}

/-- A linear map `E` on `D × D` matrices is **completely positive** when, for every `k`, applying
`E` to each `D × D` block of a positive semidefinite matrix on `ℂ^D ⊗ ℂ^k` gives a positive
semidefinite matrix; that is, `E ⊗ id_k` is positive for every `k`. -/
def IsCompletelyPositive (E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin D × Fin k) (Fin D × Fin k) ℂ), X.PosSemidef →
    (Matrix.of fun p q : Fin D × Fin k ↦
      E (Matrix.of fun i j ↦ X (i, p.2) (j, q.2)) p.1 q.1).PosSemidef

/-- A **quantum channel** on `D × D` matrices: a completely positive trace-preserving linear map. -/
structure IsChannel (E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) : Prop where
  /-- The map is completely positive. -/
  completelyPositive : IsCompletelyPositive E
  /-- The map preserves the trace. -/
  trace_map : ∀ X, (E X).trace = X.trace

/-- A **quantum dynamical semigroup** on `D × D` matrices: channels `T t` for `t ≥ 0` with
`T 0 = id` and `T (s + t) = T s ∘ T t`, such that `t ↦ T t X` is continuous on `[0, ∞)` for every
matrix `X`. The values `T t` at negative `t` are not constrained. -/
structure IsQuantumDynamicalSemigroup
    (T : ℝ → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) : Prop where
  /-- Each `T t` with `t ≥ 0` is a quantum channel. -/
  channel : ∀ t, 0 ≤ t → IsChannel (T t)
  /-- The semigroup starts at the identity. -/
  map_zero : T 0 = LinearMap.id
  /-- The semigroup law. -/
  map_add : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s ∘ₗ T t
  /-- Continuity in time, entry by entry. -/
  continuousOn : ∀ X, ContinuousOn (fun t ↦ T t X) (Set.Ici 0)

/-- `T` is **generated** by `L` when `T t = exp (t L)` for `t ≥ 0`: for every matrix `X`, the series
`∑ₖ (tᵏ / k!) Lᵏ X` converges to `T t X`, entry by entry. -/
def IsGeneratedBy (T : ℝ → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ))
    (L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ X,
    HasSum (fun k : ℕ ↦ ((t : ℂ) ^ k / (k.factorial : ℂ)) • (L ^ k) X) (T t X)

/-- `L` has **Lindblad form** when there are a Hermitian matrix `H` and finitely many matrices
`A₁, …, Aᵣ` with
`L ρ = -i (H ρ - ρ H) + ∑ⱼ (Aⱼ ρ Aⱼᴴ - ½ (Aⱼᴴ Aⱼ ρ + ρ Aⱼᴴ Aⱼ))` for every matrix `ρ`. -/
def HasLindbladForm (L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) : Prop :=
  ∃ (r : ℕ) (H : Matrix (Fin D) (Fin D) ℂ) (A : Fin r → Matrix (Fin D) (Fin D) ℂ),
    H.IsHermitian ∧ ∀ ρ, L ρ = -Complex.I • (H * ρ - ρ * H) +
      ∑ j, (A j * ρ * (A j)ᴴ - (1 / 2 : ℂ) • ((A j)ᴴ * A j * ρ + ρ * ((A j)ᴴ * A j)))

/-- **Gorini–Kossakowski–Sudarshan–Lindblad theorem, for semigroups.** A family `T t` of linear maps
is a quantum dynamical semigroup if and only if it is `exp (t L)`, for `t ≥ 0`, with a generator `L`
of Lindblad form. -/
theorem isQuantumDynamicalSemigroup_iff (T : ℝ → Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) :
    IsQuantumDynamicalSemigroup T ↔ ∃ L, HasLindbladForm L ∧ IsGeneratedBy T L := by
  sorry

/-- **Gorini–Kossakowski–Sudarshan–Lindblad theorem, for generators.** A linear map generates a
quantum dynamical semigroup if and only if it has Lindblad form. -/
theorem exists_semigroup_iff_hasLindbladForm (L : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) :
    (∃ T, IsQuantumDynamicalSemigroup T ∧ IsGeneratedBy T L) ↔ HasLindbladForm L := by
  sorry

end GKSL
