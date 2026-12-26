/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerGraph.StabilizerLabels
import Mathlib.Tactic.FinCases

/-!
# Single-qubit Clifford unitaries and the labels of Pauli strings

The Hadamard gate `H` exchanges `X` and `Z`, and the phase gate `S = diag(1, i)` sends `X` to
`Y ∝ XZ` and fixes `Z`. On labels `(a, b)` of `X^a Z^b` they act by `(a, b) ↦ (b, a)` and
`(a, b) ↦ (a, a + b)`, up to a phase. A product `W = ⊗_v U_v` of single-qubit matrices acting so
on every qubit carries every eigenvector of `X^a Z^b` to an eigenvector of the transformed string.

## Main definitions

* `StabilizerGraph.pauliOne`, `StabilizerGraph.hadamardOne`, `StabilizerGraph.phaseOne` — the
  single-qubit Pauli matrices `X^a Z^b`, the Hadamard gate and the phase gate.

## Main results

* `StabilizerGraph.pauliOne_mul_hadamardOne`, `StabilizerGraph.pauliOne_mul_phaseOne` — the
  conjugation rules.
* `StabilizerGraph.isEigen_piKronecker` — eigenvectors under a product of single-qubit matrices.
-/

@[expose] public section

open Finset Matrix StabilizerPolytope Complex
open scoped BigOperators

namespace StabilizerGraph

/-- The single-qubit Pauli matrix `X^a Z^b`. -/
def pauliOne (a b : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  of fun s t ↦ if s = t + a then bitSign (b * t) else 0

/-- The Hadamard gate `2^{-1/2} (-1)^{st}`. -/
noncomputable def hadamardOne : Matrix (ZMod 2) (ZMod 2) ℂ :=
  of fun s t ↦ ((√(1 / 2) : ℝ) : ℂ) * bitSign (s * t)

/-- The phase gate `diag(1, i)`. -/
def phaseOne : Matrix (ZMod 2) (ZMod 2) ℂ :=
  of fun s t ↦ if s = t then (if t = 1 then I else 1) else 0

theorem sum_zmod_two (f : ZMod 2 → ℂ) : ∑ u, f u = f 0 + f 1 := Fin.sum_univ_two f

theorem zmod_two_cases' (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

@[simp] theorem zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

@[simp] theorem zmod_two_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

@[simp] theorem zmod_two_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

theorem sqrt_half_mul_self : ((√(1 / 2) : ℝ) : ℂ) * ((√(1 / 2) : ℝ) : ℂ) = 1 / 2 := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- `H X^a Z^b H = (-1)^{ab} X^b Z^a`. -/
theorem pauliOne_mul_hadamardOne (a b : ZMod 2) :
    pauliOne b a * hadamardOne = bitSign (a * b) • (hadamardOne * pauliOne a b) := by
  ext s t
  rcases zmod_two_cases' a with rfl | rfl <;> rcases zmod_two_cases' b with rfl | rfl <;>
    rcases zmod_two_cases' s with rfl | rfl <;> rcases zmod_two_cases' t with rfl | rfl <;>
    simp [pauliOne, hadamardOne, Matrix.mul_apply, sum_zmod_two, bitSign]

/-- `S X^a Z^b S† = i^a X^a Z^{a+b}`. -/
theorem pauliOne_mul_phaseOne (a b : ZMod 2) :
    pauliOne a (a + b) * phaseOne = (if a = 1 then -I else 1) • (phaseOne * pauliOne a b) := by
  ext s t
  rcases zmod_two_cases' a with rfl | rfl <;> rcases zmod_two_cases' b with rfl | rfl <;>
    rcases zmod_two_cases' s with rfl | rfl <;> rcases zmod_two_cases' t with rfl | rfl <;>
    simp [pauliOne, phaseOne, Matrix.mul_apply, bitSign]

theorem hadamardOne_unitary : hadamardOneᴴ * hadamardOne = 1 := by
  have hs : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext s t
  rcases zmod_two_cases' s with rfl | rfl <;> rcases zmod_two_cases' t with rfl | rfl <;>
    simp [hadamardOne, Matrix.mul_apply, sum_zmod_two, bitSign, conj_ofReal] <;>
    rw [hs] <;> norm_num

theorem phaseOne_unitary : phaseOneᴴ * phaseOne = 1 := by
  ext s t
  rcases zmod_two_cases' s with rfl | rfl <;> rcases zmod_two_cases' t with rfl | rfl <;>
    simp [phaseOne, Matrix.mul_apply]

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem pauliString_eq_piKronecker_pauliOne (a b : V → ZMod 2) :
    pauliString a b = piKronecker fun v ↦ pauliOne (a v) (b v) :=
  pauliString_eq_piKronecker a b

/-- **Conjugation of a Pauli string by a product of single-qubit matrices.** If every `U_v` carries
the single-qubit label `(a, b)` to `τ_v(a, b)` with the phase `ω_v(a, b)`, then `⊗_v U_v` carries
`X^a Z^b` to the string of the transformed labels. -/
theorem pauliString_mul_piKronecker (U : V → Matrix (ZMod 2) (ZMod 2) ℂ)
    (τ : V → ZMod 2 → ZMod 2 → ZMod 2 × ZMod 2) (ω : V → ZMod 2 → ZMod 2 → ℂ)
    (h : ∀ v a b, pauliOne (τ v a b).fst (τ v a b).snd * U v = ω v a b • (U v * pauliOne a b))
    (x : (V → ZMod 2) × (V → ZMod 2)) :
    pauliString (fun v ↦ (τ v (x.fst v) (x.snd v)).fst) (fun v ↦ (τ v (x.fst v) (x.snd v)).snd) *
        piKronecker U =
      (∏ v, ω v (x.fst v) (x.snd v)) • (piKronecker U * pauliString x.fst x.snd) := by
  rw [pauliString_eq_piKronecker_pauliOne, pauliString_eq_piKronecker_pauliOne, piKronecker_mul,
    piKronecker_mul]
  ext σ ρ
  simp only [piKronecker_apply, h, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- **Eigenvectors under a product of single-qubit matrices.** -/
theorem isEigen_piKronecker {ψ : (V → ZMod 2) → ℂ} (U : V → Matrix (ZMod 2) (ZMod 2) ℂ)
    (τ : V → ZMod 2 → ZMod 2 → ZMod 2 × ZMod 2) (ω : V → ZMod 2 → ZMod 2 → ℂ)
    (h : ∀ v a b, pauliOne (τ v a b).fst (τ v a b).snd * U v = ω v a b • (U v * pauliOne a b))
    {x : (V → ZMod 2) × (V → ZMod 2)} (hx : IsEigen ψ x) :
    IsEigen (piKronecker U *ᵥ ψ)
      (fun v ↦ (τ v (x.fst v) (x.snd v)).fst, fun v ↦ (τ v (x.fst v) (x.snd v)).snd) := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨(∏ v, ω v (x.fst v) (x.snd v)) * z, ?_⟩
  change pauliString _ _ *ᵥ (piKronecker U *ᵥ ψ) = _
  rw [mulVec_mulVec, pauliString_mul_piKronecker U τ ω h x, smul_mulVec, ← mulVec_mulVec, hz,
    mulVec_smul, smul_smul]

end StabilizerGraph
