/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Semigroup.Kernel
public import QICLean.Channel.Semigroup.LindbladForm.Basic
public import QICLean.Channel.KrausMap.KrausAction
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Kernel of the Liouvillian — Wolf Theorem 7.2

This file formalizes the faithful-stationary-state kernel/commutant statement
from Wolf Theorem 7.2. For a Lindblad form

$$
L(\rho) = i(\rho H - H \rho) + \sum_j \left(L_j \rho L_j^\dagger -
  \frac{1}{2} L_j^\dagger L_j \rho - \frac{1}{2} \rho L_j^\dagger L_j\right),
$$

we define the adjoint / Heisenberg generator `L*` by the trace-pairing identity

$$
\operatorname{tr}(\rho \, L^*(A)) = \operatorname{tr}(L(\rho) \, A).
$$

With the Schrödinger-picture sign convention used in `LindbladForm.toLinearMap`,
the Hamiltonian term in `L*` is `i (H A - A H)`.

## Main results

* `LindbladForm.toAdjointLinearMap` — the adjoint / Heisenberg generator.
* `LindbladForm.trace_mul_toAdjointLinearMap_eq_trace_toLinearMap_mul` — the
  trace-pairing identity characterizing `L*`.
* `LindbladForm.mem_adjointKernel_of_mem_commutant` — if `A` commutes with the
  Hamiltonian, the Lindblad operators, and their adjoints, then `L*(A) = 0`
  (Wolf Theorem 7.2, easy direction).
* `LindbladForm.adjointKernel_eq_commutant_of_hasFaithfulStationaryState` — the
  Wolf Theorem 7.2, faithful direction.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators NNReal MatrixOrder TNOperatorSpace
open Matrix Finset

noncomputable section

variable {D : ℕ}

namespace LindbladForm

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The dissipative part of the adjoint / Heisenberg generator for a single
Lindblad operator. -/
def adjointDissipator (Lop : Mat) (A : Mat) : Mat :=
  Lopᴴ * A * Lop -
  (1 / 2 : ℂ) • (Lopᴴ * Lop * A) -
  (1 / 2 : ℂ) • (A * (Lopᴴ * Lop))

/-- The adjoint / Heisenberg generator attached to a Lindblad form.

It is characterized below by the trace-pairing identity
`trace (ρ * F.toAdjointLinearMap A) = trace (F.toLinearMap ρ * A)`. -/
def toAdjointLinearMap (F : LindbladForm D) :
    Mat →ₗ[ℂ] Mat :=
  Kraus.adjointMapLM F.L - LinearMap.mulRight ℂ F.toGeneratorDecomp.κ -
    LinearMap.mulLeft ℂ F.toGeneratorDecomp.κᴴ

@[simp] theorem toAdjointLinearMap_apply_raw (F : LindbladForm D) (A : Mat) :
    F.toAdjointLinearMap A =
      Kraus.adjointMap F.L A - A * F.toGeneratorDecomp.κ - F.toGeneratorDecomp.κᴴ * A := by
  simp only [toAdjointLinearMap, LinearMap.sub_apply, Kraus.adjointMapLM_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply]

/-- Explicit Heisenberg-picture formula for the adjoint generator. -/
theorem toAdjointLinearMap_apply (F : LindbladForm D) (A : Mat) :
    F.toAdjointLinearMap A =
      Complex.I • (F.H * A - A * F.H) + ∑ j : Fin F.r, adjointDissipator (F.L j) A := by
  rw [toAdjointLinearMap_apply_raw, F.conjTranspose_κ, LindbladForm.toGeneratorDecomp,
    Kraus.adjointMap]
  simp only [adjointDissipator, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, add_mul, mul_add, neg_mul, smul_mul_assoc, mul_smul_comm]
  module

/-- The trace-pairing identity characterizing `toAdjointLinearMap`. -/
theorem trace_mul_toAdjointLinearMap_eq_trace_toLinearMap_mul
    (F : LindbladForm D) (ρ A : Mat) :
    Matrix.trace (ρ * F.toAdjointLinearMap A) = Matrix.trace (F.toLinearMap ρ * A) := by
  have hφ : trace (ρ * Kraus.adjointMap F.L A) = trace (F.toGeneratorDecomp.φ ρ * A) := by
    rw [trace_mul_comm, ← Kraus.trace_mul_map_eq_trace_adjointMap_mul, trace_mul_comm]
    rfl
  rw [F.toLinearMap_eq_generatorDecomp, GeneratorDecomp.toLinearMap_apply,
    toAdjointLinearMap_apply_raw]
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, hφ, trace_mul_cycle' ρ A, Matrix.mul_assoc]

@[simp] theorem toAdjointLinearMap_conjTranspose (F : LindbladForm D) (A : Mat) :
    F.toAdjointLinearMap Aᴴ = (F.toAdjointLinearMap A)ᴴ := by
  simp only [toAdjointLinearMap_apply_raw, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_conjTranspose, Kraus.adjointMap_conjTranspose, sub_right_comm]

/-- The commutant of the Hamiltonian, the Lindblad operators, and their adjoints. -/
def commutant (F : LindbladForm D) : Set Mat :=
  {A | A * F.H = F.H * A ∧
      ∀ j : Fin F.r, A * F.L j = F.L j * A ∧ A * (F.L j)ᴴ = (F.L j)ᴴ * A}

@[simp] theorem mem_commutant (F : LindbladForm D) (A : Mat) :
    A ∈ F.commutant ↔
      A * F.H = F.H * A ∧
      ∀ j : Fin F.r, A * F.L j = F.L j * A ∧ A * (F.L j)ᴴ = (F.L j)ᴴ * A :=
  Iff.rfl

/-- The kernel of the adjoint generator, viewed as a set. -/
def adjointKernel (F : LindbladForm D) : Set Mat :=
  {A | F.toAdjointLinearMap A = 0}

@[simp] theorem mem_adjointKernel (F : LindbladForm D) (A : Mat) :
    A ∈ F.adjointKernel ↔ F.toAdjointLinearMap A = 0 :=
  Iff.rfl

private theorem adjointDissipator_eq_zero_of_commute {Lop A : Mat}
    (hL : A * Lop = Lop * A) (hLstar : A * Lopᴴ = Lopᴴ * A) :
    adjointDissipator Lop A = 0 := by
  have h1 : Lopᴴ * A * Lop = Lopᴴ * Lop * A := by rw [mul_assoc, hL, ← mul_assoc]
  have h2 : A * (Lopᴴ * Lop) = Lopᴴ * Lop * A := by rw [← mul_assoc, hLstar, h1]
  rw [adjointDissipator, h1, h2]
  module

/-- Wolf Theorem 7.2, easy direction: the commutant lies in the kernel of the
adjoint generator. -/
theorem mem_adjointKernel_of_mem_commutant (F : LindbladForm D) {A : Mat}
    (hA : A ∈ F.commutant) :
    A ∈ F.adjointKernel := by
  rw [mem_adjointKernel, toAdjointLinearMap_apply, hA.1, sub_self, smul_zero, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ adjointDissipator_eq_zero_of_commute (hA.2 j).1 (hA.2 j).2

/-- **Dissipation identity** (Wolf Equation 7.27):
`L*(A†A) = A† L*(A) + L*(A)† A + ∑ⱼ [A, Lⱼ]† [A, Lⱼ]`. -/
private theorem toAdjointLinearMap_conjTranspose_mul_self (F : LindbladForm D) (A : Mat) :
    F.toAdjointLinearMap (Aᴴ * A) =
      Aᴴ * F.toAdjointLinearMap A + (F.toAdjointLinearMap A)ᴴ * A +
        ∑ j : Fin F.r, (A * F.L j - F.L j * A)ᴴ * (A * F.L j - F.L j * A) := by
  have hsum : ∑ j : Fin F.r, (A * F.L j - F.L j * A)ᴴ * (A * F.L j - F.L j * A) =
      Kraus.adjointMap F.L (Aᴴ * A) - Kraus.adjointMap F.L Aᴴ * A -
        Aᴴ * Kraus.adjointMap F.L A +
          Aᴴ * (F.toGeneratorDecomp.κ + F.toGeneratorDecomp.κᴴ) * A := by
    simp only [F.κ_add_conjTranspose_κ, Kraus.adjointMap, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [conjTranspose_sub, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  rw [hsum, ← toAdjointLinearMap_conjTranspose]
  simp only [toAdjointLinearMap_apply_raw, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- An element of the adjoint kernel commutes with the Lindblad operators if there is a faithful
stationary state `ρ`: the dissipation identity gives `L*(A†A) = ∑ⱼ [A, Lⱼ]† [A, Lⱼ] ≥ 0`, and
`tr(ρ L*(A†A)) = tr(L(ρ) A†A) = 0`. -/
private theorem mul_L_eq_of_mem_adjointKernel (F : LindbladForm D) {ρ A : Mat} (hρ : ρ.PosDef)
    (hker : F.toLinearMap ρ = 0) (hA : F.toAdjointLinearMap A = 0) (j : Fin F.r) :
    A * F.L j = F.L j * A := by
  have hid := F.toAdjointLinearMap_conjTranspose_mul_self A
  rw [hA, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, zero_add] at hid
  have hpsd : (F.toAdjointLinearMap (Aᴴ * A)).PosSemidef :=
    hid ▸ posSemidef_sum _ fun _ _ ↦ posSemidef_conjTranspose_mul_self _
  have hzero := posSemidef_eq_zero_of_posDef_trace_mul_eq_zero hpsd hρ (by
    rw [trace_mul_toAdjointLinearMap_eq_trace_toLinearMap_mul, hker, Matrix.zero_mul, trace_zero])
  exact sub_eq_zero.1 (eq_zero_of_sum_conjTranspose_mul_self_eq_zero _ (hid.symm.trans hzero) j)

/-- Wolf Theorem 7.2, faithful direction.

The dissipation identity (Wolf Equation 7.27) shows that `A` and `A†` commute with every `Lⱼ`, so
`L*(A) = 0` reduces to `[H, A] = 0`. -/
theorem mem_commutant_of_mem_adjointKernel_of_hasFaithfulStationaryState
    (F : LindbladForm D)
    (hstat : HasFaithfulStationaryState (D := D) F.toLinearMap)
    {A : Mat} (hA : A ∈ F.adjointKernel) :
    A ∈ F.commutant := by
  obtain ⟨ρ, -, hρ, hker⟩ := hstat
  have hL := F.mul_L_eq_of_mem_adjointKernel hρ hker hA
  have hLstar (j : Fin F.r) : A * (F.L j)ᴴ = (F.L j)ᴴ * A := by
    have h := F.mul_L_eq_of_mem_adjointKernel hρ hker (A := Aᴴ)
      (by rw [toAdjointLinearMap_conjTranspose, hA, conjTranspose_zero]) j
    simpa using (congrArg conjTranspose h).symm
  refine ⟨?_, fun j ↦ ⟨hL j, hLstar j⟩⟩
  rw [mem_adjointKernel, toAdjointLinearMap_apply,
    Finset.sum_eq_zero fun j _ ↦ adjointDissipator_eq_zero_of_commute (hL j) (hLstar j), add_zero,
    smul_eq_zero, or_iff_right Complex.I_ne_zero] at hA
  exact (sub_eq_zero.1 hA).symm

/-- Wolf Theorem 7.2: under a faithful stationary state, the adjoint kernel equals
the commutant. -/
theorem adjointKernel_eq_commutant_of_hasFaithfulStationaryState
    (F : LindbladForm D)
    (hstat : HasFaithfulStationaryState (D := D) F.toLinearMap) :
    F.adjointKernel = F.commutant :=
  Set.ext fun _ ↦ ⟨F.mem_commutant_of_mem_adjointKernel_of_hasFaithfulStationaryState hstat,
    F.mem_adjointKernel_of_mem_commutant⟩

end LindbladForm
