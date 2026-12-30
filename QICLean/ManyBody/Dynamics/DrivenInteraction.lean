/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# Driven interactions with integrated pair strength

Only terms on two or more sites carry a weight. The strength envelope
can vary during the drive. Its integral is the time parameter for
propagation estimates, invariant under affine changes of time.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {G : SimpleGraph V} {F : ℕ∞ → ℝ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- The norm cost paid by terms that can transmit information between sites. -/
noncomputable def Interaction.multiWeight (Φ : Interaction X T) (i : ι) : ℝ :=
  if 1 < (T i).card then ‖Φ.term i‖ else 0

omit [Fintype ι] in
theorem Interaction.multiWeight_nonneg (Φ : Interaction X T) (i : ι) :
    0 ≤ Φ.multiWeight i := by
  unfold multiWeight
  split <;> positivity

omit [Fintype ι] in
theorem Interaction.multiWeight_le (Φ : Interaction X T) (i : ι) :
    Φ.multiWeight i ≤ ‖Φ.term i‖ := by
  unfold multiWeight
  split
  · exact le_rfl
  exact norm_nonneg _

/-- Passing from a full pairwise bound to the smaller cost that ignores on-site fields. -/
theorem Interaction.hasDecayBound_multiWeight {Φ : Interaction X T} {b : ℝ}
    (hb : HasDecayBound G T (fun i ↦ ‖Φ.term i‖) F b) :
    HasDecayBound G T Φ.multiWeight F b :=
  fun x y ↦ (Finset.sum_le_sum fun i _ ↦ Φ.multiWeight_le i).trans (hb x y)

/-- Real change of speed, including reversal. -/
noncomputable def Interaction.rescale (Φ : Interaction X T) (r : ℝ) : Interaction X T :=
  ⟨fun i ↦ (r : ℂ) • Φ.term i, fun i ↦ Subalgebra.smul_mem _ (Φ.mem i) _⟩

theorem Interaction.hamiltonian_rescale (Φ : Interaction X T) (r : ℝ) :
    (Φ.rescale r).hamiltonian = r • Φ.hamiltonian := by
  rw [← Complex.coe_smul]
  exact (Finset.smul_sum (r := (r : ℂ))).symm

omit [Fintype ι] in
theorem Interaction.isHermitian_rescale {Φ : Interaction X T}
    (h : ∀ i, (Φ.term i).IsHermitian) (r : ℝ) (i : ι) : ((Φ.rescale r).term i).IsHermitian := by
  change ((r : ℂ) • Φ.term i).IsHermitian
  rw [IsHermitian, Matrix.conjTranspose_smul, (h i).eq]
  simp

omit [Fintype ι] in
theorem Interaction.multiWeight_rescale (Φ : Interaction X T) (r : ℝ) (i : ι) :
    (Φ.rescale r).multiWeight i = |r| * Φ.multiWeight i := by
  simp only [rescale, multiWeight, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  split <;> simp

theorem Interaction.hasDecayBound_rescale {Φ : Interaction X T} {b : ℝ}
    (h : HasDecayBound G T Φ.multiWeight F b) (r : ℝ) :
    HasDecayBound G T (Φ.rescale r).multiWeight F (|r| * b) := by
  intro x y
  simp_rw [multiWeight_rescale]
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x y) (abs_nonneg _)

/-- A continuous family of interactions, a time-varying bound for the interacting
terms, and its propagator. The convention is `U' = i H U`. -/
structure DrivenInteraction (G : SimpleGraph V) (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (T : ι → Finset V) (F : ℕ∞ → ℝ) where
  /-- The Hamiltonian terms on fixed supports. -/
  terms : ℝ → Interaction X T
  /-- An envelope for the pair sums. -/
  speed : ℝ → ℝ
  /-- The Schrödinger propagator. -/
  path : ℝ → Matrix (Config X) (Config X) ℂ
  /-- Termwise Hermiticity. -/
  hermitian : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ((terms t).term i).IsHermitian
  /-- Termwise continuity. -/
  continuous : ∀ i, ContinuousOn (fun t ↦ (terms t).term i) (Icc 0 1)
  /-- The speed is continuous. -/
  continuous_speed : ContinuousOn speed (Icc 0 1)
  /-- The speed is nonnegative. -/
  nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ speed t
  /-- Only terms acting on several sites enter this estimate. -/
  decay : ∀ t ∈ Icc (0 : ℝ) 1, HasDecayBound G T (terms t).multiWeight F (speed t)
  /-- The path starts at the identity. -/
  initial : path 0 = 1
  /-- Equation of motion with one-sided derivatives allowed at the endpoints. -/
  deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt path
    (Complex.I • ((terms t).hamiltonian * path t)) (Icc 0 1) t

namespace DrivenInteraction

variable (P : DrivenInteraction G X T F)

/-- Integrated strength of the drive on the whole interval. -/
noncomputable def length : ℝ := ∫ t in (0 : ℝ)..1, P.speed t

theorem length_nonneg : 0 ≤ P.length :=
  intervalIntegral.integral_nonneg zero_le_one P.nonneg

theorem continuous_multiWeight (i : ι) :
    ContinuousOn (fun t ↦ (P.terms t).multiWeight i) (Icc 0 1) := by
  by_cases h : 1 < (T i).card
  · simpa only [Interaction.multiWeight, ite_eq_left h] using (P.continuous i).norm
  simp only [Interaction.multiWeight, ite_eq_right h]
  exact continuousOn_const

theorem unitary {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.path t ∈ unitaryGroup (Config X) ℂ :=
  MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
    (G := fun t ↦ (P.terms t).hamiltonian)
    (fun t ht ↦ LocalInteraction.isHermitian_hamiltonian (P.hermitian t ht)) P.initial P.deriv ht

/-- Heisenberg evolution from the beginning of the drive to the end. -/
noncomputable def evolve (A : Op) : Op := (P.path 1)ᴴ * A * P.path 1

theorem norm_evolve (A : Op) : ‖P.evolve A‖ = ‖A‖ :=
  MatrixEvolution.norm_conjTranspose_mul_mul_eq
    (P.unitary ⟨zero_le_one, le_rfl⟩) (P.unitary ⟨zero_le_one, le_rfl⟩) _

end DrivenInteraction

end ManyBody
