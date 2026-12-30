/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.ManyBody.Dynamics.DecayPropagation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Locality on subintervals

Translate a time-local hypothesis on an interaction and any conclusion
about its propagator from initial time zero to arbitrary initial times.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- **The propagator between two times.** Let `U` be the propagator of a continuous Hermitian
generator `G` on `[0, 1]`. For `r ∈ [0, 1]` the propagator `W` of the generator
`u ↦ G (min (r + u) 1)` satisfies `W (s - r) = U s U(r)ᴴ` for `r ≤ s ≤ 1`. -/
theorem exists_propagator_shift {n : Type*} [Fintype n] [DecidableEq n] {G U : ℝ → Matrix n n ℂ}
    (hGc : ContinuousOn G (Icc 0 1)) (hG : ∀ t ∈ Icc (0 : ℝ) 1, (G t).IsHermitian) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 1) t)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ W : ℝ → Matrix n n ℂ, W 0 = 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt W (Complex.I • (G (min (r + u) 1) * W u)) (Icc 0 1) u) ∧
      ∀ s ∈ Icc r 1, W (s - r) = U s * (U r)ᴴ := by
  have hmaps : MapsTo (fun u ↦ min (r + u) 1) (Icc (0 : ℝ) 1) (Icc 0 1) := fun u hu ↦
    ⟨le_min (by linarith [hr.1, hu.1]) zero_le_one, min_le_right _ _⟩
  have hGc' : ContinuousOn (fun u ↦ G (min (r + u) 1)) (Icc 0 1) :=
    hGc.comp (by fun_prop) hmaps
  obtain ⟨W, hW0, hW, -⟩ := MatrixEvolution.exists_unitary_solution_Icc zero_le_one hGc'
    fun u hu ↦ hG _ (hmaps hu)
  refine ⟨W, hW0, hW, fun s hs ↦ ?_⟩
  have hUr : U r * (U r)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem
      (MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU0 hU hr)
  have hsub : Icc 0 (1 - r) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith [hr.1])
  have h := MatrixEvolution.eq_of_hasDerivWithinAt_smul_Icc (T := 1 - r)
    (V := fun u ↦ U (r + u) * (U r)ᴴ) (hGc'.mono hsub) (by rw [hW0, add_zero, hUr])
    (fun u hu ↦ (hW u (hsub hu)).mono hsub) (fun u hu ↦ ?_)
    (⟨by linarith [hs.1], by linarith [hs.2]⟩ : s - r ∈ Icc 0 (1 - r))
  · simpa using h
  have hru : r + u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1, hu.1], by linarith [hu.2]⟩
  have h1 := (hU (r + u) hru).scomp u
    (((hasDerivAt_id' u).const_add r).hasDerivWithinAt (s := Icc 0 (1 - r)))
    fun v (hv : v ∈ Icc 0 (1 - r)) ↦
      (⟨by linarith [hr.1, hv.1], by linarith [hv.2]⟩ : r + v ∈ Icc (0 : ℝ) 1)
  refine (h1.mul_const (U r)ᴴ).congr_deriv ?_
  rw [one_smul, min_eq_left hru.2, smul_mul_assoc, mul_assoc]

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- A property of all propagators generated in the class `P` also
holds for every forward segment of each such propagator. -/
theorem propagator_mul_of_local
    {P : Interaction X T → Prop} {Q : ℝ → Op → Prop}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, P (Φ t))
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hrs : r ≤ s) (hs : s ≤ 1)
    (hQ : ∀ Ψ : ℝ → Interaction X T,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Ψ t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Ψ t).term k) (Icc 0 1)) →
      (∀ t ∈ Icc (0 : ℝ) 1, P (Ψ t)) → ∀ W : ℝ → Op, W 0 = 1 →
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt W (Complex.I • ((Ψ t).hamiltonian * W t)) (Icc 0 1) t) →
      ∀ t ∈ Icc (0 : ℝ) 1, Q t (W t)) : Q (s - r) (U s * (U r)ᴴ) := by
  obtain ⟨W, hW0, hW, hWeq⟩ := exists_propagator_shift (G := fun s ↦ (Φ s).hamiltonian)
    (LocalInteraction.continuousOn_hamiltonian hc)
    (fun s hs ↦ Interaction.isHermitian_hamiltonian (hH s hs)) hU₀ hU hr
  have hmaps (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : min (r + u) 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (by linarith [hr.1, hu.1]) zero_le_one, min_le_right _ _⟩
  rw [← hWeq s ⟨hrs, hs⟩]
  exact hQ (fun u ↦ Φ (min (r + u) 1)) (fun u hu k ↦ hH _ (hmaps u hu) k)
    (fun k ↦ (hc k).comp (by fun_prop) hmaps) (fun u hu ↦ h _ (hmaps u hu))
    W hW0 hW (s - r) ⟨by linarith, by linarith [hr.1]⟩

end ManyBody
