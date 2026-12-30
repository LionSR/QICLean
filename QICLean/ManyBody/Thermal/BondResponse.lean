/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.SharpMarginalInformation
public import QICLean.Analysis.Real.TiltResponse

/-!
# Joint thermal response of a two-level bond

A single cyclic bond has the same thermal statistics as a binary
tilt of rational prior probability. Its unperturbed state is at
once the zero-Hamiltonian Gibbs state and the product of its own
marginals. We evaluate both relative entropies and the distance.
-/

@[expose] public section

open Matrix NormedSpace Finset ManyBody.GlobalMarkov
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ManyBody

/-- Reverse entropy of a tilted projection, relative to the flat prior. -/
theorem quantumRelativeEntropy_uniform_projection
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {P : Matrix n n ℂ}
    (hP : P.IsHermitian) (hs : P * P = P) {p : ℝ}
    (ht : P.trace.re = Fintype.card n * p) (hp : p ∈ Set.Icc (0 : ℝ) 1) (w : ℝ) :
    quantumRelativeEntropy (gibbsState (-(0 : ℝ)) P) (gibbsState (-w) P) =
      Real.binaryTiltInformation (Real.binaryTilt p w) (-w) := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have h : (gibbsState (-(0 : ℝ)) P * P).trace.re = p := by
    simp only [gibbsState, neg_zero, zero_smul, exp_zero, trace_one, Complex.natCast_re,
      Matrix.smul_mul, Matrix.one_mul, trace_smul, Complex.smul_re, smul_eq_mul, ht,
      inv_mul_cancel_left₀ hn]
  rw [quantumRelativeEntropy_gibbsState_eq_freeEnergy_add_log _ hP
      (gibbsState_posSemidef _ hP) (gibbsState_trace _ hP),
    freeEnergy, h, vonNeumannEntropy_gibbsState_projection hP hs ht hp,
    Real.binaryTiltInformation_zero, neg_neg, trace_exp_smul_projection hP hs ht,
    Real.log_mul hn (Real.binaryPartition_pos hp w).ne', Real.binaryTiltInformation_neg hp]
  ring

/-- Joint response witness on two classical spins, for every rational
fraction of the lower level and every signed temperature. -/
theorem SumBond.exists_response (β : ℝ) (n m : ℕ) [NeZero n] (hm : m ≤ n) :
    ∃ H : Matrix (Fin 2 → ZMod n) (Fin 2 → ZMod n) ℂ,
      let A : Finset (Fin 2) := {0}
      let p := m / (n : ℝ)
      let σ := gibbsState β H
      let τ := productOfMarginals (X := fun _ : Fin 2 ↦ ZMod n) σ A Aᶜ
      H.IsHermitian ∧ ‖H‖ = 1 ∧ τ = gibbsState β 0 ∧
      traceNorm (τ - σ) = 2 * |Real.binaryTilt p (2 * β) - p| ∧
      quantumRelativeEntropy σ τ = Real.binaryTiltInformation p (2 * β) ∧
      quantumRelativeEntropy τ σ =
        Real.binaryTiltInformation (Real.binaryTilt p (2 * β)) (-(2 * β)) := by
  obtain ⟨T, _, ht⟩ := exists_subset_card_eq (show m ≤ (univ : Finset (ZMod n)).card by
    rw [card_univ, ZMod.card]
    exact hm)
  let A : Finset (Fin 2) := {0}
  have hx : (0 : Fin 2) ∈ A := by simp [A]
  have hy : (1 : Fin 2) ∉ A := by simp [A]
  let P := projection (0 : Fin 2) 1 T
  let p := (T.card : ℝ) / Fintype.card (ZMod n)
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold p; positivity, (div_le_one (by positivity)).mpr (Nat.cast_le.mpr T.card_le_univ)⟩
  have ha : regionExpectation (X := fun _ ↦ ZMod n) A P = p • 1 := by
    unfold P
    rw [projection_comm]
    exact regionExpectation_projection (by decide) hy T
  have hb := regionExpectation_projection (show (0 : Fin 2) ≠ 1 by decide)
    (by simpa using hx : (0 : Fin 2) ∉ Aᶜ) T
  have hh := projection_isHermitian (0 : Fin 2) 1 T
  have hs := projection_mul_self (0 : Fin 2) 1 T
  have he := productOfMarginals_eq_uniform
    (regionExpectation_gibbsState_projection hh hs hp ha (2 * β))
    (regionExpectation_gibbsState_projection hh hs hp hb (2 * β))
  have hu : gibbsState (-(0 : ℝ)) P = gibbsState β 0 := by simp [gibbsState]
  have he' : productOfMarginals (X := fun _ ↦ ZMod n) (gibbsState (-(2 * β)) P) A Aᶜ =
      gibbsState (-(0 : ℝ)) P := by
    rw [hu]
    simpa only [gibbsState, smul_zero, exp_zero, trace_one, Complex.natCast_re] using he
  refine ⟨bond (0 : Fin 2) 1 T, bond_isHermitian _ _ _, norm_bond _ _ _, ?_⟩
  have heq : p = m / (n : ℝ) := by simp only [p, ht, ZMod.card]
  rw [bond, gibbsState_reflection, ← heq]
  obtain ⟨hd, hi⟩ := projection_statistics hx hy T (2 * β)
  rw [stateMutualInformation_eq_quantumRelativeEntropy (gibbsState_posSemidef _ hh)] at hi
  refine ⟨he'.trans hu, hd, hi, ?_⟩
  rw [he']
  exact quantumRelativeEntropy_uniform_projection hh hs (trace_projection_of_flat ha) hp _

end ManyBody
