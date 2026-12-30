/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.ThermalResponse
public import QICLean.ManyBody.Thermal.BondResponse

/-!
# Two temperatures of a cyclic spin bond

At any fixed field, a second temperature of the same Hamiltonian
traces the binary divergence curve. Rational degeneracies are realized
exactly by two finite classical spins.
-/

@[expose] public section

open Matrix NormedSpace Finset ManyBody.GlobalMarkov Real
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ManyBody

/-- Relative entropy of two temperatures of the same projection,
including zero and full rank. -/
theorem quantumRelativeEntropy_gibbsState_projection
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {P : Matrix n n ℂ}
    (hP : P.IsHermitian) (hs : P * P = P) {p : ℝ}
    (ht : P.trace.re = Fintype.card n * p) (hp : p ∈ Set.Icc (0 : ℝ) 1) (w u : ℝ) :
    quantumRelativeEntropy (gibbsState (-w) P) (gibbsState (-u) P) =
      (w - u) * binaryTilt p w - log (binaryPartition p w) + log (binaryPartition p u) := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := by positivity
  rw [quantumRelativeEntropy_gibbsState_eq_freeEnergy_add_log _ hP
      (gibbsState_posSemidef _ hP) (gibbsState_trace _ hP),
    freeEnergy, trace_gibbsState_mul_projection hP hs ht hp,
    vonNeumannEntropy_gibbsState_projection hP hs ht hp, neg_neg,
    trace_exp_smul_projection hP hs ht, log_mul hn (binaryPartition_pos hp u).ne',
    binaryTiltInformation, mul_div_assoc, ← binaryTilt]
  ring

/-- **Binary points realized by finite spins.** The prior can be any
rational in the unit interval. The input field `w` is unrestricted. -/
theorem SumBond.thermalPair {t : ℝ} (ht : 0 ≤ t) (w : ℝ)
    (n m : ℕ) [NeZero n] (hm : m ≤ n) :
    let p := m / (n : ℝ)
    IsThermalPair t (2 * |binaryTilt p w - p|)
      ((w - 2 * t) * binaryTilt p w - log (binaryPartition p w) +
        log (binaryPartition p (2 * t))) := by
  obtain ⟨T, _, hc⟩ := exists_subset_card_eq (show m ≤ (univ : Finset (ZMod n)).card by
    rw [card_univ, ZMod.card]
    exact hm)
  let A : Finset (Fin 2) := {0}
  have hx : (0 : Fin 2) ∈ A := by simp [A]
  have hy : (1 : Fin 2) ∉ A := by simp [A]
  let P := projection (0 : Fin 2) 1 T
  let H := bond (0 : Fin 2) 1 T
  let p := (T.card : ℝ) / Fintype.card (ZMod n)
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold p; positivity, (div_le_one (by positivity)).mpr (Nat.cast_le.mpr T.card_le_univ)⟩
  have ha : regionExpectation (X := fun _ ↦ ZMod n) A P = p • 1 := by
    unfold P
    rw [projection_comm]
    exact regionExpectation_projection (by decide) hy T
  have hh := projection_isHermitian (0 : Fin 2) 1 T
  have hs := projection_mul_self (0 : Fin 2) 1 T
  have h := IsThermalPair.cut (X := fun _ ↦ ZMod n) (A := A) (K := H) (t := t)
    (zero_mem _) (zero_mem _) (bond_isHermitian (0 : Fin 2) 1 T) (by simp [H]) t
    (gibbsState_posSemidef (-w) hh) (gibbsState_trace (-w) hh)
    (c := 0) (by simp [H, norm_bond, abs_of_nonneg ht])
  have heq : p = m / (n : ℝ) := by simp only [p, hc, ZMod.card]
  dsimp only
  rw [← heq]
  rw [bond, gibbsState_reflection,
    quantumRelativeEntropy_gibbsState_projection hh hs (trace_projection_of_flat ha) hp,
    (projection_statistics hx hy T w).1] at h
  exact h

/-- At slope `a` choose input field `2(t+a)`. This gives equality in
the affine inequality with the cost of the chosen prior. -/
theorem SumBond.thermalPair_tilt {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (n m : ℕ) [NeZero n] (hm : m ≤ n) :
    let p := m / (n : ℝ)
    let d := 2 * (binaryTilt p (2 * (t + a)) - p)
    IsThermalPair t d (d * a - tiltPenalty p t a) := by
  have h := thermalPair ht (2 * (t + a)) n m hm
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : m / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hm)⟩
  dsimp only at h ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr (le_binaryTilt hp (by positivity)))] at h
  convert h using 1
  unfold tiltPenalty
  ring

end ManyBody
