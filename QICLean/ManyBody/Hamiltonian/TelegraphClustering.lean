/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.WindowFilter
public import QICLean.ManyBody.Hamiltonian.StripClustering
import QICLean.Spectral.Projection.ProjectionBounds
import Mathlib.Tactic.Abel

/-!
# Analytic clustering at the full gap for every ground rank

The telegraph rule suppresses both off-diagonal blocks while preserving the
compression exactly. This recovers the commutator of the two compressed
observables at the same exponent as the symmetric part, even when the
ground space is degenerate.
-/

@[expose] public section

open Matrix Real Telegraph SineStrip
open scoped Matrix.Norms.L2Operator

namespace ManyBody.IsLowEnergyPatch

variable {T γ v C : ℝ} {n : Type*} [Fintype n] [DecidableEq n]
  {H A B P W : Matrix n n ℂ} {μ : Window T}
local notation "M" => Matrix n n ℂ

private theorem compression_bound (hP : IsStarProjection P) (A : M) :
    ‖P * A * P‖ ≤ ‖A‖ :=
  (norm_mul_projection_le _ hP).trans (norm_projection_mul_le _ hP)

private theorem commutator_bound (hP : IsStarProjection P) (A B : M) :
    ‖P * A * P * B * P - P * B * P * A * P‖ ≤ 2 * (‖A‖ * ‖B‖) := by
  have h (F G : M) : ‖P * F * P * G * P‖ ≤ ‖F‖ * ‖G‖ :=
    (norm_mul_projection_le _ hP).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (compression_bound hP F) (norm_nonneg _)))
  exact (norm_sub_le _ _).trans ((add_le_add (h A B) (h B A)).trans_eq (by ring))

/-- The difference between a compressed commutator and the commutator of the
compressions involves just two excursions through the complement. -/
theorem norm_compressed_commutator_le_of_filter (hP : IsLowEnergyPatch H P 0 γ)
    (hH : H.IsHermitian) (hf : μ.IsGroundFilter H P γ v) (A B : M) :
    ‖P * A * P * B * P - P * B * P * A * P‖ ≤
      ‖μ.evolve H A * B - B * μ.evolve H A‖ +
        (‖P * A * (1 - P)‖ * ‖(1 - P) * B * P‖ +
          ‖P * B * (1 - P)‖ * ‖(1 - P) * A * P‖) / cosh (T * γ) := by
  let F := μ.evolve H A
  let Q := (1 : M) - P
  have hQ : Q * Q = Q := hP.isStarProjection.one_sub.isIdempotentElem.eq
  have hmul (X Y : M) : P * X * Q * (Q * Y * P) = P * X * Y * P - P * X * P * Y * P := by
    rw [← mul_assoc _ _ P, ← mul_assoc _ Q Y, mul_assoc (P * X) Q Q, hQ]
    unfold Q
    rw [mul_sub, mul_one, sub_mul, sub_mul]
  have he : P * A * P * B * P - P * B * P * A * P =
      P * (F * B - B * F) * P - (P * F * Q * (Q * B * P) - P * B * Q * (Q * F * P)) := by
    have h0 : P * F * P = P * A * P := μ.compression hP hH A
    have h1 : P * B * P * F * P = P * B * P * A * P := by
      rw [mul_assoc _ F P, mul_assoc (P * B), ← mul_assoc P F, h0]
      simp only [mul_assoc]
    rw [hmul, hmul, h0, h1, mul_sub P, sub_mul, ← mul_assoc P F, ← mul_assoc P B]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add (compression_bound hP.isStarProjection _) ?_)
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (hf.leakage_in hH hP.isStarProjection A) (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (hf.leakage A) (norm_nonneg _)))).trans_eq ?_)
  unfold Q
  ring

private theorem off_bound (hP : IsStarProjection P) (A : M) :
    ‖P * A * (1 - P)‖ ≤ ‖A‖ ∧ ‖(1 - P) * A * P‖ ≤ ‖A‖ :=
  ⟨(norm_mul_projection_le _ hP.one_sub).trans (norm_projection_mul_le _ hP),
   (norm_mul_projection_le _ hP).trans (norm_projection_mul_le _ hP.one_sub)⟩

/-- **Finite-time commutation of ground-space compressions.** A separate
amplitude controls the real-time error, with no requirement outside the window. -/
theorem norm_compressed_commutator_le_window (hP : IsLowEnergyPatch H P 0 γ)
    (hH : H.IsHermitian) (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hLR : ∀ t : ℝ, |t| ≤ T → ‖heisenbergEvolution H t A * B -
      B * heisenbergEvolution H t A‖ ≤ C * (exp (v * |t|) - 1)) :
    ‖P * A * P * B * P - P * B * P * A * P‖ ≤
      (C * exp (T * √(γ ^ 2 + v ^ 2)) + 2 * (‖A‖ * ‖B‖)) / cosh (T * γ) := by
  obtain ⟨μ, _, hf⟩ := hP.exists_groundFilter hH hγ hT v
  obtain ⟨h₁, h₂⟩ := off_bound hP.isStarProjection A
  obtain ⟨h₃, h₄⟩ := off_bound hP.isStarProjection B
  refine (hP.norm_compressed_commutator_le_of_filter hH hf A B).trans ?_
  conv_rhs => rw [add_div]
  refine add_le_add (hf.growth.norm_commutator_le hC hLR)
    (div_le_div_of_nonneg_right ?_ (cosh_pos _).le)
  exact (add_le_add (mul_le_mul h₁ h₄ (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul h₃ h₂ (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

/-- The full-gap analytic exponent for the internal commutator. -/
theorem norm_compressed_commutator_le_stripPower (hP : IsLowEnergyPatch H P 0 γ)
    (hH : H.IsHermitian) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hLR : ∀ t, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1)) :
    ‖P * A * P * B * P - P * B * P * A * P‖ ≤ 8 * C ^ stripPower γ v * (‖A‖ * ‖B‖) := by
  rw [mul_right_comm 8]
  refine le_stripPower_of_windows hγ hC (by positivity)
    ((commutator_bound hP.isStarProjection A B).trans (by gcongr; norm_num)) ?_
  intro T hT hc
  refine (hP.norm_compressed_commutator_le_window hH hγ.le (by positivity) hT.le
    (fun t _ ↦ hLR t)).trans ?_
  have hp : exp (T * γ) / 2 ≤ cosh (T * γ) := by
    rw [cosh_eq]
    linarith [exp_pos (-(T * γ))]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hp).trans ?_
  rw [exp_neg, ← div_eq_mul_inv, div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ ‖A‖ * ‖B‖ by positivity)]

/-- **Ordinary connected correlation through the excited sector at the full
analytic exponent**, without a rank assumption or a loss in the gap. -/
theorem norm_excursion_le_stripPower (hP : IsLowEnergyPatch H P 0 γ)
    (hH : H.IsHermitian) (hγ : 0 < γ) (hv : 0 ≤ v) (hC : 0 ≤ C)
    (hLR : ∀ t, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      2 * (‖A‖ * ‖B‖) * C * (exp (v * |t|) - 1)) :
    ‖P * A * (1 - P) * B * P‖ ≤ 16 * C ^ stripPower γ v * (‖A‖ * ‖B‖) := by
  have hs := hP.norm_symmetrized_le_stripPower hH hγ hv hC hLR
  have hc := hP.norm_compressed_commutator_le_stripPower hH hγ hC hLR
  let K := P * A * P * B * P - P * B * P * A * P
  rw [show P * A * (1 - P) * B * P = bandCorrelation (1 / 2) P A B - (1 / 2 : ℂ) • K by
    rw [bandCorrelation, add_sub_cancel_right]]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  unfold K
  linarith

end ManyBody.IsLowEnergyPatch
