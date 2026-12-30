/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.RapidEnvelope
public import QICLean.ManyBody.Dynamics.Propagation.Moment
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched

/-!
# Summing a weighted kernel over spheres

A single radial condition gives site moments on every graph of the
specified sphere growth. The value at infinite distance is taken to
vanish. No sign or monotonicity condition is imposed on the kernel.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {S : Finset V} {G : SimpleGraph V} {F : ℕ∞ → ℝ} {b b₁ Kg : ℝ} {kg : ℕ}

theorem RadialMoment.kernel_le (m : RadialMoment (fun r : ℕ ↦ F r) kg)
    (htop : F ⊤ = 0) (L : ℕ) (d : ℕ∞) :
    F d * m.W (capDistance L d) ≤ m.C * stretchedDecayFunction 0 1 (kg + 2) d := by
  induction d using ENat.recTopCoe with
  | top => simp [htop]
  | coe d =>
    rw [stretchedDecayFunction_add_two_natCast, zero_mul, neg_zero, Real.exp_zero, mul_one_div,
      le_div_iff₀ (by positivity)]
    refine le_trans ?_ (m.bound d)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _)
      (m.radial.mono (capDistance_le le_rfl)) (m.radial.pos _).le (abs_nonneg _))
      (by positivity)

omit [DecidableEq V] in
theorem RadialMoment.sum_le [Fintype V] (m : RadialMoment (fun r : ℕ ↦ F r) kg)
    (htop : F ⊤ = 0) (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg)
    (L : ℕ) (x : V) :
    ∑ y, F (G.edist x y) * m.W (capDistance L (G.edist x y)) ≤ m.mass Kg := by
  refine le_trans (Finset.sum_le_sum fun y _ ↦ m.kernel_le htop L (G.edist x y)) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sum_stretchedDecayFunction_le (α := 1) le_rfl hG x).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)) m.pos.le

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {A : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Simultaneous comparison with every admissible moment. -/
theorem norm_propagator_sub_regionExpectation_le_rapid
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg)
    (hF : HasRapidDecay (fun r : ℕ ↦ F r)) (htop : F ⊤ = 0)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hb : 0 ≤ b) (hb₁ : b ≤ b₁)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDecayBound G T (Φ t).multiWeight F b)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hA : A ∈ supportedOperators X S) (l : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - regionExpectation (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
      b * ‖A‖ * S.card * rapidEnvelope (fun r : ℕ ↦ F r) kg Kg b₁ l := by
  have : Nonempty (RadialMoment (fun r : ℕ ↦ F r) kg) :=
    (RadialMoment.exists_pow hF kg 0).nonempty
  rw [rapidEnvelope, Real.mul_iInf_of_nonneg (by positivity)]
  refine le_ciInf fun m ↦ norm_propagator_sub_regionExpectation_le_of_moment_linear hH hc
    hb hb₁ m.radial (m.mass_pos Kg) ?_ hU₀ hU hA l ht
  exact fun s hs ↦ (h s hs).hasSiteMoment (Φ s).multiWeight_nonneg hb
    (fun r ↦ (m.radial.pos r).le) (m.sum_le htop hG)

end ManyBody
