/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Cut
public import QICLean.ManyBody.Dynamics.Propagation.Sphere
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import Mathlib.Tactic.Ring

/-!
# Local approximations generated entirely within the neighbourhood

The rapid envelope works for the restricted dynamics as well as the
regional expectation, with an extra factor one half. No truncation of
the field strengths on either side of the cut is required.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {S : Finset V} {G : SimpleGraph V} {F : ℕ∞ → ℝ} {b b₁ Kg : ℝ} {kg : ℕ}
  {D : Finset V} {W : ℕ → ℝ}

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ Ψ : ℝ → Interaction X T} {U Y : ℝ → Matrix (Config X) (Config X) ℂ}
  {A : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

open Real

theorem norm_propagator_sub_restrict_le_of_moment
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hW : IsRadialWeight W) (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ t).multiWeight W b)
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hY₀ : Y 0 = 1)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Y
      (Complex.I • (((Φ t).restrict fun k ↦ T k ⊆ D).hamiltonian * Y t)) (Icc 0 1) t)
    (hA : A ∈ supportedOperators X S) {l : ℕ} (hD : graphNeighborhood G S l ⊆ D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - (Y t)ᴴ * A * Y t‖ ≤
      ‖A‖ * (exp (2 * b * t) - 1) * S.card / W (l + 1) := by
  refine (norm_propagator_sub_restrict_le_of_siteSum (w := sourceWeight G S W l) hH hc hb
    (fun _ ↦ hW.source_pos.le)
    (fun x hx ↦ (hW.source_of_outside (fun hy ↦ Finset.mem_compl.mp hx (hD hy))).ge)
    (fun s hs x _ ↦ (h s hs).source_le (Φ s).multiWeight_nonneg hW S l x)
    hU₀ hU hY₀ hY (subset_graphNeighborhood.trans hD) hA ht).trans_eq ?_
  rw [Finset.sum_congr rfl fun x hx ↦ hW.source_of_mem hx, Finset.sum_const, nsmul_eq_mul]
  ring

theorem norm_propagator_sub_restrict_le_rapid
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
    (hY₀ : Y 0 = 1)
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Y
      (Complex.I • (((Φ t).restrict fun k ↦ T k ⊆ D).hamiltonian * Y t)) (Icc 0 1) t)
    (hA : A ∈ supportedOperators X S) {l : ℕ} (hD : graphNeighborhood G S l ⊆ D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - (Y t)ᴴ * A * Y t‖ ≤
      b * ‖A‖ * S.card / 2 * rapidEnvelope (fun r : ℕ ↦ F r) kg Kg b₁ l := by
  have : Nonempty (RadialMoment (fun r : ℕ ↦ F r) kg) :=
    (RadialMoment.exists_pow hF kg 0).nonempty
  rw [rapidEnvelope, Real.mul_iInf_of_nonneg (by positivity)]
  refine le_ciInf fun m ↦ ?_
  have hM := m.mass_pos Kg
  refine (norm_propagator_sub_restrict_le_of_moment hH hc m.radial (mul_nonneg hb hM.le)
    (fun s hs ↦ (h s hs).hasSiteMoment (Φ s).multiWeight_nonneg hb
      (fun r ↦ (m.radial.pos r).le) (m.sum_le htop hG)) hU₀ hU hY₀ hY hA hD ht).trans ?_
  have h₁ := (div_le_iff₀ hM).mp (exp_sub_one_div_le hb hb₁ hM ht)
  rw [mul_assoc 2 b (m.mass Kg)] at h₁
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (m.radial.pos _).le
  unfold RadialMoment.cost
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Two-time version of the rapid conditional expectation estimate.
The weights need only satisfy the pair bound at each instant. -/
theorem norm_propagator_mul_sub_regionExpectation_le_rapid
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
    (hA : A ∈ supportedOperators X S) (l : ℕ) {r s : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hrs : r ≤ s) (hs : s ≤ 1) :
    ‖(U s * (U r)ᴴ)ᴴ * A * (U s * (U r)ᴴ) - regionExpectation (graphNeighborhood G S l)
      ((U s * (U r)ᴴ)ᴴ * A * (U s * (U r)ᴴ))‖ ≤
      b * ‖A‖ * S.card * rapidEnvelope (fun r : ℕ ↦ F r) kg Kg b₁ l := by
  exact propagator_mul_of_local (P := fun Ψ ↦ HasDecayBound G T Ψ.multiWeight F b)
    (Q := fun _ Y ↦ ‖Yᴴ * A * Y - regionExpectation (graphNeighborhood G S l)
      (Yᴴ * A * Y)‖ ≤ b * ‖A‖ * S.card * rapidEnvelope (fun r : ℕ ↦ F r) kg Kg b₁ l)
    hH hc h hU₀ hU hr hrs hs fun _ hH' hc' h' _ hW₀ hW _ ht ↦
      norm_propagator_sub_regionExpectation_le_rapid hG hF htop hH' hc' hb hb₁ h' hW₀ hW hA l ht

end ManyBody
