/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.RapidCut

/-!
# Distance from the exterior

Each site of the support may use its own distance from the exterior.
This allows a local current estimate to account for both the distance
to the cut and the distance to the edge of the simulation region.
-/

@[expose] public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} {G : SimpleGraph V} {R : ℕ} {x y : V} {W : ℕ → ℝ}

variable [Fintype V] [DecidableEq V] {D : Finset V}

/-- Reciprocal of the capped cost to reach the complement of `D`. -/
noncomputable def escapeWeight (G : SimpleGraph V) (D : Finset V) (W : ℕ → ℝ) (R : ℕ)
    (x : V) : ℝ :=
  1 / W (capDistance R (setEdist G Dᶜ x))

theorem IsRadialWeight.escape_pos (h : IsRadialWeight W) : 0 < escapeWeight G D W R x :=
  one_div_pos.mpr (h.pos _)

theorem IsRadialWeight.escape_of_outside (h : IsRadialWeight W) (hx : x ∈ Dᶜ) :
    escapeWeight G D W R x = 1 := by
  simp [escapeWeight, setEdist_eq_zero_iff.mpr hx, capDistance, h.zero]

theorem IsRadialWeight.escape_le (h : IsRadialWeight W) :
    escapeWeight G D W R y ≤ W (capDistance R (G.edist x y)) * escapeWeight G D W R x := by
  rw [escapeWeight, escapeWeight, mul_one_div, div_le_div_iff₀ (h.pos _) (h.pos _), one_mul,
    G.edist_comm]
  exact (h.mono (capDistance_triangle G Dᶜ _ y x)).trans (h.add_le _ _)

/-- If a jump to `y` and a jump to the exterior together cost at
least `R` in distance, the two weights recover the full factor `W R`. -/
theorem IsRadialWeight.escape_mul_le (h : IsRadialWeight W)
    (he : ∀ z ∈ Dᶜ, (R : ℕ∞) ≤ G.edist x y + G.edist x z) :
    escapeWeight G D W R x * W R ≤ W (capDistance R (G.edist x y)) := by
  have hd : R ≤ capDistance R (G.edist x y) + capDistance R (setEdist G Dᶜ x) := by
    rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, coe_capDistance, coe_capDistance]
    rcases le_or_gt (R : ℕ∞) (G.edist x y) with ha | ha
    · rw [min_eq_right ha]
      exact le_self_add
    rcases le_or_gt (R : ℕ∞) (setEdist G Dᶜ x) with hb | hb
    · rw [min_eq_right hb]
      exact le_add_self
    obtain ⟨z, hz, hez⟩ := exists_mem_edist_eq_setEdist (ne_top_of_lt hb)
    rw [min_eq_left ha.le, min_eq_left hb.le, ← hez]
    exact he z hz
  rw [escapeWeight, mul_comm, mul_one_div, div_le_iff₀ (h.pos _)]
  exact (h.mono hd).trans (h.add_le _ _)

variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {b : ℝ} {S : Finset V}

theorem HasSiteMoment.escape_le {a : ι → ℝ} (h : HasSiteMoment G T a W b)
    (ha : ∀ i, 0 ≤ a i) (hW : IsRadialWeight W) (D : Finset V) (R : ℕ) (x : V) :
    siteSum T a (escapeWeight G D W R) x ≤ b * escapeWeight G D W R x :=
  h.test_le ha (fun _ ↦ hW.escape_pos.le) R (fun _ _ ↦ hW.escape_le) x

variable {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ Ψ : ℝ → Interaction X T} {U Y : ℝ → Matrix (Config X) (Config X) ℂ}
  {A : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Inhomogeneous cut bound, retaining the individual escape factors. -/
theorem norm_propagator_sub_restrict_le_escape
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
    (hd : S ⊆ D) (hA : A ∈ supportedOperators X S) (R : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - (Y t)ᴴ * A * Y t‖ ≤
      (exp (2 * b * t) - 1) * (∑ x ∈ S, escapeWeight G D W R x) * ‖A‖ :=
  norm_propagator_sub_restrict_le_of_siteSum hH hc hb (fun _ ↦ hW.escape_pos.le)
    (fun _ hx ↦ (hW.escape_of_outside hx).ge)
    (fun s hs x _ ↦ (h s hs).escape_le (Φ s).multiWeight_nonneg hW D R x)
    hU₀ hU hY₀ hY hd hA ht

end ManyBody
