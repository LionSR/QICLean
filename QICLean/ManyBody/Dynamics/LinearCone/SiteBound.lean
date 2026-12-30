/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.LinearCone.Commutator
public import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
public import QICLean.Analysis.Real.LinearCone.Schedule

/-!
# One-site estimates for a map on a spin system

Use a kernel on extended distances. A zero value at infinity
enforces exact decoupling across connected components.
-/

@[expose] public section

open Matrix Finset Real.LinearCone
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {A B H : Matrix (Config X) (Config X) ℂ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {G : SimpleGraph V} {F : ℕ∞ → ℝ}

/-- A bound at a pair of sites, for all on-site contractions. -/
def HasSiteBound (G : SimpleGraph V) (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (Ψ : Matrix (Config X) (Config X) ℂ →
      Matrix (Config X) (Config X) ℂ) (F : ℕ∞ → ℝ) : Prop :=
  ∀ x y, ∀ A ∈ supportedOperators X {x}, ∀ B ∈ supportedOperators X {y},
    ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ‖Ψ A * B - B * Ψ A‖ ≤ 2 * F (G.edist x y)

/-- The commutators of an evolved contraction with all on-site unitaries. -/
theorem HasSiteBound.site {Ψ : Op → Op} (h : HasSiteBound G X Ψ F)
    {x : V} (hA : A ∈ supportedOperators X {x}) (ha : ‖A‖ ≤ 1) :
    HasSiteCommutators (Ψ A) (fun z ↦ 2 * F (G.edist x z)) :=
  fun z U hU hu ↦ h x z A hA U hU ha (CStarRing.norm_le_one_of_mem_unitary hu)

/-- Intermediate profile extended by zero at infinity. -/
noncomputable def coneWeight (a α s : ℝ) (d : ℕ∞) : ℝ :=
  if d = ⊤ then 0 else weight a α s d.toNat

theorem coneWeight_nonneg (a α s : ℝ) (d : ℕ∞) : 0 ≤ coneWeight a α s d := by
  unfold coneWeight
  split
  · rfl
  exact (Real.exp_pos _).le

@[simp] theorem coneWeight_top (a α s : ℝ) : coneWeight a α s ⊤ = 0 := by
  simp [coneWeight]

@[simp] theorem coneWeight_natCast (a α s : ℝ) (r : ℕ) :
    coneWeight a α s r = weight a α s r := by simp [coneWeight]

/-- Final profile at a prescribed radius. -/
noncomputable def coneProfile (a α R : ℝ) (d : ℕ∞) : ℝ :=
  if d = ⊤ then 0 else profile a α R d.toNat

@[simp] theorem coneProfile_natCast (a α R : ℝ) (r : ℕ) :
    coneProfile a α R r = profile a α R r := by simp [coneProfile]

@[simp] theorem coneProfile_top (a α R : ℝ) : coneProfile a α R ⊤ = 0 := by simp [coneProfile]

theorem coneProfile_nonneg (a α R : ℝ) (d : ℕ∞) : 0 ≤ coneProfile a α R d := by
  unfold coneProfile
  split
  · rfl
  exact (profile_pos _ _ _ _).le

/-- Removal of the auxiliary radius and rate. -/
theorem coneWeight_le_coneProfile {a α s R : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hs : 0 ≤ s) (hr : 2 * s ≤ R) (d : ℕ∞) :
    coneWeight a α s d ≤ coneProfile a α R d := by
  cases d using ENat.recTopCoe with
  | top => simp
  | coe r =>
    rw [coneWeight_natCast, coneProfile_natCast]
    exact profile_mono ha (le_rate _ _ hs) hα ((radius_le _).trans hr) _

end ManyBody
