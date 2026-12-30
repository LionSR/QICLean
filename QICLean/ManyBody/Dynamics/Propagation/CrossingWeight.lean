/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.CrossingRate
public import QICLean.ManyBody.Dynamics.Propagation.BoundaryWeight

/-!
# Travel from one interaction boundary to the other

The growth exponent combines the strength of interactions leaving a support
with a weighted count of its boundary sites. Counting all sites instead still
allows the entry site to contribute only one. The distance in the spatial
prefactor is measured between the two actual boundaries.
-/

@[expose] public section

open Matrix Real Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V κ : Type*} {T : κ → Finset V} {S Y : Finset V} {G : SimpleGraph V}
  {W : ℕ → ℝ} {R N r : ℕ} {a b c k : ℝ}

/-- The distance moment of the sites where a propagation step can continue. -/
theorem IsRadialWeight.step_le_of_boundary (hW : IsRadialWeight W)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (hk : ∀ i, ((interactionBoundary T (T i)).card : ℝ) ≤ k) (N : ℕ)
    (i : κ) (x : V) (hx : x ∈ T i) :
    ∑ y ∈ interactionBoundary T (T i), W (capDistance N (G.edist x y)) ≤ k * W R := by
  refine (sum_le_sum fun y hy ↦ hW.mono (capDistance_le
    (hR i x hx y (interactionBoundary_subset _ _ hy)))).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hk i) (hW.pos _).le

/-- Entry at `x` costs one. Only the other sites can pay the full range cost. -/
theorem IsRadialWeight.step_le_of_card (hW : IsRadialWeight W)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (hk : ∀ i, ((T i).card : ℝ) ≤ k) (N : ℕ)
    (i : κ) (x : V) (hx : x ∈ T i) :
    ∑ y ∈ interactionBoundary T (T i), W (capDistance N (G.edist x y)) ≤
      (k - 1 + 1 / W R) * W R := by
  classical
  have hp := hW.pos R
  refine (sum_le_sum_of_subset_of_nonneg (interactionBoundary_subset T (T i))
    (fun _ _ _ ↦ (hW.pos _).le)).trans ?_
  rw [← sum_erase_add _ _ hx, SimpleGraph.edist_self, show capDistance N 0 = 0 by
    simp [capDistance], hW.zero, add_mul, div_mul_cancel₀ _ hp.ne']
  refine add_le_add_left ?_ _
  refine (sum_le_sum fun y hy ↦ hW.mono (capDistance_le
    (hR i x hx y (mem_of_mem_erase hy)))).trans ?_
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨_, hx⟩),
    Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by gcongr; apply hk) hp.le

/-- Uniform improvement for all spatial exponents at least the reciprocal range.
For pair interactions this allows `1 + 1/e` in place of `2`. -/
theorem step_le_of_card_exponential (ha : 0 ≤ a) (haR : 1 ≤ a * R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (hk : ∀ i, ((T i).card : ℝ) ≤ k) (N : ℕ)
    (i : κ) (x : V) (hx : x ∈ T i) :
    ∑ y ∈ interactionBoundary T (T i), exp (a * capDistance N (G.edist x y)) ≤
      (k - 1 + 1 / exp 1) * exp (a * R) := by
  refine ((IsRadialWeight.exponential ha).step_le_of_card hR hk N i x hx).trans ?_
  gcongr

/-- The first term meeting the target necessarily meets its boundary. -/
theorem IsRadialWeight.crossingPotential_le [DecidableEq V] (hW : IsRadialWeight W)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞)) (hk : 0 < k)
    (hJ : ∀ i, ∀ x ∈ T i, ∑ y ∈ interactionBoundary T (T i),
      W (capDistance N (G.edist x y)) ≤ k * W R)
    (i : κ) (x : V) (hx : x ∈ T i) (hx' : x ∉ Y) :
    crossingPotential T Y
      (fun y ↦ 1 / W (capDistance N (setEdist G (interactionBoundary T Y) y))) k i ≤
      W R * (1 / W (capDistance N (setEdist G (interactionBoundary T Y) x))) := by
  let w y := 1 / W (capDistance N (setEdist G (interactionBoundary T Y) y))
  have hw : 0 ≤ w x := one_div_nonneg.mpr (hW.pos _).le
  have he y : w y ≤ W (capDistance N (G.edist x y)) * w x :=
    hW.boundary_ratio G _ N x y
  unfold crossingPotential
  split
  · rw [div_le_iff₀ hk, mul_comm _ k, ← mul_assoc]
    refine (sum_le_sum fun y _ ↦ he y).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hJ i x hx) hw
  next hi =>
    obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp hi
    have hym : y ∈ interactionBoundary T Y :=
      mem_interactionBoundary.mpr ⟨hy', i, hy, fun h ↦ hx' (h hx)⟩
    have hw' : w y = 1 := by
      simp [w, setEdist_eq_zero_iff.mpr hym, capDistance, hW.zero]
    exact hw'.ge.trans ((he y).trans (mul_le_mul_of_nonneg_right
      (hW.mono (capDistance_le (hR i x hx y hy))) hw))

variable [Fintype κ]
variable {n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕]
  {U : ℝ → Matrix n n ℂ} {A B : Matrix n n ℂ}

/-- **Lieb–Robinson bound with two interaction boundaries** for any radial weight
and any distance cap. Disconnected sites can be sent arbitrarily far away. -/
theorem norm_heisenberg_commutator_le_crossingWeight {Φ : LocalInteraction 𝓡 T}
    (hH : ∀ i, (Φ.term i).IsHermitian) (hW : IsRadialWeight W)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞)) (hk : 0 < k)
    (hJ : ∀ i, ∀ x ∈ T i, ∑ y ∈ interactionBoundary T (T i),
      W (capDistance N (G.edist x y)) ≤ k * W R)
    (hb : 0 ≤ b) (hstep : ∀ i, 1 < (T i).card → Disjoint (T i) Y →
      HasExitBound T (fun j ↦ ‖Φ.term j‖) (T i) b)
    (hfirst : HasExitBound T (fun j ↦ ‖Φ.term j‖) S (c * b))
    (hd : Disjoint S Y) (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 Y) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * (‖A‖ * ‖B‖) *
        (c * boundaryWeight G W N (interactionBoundary T S) (interactionBoundary T Y) / k) *
        (exp (2 * (k * W R * b) * |t|) - 1) := by
  classical
  exact norm_heisenberg_commutator_le_exit hH (fun _ ↦ one_div_nonneg.mpr (hW.pos _).le)
    (hW.pos _).le hk (hW.crossingPotential_le hR hk hJ) hb hstep hfirst hd hA hB t

/-- Distance between the two boundaries at an arbitrary spatial rate. -/
theorem norm_heisenberg_commutator_le_boundaryDistance {Φ : LocalInteraction 𝓡 T}
    (hH : ∀ i, (Φ.term i).IsHermitian) (ha : 0 ≤ a)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞)) (hk : 0 < k)
    (hJ : ∀ i, ∀ x ∈ T i, ∑ y ∈ interactionBoundary T (T i),
      exp (a * capDistance r (G.edist x y)) ≤ k * exp (a * R))
    (hb : 0 ≤ b) (hstep : ∀ i, 1 < (T i).card → Disjoint (T i) Y →
      HasExitBound T (fun j ↦ ‖Φ.term j‖) (T i) b)
    (hfirst : HasExitBound T (fun j ↦ ‖Φ.term j‖) S (c * b))
    (hd : Disjoint S Y) (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 Y)
    (hr : ∀ x ∈ interactionBoundary T S, ∀ y ∈ interactionBoundary T Y, (r : ℕ∞) ≤ G.edist x y)
    (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * (‖A‖ * ‖B‖) * (c * (interactionBoundary T S).card / k * exp (-(a * r))) *
        (exp (2 * k * b * exp (a * R) * |t|) - 1) := by
  refine (norm_heisenberg_commutator_le_crossingWeight hH (IsRadialWeight.exponential ha)
    hR hk hJ hb hstep hfirst hd hA hB t).trans_eq ?_
  have he x (hx : x ∈ interactionBoundary T S) :
      capDistance r (setEdist G (interactionBoundary T Y) x) = r :=
    capDistance_of_le (le_setEdist_iff.mpr (hr x hx))
  unfold boundaryWeight
  rw [sum_congr rfl (fun x hx ↦ by rw [he x hx]), sum_const, nsmul_eq_mul, exp_neg, one_div,
    show 2 * (k * exp (a * R) * b) = 2 * k * b * exp (a * R) by ring]
  ring

/-- The same two-boundary estimate for a drive dominated by continuous envelopes. -/
theorem norm_commutator_propagator_le_crossingWeight {β : κ → ℝ → ℝ} {t : ℝ}
    {Φ : ℝ → LocalInteraction 𝓡 T}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ s).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun s ↦ (Φ s).term k) (Set.Icc 0 1))
    (hβ : ∀ j, Continuous (β j)) (hβ₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, 0 ≤ β j s)
    (he : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, 1 < (T j).card → ‖(Φ s).term j‖ ≤ β j s)
    (hU₀ : U 0 = 1) (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ s).hamiltonian * U s)) (Set.Icc 0 1) s)
    (hW : IsRadialWeight W)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞)) (hk : 0 < k)
    (hJ : ∀ i, ∀ x ∈ T i, ∑ y ∈ interactionBoundary T (T i),
      W (capDistance N (G.edist x y)) ≤ k * W R)
    (hb : 0 ≤ b)
    (hstep : ∀ i, 1 < (T i).card → Disjoint (T i) Y → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasExitBound T (fun j ↦ β j s) (T i) b)
    (hfirst : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasExitBound T (fun j ↦ β j s) S (c * b))
    (hd : Disjoint S Y) (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 Y) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t * B - B * ((U t)ᴴ * A * U t)‖ ≤
      2 * (‖A‖ * ‖B‖) *
        (c * boundaryWeight G W N (interactionBoundary T S) (interactionBoundary T Y) / k) *
        (exp (2 * (k * W R * b) * t) - 1) := by
  classical
  let w y := 1 / W (capDistance N (setEdist G (interactionBoundary T Y) y))
  have hw x : 0 ≤ w x := one_div_nonneg.mpr (hW.pos _).le
  have hL := hW.pos R
  have hl := hW.crossingPotential_le (Y := Y) hR hk hJ
  refine norm_commutator_propagator_le_of_crossing hH hc hβ hβ₀ he hU₀ hU
    (crossingPotential_nonneg (T := T) (Y := Y) hw hk)
    (fun i hi ↦ (ite_eq_right hi).ge) (by positivity)
    (fun i hi hi' s hs ↦ crossingLoad_potential_le (hβ₀ s hs) hw hL.le hk hl hi'
      (hstep i hi hi' s hs)) ?_ hd hA hB ht
  intro s hs
  refine ((hfirst s hs).crossingLoad_le (hβ₀ s hs) hw hL.le
    (fun i x hx hx' ↦ hl i x hx (disjoint_left.mp hd hx'))).trans_eq ?_
  change W R * (c * b) * boundaryWeight G W N (interactionBoundary T S)
    (interactionBoundary T Y) = _
  field_simp

end ManyBody
