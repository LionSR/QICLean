/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.TelegraphClustering
public import QICLean.ManyBody.Hamiltonian.OptimalRate

/-!
# Spatial clustering at the full gap for degenerate ground states

The two estimates below treat arbitrary radial moments and finite-range
exit budgets. Both estimate the unsymmetrized correlation through excited
states in operator norm on the whole ground space.
-/

@[expose] public section

open Matrix Real SineStrip
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section Net

variable {V κ : Type*} {T : κ → Finset V} {S Y : Finset V} {G : SimpleGraph V}
  {W : ℕ → ℝ} {R N r : ℕ} {a b c k : ℝ}
variable [Fintype κ]
variable {n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕]
  {Φ : LocalInteraction 𝓡 T} {P A B : Matrix n n ℂ}
  {γ w μ η E : ℝ} {z : ℂ}

/-- **Full-gap decay between two boundaries**, optimized over the spatial
weight, with no assumption that the ground-state compressions commute. -/
theorem IsLowEnergyPatch.norm_excursion_le_optimalRate
    (hP : IsLowEnergyPatch Φ.hamiltonian P 0 γ) (hγ : 0 < γ)
    (hH : ∀ i, (Φ.term i).IsHermitian)
    (hR₀ : 0 < R)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞)) (hk : 0 < k)
    (hJ : ∀ a : ℝ, 0 ≤ a → 1 ≤ a * R → ∀ i, ∀ x ∈ T i,
      ∑ y ∈ interactionBoundary T (T i), exp (a * capDistance r (G.edist x y)) ≤
        k * exp (a * R))
    (hc : 0 ≤ c) (hb : 0 < b) (hstep : ∀ i, 1 < (T i).card → Disjoint (T i) Y →
      HasExitBound T (fun j ↦ ‖Φ.term j‖) (T i) b)
    (hfirst : HasExitBound T (fun j ↦ ‖Φ.term j‖) S (c * b))
    (hd : Disjoint S Y) (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 Y)
    (hr : ∀ x ∈ interactionBoundary T S, ∀ y ∈ interactionBoundary T Y, (r : ℕ∞) ≤ G.edist x y) :
    let x := γ / (2 * k * b)
    ‖P * A * (1 - P) * B * P‖ ≤
      16 * (c * (interactionBoundary T S).card / k) ^ optimalPower x *
        exp (-(optimalRate x * (r / R))) * (‖A‖ * ‖B‖) := by
  intro x
  refine le_optimalRate hγ (by positivity : 0 < 2 * k * b)
    (by positivity : 0 < (R : ℝ)) (by positivity) fun a ha haR ↦ ?_
  exact hP.norm_excursion_le_stripPower (LocalInteraction.isHermitian_hamiltonian hH)
    hγ (by positivity) (by positivity)
    (norm_heisenberg_commutator_le_boundaryDistance hH ha hR hk (hJ a ha haR)
      hb.le hstep hfirst hd hA hB hr)

end Net

variable {V : Type*} {G : SimpleGraph V} {W : ℕ → ℝ} {S Y : Finset V}
variable [Fintype V] [DecidableEq V] {X : V → Type*} [∀ x, Fintype (X x)]
  [∀ x, DecidableEq (X x)] {κ : Type*} [Fintype κ] {T : κ → Finset V}
  {Φ : Interaction X T} {A B P : Matrix (Config X) (Config X) ℂ} {M w γ : ℝ}

/-- Arbitrary-range interactions. The smaller of two distance sums
controls both the excursion and the commutator of the ground blocks. -/
theorem IsLowEnergyPatch.ground_bounds_of_moment
    (hP : IsLowEnergyPatch Φ.hamiltonian P 0 γ) (hγ : 0 < γ)
    (hH : ∀ k, (Φ.term k).IsHermitian) (hW : IsRadialWeight W) (hM : 0 ≤ M)
    (h : HasSiteMoment G T Φ.multiWeight W M) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X Y) (hSY : Disjoint S Y) (R : ℕ) :
    let C := min (boundaryWeight G W R S Y) (boundaryWeight G W R Y S)
    ‖P * A * (1 - P) * B * P‖ ≤ 16 * C ^ stripPower γ (2 * M) * (‖A‖ * ‖B‖) ∧
      ‖P * A * P * B * P - P * B * P * A * P‖ ≤
        8 * C ^ stripPower γ (2 * M) * (‖A‖ * ‖B‖) := by
  intro C
  have hC : 0 ≤ C := le_min (boundaryWeight_nonneg hW) (boundaryWeight_nonneg hW)
  have hLR := Interaction.norm_heisenberg_commutator_le_boundaryWeight hH hW hM h hA hB hSY R
  have hK := Φ.isHermitian_hamiltonian hH
  exact ⟨hP.norm_excursion_le_stripPower hK hγ (by positivity) hC hLR,
    hP.norm_compressed_commutator_le_stripPower hK hγ hC hLR⟩

/-- Finite-width bands retain the sharp threshold `w < γ` and the analytic
exponent for the same weighted boundary sum. -/
theorem IsLowEnergyPatch.norm_connected_le_moment_stripPower
    (hP : IsLowEnergyPatch Φ.hamiltonian P w γ) (hγ : w < γ)
    (hH : ∀ k, (Φ.term k).IsHermitian) (hW : IsRadialWeight W) (hM : 0 ≤ M)
    (h : HasSiteMoment G T Φ.multiWeight W M) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X Y) (hSY : Disjoint S Y) (R : ℕ) :
    ‖P * A * (1 - P) * B * P‖ ≤
      12 * min (boundaryWeight G W R S Y) (boundaryWeight G W R Y S) ^
        stripPower ((γ - w) / 2) (2 * M) * (‖A‖ * ‖B‖) :=
  hP.norm_connected_le_stripPower (Φ.isHermitian_hamiltonian hH) hγ (by positivity)
    (le_min (boundaryWeight_nonneg hW) (boundaryWeight_nonneg hW))
    (Interaction.norm_heisenberg_commutator_le_boundaryWeight hH hW hM h hA hB hSY R)

end ManyBody
