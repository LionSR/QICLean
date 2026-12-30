/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.WindowLocality
public import QICLean.ManyBody.Hamiltonian.LocalCorrection
public import QICLean.ManyBody.Hamiltonian.BalancedFilter

/-!
# Boundary corrections under a site moment bound

There is a single local prescription for every current decomposition,
all source regions and all choices of open boundary containing their
prescribed collars. Only terms in the decomposition are charged. In
particular the size of the system does not occur in either norm bound.
-/

@[expose] public section

open Matrix Real Telegraph SineStrip
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ x, Fintype (X x)]
  [∀ x, DecidableEq (X x)] {ι : Type*} [Fintype ι] {T : ι → Finset V}
  {Φ : Interaction X T} {G : SimpleGraph V} {W : ℕ → ℝ} {S D : Finset V} {l R : ℕ}
  {A B P Q : Matrix (Config X) (Config X) ℂ} {M v τ : ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {μ : Window τ} {L r κ δ : ℝ} {α : Type*} {s : Finset α}
  {J : α → Matrix (Config X) (Config X) ℂ} {Y U : α → Finset V}

namespace Interaction

/-- Combining spectral and localization errors at a common rate `r`. -/
theorem localPrimitive_sum_le (hH : ∀ i, (Φ.term i).IsHermitian) (hW : IsRadialWeight W)
    (hM : 0 ≤ M) (h : HasSiteMoment G T Φ.multiWeight W M)
    (hv : 0 < v) (hMv : 2 * M ≤ v) (hP : IsStarProjection P)
    (hf : μ.HasFilterBounds Φ.hamiltonian P v L (r * W (l + 1)) r)
    (hJ : ∑ i ∈ s, J i = Complex.I • (Φ.hamiltonian * Q - Q * Φ.hamiltonian))
    (hY : ∀ i ∈ s, J i ∈ supportedOperators X (Y i))
    (hU : ∀ i ∈ s, graphNeighborhood G (Y i) l ⊆ U i) :
    ‖(Q - ∑ i ∈ s, Φ.localPrimitive μ (U i) (J i)) * P - P * Q * P‖ ≤
      r * (‖(1 - P) * Q * P‖ + (∑ i ∈ s, (Y i).card * ‖J i‖) / v) := by
  rw [mul_add, Finset.sum_div, Finset.mul_sum]
  refine hf.corrected_le hP hJ fun i hi ↦ ?_
  refine (norm_integrated_sub_localPrimitive_le_of_buffer μ hH hW hM h hv hMv (hY i hi)
    (hU i hi)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (div_le_iff₀ (hW.pos _)).mpr hf.growth

end Interaction

/-- **Local corrections with controlled norm.** The parameter `κ < 1`
specifies the fraction of the analytic exponent to keep. The same rule
works for every charge and every decomposition of its current. -/
theorem IsLowEnergyPatch.exists_localPrimitive
    (hP : IsLowEnergyPatch Φ.hamiltonian P 0 δ) (hδ : 0 < δ)
    (hH : ∀ i, (Φ.term i).IsHermitian) (hW : IsRadialWeight W)
    (hM : 0 ≤ M) (h : HasSiteMoment G T Φ.multiWeight W M)
    (hv : 0 < v) (hMv : 2 * M ≤ v) (hκ : 0 ≤ κ) (hκ' : κ < 1) (l : ℕ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∃ μ : Window τ, μ.size ≤ 2 * Fintype.card (Config X) + 3 ∧
      (∀ D A, ‖Φ.localPrimitive μ D A‖ ≤ durationCost δ κ * ‖A‖) ∧
      ∀ (s : Finset α) (J : α → Op) (Y U : α → Finset V) (Q : Op),
        ∑ i ∈ s, J i = Complex.I • (Φ.hamiltonian * Q - Q * Φ.hamiltonian) →
        (∀ i ∈ s, J i ∈ supportedOperators X (Y i)) →
        (∀ i ∈ s, graphNeighborhood G (Y i) l ⊆ U i) →
        ‖(Q - ∑ i ∈ s, Φ.localPrimitive μ (U i) (J i)) * P - P * Q * P‖ ≤
          4 * (1 / W (l + 1)) ^ (κ * stripPower δ v) *
            (‖(1 - P) * Q * P‖ + (∑ i ∈ s, (Y i).card * ‖J i‖) / v) := by
  obtain ⟨τ, hτ, μ, hμ, hf⟩ := hP.exists_rateFilter (Φ.isHermitian_hamiltonian hH)
    hδ hv.le hκ hκ' (hW.one_le (l + 1))
  refine ⟨τ, hτ, μ, hμ, fun D A ↦ (Interaction.norm_localPrimitive_le μ hH D A).trans
    (mul_le_mul_of_nonneg_right hf.duration (norm_nonneg _)), ?_⟩
  intro s J Y U Q hJ hY hU
  exact Interaction.localPrimitive_sum_le hH hW hM h hv hMv hP.isStarProjection hf hJ hY hU

end ManyBody
