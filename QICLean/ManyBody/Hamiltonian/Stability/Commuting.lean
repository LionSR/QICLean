/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.UniformlyLocal
import QICLean.Analysis.TraceInequality.TraceMulBound
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.Spectral.Projection.CommutingProjections
import QICLean.ManyBody.Hamiltonian.Stability.GapStability

/-!
# Stability of Hamiltonians of commuting projections

Let the terms of an interaction be pairwise commuting projections. The Hamiltonian of every region
then has a gap at least one above its ground space, so the local gaps in the stability theorem of
Michalakis and Zwolak hold with a constant. Local topological quantum order holds as soon as every
operator `O` on a ball `B`, compressed to the ground space of a ball `B'` that contains a
neighbourhood of `B` of a fixed width, is a multiple of the identity: `P_{B'} O P_{B'} = z P_{B'}`.
The gap of such a Hamiltonian is therefore stable.

## Main results

* `ManyBody.Interaction.one_sub_regionGroundProjection_le` — the gap of a region.
* `ManyBody.Interaction.hasLocalGap_of_commute` — local gaps.
* `ManyBody.Interaction.hasLocalTQO_of_compression` — local topological quantum order.
* `ManyBody.exists_gap_stability_of_commute` — stability of the gap.

## References

* Bravyi, Hastings and Michalakis, arXiv:1001.0344, Theorem `thm:main` and Section `sec:tqo`.
* Michalakis and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace ManyBody

/-- The error function of a condition that holds exactly beyond the distance `c` decays rapidly. -/
theorem hasRapidDecay_ite_lt (c : ℕ) (a : ℝ) :
    HasRapidDecay fun l : ℕ ↦ if l < c then a else 0 := fun q ↦ by
  refine ⟨|a| * ((c : ℝ) + 1) ^ q, fun r ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)]
  beta_reduce
  split_ifs with h
  · gcongr
  · rw [abs_zero, zero_mul]; positivity

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}

namespace Interaction

variable {Φ : Interaction X T}

/-- **The gap of a region.** If the terms are commuting projections, the Hamiltonian of every region
`B` satisfies `1 - P_B ≤ H_B`. -/
theorem one_sub_regionGroundProjection_le (hΦ : ∀ i, IsStarProjection (Φ.term i))
    (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) (B : Finset V) :
    1 - Φ.regionGroundProjection B ≤ Φ.partialHamiltonian {i | T i ⊆ B} :=
  one_sub_kernelProjection_sum_le _ (fun i _ ↦ hΦ i) fun i _ j _ ↦ hc i j

/-- **Local gaps of commuting projections.** The Hamiltonians of all balls have gap at least one. -/
theorem hasLocalGap_of_commute (hΦ : ∀ i, IsStarProjection (Φ.term i))
    (hc : ∀ i j, Commute (Φ.term i) (Φ.term j)) (G : SimpleGraph V) (M : ℕ) :
    Φ.HasLocalGap G (fun _ ↦ 1) M := fun u r _ ↦ by
  simpa using one_sub_regionGroundProjection_le hΦ hc (graphBall G u r)

/-- **Local topological quantum order from compressions.** Suppose that for `c ≤ l` and every
operator `O` on a ball of radius `r`, the compression of `O` to the ground space of the ball of
radius `r + l` is a multiple of the identity. Then local topological quantum order holds, with error
zero beyond the distance `c`. This is the case of Hamiltonians of commuting terms in Michalakis and
Zwolak, arXiv:1109.1588, Definition `def:local_tqo`. -/
theorem hasLocalTQO_of_compression (Φ : Interaction X T) (G : SimpleGraph V) {c M : ℕ}
    (h : ∀ (u : V) (r l : ℕ), r ≤ M → c ≤ l → l ≤ M → ∀ O ∈ supportedOperators X (graphBall G u r),
      ∃ z : ℂ, Φ.regionGroundProjection (graphBall G u (r + l)) * O *
        Φ.regionGroundProjection (graphBall G u (r + l)) =
          z • Φ.regionGroundProjection (graphBall G u (r + l))) :
    Φ.HasLocalTQO G (fun l ↦ if l < c then 2 else 0) M := by
  intro u r l hr _ hl O hO P
  have hP : IsStarProjection P := Φ.isStarProjection_regionGroundProjection _
  have hPp : P.PosSemidef := nonneg_iff_posSemidef.mp hP.nonneg
  have htr : (P.trace.re : ℂ) = P.trace := 
    Complex.ext rfl (Complex.nonneg_iff.mp hPp.trace_nonneg).2
  obtain hP0 | hP0 := eq_or_ne P 0
  · rw [hP0]; simp only [Matrix.zero_mul, smul_zero, sub_zero, norm_zero]
    split_ifs <;> positivity
  have hP1 : P.trace ≠ 0 := fun h0 ↦ hP0 (hPp.trace_eq_zero_iff.mp h0)
  beta_reduce
  split_ifs with hlc
  · have h1 : ‖P‖ ≤ 1 := hP.norm_le
    have h2 : ‖(P * O).trace / P.trace‖ ≤ ‖O‖ := by
      have h3 : ‖P.trace‖ = P.trace.re := by
        rw [← htr, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re,
          abs_of_nonneg (Complex.nonneg_iff.mp hPp.trace_nonneg).1]
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hP1), h3, mul_comm]
      exact hPp.norm_trace_mul_le O
    calc _ ≤ ‖P * O * P‖ + ‖((P * O).trace / P.trace) • P‖ := norm_sub_le _ _
      _ ≤ 1 * ‖O‖ * 1 + ‖O‖ * 1 := by
        refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_smul_le _ _).trans ?_)
        · gcongr
          exact (norm_mul_le _ _).trans (by gcongr)
        · gcongr
      _ = ‖O‖ * 2 := by ring
  · obtain ⟨z, hz⟩ := h u r l hr (not_lt.mp hlc) hl O hO
    change P * O * P = z • P at hz
    have h1 : (P * O).trace = z * P.trace := by
      have h2 := congrArg Matrix.trace hz
      rwa [trace_mul_comm, ← Matrix.mul_assoc, hP.isIdempotentElem.eq, trace_smul, smul_eq_mul]
        at h2
    rw [h1, mul_div_cancel_right₀ _ hP1, hz, sub_self, norm_zero, mul_zero]

end Interaction

universe uV uX uk

/-- **Stability of the gap for commuting projections.** Let `Φ` be an interaction whose terms are
commuting projections with a common zero vector. Suppose that every operator on a ball of radius `r
≤ M`, compressed to the ground space of the ball of radius `r + l` with `c ≤ l ≤ M`, is a multiple
of the identity. Under every perturbation on balls with terms of norm at most `J f r`, `J ≤ J₀`, a
patch `P` of the spectrum of the dimension of the ground space, of a width that tends to zero with
the linear size `M` of the system, is separated by `1 / 2` from the rest of the spectrum. Neither
`J₀` nor `ε` depends on the system. Bravyi, Hastings and Michalakis, arXiv:1001.0344, Theorem
`thm:main`, in the form of Michalakis and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`.

**Scope restriction (lowest band):** The source also describes the bands of the spectrum above the
lowest one. See `docs/paper-gaps/bhm10_lowest_band.tex`. -/
theorem exists_gap_stability_of_commute (R vR c : ℕ) (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ}
    {Cf cf α : ℝ} (hcf : 0 < cf) (hα : 0 < α) (hα1 : α ≤ 1) (hf : HasStretchedDecay f Cf cf α)
    (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (𝓝 0) ∧ ∃ M₀ : ℕ,
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, IsStarProjection (Φ.term i)) → (∀ i j, Commute (Φ.term i) (Φ.term j)) →
        Φ.zeroSpace ≠ ⊥ →
        ∀ M ≥ M₀, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ kg →
        (∀ (u : V) (r l : ℕ), r ≤ M → c ≤ l → l ≤ M →
          ∀ O ∈ supportedOperators X (graphBall G u r),
          ∃ z : ℂ, Φ.regionGroundProjection (graphBall G u (r + l)) * O *
            Φ.regionGroundProjection (graphBall G u (r + l)) =
              z • Φ.regionGroundProjection (graphBall G u (r + l))) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∃ (P : Matrix (Config X) (Config X) ℂ) (e : ℝ), IsStarProjection P ∧
          Commute (Φ.hamiltonian + Ψ.hamiltonian) P ∧
          P.trace = (Φ.regionGroundProjection Finset.univ).trace ∧
          ‖(Φ.hamiltonian + Ψ.hamiltonian - (e : ℂ) • 1) * P‖ ≤ ε M ∧
          ((e + 1 / 2 : ℝ) : ℂ) • (1 - P) ≤ (Φ.hamiltonian + Ψ.hamiltonian) * (1 - P) := by
  obtain ⟨J₀, hJ₀, ε, hε, M₀, h⟩ := exists_gap_stability.{uV, uX, uk} R vR b₀ Kg kg 0 one_pos
    one_pos (hasRapidDecay_ite_lt c 2) hcf hα hα1 hf hf0
  refine ⟨J₀, hJ₀, ε, hε, M₀, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦp hc hΦ0 M hM hV hP
  refine h G Φ hΦ (fun i ↦ nonneg_iff_posSemidef.mp (hΦp i).nonneg) hΦ0 ?_ M hM hV
    (Φ.hasLocalTQO_of_compression G hP) ?_
  · simpa using Interaction.one_sub_regionGroundProjection_le hΦp hc Finset.univ
  · simpa using Interaction.hasLocalGap_of_commute hΦp hc G M

end ManyBody
