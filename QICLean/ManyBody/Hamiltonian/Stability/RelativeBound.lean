/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.Defs
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.Spectral.Projection.ProjectionBounds

/-!
# Relative boundedness of block-diagonal perturbations

A perturbation by local operators, each of which annihilates the ground projection of its ball, is
bounded in the quadratic form sense by a multiple of the unperturbed Hamiltonian. Instead of
colouring the balls as in the source, one sums the estimate
`±W_u(r) ≤ w(r) (1 - P_B) ≤ (w(r) / g(r)) H_B` over the centres `u`: a term of the Hamiltonian lies
in at most as many balls of radius `r` as one such ball has sites.

## Main results

* `ManyBody.Interaction.sum_partialHamiltonian_graphBall_le` — the sum over the centres of the
  Hamiltonians of the balls of radius `r`.
* `ManyBody.relative_bound_of_mul_regionGroundProjection_eq_zero` — relative boundedness.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Proposition `prop:relative_bound`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}

/-- Real multiples of a positive semidefinite matrix increase with the factor. -/
private theorem ofReal_smul_mono {n : Type*} {A : Matrix n n ℂ} (hA : A.PosSemidef) {a b : ℝ}
    (hab : a ≤ b) : (a : ℂ) • A ≤ (b : ℂ) • A := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact hA.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hab))

/-- A nonnegative real multiple preserves the Loewner order. -/
private theorem ofReal_smul_le {n : Type*} {A B : Matrix n n ℂ} (hAB : A ≤ B) {a : ℝ}
    (ha : 0 ≤ a) : (a : ℂ) • A ≤ (a : ℂ) • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp hAB).smul (Complex.zero_le_real.mpr ha)

/-- **The balls of radius `r` cover each term boundedly often.** If the balls of radius `r` have at
most `b` sites, the Hamiltonians of these balls sum to at most `b H`. -/
theorem Interaction.sum_partialHamiltonian_graphBall_le (G : SimpleGraph V)
    {Φ : Interaction X T} (hΦ : ∀ i, (Φ.term i).PosSemidef) (hT : ∀ i, (T i).Nonempty)
    {r : ℕ} {b : ℝ} (hb : ∀ u, ((graphBall G u r).card : ℝ) ≤ b) :
    ∑ u, Φ.partialHamiltonian {i | T i ⊆ graphBall G u r} ≤ (b : ℂ) • Φ.hamiltonian := by
  have h1 : ∑ u, Φ.partialHamiltonian {i | T i ⊆ graphBall G u r} =
      ∑ i, (((Finset.univ.filter fun u ↦ T i ⊆ graphBall G u r).card : ℝ) : ℂ) • Φ.term i := by
    simp only [LocalInteraction.partialHamiltonian, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul]
  rw [h1, LocalInteraction.hamiltonian, Finset.smul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ofReal_smul_mono (hΦ i) ?_
  obtain ⟨x, hx⟩ := hT i
  refine le_trans ?_ (hb x)
  refine Nat.cast_le.mpr (Finset.card_le_card fun u hu ↦ ?_)
  rw [mem_graphBall, SimpleGraph.edist_comm]
  exact mem_graphBall.mp ((Finset.mem_filter.mp hu).2 hx)

/-- The upper half of the relative bound. -/
private theorem sum_le_smul_hamiltonian (G : SimpleGraph V)
    {Φ : Interaction X T} (hΦ : ∀ i, (Φ.term i).PosSemidef) (hT : ∀ i, (T i).Nonempty)
    {g w b : ℕ → ℝ} {M : ℕ} (hgap : Φ.HasLocalGap G g M) (hg : ∀ r ≤ M, 0 < g r)
    (hb : ∀ u, ∀ r ≤ M, ((graphBall G u r).card : ℝ) ≤ b r)
    (W : V → ℕ → Matrix (Config X) (Config X) ℂ)
    (hWh : ∀ u, ∀ r ≤ M, (W u r).IsHermitian)
    (hWP : ∀ u, ∀ r ≤ M, W u r * Φ.regionGroundProjection (graphBall G u r) = 0)
    (hWn : ∀ u, ∀ r ≤ M, ‖W u r‖ ≤ w r) {c : ℝ}
    (hc : ∑ r ∈ Finset.range (M + 1), w r / g r * b r ≤ c) :
    ∑ u, ∑ r ∈ Finset.range (M + 1), W u r ≤ (c : ℂ) • Φ.hamiltonian := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨u₀⟩⟩
  · have hι : IsEmpty ι := ⟨fun i ↦ isEmptyElim (hT i).choose⟩
    simp [LocalInteraction.hamiltonian]
  have hw (r : ℕ) (hr : r ≤ M) : 0 ≤ w r := (norm_nonneg _).trans (hWn u₀ r hr)
  have hterm (u : V) (r : ℕ) (hr : r ≤ M) :
      W u r ≤ ((w r / g r : ℝ) : ℂ) • Φ.partialHamiltonian {i | T i ⊆ graphBall G u r} := by
    refine ((hWh u r hr).le_smul_one_sub_of_mul_eq_zero
      (Φ.isStarProjection_regionGroundProjection _) (hWP u r hr) (hWn u r hr)).trans ?_
    have h1 := ofReal_smul_le (hgap u r hr) (div_nonneg (hw r hr) (hg r hr).le)
    rwa [smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ (hg r hr).ne'] at h1
  calc ∑ u, ∑ r ∈ Finset.range (M + 1), W u r
      = ∑ r ∈ Finset.range (M + 1), ∑ u, W u r := Finset.sum_comm
    _ ≤ ∑ r ∈ Finset.range (M + 1), ((w r / g r * b r : ℝ) : ℂ) • Φ.hamiltonian := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr' : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        refine (Finset.sum_le_sum fun u _ ↦ hterm u r hr').trans ?_
        rw [← Finset.smul_sum, Complex.ofReal_mul, mul_smul]
        exact ofReal_smul_le (Interaction.sum_partialHamiltonian_graphBall_le G hΦ hT
          fun u ↦ hb u r hr') (div_nonneg (hw r hr') (hg r hr').le)
    _ ≤ (c : ℂ) • Φ.hamiltonian := by
        rw [← Finset.sum_smul, ← Complex.ofReal_sum]
        exact ofReal_smul_mono (Interaction.posSemidef_hamiltonian hΦ) hc

/-- **Relative boundedness.** Let the local gaps be `g r` and let `W_u(r)` be Hermitian operators of
norm at most `w r` that annihilate the ground projections of the balls of radius `r ≤ M` about `u`.
If the balls of radius `r` have at most `b r` sites and `∑_r w(r) b(r) / g(r) ≤ c`, then
`±∑_{u, r} W_u(r) ≤ c H`. Michalakis and Zwolak, arXiv:1109.1588,
Proposition `prop:relative_bound`, on a finite graph and without a colouring of the balls. -/
theorem relative_bound_of_mul_regionGroundProjection_eq_zero (G : SimpleGraph V)
    {Φ : Interaction X T} (hΦ : ∀ i, (Φ.term i).PosSemidef) (hT : ∀ i, (T i).Nonempty)
    {g w b : ℕ → ℝ} {M : ℕ} (hgap : Φ.HasLocalGap G g M) (hg : ∀ r ≤ M, 0 < g r)
    (hb : ∀ u, ∀ r ≤ M, ((graphBall G u r).card : ℝ) ≤ b r)
    (W : V → ℕ → Matrix (Config X) (Config X) ℂ)
    (hWh : ∀ u, ∀ r ≤ M, (W u r).IsHermitian)
    (hWP : ∀ u, ∀ r ≤ M, W u r * Φ.regionGroundProjection (graphBall G u r) = 0)
    (hWn : ∀ u, ∀ r ≤ M, ‖W u r‖ ≤ w r) {c : ℝ}
    (hc : ∑ r ∈ Finset.range (M + 1), w r / g r * b r ≤ c) :
    ∑ u, ∑ r ∈ Finset.range (M + 1), W u r ≤ (c : ℂ) • Φ.hamiltonian ∧
      -((c : ℂ) • Φ.hamiltonian) ≤ ∑ u, ∑ r ∈ Finset.range (M + 1), W u r := by
  refine ⟨sum_le_smul_hamiltonian G hΦ hT hgap hg hb W hWh hWP hWn hc, ?_⟩
  have h1 := sum_le_smul_hamiltonian G hΦ hT hgap hg hb (fun u r ↦ -W u r)
    (fun u r hr ↦ (hWh u r hr).neg) (fun u r hr ↦ by rw [Matrix.neg_mul, hWP u r hr, neg_zero])
    (fun u r hr ↦ by rw [norm_neg]; exact hWn u r hr) hc
  simp only [Finset.sum_neg_distrib] at h1
  exact neg_le.mp h1

end ManyBody
