/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.ClusteringRate
import QICLean.ManyBody.Dynamics.GraphPropagation

/-!
# Exponential decay of correlations in gapped ground states

The correlation of two observables in the unique ground state of a Hamiltonian with a spectral gap
decreases exponentially with the distance of their supports. The constants depend on the gap and on
the local constants of the interaction only. For several low-energy states below a gap the same
holds for the part of the correlation which passes through the energies above the gap. The
interaction may be given on any observable net (`ManyBody.IsObservableNet`); the first observable
belongs to the net and the second to its field operators. For spin systems both are the supported
operators.

## Main results

* `ManyBody.IsUniformlyLocal.norm_bandCorrelation_le` — explicit exponents and normalized supports.
* `ManyBody.exists_norm_patch_correlation_le_of_width` — independent of the degeneracy.
* `ManyBody.exists_norm_ground_correlation_le` — the exponential clustering theorem.
* `ManyBody.exists_norm_patch_correlation_le` — clustering in a low-energy spectral patch.

## References

* Hastings and Koma, arXiv:math-ph/0507008, Theorem 2.8 and Section 3.
* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Proposition `prop:clustering`.
-/

@[expose] public section

open Matrix GaussianFilter Real
open scoped Matrix.Norms.L2Operator InnerProductSpace NNReal

namespace ManyBody

/-- Fraction of the spatial exponent retained in a finite-range system. Choose any
`a ≥ 0`. For `R ≥ 1`, `a = 1/R` fixes the velocity coefficient at `2 e vR |b₀|`. -/
noncomputable def localClusteringPower (η a : ℝ) (R vR : ℕ) (b₀ : ℝ) :=
  clusteringPower η (2 * vR * |b₀| * exp (a * R))

section Local

variable {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 T}
  {R vR kg : ℕ} {b₀ Kg : ℝ} {P A B : Matrix n n ℂ} {S Y : Finset V} {r : ℕ}
  {w γ η a : ℝ} {c : ℂ}

omit [Fintype V] [DecidableEq V] in
private theorem disjoint_of_dist (G : SimpleGraph V) (hr0 : 1 ≤ r)
    (hr : ∀ x ∈ S, ∀ y ∈ Y, (r : ℕ∞) ≤ G.edist x y) : Disjoint S Y := by
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  have h := hr x hx x hy
  rw [SimpleGraph.edist_self, nonpos_iff_eq_zero, Nat.cast_eq_zero] at h
  omega

/-- Exponential clustering for every distance tilt and both choices of internal
product. The support prefactor has the same fractional power as the spatial decay. -/
theorem IsUniformlyLocal.norm_bandCorrelation_le
    (hΦ : IsUniformlyLocal G Φ R vR b₀ Kg kg) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hP : IsLowEnergyPatch Φ.hamiltonian P w γ) (hη : 0 < η) {μ : ℝ} (hγ : μ + η ≤ γ)
    (hμ : (c = 0 ∧ η + w ≤ μ) ∨ (c = 1 / 2 ∧ w = 0 ∧ μ = 0)) (ha : 0 ≤ a)
    (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓕 Y) (hd : Disjoint S Y)
    (hr : ∀ x ∈ S, ∀ y ∈ Y, (r : ℕ∞) ≤ G.edist x y) :
    let θ := localClusteringPower η a R vR b₀
    ‖bandCorrelation c P A B‖ ≤ 6 * ((S.card : ℝ) / vR) ^ θ *
      exp (-(a * θ * r)) * (‖A‖ * ‖B‖) := by
  intro θ
  have hLR t := norm_heisenberg_commutator_le_graphDistance_normalized_of_disjoint
    G Φ hHerm R hΦ.edist_le vR hΦ.card_le b₀ hΦ.sum_norm_le S hA Y hB hd a ha r hr t
  rw [mul_assoc 6, show -(a * θ * (r : ℝ)) = -(a * r) * θ by ring, exp_mul,
    ← mul_rpow (by positivity) (exp_pos _).le]
  refine hP.norm_bandCorrelation_le_rpow (LocalInteraction.isHermitian_hamiltonian hHerm)
    hη hγ hμ (by positivity : 0 ≤ 2 * (vR : ℝ) * |b₀| * exp (a * R))
    (by positivity) fun t ↦ (hLR t).trans_eq ?_
  ring

omit [IsObservableNet 𝓡 𝓕] in
/-- For two ordinary local observables use the smaller support, also with
fractional power. The observable and field algebras may differ in the preceding theorem. -/
theorem IsUniformlyLocal.norm_bandCorrelation_le_min [IsLocalNet 𝓡]
    (hΦ : IsUniformlyLocal G Φ R vR b₀ Kg kg) (hHerm : ∀ i, (Φ.term i).IsHermitian)
    (hP : IsLowEnergyPatch Φ.hamiltonian P w γ) (hη : 0 < η) {μ : ℝ} (hγ : μ + η ≤ γ)
    (hμ : (c = 0 ∧ η + w ≤ μ) ∨ (c = 1 / 2 ∧ w = 0 ∧ μ = 0)) (ha : 0 ≤ a)
    (hA : A ∈ 𝓡 S) (hB : B ∈ 𝓡 Y) (hd : Disjoint S Y)
    (hr : ∀ x ∈ S, ∀ y ∈ Y, (r : ℕ∞) ≤ G.edist x y) :
    let θ := localClusteringPower η a R vR b₀
    ‖bandCorrelation c P A B‖ ≤ 6 * ((min S.card Y.card : ℕ) / (vR : ℝ)) ^ θ *
      exp (-(a * θ * r)) * (‖A‖ * ‖B‖) := by
  intro θ
  have hLR t := norm_heisenberg_commutator_le_graphDistance_min
    G Φ hHerm R hΦ.edist_le vR hΦ.card_le b₀ hΦ.sum_norm_le S hA Y hB hd a ha r hr t
  rw [mul_assoc 6, show -(a * θ * (r : ℝ)) = -(a * r) * θ by ring, exp_mul,
    ← mul_rpow (by positivity) (exp_pos _).le]
  refine hP.norm_bandCorrelation_le_rpow (LocalInteraction.isHermitian_hamiltonian hHerm)
    hη hγ hμ (by positivity : 0 ≤ 2 * (vR : ℝ) * |b₀| * exp (a * R))
    (by positivity) fun t ↦ (hLR t).trans_eq ?_
  ring

end Local

private theorem normalized_card_le (s k : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ((s : ℝ) / k) ^ p ≤ s + 1 := by
  refine le_trans ?_ (rpow_le_self_of_one_le (by simp : 1 ≤ (s : ℝ) + 1) hp')
  apply rpow_le_rpow (by positivity) _ hp.le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero, div_zero]
    positivity
  exact (div_le_self (by positivity) (by exact_mod_cast hk : (1 : ℝ) ≤ k)).trans
    (le_add_of_nonneg_right zero_le_one)

/-- **Exponential clustering.** For a gap `δ` and constants `R`, `v_R`, `b₀` there are `C, c > 0`
such that for every observable net on a finite graph with a uniformly local interaction with these
constants whose Hamiltonian has a unique ground state `Ω` and a gap at least `δ` above it, and for
observables `A` and `B` supported on `S` and `S'`,
`|⟨Ω, A B Ω⟩ - ⟨Ω, A Ω⟩ ⟨Ω, B Ω⟩| ≤ C (|S| + 1) e^{-c r} ‖A‖ ‖B‖` when every site of `S` is at
distance at least `r` from every site of `S'`. Hastings and Koma, arXiv:math-ph/0507008, Theorem
2.8, for a unique ground state and interactions of finite range. -/
theorem exists_norm_ground_correlation_le {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ) (b₀ : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n]
      [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕]
      {ι : Type*} [Fintype ι] {T : ι → Finset V}
      {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 T} {Kg : ℝ} {kg : ℕ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      ∀ {E : ℝ} {Ω : EuclideanSpace ℂ n}, ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∀ {S S' : Finset V} {r : ℕ}, (∀ x ∈ S, ∀ y ∈ S', (r : ℕ∞) ≤ G.edist x y) →
      ∀ {A B : Matrix n n ℂ}, A ∈ 𝓡 S →
        B ∈ 𝓕 S' →
        ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A * B) Ω⟫_ℂ - ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ *
          ⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ ≤
          C * (S.card + 1) * Real.exp (-(c * r)) * (‖A‖ * ‖B‖) := by
  let a : ℝ := 1 / max 1 (R : ℝ)
  have ha : 0 < a := by unfold a; positivity
  let θ := localClusteringPower δ a R vR b₀
  have hθ : 0 < θ := clusteringPower_pos hδ _
  refine ⟨6, a * θ, by norm_num, mul_pos ha hθ, ?_⟩
  intro V n _ _ _ _ 𝓡 𝓕 _ ι _ T G Φ Kg kg hΦ hHerm E Ω hΩ hgap hline S S' r hr A B hA hB
  have hP := hgap.isLowEnergyPatch_vecMulVec (LocalInteraction.isHermitian_hamiltonian hHerm)
    hΩ hline
  rw [← norm_bandCorrelation_vecMulVec (1 / 2) hΩ]
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · refine (norm_bandCorrelation_le hP.isStarProjection (by norm_num : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2)
      A B).trans ?_
    simp only [Nat.cast_zero, mul_zero, neg_zero, exp_zero, mul_one]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) S.card]
  refine (hΦ.norm_bandCorrelation_le hHerm hP hδ (μ := 0) (by simp)
    (.inr ⟨rfl, rfl, rfl⟩) ha.le hA hB (disjoint_of_dist G hr0 hr) hr).trans ?_
  have hn := normalized_card_le S.card vR hθ (clusteringPower_le_one hδ _)
  gcongr

/-- **Rank-independent clustering** for every band narrower than the gap. -/
theorem exists_norm_patch_correlation_le_of_width {w γ : ℝ} (hγ : w < γ) (R vR : ℕ) (b₀ : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n]
      [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕]
      {ι : Type*} [Fintype ι] {T : ι → Finset V}
      {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 T} {Kg : ℝ} {kg : ℕ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      ∀ {P : Matrix n n ℂ}, IsLowEnergyPatch Φ.hamiltonian P w γ →
      ∀ {S S' : Finset V} {r : ℕ}, 1 ≤ r → (∀ x ∈ S, ∀ y ∈ S', (r : ℕ∞) ≤ G.edist x y) →
      ∀ {A B : Matrix n n ℂ}, A ∈ 𝓡 S →
        B ∈ 𝓕 S' →
        ‖P * A * (1 - P) * B * P‖ ≤
          C * (S.card + 1) * Real.exp (-(c * r)) * (‖A‖ * ‖B‖) := by
  let a : ℝ := 1 / max 1 (R : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hη : 0 < (γ - w) / 2 := by linarith
  let θ := localClusteringPower ((γ - w) / 2) a R vR b₀
  have hθ : 0 < θ := clusteringPower_pos hη _
  refine ⟨6, a * θ, by norm_num, mul_pos ha hθ, ?_⟩
  intro V n _ _ _ _ 𝓡 𝓕 _ ι _ T G Φ Kg kg hΦ hHerm P hP S S' r hr0 hr A B hA hB
  rw [← bandCorrelation_zero]
  refine (hΦ.norm_bandCorrelation_le hHerm hP hη (μ := (γ + w) / 2)
    (by linarith) (.inl ⟨rfl, by linarith⟩) ha.le hA hB (disjoint_of_dist G hr0 hr) hr).trans ?_
  have hn := normalized_card_le S.card vR hθ (clusteringPower_le_one hη _)
  gcongr

/-- **Clustering in a low-energy patch.** For a gap `γ`, a width `w` with `γ > 2 w` and constants
`R`, `v_R`, `b₀` there are `C, c > 0` such that for every observable net on a finite graph with a
uniformly local interaction with these constants and every low-energy patch `P` of width `w` below
a gap `γ` of its Hamiltonian, `‖P A (1 - P) B P‖ ≤ (tr P)² C (|S| + 1) e^{-c r} ‖A‖ ‖B‖` for
observables `A` and `B` supported on `S` and `S'`, when every site of `S` is at distance at least
`r` from every site of `S'`. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Proposition
`prop:clustering`, for spin systems and strictly supported observables; there the bound is stated
for `|⟨Ω, A B Ω⟩ - ⟨Ω, A P B Ω⟩|` with a unit vector `Ω` in the range of `P`. -/
theorem exists_norm_patch_correlation_le {w γ : ℝ} (hγ : 2 * w < γ) (R vR : ℕ) (b₀ : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n]
      [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕]
      {ι : Type*} [Fintype ι] {T : ι → Finset V}
      {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 T} {Kg : ℝ} {kg : ℕ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      ∀ {P : Matrix n n ℂ}, IsLowEnergyPatch Φ.hamiltonian P w γ →
      ∀ {S S' : Finset V} {r : ℕ}, 1 ≤ r → (∀ x ∈ S, ∀ y ∈ S', (r : ℕ∞) ≤ G.edist x y) →
      ∀ {A B : Matrix n n ℂ}, A ∈ 𝓡 S →
        B ∈ 𝓕 S' →
        ‖P * A * (1 - P) * B * P‖ ≤
          P.trace.re ^ 2 * (C * (S.card + 1) * Real.exp (-(c * r)) * (‖A‖ * ‖B‖)) := by
  by_cases hw : w < γ
  · obtain ⟨C, c, hC, hc, h⟩ := exists_norm_patch_correlation_le_of_width hw R vR b₀
    refine ⟨C, c, hC, hc, ?_⟩
    intro V n _ _ _ _ 𝓡 𝓕 _ ι _ T G Φ Kg kg hΦ hHerm P hP S S' r hr0 hr A B hA hB
    by_cases hne : P = 0
    · simp [hne]
    have ht := (hP.nonempty_bounds (LocalInteraction.isHermitian_hamiltonian hHerm) hne).2
    exact (h hΦ hHerm hP hr0 hr hA hB).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht))
  refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
  intro V n _ _ _ _ 𝓡 𝓕 _ ι _ T G Φ Kg kg hΦ hHerm P hP S S' r hr0 hr A B hA hB
  have hz : P = 0 := by
    by_contra hne
    linarith [(hP.nonempty_bounds (LocalInteraction.isHermitian_hamiltonian hHerm) hne).1]
  simp [hz]

end ManyBody
