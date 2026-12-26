/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.PatchClustering
import Mathlib.Analysis.Real.Pi.Bounds
import QICLean.Analysis.Norm.ApproximateProjector
import QICLean.ManyBody.Dynamics.GraphPropagation
import QICLean.ManyBody.Hamiltonian.NegativeFrequency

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

* `ManyBody.exists_norm_ground_correlation_le` — the exponential clustering theorem.
* `ManyBody.exists_norm_patch_correlation_le` — clustering in a low-energy spectral patch.

## References

* Hastings and Koma, arXiv:math-ph/0507008, Theorem 2.8 and Section 3.
* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Proposition `prop:clustering`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace NNReal

namespace ManyBody

/-- The Gaussian density of variance `1 / h` at the origin is at most `1 + h`. -/
private theorem kernel_inv_zero_le (h : ℝ≥0) : GaussianFilter.kernel h⁻¹ 0 ≤ 1 + h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [_root_.inv_zero, GaussianFilter.kernel_zero]
    simp
  have hh0 : (0 : ℝ) < h := by positivity
  have h1 : 1 ≤ √(2 * Real.pi * (h⁻¹ : ℝ≥0)) * (1 + h) := by
    have h2 : 1 / (1 + (h : ℝ)) ≤ √(2 * Real.pi * (h⁻¹ : ℝ≥0)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [NNReal.coe_inv, div_pow, one_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hh0]
      nlinarith [Real.pi_gt_three, mul_pos hh0 hh0]
    rwa [div_le_iff₀ (by positivity)] at h2
  rw [GaussianFilter.kernel_eq]
  have h3 : 0 < √(2 * Real.pi * (h⁻¹ : ℝ≥0)) := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  rwa [inv_le_iff_one_le_mul₀' h3]

/-- The error of the clustering estimate for the Gaussian width and the time proportional to the
distance `n`. -/
private theorem clustering_error_le {δ a v c s n : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hv : 0 ≤ v)
    (hav : v * a ≤ 1 / 2) (hc : 0 < c) (hc1 : c ≤ 1 / 4) (hc2 : c ≤ a ^ 2 * δ ^ 2 / 4) (hs : 0 ≤ s)
    (hn : 1 ≤ n) {k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 1 + n / δ ^ 2) :
    2 * Real.exp (-n / 2) + k * (2 * s * Real.exp (-n) * v * Real.exp (v * (a * n)) +
        (2 / (a * n)) * Real.exp (-(a * n) ^ 2 / (2 * (n / δ ^ 2)))) ≤
      (2 + (1 + 1 / (c * δ ^ 2)) * (2 * v + 2 / a)) * (s + 1) * Real.exp (-(c * n)) := by
  set E := Real.exp (-(c * n)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEE : Real.exp (-(2 * c * n)) = E * E := by rw [hE, ← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (-n / 2) ≤ E * E := by
    rw [← hEE]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : Real.exp (-n) * Real.exp (v * (a * n)) ≤ E * E := by
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans h1
    nlinarith
  have h3 : Real.exp (-(a * n) ^ 2 / (2 * (n / δ ^ 2))) ≤ E * E := by
    rw [← hEE]
    refine Real.exp_le_exp.mpr ?_
    have : -(a * n) ^ 2 / (2 * (n / δ ^ 2)) = -(a ^ 2 * δ ^ 2 / 2 * n) := by
      field_simp
    rw [this]
    nlinarith
  -- the polynomial factor is absorbed by half of the decay
  have h4 : k * E ≤ 1 + 1 / (c * δ ^ 2) := by
    have h5 : n * E ≤ 1 / c := by
      have h6 := Real.add_one_le_exp (c * n)
      have h7 : Real.exp (c * n) * E = 1 := by rw [hE, ← Real.exp_add]; simp
      rw [le_div_iff₀ hc]
      nlinarith
    calc k * E ≤ (1 + n / δ ^ 2) * E := by gcongr
      _ = E + n * E / δ ^ 2 := by ring
      _ ≤ 1 + 1 / c / δ ^ 2 := by gcongr
      _ = _ := by rw [div_div]
  have h5 : 2 / (a * n) ≤ 2 / a := by
    apply div_le_div_of_nonneg_left (by norm_num) ha
    nlinarith
  have h6 : 2 * s * Real.exp (-n) * v * Real.exp (v * (a * n)) +
      (2 / (a * n)) * Real.exp (-(a * n) ^ 2 / (2 * (n / δ ^ 2))) ≤
      (2 * v + 2 / a) * (s + 1) * (E * E) := by
    calc _ = 2 * s * v * (Real.exp (-n) * Real.exp (v * (a * n))) +
          (2 / (a * n)) * Real.exp (-(a * n) ^ 2 / (2 * (n / δ ^ 2))) := by ring
      _ ≤ 2 * s * v * (E * E) + 2 / a * (E * E) := by gcongr
      _ ≤ 2 * s * v * (E * E) + 2 / a * (E * E) + (2 * v + 2 / a * s) * (E * E) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  calc _ ≤ 2 * (E * E) + k * ((2 * v + 2 / a) * (s + 1) * (E * E)) := by gcongr
    _ = 2 * (E * E) + (k * E) * ((2 * v + 2 / a) * (s + 1) * E) := by ring
    _ ≤ 2 * (s + 1) * E + (1 + 1 / (c * δ ^ 2)) * ((2 * v + 2 / a) * (s + 1) * E) := by
      gcongr ?_ + ?_
      · nlinarith [mul_pos hE0 hE0]
      · gcongr
    _ = _ := by ring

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
  set s₀ : ℝ := vR * |b₀| * Real.exp R with hs₀
  set v : ℝ := 2 * s₀ with hv
  have hv0 : 0 ≤ v := by positivity
  set a : ℝ := 1 / (2 * (v + 1)) with ha
  have ha0 : 0 < a := by positivity
  have hav : v * a ≤ 1 / 2 := by
    rw [ha, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set c : ℝ := min (1 / 4) (a ^ 2 * δ ^ 2 / 4) with hc
  have hc0 : 0 < c := by positivity
  set C₀ : ℝ := 2 + (1 + 1 / (c * δ ^ 2)) * (2 * v + 2 / a) with hC₀
  have hC₀2 : 2 ≤ C₀ := le_add_of_nonneg_right (by positivity)
  refine ⟨2 * C₀, c, by positivity, hc0, ?_⟩
  intro V n _ _ _ _ 𝓡 𝓕 _ ι _ T G Φ Kg kg hΦ hHerm E Ω hΩ hgap hline S S' r hr A B hA hB
  have hinner (M : Matrix n n ℂ) :
      ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) M Ω⟫_ℂ‖ ≤ ‖M‖ := by
    simpa [hΩ] using norm_inner_toEuclideanCLM_le M Ω Ω
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · -- the trivial bound
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have h1 := (hinner (A * B)).trans (norm_mul_le A B)
    have h2 : ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ‖ * ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ ≤
        ‖A‖ * ‖B‖ := mul_le_mul (hinner A) (hinner B) (norm_nonneg _) (norm_nonneg _)
    have h3 : 2 * (‖A‖ * ‖B‖) ≤ 2 * C₀ * (S.card + 1) * (‖A‖ * ‖B‖) := by
      gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
    linarith
  have hn : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hΩ0 : Ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hΩ]; exact one_ne_zero)
  set A₀ := centeredObservable Ω A with hA₀
  have hA₀S : A₀ ∈ 𝓡 S :=
    centeredObservable_mem (S := Subalgebra.toSubmodule (𝓡 S).toSubalgebra) Ω
      (one_mem (𝓡 S)) hA
  have hdisj : Disjoint S S' := Finset.disjoint_left.mpr fun x hx hx' ↦ by
    have := hr x hx x hx'
    rw [SimpleGraph.edist_self] at this
    exact hr0.ne' (by exact_mod_cast nonpos_iff_eq_zero.mp this)
  have hbudget (x : V) : ∑ j with x ∈ T j,
      ((T j).card : ℝ) * ‖Φ.term j‖ * Real.exp (1 * (R : ℕ)) ≤ s₀ := by
    calc _ ≤ ∑ j with x ∈ T j, (vR : ℝ) * ‖Φ.term j‖ * Real.exp R := by
          rw [one_mul]
          gcongr with j
          exact_mod_cast hΦ.card_le j
      _ = vR * (∑ j with x ∈ T j, ‖Φ.term j‖) * Real.exp R := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
          rw [hs₀]
          gcongr
          exact (hΦ.sum_norm_le x).trans (le_abs_self _)
  have hLR (t : ℝ) : ‖heisenbergEvolution Φ.hamiltonian t A₀ * B -
      B * heisenbergEvolution Φ.hamiltonian t A₀‖ ≤
      2 * S.card * ‖A₀‖ * ‖B‖ * Real.exp (-(1 * (r : ℕ))) * (Real.exp (v * |t|) - 1) :=
    norm_heisenberg_commutator_le_graphDistance_of_disjoint G Φ hHerm (fun _ ↦ R)
      hΦ.edist_le 1 zero_le_one s₀ hbudget S hA₀S S' hB hdisj r hr t
  have hmain := norm_centered_ground_correlation_le_gaussian (q := r) (T := a * r)
    (by linarith) hδ (by positivity) (by positivity) hv0
    (LocalInteraction.isHermitian_hamiltonian hHerm) hgap hline A₀ B
    (inner_centeredObservable_eq_zero hΩ0 A) hLR
  have hh : (((r : ℝ) / δ ^ 2).toNNReal : ℝ) = r / δ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hk := kernel_inv_zero_le ((r : ℝ) / δ ^ 2).toNNReal
  rw [hh] at hk
  have herr := clustering_error_le hδ ha0 hv0 hav hc0 (min_le_left _ _) (min_le_right _ _)
    (Nat.cast_nonneg S.card) hn (GaussianFilter.kernel_nonneg _ _) hk
  dsimp only at hmain
  rw [hh, hA₀, inner_centeredObservable_mul, hΩ, ← hA₀] at hmain
  simp only [one_pow, Complex.ofReal_one, div_one, mul_one, one_mul] at hmain
  refine hmain.trans ?_
  have hA₀n : ‖A₀‖ ≤ 2 * ‖A‖ := norm_centeredObservable_le hΩ0 A
  calc _ = (2 * Real.exp (-r / 2) + GaussianFilter.kernel ((r : ℝ) / δ ^ 2).toNNReal⁻¹ 0 *
          (2 * S.card * Real.exp (-r) * v * Real.exp (v * (a * r)) +
            (2 / (a * r)) * Real.exp (-(a * r) ^ 2 / (2 * (r / δ ^ 2))))) * (‖A₀‖ * ‖B‖) := by ring
    _ ≤ (C₀ * (S.card + 1) * Real.exp (-(c * r))) * (2 * ‖A‖ * ‖B‖) := by gcongr
    _ = _ := by ring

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
  set η : ℝ := γ / 2 - w with hη
  have hη0 : 0 < η := by linarith
  set s₀ : ℝ := vR * |b₀| * Real.exp R with hs₀
  set v : ℝ := 2 * s₀ with hv
  have hv0 : 0 ≤ v := by positivity
  set a : ℝ := 1 / (2 * (v + 1)) with ha
  have ha0 : 0 < a := by positivity
  have hav : v * a ≤ 1 / 2 := by
    rw [ha, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set c : ℝ := min (1 / 4) (a ^ 2 * η ^ 2 / 4) with hc
  have hc0 : 0 < c := by positivity
  set C₀ : ℝ := 2 + (1 + 1 / (c * η ^ 2)) * (2 * v + 2 / a) with hC₀
  refine ⟨2 * C₀, c, by positivity, hc0, ?_⟩
  intro V n _ _ _ _ 𝓡 𝓕 _ ι _ T G Φ Kg kg hΦ hHerm P hP S S' r hr0 hr A B hA hB
  have hn : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hdisj : Disjoint S S' := Finset.disjoint_left.mpr fun x hx hx' ↦ by
    have := hr x hx x hx'
    rw [SimpleGraph.edist_self, nonpos_iff_eq_zero, Nat.cast_eq_zero] at this
    omega
  have hbudget (x : V) : ∑ j with x ∈ T j,
      ((T j).card : ℝ) * ‖Φ.term j‖ * Real.exp (1 * (R : ℕ)) ≤ s₀ := by
    calc _ ≤ ∑ j with x ∈ T j, (vR : ℝ) * ‖Φ.term j‖ * Real.exp R := by
          rw [one_mul]
          gcongr with j
          exact_mod_cast hΦ.card_le j
      _ = vR * (∑ j with x ∈ T j, ‖Φ.term j‖) * Real.exp R := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
          rw [hs₀]
          gcongr
          exact (hΦ.sum_norm_le x).trans (le_abs_self _)
  have hLR (t : ℝ) : ‖heisenbergEvolution Φ.hamiltonian t A * B -
      B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * S.card * ‖A‖ * ‖B‖ * Real.exp (-(1 * (r : ℕ))) * (Real.exp (v * |t|) - 1) :=
    norm_heisenberg_commutator_le_graphDistance_of_disjoint G Φ hHerm (fun _ ↦ R)
      hΦ.edist_le 1 zero_le_one s₀ hbudget S hA S' hB hdisj r hr t
  have hmain := hP.norm_connected_le (LocalInteraction.isHermitian_hamiltonian hHerm) (q := r)
    (T := a * r)
    (by linarith) hη0 le_rfl (by positivity) (by positivity) hv0 A B hLR
  have hh : (((r : ℝ) / η ^ 2).toNNReal : ℝ) = r / η ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hk := kernel_inv_zero_le ((r : ℝ) / η ^ 2).toNNReal
  rw [hh] at hk
  have hk0 := GaussianFilter.kernel_nonneg ((r : ℝ) / η ^ 2).toNNReal⁻¹ 0
  have herr := clustering_error_le hη0 ha0 hv0 hav hc0 (min_le_left _ _) (min_le_right _ _)
    (Nat.cast_nonneg S.card) hn hk0 hk
  rw [hh, one_mul] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  set E₁ := Real.exp (-(a * r) ^ 2 / (2 * (r / η ^ 2)))
  have h1 : 0 ≤ 2 * (S.card : ℝ) * Real.exp (-r) * v * Real.exp (v * (a * r)) := by positivity
  have h2 : 0 ≤ 2 * Real.exp (-(r : ℝ) / 2) := by positivity
  calc _ = (2 * Real.exp (-(r : ℝ) / 2) + GaussianFilter.kernel ((r : ℝ) / η ^ 2).toNNReal⁻¹ 0 *
          (2 * S.card * Real.exp (-r) * v * Real.exp (v * (a * r)) + 2 * ((2 / (a * r)) * E₁))) *
            (‖A‖ * ‖B‖) := by ring
    _ ≤ (2 * (2 * Real.exp (-(r : ℝ) / 2) +
          GaussianFilter.kernel ((r : ℝ) / η ^ 2).toNNReal⁻¹ 0 *
            (2 * S.card * Real.exp (-r) * v * Real.exp (v * (a * r)) + (2 / (a * r)) * E₁))) *
              (‖A‖ * ‖B‖) := by
        gcongr
        nlinarith [mul_nonneg hk0 h1]
    _ ≤ (2 * (C₀ * (S.card + 1) * Real.exp (-(c * r)))) * (‖A‖ * ‖B‖) := by gcongr
    _ = _ := by ring

end ManyBody
