/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Norm.FrequencySelection
public import QICLean.ManyBody.Hamiltonian.NegativeFrequency
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Connected correlations in a low-energy spectral patch

Let `P` be the projection onto the eigenvectors of a Hermitian matrix `H` with energies in an
interval of width `w`, below a gap `γ > w`. For matrices `A` and `B` the part `P A (1 - P) B P` of
their product which passes through the high energies is, up to a Gaussian error, the compression of
a commutator `[F, B]`, where `F` is a time average of the Heisenberg evolution of `A`. The
frequencies are shifted by `(γ + w) / 2`, halfway between the largest internal transition and the
smallest excitation. The Gaussian tails are controlled in operator norm, independently of the
rank of the patch.

## Main definitions

* `ManyBody.IsLowEnergyPatch` — the projection onto the lowest energies, of width `w` below a gap.

## Main results

* `ManyBody.IsLowEnergyPatch.norm_connected_le_of_separation` — the bound on the excursion
  `P A (1 - P) B P` from a Lieb–Robinson bound.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Assumption `ass: gap`, Proposition
  `prop:clustering` and its proof in the appendix `A:Clustering`.
* Hastings and Koma, arXiv:math-ph/0507008, Section 3, Lemma 3.1.
-/

@[expose] public section

open Matrix GaussianFilter
open scoped Matrix.Norms.L2Operator NNReal Topology

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A low-energy spectral patch.** The projection `P` is the spectral projection of `H` onto the
energies in an interval of length `w`, and all other energies exceed those by at least `γ`. For the
`p` lowest eigenvalues `E₁ ≤ … ≤ E_p` this is `E_p - E₁ ≤ w` and `E_{p+1} - E_p ≥ γ`. Bachmann,
Bols, De Roeck and Fraas, arXiv:2001.06458, Assumption `ass: gap`, where `w` is called `Δ`; the
condition `γ > 2 Δ` is a separate hypothesis. -/
structure IsLowEnergyPatch (H P : Matrix n n ℂ) (w γ : ℝ) : Prop where
  /-- `P` is an orthogonal projection. -/
  isStarProjection : IsStarProjection P
  /-- `P` commutes with `H`. -/
  commute : Commute H P
  /-- The energies in the patch differ by at most `w`. -/
  width_le : ∀ (a b : ℝ) (v u : n → ℂ), v ≠ 0 → u ≠ 0 → H *ᵥ v = (a : ℂ) • v → P *ᵥ v = v →
    H *ᵥ u = (b : ℂ) • u → P *ᵥ u = u → a - b ≤ w
  /-- The other energies lie above those of the patch by at least `γ`. -/
  gap_le : ∀ (a b : ℝ) (v u : n → ℂ), v ≠ 0 → u ≠ 0 → H *ᵥ v = (a : ℂ) • v → P *ᵥ v = v →
    H *ᵥ u = (b : ℂ) • u → P *ᵥ u = 0 → a + γ ≤ b

omit [DecidableEq n] in
/-- A low-energy patch is a spectral patch separated by its gap. -/
theorem IsLowEnergyPatch.isSpectralPatch {H P : Matrix n n ℂ} {w γ : ℝ}
    (hP : IsLowEnergyPatch H P w γ) : IsSpectralPatch H P γ where
  isStarProjection := hP.isStarProjection
  commute := hP.commute
  separated a b v u hv hu hHv hPv hHu hPu := by
    rw [abs_sub_comm]
    exact (le_sub_iff_add_le'.mpr (hP.gap_le a b v u hv hu hHv hPv hHu hPu)).trans (le_abs_self _)

/-- A Hermitian matrix and a commuting projection have a common orthonormal eigenbasis. -/
private theorem exists_common_eigenbasis {H P : Matrix n n ℂ} (hH : H.IsHermitian)
    (hP : IsStarProjection P) (hc : Commute H P) :
    ∃ (W : Matrix n n ℂ) (a b : n → ℝ), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      P = W * diagonal (fun j ↦ (b j : ℂ)) * Wᴴ ∧ (∀ k, b k = 0 ∨ b k = 1) ∧
      (∀ k, W.col k ≠ 0) ∧ (∀ k, H *ᵥ W.col k = (a k : ℂ) • W.col k) ∧
      ∀ k, P *ᵥ W.col k = (b k : ℂ) • W.col k := by
  have hPh : P.IsHermitian := hP.isSelfAdjoint
  have hPP : P * P = P := hP.isIdempotentElem.eq
  obtain ⟨W, a, b, hW, hW', hHd, hPd⟩ : ∃ (W : Matrix n n ℂ) (a b : n → ℝ), Wᴴ * W = 1 ∧
      W * Wᴴ = 1 ∧ H = W * diagonal (fun j ↦ (a j : ℂ)) * Wᴴ ∧
        P = W * diagonal (fun j ↦ (b j : ℂ)) * Wᴴ := by
    obtain ⟨W, c, hW, hW', h⟩ := exists_unitary_diagonal_of_pairwise_commute
      (fun i : Bool ↦ if i then H else P) (by rintro (_ | _) <;> simpa)
      (by
        rintro (_ | _) (_ | _)
        exacts [Commute.refl _, hc.symm, hc, Commute.refl _])
    exact ⟨W, c true, c false, hW, hW', h true, h false⟩
  have hcol {M : Matrix n n ℂ} {c : n → ℝ} (hM : M = W * diagonal (fun j ↦ (c j : ℂ)) * Wᴴ)
      (k : n) : M *ᵥ W.col k = (c k : ℂ) • W.col k := by
    have h1 : M * W = W * diagonal (fun j ↦ (c j : ℂ)) := by rw [hM, mul_assoc, hW, mul_one]
    ext i
    have h2 := congrFun (congrFun h1 i) k
    rw [mul_diagonal, mul_comm] at h2
    exact h2
  have hne (k : n) : W.col k ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun hW k) k
    rw [Matrix.mul_apply, one_apply_eq] at h1
    refine zero_ne_one (α := ℂ) (Eq.trans (Finset.sum_eq_zero fun i _ ↦ ?_).symm h1)
    rw [show W i k = 0 from congrFun h0 i, mul_zero]
  set D : Matrix n n ℂ := diagonal (fun j ↦ (b j : ℂ)) with hD
  have hDD : D * D = D := by
    have h1 : Wᴴ * P * W = D := by
      rw [hPd, mul_assoc, mul_assoc, hW, mul_one, ← mul_assoc, hW, one_mul]
    calc D * D = Wᴴ * P * (W * Wᴴ) * P * W := by rw [← h1]; simp only [mul_assoc]
      _ = D := by rw [hW', mul_one, mul_assoc Wᴴ, hPP, h1]
  have hb (k : n) : b k = 0 ∨ b k = 1 := by
    have h1 := congrFun (congrFun hDD k) k
    rw [hD, diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h1
    have h2 : b k * b k = b k := by exact_mod_cast h1
    rcases eq_or_ne (b k) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (mul_left_cancel₀ h (h2.trans (mul_one _).symm))
  exact ⟨W, a, b, hW, hW', hPd, hb, hne, hcol hHd, hcol hPd⟩

omit [DecidableEq n] in
/-- A nonempty spectral band has nonnegative width and trace at least one. -/
theorem IsLowEnergyPatch.nonempty_bounds {H P : Matrix n n ℂ} {w γ : ℝ}
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian) (hne : P ≠ 0) :
    0 ≤ w ∧ 1 ≤ P.trace.re := by
  classical
  obtain ⟨W, a, b, hW, _, hPd, hb, hv, hHv, hPv⟩ :=
    exists_common_eigenbasis hH hP.isStarProjection hP.commute
  obtain ⟨i, hi⟩ : ∃ i, b i = 1 := by
    by_contra! hzero
    have h0 (i) := (hb i).resolve_right (hzero i)
    exact hne (by simp [hPd, h0])
  have hPi : P *ᵥ W.col i = W.col i := by rw [hPv, hi]; simp
  constructor
  · simpa using hP.width_le _ _ _ _ (hv i) (hv i) (hHv i) hPi (hHv i) hPi
  · have htr : P.trace.re = ∑ k, b k := by
      rw [hPd, trace_mul_comm, ← mul_assoc, hW, one_mul, trace_diagonal]
      simp
    rw [htr, ← hi]
    refine Finset.single_le_sum (f := b) (fun j _ ↦ ?_) (Finset.mem_univ i)
    rcases hb j with h | h <;> simp [h]

/-- Simultaneously diagonalize a Hermitian matrix and its low-energy projection.
The separation inequalities hold directly on the resulting diagonal entries. -/
theorem IsLowEnergyPatch.exists_diagonalization {H P : Matrix n n ℂ} {w γ : ℝ}
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian) :
    ∃ (W : Matrix n n ℂ) (a b : n → ℝ), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      P = W * diagonal (fun j ↦ (b j : ℂ)) * Wᴴ ∧ (∀ k, b k = 0 ∨ b k = 1) ∧
      (∀ k, H *ᵥ W.col k = (a k : ℂ) • W.col k) ∧
      (∀ i j, b i = 1 → b j = 0 → a i + γ ≤ a j) ∧
      (∀ i j, b i = 1 → b j = 1 → a i - a j ≤ w) := by
  obtain ⟨W, a, b, hW, hW', hPd, hb, hne, hHv, hPv⟩ :=
    exists_common_eigenbasis hH hP.isStarProjection hP.commute
  have hPi (i) (hi : b i = 1) : P *ᵥ W.col i = W.col i := by rw [hPv, hi]; simp
  have gap (i j) (hi : b i = 1) (hj : b j = 0) : a i + γ ≤ a j :=
    hP.gap_le _ _ _ _ (hne i) (hne j) (hHv i) (hPi i hi) (hHv j) (by rw [hPv, hj]; simp)
  have width (i j) (hi : b i = 1) (hj : b j = 1) : a i - a j ≤ w :=
    hP.width_le _ _ _ _ (hne i) (hne j) (hHv i) (hPi i hi) (hHv j) (hPi j hj)
  exact ⟨W, a, b, hW, hW', hPd, hb, hHv, gap, width⟩

/-- The spectral step of patch clustering. Any uniform commutator bound for the
shifted filter gives a rank-independent estimate of the excursion out of the band. -/
theorem IsLowEnergyPatch.norm_bandCorrelation_le_of_filter {H P : Matrix n n ℂ} {w γ : ℝ}
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian) {q η K : ℝ}
    (hq : 0 < q) (hη : 0 < η) {μ : ℝ} {c : ℂ} (hγ : μ + η ≤ γ)
    (hμ : (c = 0 ∧ η + w ≤ μ) ∨ (c = 1 / 2 ∧ w = 0 ∧ μ = 0)) (A B : Matrix n n ℂ)
    (hfilter : ∀ ε : ℝ, 0 < ε →
      let F := shiftedFrequencyOperator (q / η ^ 2).toNNReal ε μ H A
      ‖F * B - B * F‖ ≤ K) :
    ‖bandCorrelation c P A B‖ ≤ 3 / 2 * Real.exp (-q / 2) * (‖A‖ * ‖B‖) + K := by
  obtain ⟨W, a, b, hW, hW', hPd, hb, hHv, gap, width⟩ := hP.exists_diagonalization hH
  let D := diagonal (fun i ↦ (b i : ℂ))
  let A' := Wᴴ * A * W
  let B' := Wᴴ * B * W
  let F := Matrix.of fun i j ↦
    (gaussianNegativeFrequencyCutoff q η (a i + μ - a j) : ℂ) * A' i j
  let G := fun ε ↦ shiftedFrequencyOperator (q / η ^ 2).toNNReal ε μ H A
  have hnorm := l2_opNorm_isometricCompression_le _ hW
  have hlim : Filter.Tendsto (fun ε ↦ Wᴴ * G ε * W) (𝓝[>] 0) (𝓝 F) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    refine ((tendsto_normalized_gaussianCauchyTransform_cutoff hq hη (a i + μ - a j)).mul_const
      (A' i j)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    symm
    rw [← star_eq_conjTranspose]
    refine (SpectralFilter.star_mul_mul_apply W (G ε) i j).trans ?_
    refine (dotProduct_shiftedFrequencyOperator_mulVec (q / η ^ 2).toNNReal hH A hε μ
      (hHv i) (hHv j)).trans ?_
    exact congrArg _ (SpectralFilter.star_mul_mul_apply W A i j).symm
  have hFB : ‖F * B' - B' * F‖ ≤ K := by
    refine le_of_tendsto ((hlim.mul_const B').sub (hlim.const_mul B')).norm ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hmul (M N : Matrix n n ℂ) : Wᴴ * M * W * (Wᴴ * N * W) = Wᴴ * (M * N) * W := by
      calc _ = Wᴴ * M * (W * Wᴴ) * N * W := by simp only [mul_assoc]
        _ = _ := by rw [hW', mul_one]; simp only [mul_assoc]
    have h := (hnorm (G ε * B - B * G ε)).trans (hfilter ε hε)
    rwa [mul_sub, sub_mul, ← hmul, ← hmul] at h
  have hin : (c = 0 ∧ ∀ i j, b j = 1 → η ≤ a i + μ - a j) ∨
      (c = 1 / 2 ∧ ∀ i j, b j = 1 → (b i = 1 → a i + μ = a j) ∧
        (b i = 0 → η ≤ a i + μ - a j)) := by
    rcases hμ with ⟨hc, hs⟩ | ⟨hc, hw, hs⟩
    · refine Or.inl ⟨hc, fun i j hj ↦ ?_⟩
      rcases hb i with hi | hi
      · linarith [gap j i hj hi, width j j hj hj]
      · linarith [width j i hj hi]
    · refine Or.inr ⟨hc, fun i j hj ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
      · linarith [width j i hj hi, width i j hi hj]
      · linarith [gap j i hj hi]
  have hout (i j) (hi : b i = 1) (hj : b j = 0) : η ≤ a j - (a i + μ) := by
    linarith [gap i j hi hj]
  have h1 : W * (1 - D) * Wᴴ = 1 - P := by rw [mul_sub, sub_mul, mul_one, hW', ← hPd]
  let E := bandCorrelation c D A' B'
  have hPE : bandCorrelation c P A B = W * E * Wᴴ := by
    have hd : W * D * Wᴴ = P := hPd.symm
    unfold bandCorrelation
    rw [← h1, ← hd]
    simp only [E, bandCorrelation, A', B', Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
  rw [hPE]
  calc
    _ ≤ ‖E‖ := by
      have hc := l2_opNorm_isometricCompression_le Wᴴ (by rwa [conjTranspose_conjTranspose]) E
      rwa [conjTranspose_conjTranspose] at hc
    _ ≤ 3 / 2 * Real.exp (-q / 2) * (‖A'‖ * ‖B'‖) + ‖F * B' - B' * F‖ :=
      norm_frequency_selection_le hq hη (fun i ↦ a i + μ) a b hb hin hout A' B' F (fun _ _ ↦ rfl)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul (hnorm A) (hnorm B) (norm_nonneg _) (norm_nonneg _)) (by positivity)) hFB

/-- Midpoint selection removes the contribution inside the band. -/
theorem IsLowEnergyPatch.norm_connected_le_of_filter {H P : Matrix n n ℂ} {w γ : ℝ}
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian) {q η K : ℝ}
    (hq : 0 < q) (hη : 0 < η) (hηγ : η ≤ (γ - w) / 2) (A B : Matrix n n ℂ)
    (hfilter : ∀ ε : ℝ, 0 < ε →
      let F := shiftedFrequencyOperator (q / η ^ 2).toNNReal ε ((γ + w) / 2) H A
      ‖F * B - B * F‖ ≤ K) :
    ‖P * A * (1 - P) * B * P‖ ≤ 3 / 2 * Real.exp (-q / 2) * (‖A‖ * ‖B‖) + K := by
  rw [← bandCorrelation_zero]
  exact hP.norm_bandCorrelation_le_of_filter hH hq hη (μ := (γ + w) / 2)
    (by linarith) (.inl ⟨rfl, by linarith⟩) A B hfilter

/-- **Dimension-free low-band clustering.** The filter can resolve the whole region
`w < γ`. In particular, bands of width approaching half the gap retain a positive
separation parameter. -/
theorem IsLowEnergyPatch.norm_connected_le_of_separation {H P : Matrix n n ℂ} {w γ : ℝ}
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian) {q η T C v : ℝ} (hq : 0 < q) (hη : 0 < η)
    (hηγ : η ≤ (γ - w) / 2) (hT : 0 < T) (hC : 0 ≤ C) (hv : 0 ≤ v) (A B : Matrix n n ℂ)
    (hLR : ∀ t : ℝ, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      C * (Real.exp (v * |t|) - 1)) :
    ‖P * A * (1 - P) * B * P‖ ≤ 3 / 2 * Real.exp (-q / 2) * (‖A‖ * ‖B‖) +
      kernel (q / η ^ 2).toNNReal⁻¹ 0 * (C * v * Real.exp (v * T) +
        (2 * ‖A‖ * ‖B‖ / T) * Real.exp (-T ^ 2 / (2 * ((q / η ^ 2).toNNReal : ℝ)))) := by
  exact hP.norm_connected_le_of_filter hH hq hη hηγ A B fun _ hε ↦
    norm_commutator_shiftedFrequencyOperator_le _ hH A B _ hε hT hC hv hLR

/-- **Correlations through the high energies.** Let `P` be a low-energy patch of `H` of width `w`
below a gap `γ`, and `0 < η ≤ γ / 2 - w`. If `‖[A(t), B]‖ ≤ C (e^{v |t|} - 1)` for the Heisenberg
evolution, then for all `q, T > 0`, with `h = q / η²`, the norm `‖P A (1 - P) B P‖` is at most
`(tr P)² (2 e^{-q/2} ‖A‖ ‖B‖ + c_h (C v e^{v T} + (4 ‖A‖ ‖B‖ / T) e^{-T²/(2h)}))`, where `c_h` is
the density at the origin of the Gaussian of variance `1 / h`. Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, proof of Proposition `prop:clustering`, with the Gaussian filter of Hastings and
Koma in place of the filter `g`. -/
theorem IsLowEnergyPatch.norm_connected_le {H P : Matrix n n ℂ} {w γ : ℝ}
    (hP : IsLowEnergyPatch H P w γ) (hH : H.IsHermitian) {q η T C v : ℝ} (hq : 0 < q) (hη : 0 < η)
    (hηγ : η ≤ γ / 2 - w) (hT : 0 < T) (hC : 0 ≤ C) (hv : 0 ≤ v) (A B : Matrix n n ℂ)
    (hLR : ∀ t : ℝ, ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      C * (Real.exp (v * |t|) - 1)) :
    ‖P * A * (1 - P) * B * P‖ ≤ P.trace.re ^ 2 * (2 * Real.exp (-q / 2) * (‖A‖ * ‖B‖) +
      kernel (q / η ^ 2).toNNReal⁻¹ 0 * (C * v * Real.exp (v * T) +
        (4 * ‖A‖ * ‖B‖ / T) * Real.exp (-T ^ 2 / (2 * ((q / η ^ 2).toNNReal : ℝ))))) := by
  have hk := kernel_nonneg (q / η ^ 2).toNNReal⁻¹ 0
  by_cases hne : P = 0
  · rw [hne, zero_mul, zero_mul, zero_mul, zero_mul, norm_zero]
    positivity
  obtain ⟨hw, htr⟩ := hP.nonempty_bounds hH hne
  refine (hP.norm_connected_le_of_separation hH hq hη (by linarith) hT hC hv A B hLR).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ htr))
  gcongr <;> norm_num

end ManyBody
