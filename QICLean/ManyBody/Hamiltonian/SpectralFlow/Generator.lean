/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.MatrixFilter
public import QICLean.Analysis.FilterFunction.FlowKernelTransform
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs

/-!
# Averages of the Heisenberg evolution and the generator of the spectral flow

For an integrable real function `f`, a Hermitian matrix `H` and a matrix `K`, the average
`∫ f(t) e^{itH} K e^{-itH} dt` is linear in `K`, bounded by `(∫ |f|) ‖K‖`, Hermitian when `K` is,
and jointly continuous in `H` and `K`. A matrix commuting with `H` can be taken out of the average.
Between eigenvectors of `H` with eigenvalues `E` and `E'` the average multiplies the matrix element
of `K` by `∫ f(t) e^{it(E - E')} dt`.

The generator `D(H, K)` of the spectral flow and the spectral cutoff `F(H, K)` are the averages for
the kernels `W` and `w`. The multipliers are `(1 - χ(E - E')) i/(E - E')` and `χ(E - E')`, which
gives `H D(H, K) - D(H, K) H = i (K - F(H, K))`. Nothing here involves sites.

## Main definitions

* `ManyBody.heisenbergAverage` — the average against an arbitrary real function.

## Main results

* `ManyBody.isHermitian_spectralFlowGenerator`, `ManyBody.norm_spectralFlowGenerator_le`,
  `ManyBody.commute_spectralFlowGenerator`, `ManyBody.continuousOn_spectralFlowGenerator`, the
  linearity lemmas, and the same for `ManyBody.spectralCutoffAverage`.
* `ManyBody.spectralCutoffAverage_self` — `F(H, H) = H`.
* `ManyBody.dotProduct_spectralFlowGenerator_mulVec` — the matrix elements of `D(H, K)`.
* `ManyBody.mul_spectralFlowGenerator_sub` — the commutator of `H` with `D(H, K)`.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Proposition `prop:main` and
  eq. `eq:D_S`.
* Michalakis and Zwolak, arXiv:1109.1588, eq. `F:operator`.
-/

@[expose] public section

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator Topology

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The Heisenberg evolution as a function of the operator -/

/-- The evolution is continuous in time. -/
theorem continuous_heisenbergEvolution (H A : Matrix n n ℂ) :
    Continuous fun t : ℝ ↦ heisenbergEvolution H t A :=
  continuous_hermitianUnitaryPath_conj H A

/-- A matrix commuting with `H` commutes with the unitary path of `H`. -/
private theorem commute_hermitianUnitaryPath {H M : Matrix n n ℂ} (h : Commute M H) (t : ℝ) :
    Commute M (hermitianUnitaryPath H t) :=
  ((h.smul_right Complex.I).smul_right t).exp_right

/-- A matrix commuting with `H` can be taken out of the evolution on the left. -/
theorem heisenbergEvolution_mul_left {H M : Matrix n n ℂ} (h : Commute M H) (t : ℝ)
    (A : Matrix n n ℂ) : heisenbergEvolution H t (M * A) = M * heisenbergEvolution H t A := by
  simp only [heisenbergEvolution, ← mul_assoc, (commute_hermitianUnitaryPath h t).eq]

/-- A matrix commuting with `H` can be taken out of the evolution on the right. -/
theorem heisenbergEvolution_mul_right {H M : Matrix n n ℂ} (h : Commute M H) (t : ℝ)
    (A : Matrix n n ℂ) : heisenbergEvolution H t (A * M) = heisenbergEvolution H t A * M := by
  simp only [heisenbergEvolution, mul_assoc, (commute_hermitianUnitaryPath h (-t)).eq]

/-- The evolution of the adjoint is the adjoint of the evolution. -/
theorem heisenbergEvolution_conjTranspose {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ)
    (A : Matrix n n ℂ) : heisenbergEvolution H t Aᴴ = (heisenbergEvolution H t A)ᴴ := by
  simp only [heisenbergEvolution, conjTranspose_mul, hermitianUnitaryPath_conjTranspose hH, neg_neg,
    mul_assoc]

/-! ### Averages against an arbitrary function -/

/-- The average `∫ f(t) e^{itH} K e^{-itH} dt` of the Heisenberg evolution against a real
function. The generator of the spectral flow and the spectral cutoff are the cases `f = W` and
`f = w`. -/
noncomputable def heisenbergAverage (f : ℝ → ℝ) (H K : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t : ℝ, f t • heisenbergEvolution H t K

/-- The generator of the spectral flow is the average against `W`. -/
theorem spectralFlowGenerator_eq (p : ℕ) (δ : ℝ) (H K : Matrix n n ℂ) :
    spectralFlowGenerator p δ H K = heisenbergAverage (spectralFlowKernel p δ) H K := rfl

/-- The spectral cutoff is the average against `w`. -/
theorem spectralCutoffAverage_eq (p : ℕ) (δ : ℝ) (H K : Matrix n n ℂ) :
    spectralCutoffAverage p δ H K = heisenbergAverage (spectralKernel p δ) H K := rfl

section Average

variable {f : ℝ → ℝ} {H : Matrix n n ℂ}

/-- The integrand of the average is integrable. -/
theorem integrable_smul_heisenbergEvolution (hf : Integrable f) (hH : H.IsHermitian)
    (K : Matrix n n ℂ) : Integrable fun t ↦ f t • heisenbergEvolution H t K := by
  refine (hf.norm.mul_const ‖K‖).mono'
    (hf.aestronglyMeasurable.smul (continuous_heisenbergEvolution H K).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, norm_heisenbergEvolution hH]

/-- The average is bounded by the `L¹` norm of the function. -/
theorem norm_heisenbergAverage_le (hf : Integrable f) (hH : H.IsHermitian) (K : Matrix n n ℂ) :
    ‖heisenbergAverage f H K‖ ≤ (∫ t, |f t|) * ‖K‖ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.abs.mul_const _) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, norm_heisenbergEvolution hH, Real.norm_eq_abs]

/-- The average is additive in the operator. -/
theorem heisenbergAverage_add (hf : Integrable f) (hH : H.IsHermitian) (K L : Matrix n n ℂ) :
    heisenbergAverage f H (K + L) = heisenbergAverage f H K + heisenbergAverage f H L := by
  unfold heisenbergAverage
  rw [← integral_add (integrable_smul_heisenbergEvolution hf hH K)
    (integrable_smul_heisenbergEvolution hf hH L)]
  simp only [heisenbergEvolution, mul_add, add_mul, smul_add]

/-- The average is homogeneous in the operator. -/
theorem heisenbergAverage_smul (f : ℝ → ℝ) (H : Matrix n n ℂ) (c : ℂ) (K : Matrix n n ℂ) :
    heisenbergAverage f H (c • K) = c • heisenbergAverage f H K := by
  unfold heisenbergAverage
  rw [← integral_smul]
  simp only [heisenbergEvolution, mul_smul_comm, smul_mul_assoc, smul_comm c]

/-- The average as a linear map in the operator. -/
noncomputable def heisenbergAverageₗ (hf : Integrable f) (hH : H.IsHermitian) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := heisenbergAverage f H
  map_add' := heisenbergAverage_add hf hH
  map_smul' := heisenbergAverage_smul f H

@[simp] theorem heisenbergAverageₗ_apply (hf : Integrable f) (hH : H.IsHermitian)
    (K : Matrix n n ℂ) : heisenbergAverageₗ hf hH K = heisenbergAverage f H K := rfl

/-- A matrix commuting with `H` can be taken out of the average on the left. -/
theorem heisenbergAverage_mul_left (hf : Integrable f) (hH : H.IsHermitian) {M : Matrix n n ℂ}
    (h : Commute M H) (K : Matrix n n ℂ) :
    heisenbergAverage f H (M * K) = M * heisenbergAverage f H K := by
  unfold heisenbergAverage
  rw [← integral_const_mul_of_integrable (integrable_smul_heisenbergEvolution hf hH K)]
  simp only [heisenbergEvolution_mul_left h, mul_smul_comm]

/-- A matrix commuting with `H` can be taken out of the average on the right. -/
theorem heisenbergAverage_mul_right (hf : Integrable f) (hH : H.IsHermitian) {M : Matrix n n ℂ}
    (h : Commute M H) (K : Matrix n n ℂ) :
    heisenbergAverage f H (K * M) = heisenbergAverage f H K * M := by
  unfold heisenbergAverage
  rw [← integral_mul_const_of_integrable (integrable_smul_heisenbergEvolution hf hH K)]
  simp only [heisenbergEvolution_mul_right h, smul_mul_assoc]

/-- The average commutes with every matrix that commutes with `H` and `K`. -/
theorem commute_heisenbergAverage (hf : Integrable f) (hH : H.IsHermitian) {M K : Matrix n n ℂ}
    (h : Commute M H) (hK : Commute M K) : Commute M (heisenbergAverage f H K) := by
  rw [Commute, SemiconjBy, ← heisenbergAverage_mul_left hf hH h, hK.eq,
    heisenbergAverage_mul_right hf hH h]

/-- An operator commuting with `H` is multiplied by the integral of the function. -/
theorem heisenbergAverage_of_commute (f : ℝ → ℝ) {K : Matrix n n ℂ} (h : Commute K H) :
    heisenbergAverage f H K = (∫ t, f t) • K := by
  have hc (t : ℝ) : heisenbergEvolution H t K = K := by
    have h1 := heisenbergEvolution_mul_left h t 1
    rwa [mul_one, heisenbergEvolution, heisenbergEvolution, mul_one,
      hermitianUnitaryPath_mul_neg, mul_one] at h1
  simp only [heisenbergAverage, hc, integral_smul_const]

/-- The average of the adjoint is the adjoint of the average. -/
theorem heisenbergAverage_conjTranspose (f : ℝ → ℝ) (hH : H.IsHermitian) (K : Matrix n n ℂ) :
    heisenbergAverage f H Kᴴ = (heisenbergAverage f H K)ᴴ := by
  have h := (starL' ℝ : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ).integral_comp_comm (μ := volume)
    (fun t : ℝ ↦ f t • heisenbergEvolution H t K)
  simp only [starL'_apply, star_smul, star_trivial, star_eq_conjTranspose,
    ← heisenbergEvolution_conjTranspose hH] at h
  exact h

/-- The average of a Hermitian matrix is Hermitian. -/
theorem isHermitian_heisenbergAverage (f : ℝ → ℝ) (hH : H.IsHermitian) {K : Matrix n n ℂ}
    (hK : K.IsHermitian) : (heisenbergAverage f H K).IsHermitian := by
  rw [IsHermitian, ← heisenbergAverage_conjTranspose f hH, hK.eq]

/-- **Matrix elements of the average** between eigenvectors of `H`: the matrix element of `K` is
multiplied by `∫ f(t) e^{it(E - E')} dt`. -/
theorem dotProduct_heisenbergAverage_mulVec (hf : Integrable f) (hH : H.IsHermitian)
    (K : Matrix n n ℂ) {v w : n → ℂ} {E E' : ℝ} (hv : H *ᵥ v = (E : ℂ) • v)
    (hw : H *ᵥ w = (E' : ℂ) • w) :
    star v ⬝ᵥ (heisenbergAverage f H K *ᵥ w) =
      (∫ t, (f t : ℂ) * Complex.exp (t * ((E - E' : ℝ) : ℂ) * Complex.I)) *
        (star v ⬝ᵥ (K *ᵥ w)) := by
  let L : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ star v ⬝ᵥ (M *ᵥ w)
      map_add' := fun M N ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }
  have h := (LinearMap.toContinuousLinearMap L).integral_comp_comm
    (integrable_smul_heisenbergEvolution hf hH K)
  change _ = L (heisenbergAverage f H K) at h
  change L (heisenbergAverage f H K) = _
  rw [← h, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  change star v ⬝ᵥ ((f t • heisenbergEvolution H t K) *ᵥ w) = _
  rw [← Complex.coe_smul, smul_mulVec, dotProduct_smul, heisenbergEvolution,
    dotProduct_conj_mulVec hH K hv hw, smul_eq_mul, ← mul_assoc]
  push_cast
  rfl

/-- The average is continuous where `H` and `K` are, as long as `H` is Hermitian. -/
theorem continuousOn_heisenbergAverage {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    (hf : Integrable f) {S : Set α} {H K : α → Matrix n n ℂ} (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hHc : ContinuousOn H S) (hKc : ContinuousOn K S) :
    ContinuousOn (fun s ↦ heisenbergAverage f (H s) (K s)) S := by
  intro s hs
  have hbound : ∀ᶠ r in 𝓝[S] s, ‖K r‖ ≤ ‖K s‖ + 1 :=
    ((hKc s hs).norm.eventually_lt_const (lt_add_one _)).mono fun _ h ↦ h.le
  refine continuousWithinAt_of_dominated (bound := fun t ↦ |f t| * (‖K s‖ + 1)) ?_ ?_
    (hf.abs.mul_const _) (Filter.Eventually.of_forall fun t ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (integrable_smul_heisenbergEvolution hf (hH r hr) _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, hbound] with r hr hr'
    refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [norm_smul, norm_heisenbergEvolution (hH r hr), Real.norm_eq_abs]
    gcongr
  · have hpath (t : ℝ) : ContinuousWithinAt (fun r ↦ hermitianUnitaryPath (H r) t) S s := by
      exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).continuousAt.comp_continuousWithinAt
        (((hHc s hs).const_smul Complex.I).const_smul t)
    exact (((hpath t).mul (hKc s hs)).mul (hpath (-t))).const_smul (f t)

end Average

section Filters

variable {p : ℕ} {δ : ℝ} {H : Matrix n n ℂ}

/-! ### The generator of the spectral flow -/

/-- `‖D(H, K)‖ ≤ (∫ |W|) ‖K‖`. -/
theorem norm_spectralFlowGenerator_le (hp : 1 ≤ p) (hδ : 0 < δ) (hH : H.IsHermitian)
    (K : Matrix n n ℂ) :
    ‖spectralFlowGenerator p δ H K‖ ≤ (∫ t, |spectralFlowKernel p δ t|) * ‖K‖ :=
  norm_heisenbergAverage_le (integrable_spectralFlowKernel hp hδ) hH K

/-- The generator is Hermitian for Hermitian `H` and `K`. -/
theorem isHermitian_spectralFlowGenerator (p : ℕ) (δ : ℝ) (hH : H.IsHermitian)
    {K : Matrix n n ℂ} (hK : K.IsHermitian) : (spectralFlowGenerator p δ H K).IsHermitian :=
  isHermitian_heisenbergAverage _ hH hK

/-- The generator is additive in `K`. -/
theorem spectralFlowGenerator_add (hp : 1 ≤ p) (hδ : 0 < δ) (hH : H.IsHermitian)
    (K L : Matrix n n ℂ) : spectralFlowGenerator p δ H (K + L) =
      spectralFlowGenerator p δ H K + spectralFlowGenerator p δ H L :=
  heisenbergAverage_add (integrable_spectralFlowKernel hp hδ) hH K L

/-- The generator is homogeneous in `K`. -/
theorem spectralFlowGenerator_smul (p : ℕ) (δ : ℝ) (H : Matrix n n ℂ) (c : ℂ) (K : Matrix n n ℂ) :
    spectralFlowGenerator p δ H (c • K) = c • spectralFlowGenerator p δ H K :=
  heisenbergAverage_smul _ H c K

/-- The generator is additive over finite sums in `K`. -/
theorem spectralFlowGenerator_sum (hp : 1 ≤ p) (hδ : 0 < δ) (hH : H.IsHermitian) {ι : Type*}
    (s : Finset ι) (K : ι → Matrix n n ℂ) : spectralFlowGenerator p δ H (∑ i ∈ s, K i) =
      ∑ i ∈ s, spectralFlowGenerator p δ H (K i) :=
  map_sum (heisenbergAverageₗ (integrable_spectralFlowKernel hp hδ) hH) K s

/-- The generator commutes with every matrix that commutes with `H` and `K`. -/
theorem commute_spectralFlowGenerator (hp : 1 ≤ p) (hδ : 0 < δ) (hH : H.IsHermitian)
    {M K : Matrix n n ℂ} (h : Commute M H) (hK : Commute M K) :
    Commute M (spectralFlowGenerator p δ H K) :=
  commute_heisenbergAverage (integrable_spectralFlowKernel hp hδ) hH h hK

/-- The generator is continuous where `H` and `K` are. -/
theorem continuousOn_spectralFlowGenerator {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] (hp : 1 ≤ p) (hδ : 0 < δ) {S : Set α} {H K : α → Matrix n n ℂ}
    (hH : ∀ s ∈ S, (H s).IsHermitian) (hHc : ContinuousOn H S) (hKc : ContinuousOn K S) :
    ContinuousOn (fun s ↦ spectralFlowGenerator p δ (H s) (K s)) S :=
  continuousOn_heisenbergAverage (integrable_spectralFlowKernel hp hδ) hH hHc hKc

/-- **Matrix elements of the generator** between eigenvectors of `H`: the matrix element of `K` is
multiplied by `(1 - χ(E - E')) i/(E - E')`, and by `0` at equal energies. -/
theorem dotProduct_spectralFlowGenerator_mulVec (hp : 1 ≤ p) (hδ : 0 < δ) (hH : H.IsHermitian)
    (K : Matrix n n ℂ) {v w : n → ℂ} {E E' : ℝ} (hv : H *ᵥ v = (E : ℂ) • v)
    (hw : H *ᵥ w = (E' : ℂ) • w) :
    star v ⬝ᵥ (spectralFlowGenerator p δ H K *ᵥ w) =
      (1 - spectralCutoff p δ (E - E')) * (Complex.I / ((E - E' : ℝ) : ℂ)) *
        (star v ⬝ᵥ (K *ᵥ w)) := by
  rw [spectralFlowGenerator_eq,
    dotProduct_heisenbergAverage_mulVec (integrable_spectralFlowKernel hp hδ) hH K hv hw,
    integral_spectralFlowKernel_mul_exp' hp hδ]

/-! ### The spectral cutoff -/

/-- `‖F(H, K)‖ ≤ (∫ |w|) ‖K‖`. -/
theorem norm_spectralCutoffAverage_le (hp : 1 ≤ p) (hδ : 0 < δ) (hH : H.IsHermitian)
    (K : Matrix n n ℂ) :
    ‖spectralCutoffAverage p δ H K‖ ≤ (∫ t, |spectralKernel p δ t|) * ‖K‖ :=
  norm_heisenbergAverage_le (integrable_spectralKernel hp hδ) hH K

/-- The cutoff is Hermitian for Hermitian `H` and `K`. -/
theorem isHermitian_spectralCutoffAverage (p : ℕ) (δ : ℝ) (hH : H.IsHermitian)
    {K : Matrix n n ℂ} (hK : K.IsHermitian) : (spectralCutoffAverage p δ H K).IsHermitian :=
  isHermitian_heisenbergAverage _ hH hK

/-- The cutoff is additive in `K`. -/
theorem spectralCutoffAverage_add (hp : 1 ≤ p) (hδ : 0 < δ) (hH : H.IsHermitian)
    (K L : Matrix n n ℂ) : spectralCutoffAverage p δ H (K + L) =
      spectralCutoffAverage p δ H K + spectralCutoffAverage p δ H L :=
  heisenbergAverage_add (integrable_spectralKernel hp hδ) hH K L

/-- The cutoff is homogeneous in `K`. -/
theorem spectralCutoffAverage_smul (p : ℕ) (δ : ℝ) (H : Matrix n n ℂ) (c : ℂ) (K : Matrix n n ℂ) :
    spectralCutoffAverage p δ H (c • K) = c • spectralCutoffAverage p δ H K :=
  heisenbergAverage_smul _ H c K

/-- The cutoff is additive over finite sums in `K`. -/
theorem spectralCutoffAverage_sum (hp : 1 ≤ p) (hδ : 0 < δ) (hH : H.IsHermitian) {ι : Type*}
    (s : Finset ι) (K : ι → Matrix n n ℂ) : spectralCutoffAverage p δ H (∑ i ∈ s, K i) =
      ∑ i ∈ s, spectralCutoffAverage p δ H (K i) :=
  map_sum (heisenbergAverageₗ (integrable_spectralKernel hp hδ) hH) K s

/-- The cutoff fixes every operator commuting with `H`, because `∫ w = 1`. -/
theorem spectralCutoffAverage_of_commute (hp : 1 ≤ p) (hδ : 0 < δ) {K : Matrix n n ℂ}
    (h : Commute K H) : spectralCutoffAverage p δ H K = K := by
  rw [spectralCutoffAverage_eq, heisenbergAverage_of_commute _ h, integral_spectralKernel hp hδ,
    one_smul]

/-- The cutoff of the Hamiltonian is the Hamiltonian, `F(H, H) = H`. -/
theorem spectralCutoffAverage_self (hp : 1 ≤ p) (hδ : 0 < δ) (H : Matrix n n ℂ) :
    spectralCutoffAverage p δ H H = H :=
  spectralCutoffAverage_of_commute hp hδ (Commute.refl H)

/-- The cutoff commutes with every matrix that commutes with `H` and `K`. -/
theorem commute_spectralCutoffAverage_of_commute (hp : 1 ≤ p) (hδ : 0 < δ) (hH : H.IsHermitian)
    {M K : Matrix n n ℂ} (h : Commute M H) (hK : Commute M K) :
    Commute M (spectralCutoffAverage p δ H K) :=
  commute_heisenbergAverage (integrable_spectralKernel hp hδ) hH h hK

/-- The cutoff is continuous where `H` and `K` are. -/
theorem continuousOn_spectralCutoffAverage {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] (hp : 1 ≤ p) (hδ : 0 < δ) {S : Set α} {H K : α → Matrix n n ℂ}
    (hH : ∀ s ∈ S, (H s).IsHermitian) (hHc : ContinuousOn H S) (hKc : ContinuousOn K S) :
    ContinuousOn (fun s ↦ spectralCutoffAverage p δ (H s) (K s)) S :=
  continuousOn_heisenbergAverage (integrable_spectralKernel hp hδ) hH hHc hKc

/-- **Matrix elements of the cutoff** between eigenvectors of `H`: the matrix element of `K` is
multiplied by `χ(E - E')`. -/
theorem dotProduct_spectralCutoffAverage_mulVec (hp : 1 ≤ p) (hδ : 0 < δ) (hH : H.IsHermitian)
    (K : Matrix n n ℂ) {v w : n → ℂ} {E E' : ℝ} (hv : H *ᵥ v = (E : ℂ) • v)
    (hw : H *ᵥ w = (E' : ℂ) • w) :
    star v ⬝ᵥ (spectralCutoffAverage p δ H K *ᵥ w) =
      (spectralCutoff p δ (E - E') : ℂ) * (star v ⬝ᵥ (K *ᵥ w)) := by
  rw [spectralCutoffAverage_eq,
    dotProduct_heisenbergAverage_mulVec (integrable_spectralKernel hp hδ) hH K hv hw,
    integral_spectralKernel_mul_exp hp hδ]

/-! ### The commutator with the Hamiltonian -/

omit [DecidableEq n] in
/-- Moving a Hermitian matrix onto an eigenvector in the left entry of an inner product. -/
private theorem star_dotProduct_mulVec_of_eigenvector (hH : H.IsHermitian) {v : n → ℂ} {E : ℝ}
    (hv : H *ᵥ v = (E : ℂ) • v) (w : n → ℂ) :
    star v ⬝ᵥ (H *ᵥ w) = (E : ℂ) * (star v ⬝ᵥ w) := by
  have h : star v ᵥ* H = (E : ℂ) • star v := by
    rw [← hH.eq, ← star_mulVec, hv, star_smul, Complex.star_def, Complex.conj_ofReal]
  rw [dotProduct_mulVec, h, smul_dotProduct, smul_eq_mul]

/-- **The commutator of `H` with the generator**, `[H, D(H, K)] = i (K - F(H, K))`. In an
eigenbasis of `H` both sides have the matrix elements `i (1 - χ(E - E')) K_{EE'}`. -/
theorem mul_spectralFlowGenerator_sub (hp : 1 ≤ p) (hδ : 0 < δ) (hH : H.IsHermitian)
    (K : Matrix n n ℂ) :
    H * spectralFlowGenerator p δ H K - spectralFlowGenerator p δ H K * H =
      Complex.I • (K - spectralCutoffAverage p δ H K) := by
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.property
  have hinj (A B : Matrix n n ℂ) (h : star U * A * U = star U * B * U) : A = B := by
    have h1 := congrArg (fun M ↦ U * M * star U) h
    have h2 (M : Matrix n n ℂ) : U * (star U * M * U) * star U = M := by
      rw [show U * (star U * M * U) * star U = (U * star U) * M * (U * star U) by
        simp only [mul_assoc], hUU, one_mul, mul_one]
    simpa only [h2] using h1
  refine hinj _ _ (Matrix.ext fun k l ↦ ?_)
  have hk := mulVec_eigenvectorBasis_complex hH k
  have hl := mulVec_eigenvectorBasis_complex hH l
  have hvec (M : Matrix n n ℂ) : star ⇑(hH.eigenvectorBasis k) ⬝ᵥ (H *ᵥ M *ᵥ
      ⇑(hH.eigenvectorBasis l)) = (hH.eigenvalues k : ℂ) *
        (star ⇑(hH.eigenvectorBasis k) ⬝ᵥ (M *ᵥ ⇑(hH.eigenvectorBasis l))) :=
    star_dotProduct_mulVec_of_eigenvector hH hk _
  rw [star_mul_mul_apply, star_mul_mul_apply]
  change star ⇑(hH.eigenvectorBasis k) ⬝ᵥ (_ *ᵥ ⇑(hH.eigenvectorBasis l)) =
    star ⇑(hH.eigenvectorBasis k) ⬝ᵥ (_ *ᵥ ⇑(hH.eigenvectorBasis l))
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hl, mulVec_smul, dotProduct_sub, hvec,
    dotProduct_smul, smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub,
    dotProduct_spectralFlowGenerator_mulVec hp hδ hH K hk hl,
    dotProduct_spectralCutoffAverage_mulVec hp hδ hH K hk hl, smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne (hH.eigenvalues k) (hH.eigenvalues l) with h | h
  · simp [h, spectralCutoff_zero p hδ]
  · have hne : ((hH.eigenvalues k - hH.eigenvalues l : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.2 h
    push_cast at hne ⊢
    field_simp

/-- The generator of a commutator with `H`, `D(H, [H, Y]) = i (Y - F(H, Y))`. The generator thus
inverts the commutator with `H` on the operators whose cutoff vanishes. -/
theorem spectralFlowGenerator_commutator (hp : 1 ≤ p) (hδ : 0 < δ) (hH : H.IsHermitian)
    (Y : Matrix n n ℂ) :
    spectralFlowGenerator p δ H (H * Y - Y * H) =
      Complex.I • (Y - spectralCutoffAverage p δ H Y) := by
  have hW := integrable_spectralFlowKernel hp hδ
  rw [← mul_spectralFlowGenerator_sub hp hδ hH Y, spectralFlowGenerator_eq,
    ← heisenbergAverageₗ_apply hW hH, map_sub, heisenbergAverageₗ_apply, heisenbergAverageₗ_apply,
    heisenbergAverage_mul_left hW hH (Commute.refl H),
    heisenbergAverage_mul_right hW hH (Commute.refl H)]
  rfl

end Filters

end ManyBody
