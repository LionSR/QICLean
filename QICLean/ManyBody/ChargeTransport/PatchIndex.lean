/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.PatchClustering
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.Algebra.Hermitian.OrthogonalProjection
import QICLean.Analysis.Exponential.CommutingTransportTrace
import QICLean.Analysis.Exponential.ProjectionCompression
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.ManyBody.ChargeTransport.Fluctuations
import QICLean.ManyBody.ChargeTransport.Index
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Hamiltonian.ExponentialClustering
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Projection
import QICLean.Analysis.Isometry.FramePerturbation

/-!
# The rational index of charge transport

Let `P` be the projection of rank `p` onto the low-energy states of a charge-conserving Hamiltonian,
below a spectral gap. An almost local unitary operator `U` which almost commutes with `P` transports
charge through each of the two distant boundaries of a region, `Uᴴ Q U - Q ≈ T₁ + T₂`. The trace
`tr(P T₁)` is close to an integer. The charge transported in the average state `P / p` is therefore
close to a multiple of `1 / p`.

## Main results

* `ManyBody.exists_int_norm_trace_transportedCharge_sub_le` — the index theorem for one system and
  an arbitrary projection.
* `ManyBody.exists_int_norm_trace_transportedCharge_sub_le_of_isLowEnergyPatch` — the index theorem
  for a low-energy patch, with an explicit error.
* `ManyBody.exists_hasRapidDecay_trace_transportedCharge` — the asymptotic form.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Theorem `thm:Index`.
-/

@[expose] public section

open Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator Nat

namespace ManyBody

section OneSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {q : V → Matrix (Config X) (Config X) ℂ} {Γ S₁ S₂ : Finset V}

omit [Fintype V] [DecidableEq V] in
/-- **The index theorem for a projection, for one finite system**, in any net of local algebras
`𝓡` and for charges of finite range. Let `q_Z` be local charges with integer eigenvalues,
`Q = ∑_{Z ⊆ Γ} q_Z` the charge of a region `Γ`, `S₁ ⊆ S₁'` and `S₂ ⊆ S₂'` regions with `S₁'` and
`S₂'` disjoint, such that every charge `q_Z`, `Z ⊆ Γ`, which meets `S_j` lies inside `S_j'`, `U` a
unitary operator and `P` an orthogonal projection of trace `p`. Assume

* `Uᴴ K₁ U` and `Uᴴ K₂ U` are within `ε_U` of operators in the algebras of `S₁` and `S₂`;
* `‖Uᴴ Q U - Q - T₁ - T₂‖ ≤ ε_T` with `T₁` and `T₂` Hermitian and in the algebras of `S₁` and
  `S₂`, chosen so that `‖e^{2πi (Q + T₁)} - 1‖ ≤ ε_c`;
* `‖[U, P]‖ ≤ ν`, and `‖[Q - K₁ - K₂, P]‖ ≤ κ` with `K₁` and `K₂` Hermitian and in the algebras of
  `S₁` and `S₂`;
* `‖P A (1 - P) B P‖ ≤ ζ ‖A‖ ‖B‖` for `A` in the algebra of `S₁'` and `B` in that of `S₂'`.

Then `tr(P T₁)` is within `400 p! p (1 + M) (ε_T + ε_c + ε_U + ν + κ + √ζ)` of an integer, for any
bound `M` on the norms of `T₁` and `K₁`. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, proof
of Theorem `thm:Index`, with the charges of Section `sec:charge`; for on-site charges
`S_j' = S_j`. -/
theorem exists_int_norm_trace_transportedCharge_sub_le_of_isLocalNet
    {n : Type*} [Fintype n] [DecidableEq n] {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
    (hR : IsLocalNet 𝓡) {q : Finset V → Matrix n n ℂ} (hq : IsLocalCharge 𝓡 q)
    {S₁' S₂' : Finset V} (hS : Disjoint S₁' S₂') (hS₁ : S₁ ⊆ S₁') (hS₂ : S₂ ⊆ S₂')
    (h₁ : ∀ Z ⊆ Γ, q Z ≠ 0 → ¬Disjoint Z S₁ → Z ⊆ S₁')
    (h₂ : ∀ Z ⊆ Γ, q Z ≠ 0 → ¬Disjoint Z S₂ → Z ⊆ S₂')
    {P : Matrix n n ℂ} (hP : IsStarProjection P) {p : ℕ}
    (hp : P.trace = p) {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) {T₁ T₂ K₁ K₂ R₁ R₂ : Matrix n n ℂ}
    (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian)
    (hT₁S : T₁ ∈ 𝓡 S₁) (hT₂S : T₂ ∈ 𝓡 S₂) (hK₁S : K₁ ∈ 𝓡 S₁) (hK₂S : K₂ ∈ 𝓡 S₂)
    (hR₁S : R₁ ∈ 𝓡 S₁) (hR₂S : R₂ ∈ 𝓡 S₂)
    {M εT εc εU ν κ ζ : ℝ} (hMT : ‖T₁‖ ≤ M) (hMK : ‖K₁‖ ≤ M)
    (hU₁ : ‖Uᴴ * K₁ * U - R₁‖ ≤ εU) (hU₂ : ‖Uᴴ * K₂ * U - R₂‖ ≤ εU)
    (hT : ‖Uᴴ * totalCharge q Γ * U - totalCharge q Γ - T₁ - T₂‖ ≤ εT)
    (hc : ‖hermitianUnitaryPath (totalCharge q Γ + T₁) (2 * Real.pi) - 1‖ ≤ εc)
    (hinv : ‖U * P - P * U‖ ≤ ν)
    (hK : ‖(totalCharge q Γ - K₁ - K₂) * P - P * (totalCharge q Γ - K₁ - K₂)‖ ≤ κ)
    (hζ : 0 ≤ ζ) (hclus : ∀ A ∈ 𝓡 S₁', ∀ B ∈ 𝓡 S₂',
      ‖P * A * (1 - P) * B * P‖ ≤ ζ * (‖A‖ * ‖B‖)) :
    ∃ m : ℤ, ‖(P * T₁).trace - m‖ ≤
      400 * (p ! * p) * (1 + M) * (εT + εc + εU + ν + κ + √ζ) := by
  obtain ⟨k, W, hW, hWP⟩ := hP.exists_matrix_range_isometry
  have hk : k = p := by
    have h := congrArg trace hWP
    rw [trace_mul_comm, hW, trace_one, Fintype.card_fin, hp] at h
    exact_mod_cast h
  subst hk
  obtain ⟨𝓐, 𝓑, Q₁, Qm, Q₂, h𝓐, h𝓐', h𝓑, h𝓑', hcomm, hQ, hQ₁, hQ₂, hm₁, hm₂, hQ₁H, hQmH, hQ₂H,
    hQ₁i, hQmi, hQ₂i⟩ := hq.exists_split hR hS hS₁ hS₂ h₁ h₂
  have hherm (R : Matrix n n ℂ) : ((2⁻¹ : ℂ) • (R + Rᴴ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    simp
  have hhalf {S : Finset V} {R : Matrix n n ℂ} (hR' : R ∈ 𝓡 S) : (2⁻¹ : ℂ) • (R + Rᴴ) ∈ 𝓡 S :=
    SMulMemClass.smul_mem _ (add_mem hR' (star_mem hR'))
  have hclus' : ∀ A ∈ 𝓐, ∀ B ∈ 𝓑,
      ‖Wᴴ * (A * B) * W - Wᴴ * A * W * (Wᴴ * B * W)‖ ≤ ζ * (‖A‖ * ‖B‖) := fun A hA B hB ↦ by
    have h1 : Wᴴ * P = Wᴴ := by rw [← hWP, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    have h2 : P * W = W := by rw [← hWP, Matrix.mul_assoc, hW, Matrix.mul_one]
    have h3 : Wᴴ * (A * B) * W - Wᴴ * A * W * (Wᴴ * B * W) =
        Wᴴ * (P * A * (1 - P) * B * P) * W := by
      calc _ = Wᴴ * A * (1 - W * Wᴴ) * B * W := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = Wᴴ * P * A * (1 - P) * B * (P * W) := by rw [h1, h2, hWP]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h3]
    exact (l2_opNorm_isometricCompression_le _ hW _).trans (hclus A (h𝓐' hA) B (h𝓑' hB))
  rw [hQ] at hT hc hK
  rw [← hWP] at hinv hK
  have hmain := exists_int_norm_trace_transport_sub_le hcomm hQ₁ hQ₂ hm₁ hm₂ hQ₁H hQmH hQ₂H hQ₁i
    hQmi hQ₂i hU (h𝓐 hT₁S) (h𝓑 hT₂S) (h𝓐 hK₁S) (h𝓑 hK₂S) (h𝓐 (hhalf hR₁S)) (h𝓑 (hhalf hR₂S))
    hT₁ hT₂ hK₁ hK₂ (hherm R₁) (hherm R₂) hW hMT hMK hT hc
    (norm_sub_half_add_conjTranspose_le (isHermitian_conjTranspose_mul_mul U hK₁) hU₁)
    (norm_sub_half_add_conjTranspose_le (isHermitian_conjTranspose_mul_mul U hK₂) hU₂)
    hinv hK hζ hclus'
  rw [Fintype.card_fin] at hmain
  have htr : (Wᴴ * T₁ * W).trace = (P * T₁).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hWP]
  rwa [htr] at hmain

/-- **The index theorem for a projection, for one finite system.** Let `q` be on-site charges with
integer eigenvalues, `Q` the charge of a region `Γ`, `S₁` and `S₂` disjoint regions, `U` a unitary
operator and `P` an orthogonal projection of trace `p`. Assume

* `Uᴴ K₁ U` and `Uᴴ K₂ U` are within `ε_U` of operators supported on `S₁` and on `S₂`;
* `‖Uᴴ Q U - Q - T₁ - T₂‖ ≤ ε_T` with `T₁` and `T₂` Hermitian and supported on `S₁` and `S₂`,
  chosen so that `‖e^{2πi (Q + T₁)} - 1‖ ≤ ε_c`;
* `‖[U, P]‖ ≤ ν`, and `‖[Q - K₁ - K₂, P]‖ ≤ κ` with `K₁` and `K₂` Hermitian and supported on `S₁`
  and `S₂`;
* `‖P A (1 - P) B P‖ ≤ ζ ‖A‖ ‖B‖` for `A` supported on `S₁` and `B` supported on `S₂`.

Then `tr(P T₁)` is within `400 p! p (1 + M) (ε_T + ε_c + ε_U + ν + κ + √ζ)` of an integer, for any
bound `M` on the norms of `T₁` and `K₁`. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, proof
of Theorem `thm:Index`. -/
theorem exists_int_norm_trace_transportedCharge_sub_le (hq : IsOnSiteCharge q)
    (hS : Disjoint S₁ S₂) {P : Matrix (Config X) (Config X) ℂ} (hP : IsStarProjection P) {p : ℕ}
    (hp : P.trace = p) {U : Matrix (Config X) (Config X) ℂ}
    (hU : U ∈ unitaryGroup (Config X) ℂ) {T₁ T₂ K₁ K₂ R₁ R₂ : Matrix (Config X) (Config X) ℂ}
    (hT₁ : T₁.IsHermitian) (hT₂ : T₂.IsHermitian) (hK₁ : K₁.IsHermitian) (hK₂ : K₂.IsHermitian)
    (hT₁S : T₁ ∈ supportedOperators X S₁) (hT₂S : T₂ ∈ supportedOperators X S₂)
    (hK₁S : K₁ ∈ supportedOperators X S₁) (hK₂S : K₂ ∈ supportedOperators X S₂)
    (hR₁S : R₁ ∈ supportedOperators X S₁) (hR₂S : R₂ ∈ supportedOperators X S₂)
    {M εT εc εU ν κ ζ : ℝ} (hMT : ‖T₁‖ ≤ M) (hMK : ‖K₁‖ ≤ M)
    (hU₁ : ‖Uᴴ * K₁ * U - R₁‖ ≤ εU) (hU₂ : ‖Uᴴ * K₂ * U - R₂‖ ≤ εU)
    (hT : ‖Uᴴ * regionCharge q Γ * U - regionCharge q Γ - T₁ - T₂‖ ≤ εT)
    (hc : ‖hermitianUnitaryPath (regionCharge q Γ + T₁) (2 * Real.pi) - 1‖ ≤ εc)
    (hinv : ‖U * P - P * U‖ ≤ ν)
    (hK : ‖(regionCharge q Γ - K₁ - K₂) * P - P * (regionCharge q Γ - K₁ - K₂)‖ ≤ κ)
    (hζ : 0 ≤ ζ) (hclus : ∀ A ∈ supportedOperators X S₁, ∀ B ∈ supportedOperators X S₂,
      ‖P * A * (1 - P) * B * P‖ ≤ ζ * (‖A‖ * ‖B‖)) :
    ∃ m : ℤ, ‖(P * T₁).trace - m‖ ≤
      400 * (p ! * p) * (1 + M) * (εT + εc + εU + ν + κ + √ζ) := by
  rw [← totalCharge_onSiteCharge] at hT hc hK
  exact exists_int_norm_trace_transportedCharge_sub_le_of_isLocalNet
    (isLocalNet_supportedOperators X) hq.isLocalCharge hS subset_rfl subset_rfl
    (fun Z _ ↦ subset_of_onSiteCharge_ne_zero q)
    (fun Z _ ↦ subset_of_onSiteCharge_ne_zero q) hP hp hU hT₁ hT₂
    hK₁ hK₂ hT₁S hT₂S hK₁S hK₂S hR₁S hR₂S hMT hMK hU₁ hU₂ hT hc hinv hK hζ hclus

end OneSystem

/-- The part of a Hermitian operator `Q` which is resolved by its commutator with `H` carries all of
the commutator of `Q` with a spectral patch, so an approximation `K₁ + K₂` of this part does so up
to an error. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, eq. `QbarP`. -/
theorem norm_commutator_sub_le_of_isSpectralPatch {n : Type*} [Fintype n] [DecidableEq n]
    {δ : ℝ} (hδ : 0 < δ) {H P Q K₁ K₂ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hP : IsSpectralPatch H P δ) {ε : ℝ}
    (h : ‖spectralFlowGenerator 1 δ H (-Complex.I • (H * Q - Q * H)) - (K₁ + K₂)‖ ≤ ε) :
    ‖(Q - K₁ - K₂) * P - P * (Q - K₁ - K₂)‖ ≤ 2 * ε := by
  have h1 : Q - spectralFlowGenerator 1 δ H (-Complex.I • (H * Q - Q * H)) =
      filterIntegral 1 δ H Q := by
    rw [spectralFlowGenerator_smul, spectralFlowGenerator_commutator le_rfl hδ hH, smul_smul,
      neg_mul, Complex.I_mul_I, neg_neg, one_smul, sub_sub_cancel]
  have h2 := (commute_filterIntegral le_rfl hδ hH hP Q).eq
  set D := spectralFlowGenerator 1 δ H (-Complex.I • (H * Q - Q * H))
  have h3 : (Q - K₁ - K₂) * P - P * (Q - K₁ - K₂) =
      (D - (K₁ + K₂)) * P - P * (D - (K₁ + K₂)) := by
    have h4 : Q - K₁ - K₂ = filterIntegral 1 δ H Q + (D - (K₁ + K₂)) := by rw [← h1]; abel
    rw [h4, add_mul, mul_add, h2]
    abel
  have hP1 := hP.isStarProjection.norm_le
  rw [h3]
  have h5 := (norm_mul_le (D - (K₁ + K₂)) P).trans (mul_le_of_le_one_right (norm_nonneg _) hP1)
  have h6 := (norm_mul_le P (D - (K₁ + K₂))).trans (mul_le_of_le_one_left (norm_nonneg _) hP1)
  linarith [norm_sub_le ((D - (K₁ + K₂)) * P) (P * (D - (K₁ + K₂)))]

universe uV uX uk

/-- **The rational index for a low-energy patch, for charges of finite range.** For a gap `γ`, a
width `w` with `γ > 2 w`, the constants of a uniformly local interaction, a range `R_q` and a bound
`m` on the norms of the charges `q_Z` there are `C, c > 0` with the following property. Let `P` be a
low-energy patch of width `w` below the gap `γ` and of rank `p ≥ 1`, of the Hamiltonian of such an
interaction with Hermitian terms, each conserving the total charge, and let the charges have range
`R_q`. Let `Q` be the charge of a region `Γ`, and let every term be outside `Γ`, in `B₁`, in `B₂`,
or have its `R_q`-neighbourhood inside `Γ`. Let `S₁` and `S₂` contain the `l`-neighbourhoods of
`B₁` and `B₂`, and let their `R_q`-neighbourhoods be at distance at least `r ≥ 1` from each
other. Let `U` be a unitary operator such that

* conjugation by `U` maps the operators supported on the `l`-neighbourhood of `B_j` to operators
  supported on `S_j`, up to a relative error `ε_U`;
* `‖Uᴴ Q U - Q - T₁ - T₂‖ ≤ ε_T` with `T₁`, `T₂` Hermitian and supported on `S₁`, `S₂`, chosen such
  that `‖e^{2πi (Q + T₁)} - 1‖ ≤ ε_c`, and `‖T₁‖ ≤ M`;
* `‖[U, P]‖ ≤ ν`.

Then `tr(P T₁)` is within
`C p! p² (1 + M) (1 + |V|)² (ε_T + ε_c + ε_U + ν + e^{-c √l} + e^{-c r})` of an integer. Bachmann,
Bols, De Roeck and Fraas, arXiv:2001.06458, Theorem `thm:Index`, for one system, with the charges
of Section `sec:charge`. -/
theorem exists_int_norm_trace_transportedCharge_sub_le_of_isLowEnergyPatch_of_hasChargeRange
    {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ) (R vR : ℕ) (b₀ Kg m : ℝ) (kg Rq : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : Interaction X T}
      {q : Finset V → Matrix (Config X) (Config X) ℂ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators X) q → HasChargeRange G q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      ∀ {P : Matrix (Config X) (Config X) ℂ} {p : ℕ}, IsLowEnergyPatch Φ.hamiltonian P w γ →
      P.trace = p → 1 ≤ p →
      ∀ {Γ B₁ B₂ S₁ S₂ : Finset V} {l r : ℕ},
      (∀ i, graphNeighborhood G (T i) Rq ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) →
      graphNeighborhood G B₁ l ⊆ S₁ → graphNeighborhood G B₂ l ⊆ S₂ → 1 ≤ r →
      (∀ x ∈ graphNeighborhood G S₁ Rq, ∀ y ∈ graphNeighborhood G S₂ Rq,
        (r : ℕ∞) ≤ G.edist x y) →
      ∀ {U T₁ T₂ : Matrix (Config X) (Config X) ℂ} {M εT εc εU ν : ℝ},
      U ∈ unitaryGroup (Config X) ℂ → T₁.IsHermitian → T₂.IsHermitian →
      T₁ ∈ supportedOperators X S₁ → T₂ ∈ supportedOperators X S₂ → ‖T₁‖ ≤ M → 0 ≤ εU →
      (∀ A ∈ supportedOperators X (graphNeighborhood G B₁ l),
        ∃ A' ∈ supportedOperators X S₁, ‖Uᴴ * A * U - A'‖ ≤ εU * ‖A‖) →
      (∀ A ∈ supportedOperators X (graphNeighborhood G B₂ l),
        ∃ A' ∈ supportedOperators X S₂, ‖Uᴴ * A * U - A'‖ ≤ εU * ‖A‖) →
      ‖Uᴴ * totalCharge q Γ * U - totalCharge q Γ - T₁ - T₂‖ ≤ εT →
      ‖hermitianUnitaryPath (totalCharge q Γ + T₁) (2 * Real.pi) - 1‖ ≤ εc →
      ‖U * P - P * U‖ ≤ ν →
      ∃ k : ℤ, ‖(P * T₁).trace - k‖ ≤
        C * (p ! * p ^ 2) * (1 + M) * (1 + Fintype.card V) ^ 2 *
          (εT + εc + εU + ν + Real.exp (-(c * √l)) + Real.exp (-(c * r))) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hfl⟩ :=
    exists_norm_spectralFlowGenerator_sub_localFluctuation_le_of_hasChargeRange.{uV, uX, uk} hγ0 R
      vR b₀ Kg m kg Rq
  obtain ⟨C₂, c₂, hC₂, hc₂, hcl⟩ := exists_norm_patch_correlation_le.{uV, uX, uk} hγ R vR b₀
  refine ⟨400 * (1 + C₁) * (1 + 2 * C₁ + C₂), min c₁ (c₂ / 2), by positivity, by positivity, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ q hΦ hHerm hq hqR hm hcons P p hP hp hp1 Γ B₁ B₂ S₁ S₂ l r hgeo hS₁
    hS₂ hr hdist U T₁ T₂ M εT εc εU ν hU hT₁ hT₂ hT₁S hT₂S hM hεU hU₁ hU₂ hT hc hν
  classical
  obtain ⟨hKn, hK⟩ := hfl hΦ hHerm hq hqR hm hcons Γ l
  set I₁ : Finset ι := {i | T i ⊆ B₁}
  set I₂ : Finset ι := {i | T i ⊆ B₂ ∧ ¬ T i ⊆ B₁}
  have hI : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_filter]
    exact fun i _ h h' ↦ h'.2 h
  have hdiff := hK hI fun i hi₁ hi₂ ↦ by
    simp only [I₁, I₂, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hi₁ hi₂
    rcases hgeo i with h | h | h | h
    exacts [Or.inl h, Or.inr h, absurd h hi₁, absurd (hi₂ h) hi₁]
  have hK₁S := localFluctuation_mem (G := G) (Φ := Φ) (Q := totalCharge q) (Γ := Γ) (δ := γ)
    (l := l) (I := I₁) (B := B₁) fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hK₂S := localFluctuation_mem (G := G) (Φ := Φ) (Q := totalCharge q) (Γ := Γ) (δ := γ)
    (l := l) (I := I₂) (B := B₂) fun i hi ↦ (Finset.mem_filter.mp hi).2.1
  obtain ⟨R₁, hR₁, hR₁n⟩ := hU₁ _ hK₁S
  obtain ⟨R₂, hR₂, hR₂n⟩ := hU₂ _ hK₂S
  have hS : Disjoint (graphNeighborhood G S₁ Rq) (graphNeighborhood G S₂ Rq) :=
    Finset.disjoint_left.mpr fun x hx hx' ↦ by
    have h := hdist x hx x hx'
    rw [SimpleGraph.edist_self, nonpos_iff_eq_zero, Nat.cast_eq_zero] at h
    omega
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  -- the commutator of `Q - K₁ - K₂` with the patch
  have hcomm := norm_commutator_sub_le_of_isSpectralPatch hγ0 (Φ.isHermitian_hamiltonian hHerm)
    hP.isSpectralPatch hdiff
  have hpr : P.trace.re = p := by rw [hp, Complex.natCast_re]
  have hKh (I : Finset ι) := isHermitian_localFluctuation (G := G) (δ := γ) (l := l) (I := I) hHerm
    (hq.isHermitian_totalCharge Γ)
  obtain ⟨k, hk⟩ := exists_int_norm_trace_transportedCharge_sub_le_of_isLocalNet
    (isLocalNet_supportedOperators X) hq hS subset_graphNeighborhood subset_graphNeighborhood
    (fun _ _ hZ hZS ↦ hqR.subset_graphNeighborhood hZ hZS)
    (fun _ _ hZ hZS ↦ hqR.subset_graphNeighborhood hZ hZS) hP.isStarProjection hp hU
    hT₁ hT₂ (hKh I₁) (hKh I₂) hT₁S hT₂S (supportedOperators_mono hS₁ hK₁S)
    (supportedOperators_mono hS₂ hK₂S) hR₁ hR₂
    (M := M + C₁ * Fintype.card V) (hM.trans (le_add_of_nonneg_right (by positivity)))
    ((hKn I₁).trans (le_add_of_nonneg_left hM0))
    (hR₁n.trans (mul_le_mul_of_nonneg_left (hKn I₁) hεU))
    (hR₂n.trans (mul_le_mul_of_nonneg_left (hKn I₂) hεU)) hT hc hν hcomm
    (ζ := (p : ℝ) ^ 2 * (C₂ * ((graphNeighborhood G S₁ Rq).card + 1) * Real.exp (-(c₂ * r))))
    (by positivity)
    (fun A hA B hB ↦ (hcl hΦ hHerm hP hr hdist hA hB).trans_eq (by rw [hpr]; ring))
  refine ⟨k, hk.trans ?_⟩
  set N : ℝ := 1 + Fintype.card V with hN
  have hN1 : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  have hVN : (Fintype.card V : ℝ) ≤ N := by linarith
  have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hSV : ((graphNeighborhood G S₁ Rq).card : ℝ) + 1 ≤ N := by
    have : ((graphNeighborhood G S₁ Rq).card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Finset.card_le_univ _
    linarith
  have hεT : 0 ≤ εT := (norm_nonneg _).trans hT
  have hεc : 0 ≤ εc := (norm_nonneg _).trans hc
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hν
  set c := min c₁ (c₂ / 2)
  have hsqrt :
      √((p : ℝ) ^ 2 * (C₂ * ((graphNeighborhood G S₁ Rq).card + 1) * Real.exp (-(c₂ * r)))) ≤
        p * ((1 + C₂) * N * Real.exp (-(c * r))) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : Real.exp (-(c₂ * r)) ≤ Real.exp (-(c * r)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right (min_le_right c₁ (c₂ / 2)) (Nat.cast_nonneg (α := ℝ) r)
      push_cast
      linarith
    have h2 : C₂ * ((graphNeighborhood G S₁ Rq).card + 1) ≤ ((1 + C₂) * N) ^ 2 := by
      have h3 : 1 ≤ (1 + C₂) * N := one_le_mul_of_one_le_of_one_le (by linarith) hN1
      calc C₂ * ((graphNeighborhood G S₁ Rq).card + 1) ≤ (1 + C₂) * N := by gcongr; linarith
        _ ≤ _ := le_self_pow₀ h3 two_ne_zero
    rw [mul_pow, mul_pow]
    gcongr
  have hexp : Real.exp (-(c₁ * √l)) ≤ Real.exp (-(c * √l)) := by
    gcongr
    exact min_le_left _ _
  set K : ℝ := p * ((1 + 2 * C₁ + C₂) * N) with hKdef
  have hK0 : 1 ≤ (1 + 2 * C₁ + C₂) * N := one_le_mul_of_one_le_of_one_le (by linarith) hN1
  have hK1 : (1 + 2 * C₁ + C₂) * N ≤ K := le_mul_of_one_le_left (by linarith) hp1'
  have hsum : εT + εc + εU * (C₁ * Fintype.card V) + ν +
      2 * (C₁ * Fintype.card V * Real.exp (-(c₁ * √l))) +
      √((p : ℝ) ^ 2 * (C₂ * ((graphNeighborhood G S₁ Rq).card + 1) * Real.exp (-(c₂ * r)))) ≤ K *
        (εT + εc + εU + ν + Real.exp (-(c * √l)) + Real.exp (-(c * r))) := by
    have h1 : 1 ≤ K := hK0.trans hK1
    have h2 : 2 * (C₁ * Fintype.card V) ≤ K := by
      refine le_trans ?_ hK1
      calc 2 * (C₁ * Fintype.card V) = 2 * C₁ * Fintype.card V := by ring
        _ ≤ _ := by gcongr; linarith
    have h2' : C₁ * Fintype.card V ≤ K := by
      have : 0 ≤ C₁ * (Fintype.card V : ℝ) := by positivity
      linarith
    have h3 : p * ((1 + C₂) * N) ≤ K := by rw [hKdef]; gcongr; linarith
    calc _ ≤ K * εT + K * εc + εU * K + K * ν + K * Real.exp (-(c * √l)) +
          K * Real.exp (-(c * r)) := by
          have h4 : 2 * (C₁ * Fintype.card V * Real.exp (-(c₁ * √l))) ≤
              K * Real.exp (-(c * √l)) := by
            rw [← mul_assoc]
            gcongr
          have h5 := hsqrt.trans_eq (mul_assoc _ _ _).symm
          have h6 := h5.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(c * r))).le)
          have h7 := le_mul_of_one_le_left hεT h1
          have h8 := le_mul_of_one_le_left hεc h1
          have h9 := le_mul_of_one_le_left hν0 h1
          have h10 := mul_le_mul_of_nonneg_left h2' hεU
          linarith
      _ = _ := by ring
  have hpre : 1 + (M + C₁ * Fintype.card V) ≤ (1 + C₁) * (1 + M) * N := by
    have h1 : 1 + M ≤ (1 + M) * N := le_mul_of_one_le_right (by linarith) hN1
    have h2 : C₁ * Fintype.card V ≤ C₁ * ((1 + M) * N) := by
      gcongr
      exact hVN.trans (le_mul_of_one_le_left (by linarith) (by linarith))
    linarith
  calc _ ≤ 400 * (p ! * p) * ((1 + C₁) * (1 + M) * N) * (K *
        (εT + εc + εU + ν + Real.exp (-(c * √l)) + Real.exp (-(c * r)))) := by gcongr
    _ = _ := by rw [hKdef]; ring

/-- **The rational index for a low-energy patch.** For a gap `γ`, a width `w` with `γ > 2 w`, the
constants of a uniformly local interaction and a bound `m` on the on-site charges there are
`C, c > 0` with the following property. Let `P` be a low-energy patch of width `w` below the gap `γ`
and of rank `p ≥ 1`, of the Hamiltonian of such an interaction with Hermitian terms, each conserving
the total charge. Let `Q` be the charge of a region `Γ`, and let every term be supported inside `Γ`,
outside `Γ`, in `B₁` or in `B₂`. Let `S₁` and `S₂` contain the `l`-neighbourhoods of `B₁` and `B₂`
and be at distance at least `r ≥ 1` from each other. Let `U` be a unitary operator such that

* conjugation by `U` maps the operators supported on the `l`-neighbourhood of `B_j` to operators
  supported on `S_j`, up to a relative error `ε_U`;
* `‖Uᴴ Q U - Q - T₁ - T₂‖ ≤ ε_T` with `T₁`, `T₂` Hermitian and supported on `S₁`, `S₂`, chosen such
  that `‖e^{2πi (Q + T₁)} - 1‖ ≤ ε_c`, and `‖T₁‖ ≤ M`;
* `‖[U, P]‖ ≤ ν`.

Then `tr(P T₁)` is within
`C p! p² (1 + M) (1 + |V|)² (ε_T + ε_c + ε_U + ν + e^{-c √l} + e^{-c r})` of an integer. Bachmann,
Bols, De Roeck and Fraas, arXiv:2001.06458, Theorem `thm:Index`, for one system. The case
`R_q = 0` of
`ManyBody.exists_int_norm_trace_transportedCharge_sub_le_of_isLowEnergyPatch_of_hasChargeRange`. -/
theorem exists_int_norm_trace_transportedCharge_sub_le_of_isLowEnergyPatch {w γ : ℝ} (hγ0 : 0 < γ)
    (hγ : 2 * w < γ) (R vR : ℕ) (b₀ Kg m : ℝ) (kg : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : Interaction X T}
      {q : V → Matrix (Config X) (Config X) ℂ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      ∀ {P : Matrix (Config X) (Config X) ℂ} {p : ℕ}, IsLowEnergyPatch Φ.hamiltonian P w γ →
      P.trace = p → 1 ≤ p →
      ∀ {Γ B₁ B₂ S₁ S₂ : Finset V} {l r : ℕ},
      (∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) →
      graphNeighborhood G B₁ l ⊆ S₁ → graphNeighborhood G B₂ l ⊆ S₂ → 1 ≤ r →
      (∀ x ∈ S₁, ∀ y ∈ S₂, (r : ℕ∞) ≤ G.edist x y) →
      ∀ {U T₁ T₂ : Matrix (Config X) (Config X) ℂ} {M εT εc εU ν : ℝ},
      U ∈ unitaryGroup (Config X) ℂ → T₁.IsHermitian → T₂.IsHermitian →
      T₁ ∈ supportedOperators X S₁ → T₂ ∈ supportedOperators X S₂ → ‖T₁‖ ≤ M → 0 ≤ εU →
      (∀ A ∈ supportedOperators X (graphNeighborhood G B₁ l),
        ∃ A' ∈ supportedOperators X S₁, ‖Uᴴ * A * U - A'‖ ≤ εU * ‖A‖) →
      (∀ A ∈ supportedOperators X (graphNeighborhood G B₂ l),
        ∃ A' ∈ supportedOperators X S₂, ‖Uᴴ * A * U - A'‖ ≤ εU * ‖A‖) →
      ‖Uᴴ * regionCharge q Γ * U - regionCharge q Γ - T₁ - T₂‖ ≤ εT →
      ‖hermitianUnitaryPath (regionCharge q Γ + T₁) (2 * Real.pi) - 1‖ ≤ εc →
      ‖U * P - P * U‖ ≤ ν →
      ∃ k : ℤ, ‖(P * T₁).trace - k‖ ≤
        C * (p ! * p ^ 2) * (1 + M) * (1 + Fintype.card V) ^ 2 *
          (εT + εc + εU + ν + Real.exp (-(c * √l)) + Real.exp (-(c * r))) := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    exists_int_norm_trace_transportedCharge_sub_le_of_isLowEnergyPatch_of_hasChargeRange.{uV, uX,
      uk} hγ0 hγ R vR b₀ Kg |m| kg 0
  refine ⟨C, c, hC, hc, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ q hΦ hHerm hq hm hcons P p hP hp hp1 Γ B₁ B₂ S₁ S₂ l r hgeo hS₁
    hS₂ hr hdist U T₁ T₂ M εT εc εU ν hU hT₁ hT₂ hT₁S hT₂S hM hεU hU₁ hU₂ hT hc hν
  have hQ : totalCharge (onSiteCharge q) = regionCharge q := funext (totalCharge_onSiteCharge q)
  exact h hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge G q) (norm_onSiteCharge_le hm)
    (by rwa [hQ]) hP hp hp1 (fun i ↦ by simpa using hgeo i) hS₁ hS₂ hr (by simpa using hdist) hU
    hT₁ hT₂ hT₁S hT₂S hM hεU hU₁ hU₂ (by rwa [hQ]) (by rwa [hQ]) hν

/-- **The rational index, for charges of finite range.** Fix a gap `γ`, a width `w` with
`γ > 2 w`, a rank `p ≥ 1`, the constants of a uniformly local interaction, a range `R_q` and a bound
`m` on the norms of the charges `q_Z`, a function `f` of rapid decay, a constant `C` and an exponent
`D`. There is a function `g` of rapid decay with the following
property, for every finite graph and every spin system on its vertex set `Λ`. Let `H` be the
Hamiltonian of such an interaction, with Hermitian terms that conserve the total charge, and let
the charges `q_Z` have range `R_q`. Let its `p`
lowest eigenvalues lie in an interval of length `w` and be separated from the others by at least
`γ`, and let `P` be the projection onto their eigenvectors. Let `Q` be the charge of a region `Γ`
whose boundary consists of two parts at a large distance: every term of `H` is outside `Γ`, in
`B₋`, in `B₊`, or has its `R_q`-neighbourhood inside `Γ`, the distance between `B₋` and `B₊` is at
least `ℓ`, and `|Λ| ≤ C (1 + ℓ)^D`. Let `U` be a unitary operator such that

* `U` is almost local: for `A` supported on `S` and every radius `n` there is `A'`, supported on the
  `n`-neighbourhood of `S`, with `‖Uᴴ A U - A'‖ ≤ f(n) ‖A‖ |S|`;
* `‖[U, P]‖ ≤ f(ℓ)`;
* `‖Uᴴ Q U - Q - T₋ - T₊‖ ≤ f(ℓ)` with `T₋` and `T₊` Hermitian and supported on the
  `ℓ/4`-neighbourhoods of `B₋` and `B₊`, where the choice of `T₋` is such that
  `‖e^{2πi (Q + T₋)} - 1‖ ≤ f(ℓ)` and `‖T₋‖ ≤ C |Λ|`.

Then `tr(P T₋)` is within `g(ℓ)` of an integer. Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, Theorem `thm:Index`, where the distance of the two parts of the boundary is
proportional to the diameter `L` of the graph.

**Scope restriction (spin systems):** the source treats spin systems and lattice fermions on the
same footing. This is the statement for spin systems, with the charges of Section `sec:charge`.
See `docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_trace_transportedCharge_of_hasChargeRange {w γ : ℝ} (hγ0 : 0 < γ)
    (hγ : 2 * w < γ) {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ) (kg Rq : ℕ) {f : ℕ → ℝ}
    (hf : HasRapidDecay f) (C : ℝ) (D : ℕ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : Interaction X T}
      {q : Finset V → Matrix (Config X) (Config X) ℂ} {P U Tm Tp : Matrix (Config X) (Config X) ℂ}
      {Γ Bm Bp : Finset V} {ℓ : ℕ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge (supportedOperators X) q → HasChargeRange G q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (totalCharge q Finset.univ)) →
      -- the low-energy patch
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      -- the geometry
      (Fintype.card V : ℝ) ≤ C * (1 + ℓ) ^ D →
      (∀ i, graphNeighborhood G (T i) Rq ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ Bm ∨ T i ⊆ Bp) →
      (∀ x ∈ Bm, ∀ y ∈ Bp, (ℓ : ℕ∞) ≤ G.edist x y) →
      -- the unitary operator
      U ∈ unitaryGroup (Config X) ℂ →
      (∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
        ∃ A' ∈ supportedOperators X (graphNeighborhood G S n),
          ‖Uᴴ * A * U - A'‖ ≤ f n * ‖A‖ * S.card) →
      ‖U * P - P * U‖ ≤ f ℓ →
      -- the transported charge
      Tm.IsHermitian → Tp.IsHermitian →
      Tm ∈ supportedOperators X (graphNeighborhood G Bm (ℓ / 4)) →
      Tp ∈ supportedOperators X (graphNeighborhood G Bp (ℓ / 4)) →
      ‖Uᴴ * totalCharge q Γ * U - totalCharge q Γ - Tm - Tp‖ ≤ f ℓ →
      ‖hermitianUnitaryPath (totalCharge q Γ + Tm) (2 * Real.pi) - 1‖ ≤ f ℓ →
      ‖Tm‖ ≤ C * Fintype.card V →
      ∃ k : ℤ, ‖(P * Tm).trace - k‖ ≤ g ℓ := by
  obtain ⟨C₀, c, hC₀, hc, hidx⟩ :=
    exists_int_norm_trace_transportedCharge_sub_le_of_isLowEnergyPatch_of_hasChargeRange.{uV, uX,
      uk} hγ0 hγ R vR b₀ Kg m kg Rq
  set N : ℕ → ℝ := fun ℓ ↦ (1 + |C|) * ((ℓ : ℝ) + 1) ^ D with hN
  have hN1 (ℓ : ℕ) : 1 ≤ N ℓ := one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg C])
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]))
  have hNmul {h : ℕ → ℝ} (hh : HasRapidDecay h) : HasRapidDecay fun ℓ ↦ N ℓ * h ℓ := by
    simpa only [hN, mul_assoc] using (hh.pow_mul D).const_mul (1 + |C|)
  have he₁ : HasRapidDecay fun r ↦ Real.exp (-(c * √r)) := by
    simpa only [Real.sqrt_eq_rpow] using hasRapidDecay_exp_rpow hc one_half_pos
  set F : ℕ → ℝ := fun ℓ ↦ |f ℓ| + |f ℓ| + N ℓ * |f (ℓ / 8)| + |f ℓ| +
    Real.exp (-(c * √(ℓ / 8 : ℕ))) + Real.exp (-(c * (ℓ / 8 : ℕ))) with hF
  have hFr : HasRapidDecay F :=
    ((((hf.abs.add hf.abs).add (hNmul (hf.div_two_pow 3).abs)).add hf.abs).add
      (he₁.div_two_pow 3)).add ((hasRapidDecay_exp hc).div_two_pow 3)
  set A : ℝ := C₀ * (p ! * p ^ 2) * (1 + |C|) * 4 with hA
  refine ⟨fun ℓ ↦ (if ℓ < 8 * (2 * Rq + 1) then 1 else 0) + A * (N ℓ * (N ℓ * (N ℓ * F ℓ))),
    (hasRapidDecay_ite _).add ((hNmul (hNmul (hNmul hFr))).const_mul _), ?_⟩
  intro V _ _ X _ _ ι _ T G Φ q P U Tm Tp Γ Bm Bp ℓ hΦ hHerm hq hqR hm hcons hP hp hcard hgeo hdist
    hU hloc hUP hTm hTp hTmS hTpS hT hexp hTmn
  have hN0 : 0 ≤ N ℓ := zero_le_one.trans (hN1 ℓ)
  have hF0 : 0 ≤ F ℓ := by positivity
  have hrest : 0 ≤ A * (N ℓ * (N ℓ * (N ℓ * F ℓ))) := by positivity
  beta_reduce
  rcases Nat.lt_or_ge ℓ (8 * (2 * Rq + 1)) with hℓ | hℓ
  · obtain ⟨x, hx⟩ := exists_real_trace_mul hP.isStarProjection hTm
    refine ⟨round x, ?_⟩
    rw [hx, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ite_eq_left hℓ]
    linarith [abs_sub_round x]
  rw [ite_eq_right (by omega), zero_add]
  have hVN : (Fintype.card V : ℝ) ≤ N ℓ := by
    refine hcard.trans ?_
    rw [hN]
    beta_reduce
    rw [add_comm (1 : ℝ) ℓ]
    gcongr
    linarith [le_abs_self C]
  have hSN (S : Finset V) : (S.card : ℝ) ≤ N ℓ :=
    le_trans (by exact_mod_cast Finset.card_le_univ S) hVN
  have hnb (B : Finset V) (a b : ℕ) (hab : a + b ≤ ℓ / 4) :
      graphNeighborhood G (graphNeighborhood G B a) b ⊆ graphNeighborhood G B (ℓ / 4) :=
    fun _ hx ↦ graphNeighborhood_mono G B hab (graphNeighborhood_graphNeighborhood_subset hx)
  have hloc' (B : Finset V) : ∀ A ∈ supportedOperators X (graphNeighborhood G B (ℓ / 8)),
      ∃ A' ∈ supportedOperators X (graphNeighborhood G B (ℓ / 4)),
        ‖Uᴴ * A * U - A'‖ ≤ N ℓ * |f (ℓ / 8)| * ‖A‖ := fun A hA ↦ by
    obtain ⟨A', hA', h⟩ := hloc _ A hA (ℓ / 8)
    refine ⟨A', supportedOperators_mono (hnb B _ _ (by omega)) hA', h.trans ?_⟩
    calc _ ≤ |f (ℓ / 8)| * ‖A‖ * N ℓ := by
          gcongr
          · exact le_abs_self _
          · exact hSN _
      _ = _ := by ring
  have hdist' : ∀ x ∈ graphNeighborhood G (graphNeighborhood G Bm (ℓ / 4)) Rq,
      ∀ y ∈ graphNeighborhood G (graphNeighborhood G Bp (ℓ / 4)) Rq,
      ((ℓ / 8 : ℕ) : ℕ∞) ≤ G.edist x y := by
    intro x hx y hy
    obtain ⟨x', hx', hxx⟩ :=
      mem_graphNeighborhood.mp (graphNeighborhood_graphNeighborhood_subset hx)
    obtain ⟨y', hy', hyy⟩ :=
      mem_graphNeighborhood.mp (graphNeighborhood_graphNeighborhood_subset hy)
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    rw [← he, Nat.cast_lt] at hlt
    have h1 := hdist x' hx' y' hy'
    have h2 : G.edist x' y' ≤ ((ℓ / 4 + Rq + (e + (ℓ / 4 + Rq)) : ℕ) : ℕ∞) := by
      push_cast
      refine (G.edist_triangle (v := x)).trans (add_le_add hxx
        ((G.edist_triangle (v := y)).trans (add_le_add he.ge ?_)))
      rwa [SimpleGraph.edist_comm]
    have h3 := h1.trans h2
    rw [Nat.cast_le] at h3
    omega
  have hCn : C * (Fintype.card V : ℝ) ≤ |C| * N ℓ := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_
    gcongr
  obtain ⟨k, hk⟩ := hidx hΦ hHerm hq hqR hm hcons hP hp hp1 (Γ := Γ) (l := ℓ / 8) (r := ℓ / 8) hgeo
    (graphNeighborhood_mono G Bm (by omega)) (graphNeighborhood_mono G Bp (by omega)) (by omega)
    hdist' hU hTm hTp hTmS hTpS (hTmn.trans hCn) (by positivity) (hloc' Bm) (hloc' Bp)
    (hT.trans (le_abs_self _)) (hexp.trans (le_abs_self _)) (hUP.trans (le_abs_self _))
  refine ⟨k, hk.trans ?_⟩
  have h1 : 1 + |C| * N ℓ ≤ (1 + |C|) * N ℓ := by linarith [hN1 ℓ]
  have h2 : 1 + (Fintype.card V : ℝ) ≤ 2 * N ℓ := by linarith [hN1 ℓ]
  calc _ ≤ C₀ * (p ! * p ^ 2) * ((1 + |C|) * N ℓ) * (2 * N ℓ) ^ 2 * F ℓ := by gcongr
    _ = _ := by rw [hA]; ring

/-- **The rational index.** Fix a gap `γ`, a width `w` with `γ > 2 w`, a rank `p ≥ 1`, the constants
of a uniformly local interaction, a bound `m` on the on-site charges, a function `f` of rapid decay,
a constant `C` and an exponent `D`. There is a function `g` of rapid decay with the following
property, for every finite graph and every spin system on its vertex set `Λ`. Let `H` be the
Hamiltonian of such an interaction, with Hermitian terms that conserve the total charge. Let its `p`
lowest eigenvalues lie in an interval of length `w` and be separated from the others by at least
`γ`, and let `P` be the projection onto their eigenvectors. Let `Q` be the charge of a region `Γ`
whose boundary consists of two parts at a large distance: every term of `H` is supported inside `Γ`,
outside `Γ`, in `B₋` or in `B₊`, the distance between `B₋` and `B₊` is at least `ℓ`, and
`|Λ| ≤ C (1 + ℓ)^D`. Let `U` be a unitary operator such that

* `U` is almost local: for `A` supported on `S` and every radius `n` there is `A'`, supported on the
  `n`-neighbourhood of `S`, with `‖Uᴴ A U - A'‖ ≤ f(n) ‖A‖ |S|`;
* `‖[U, P]‖ ≤ f(ℓ)`;
* `‖Uᴴ Q U - Q - T₋ - T₊‖ ≤ f(ℓ)` with `T₋` and `T₊` Hermitian and supported on the
  `ℓ/4`-neighbourhoods of `B₋` and `B₊`, where the choice of `T₋` is such that
  `‖e^{2πi (Q + T₋)} - 1‖ ≤ f(ℓ)` and `‖T₋‖ ≤ C |Λ|`.

Then `tr(P T₋)` is within `g(ℓ)` of an integer. Bachmann, Bols, De Roeck and Fraas,
arXiv:2001.06458, Theorem `thm:Index`, where the distance of the two parts of the boundary is
proportional to the diameter `L` of the graph.

**Scope restriction (spin systems, on-site charges):** the source treats spin systems and lattice
fermions on the same footing, and its charges are sums of commuting terms of bounded range with
integer spectrum. This is the statement for spin systems and on-site charges, the case `R_q = 0` of
`ManyBody.exists_hasRapidDecay_trace_transportedCharge_of_hasChargeRange`. See
`docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_trace_transportedCharge {w γ : ℝ} (hγ0 : 0 < γ) (hγ : 2 * w < γ)
    {p : ℕ} (hp1 : 1 ≤ p) (R vR : ℕ) (b₀ Kg m : ℝ) (kg : ℕ) {f : ℕ → ℝ} (hf : HasRapidDecay f)
    (C : ℝ) (D : ℕ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : Interaction X T}
      {q : V → Matrix (Config X) (Config X) ℂ} {P U Tm Tp : Matrix (Config X) (Config X) ℂ}
      {Γ Bm Bp : Finset V} {ℓ : ℕ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      -- the low-energy patch
      IsLowEnergyPatch Φ.hamiltonian P w γ → P.trace = p →
      -- the geometry
      (Fintype.card V : ℝ) ≤ C * (1 + ℓ) ^ D →
      (∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ Bm ∨ T i ⊆ Bp) →
      (∀ x ∈ Bm, ∀ y ∈ Bp, (ℓ : ℕ∞) ≤ G.edist x y) →
      -- the unitary operator
      U ∈ unitaryGroup (Config X) ℂ →
      (∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
        ∃ A' ∈ supportedOperators X (graphNeighborhood G S n),
          ‖Uᴴ * A * U - A'‖ ≤ f n * ‖A‖ * S.card) →
      ‖U * P - P * U‖ ≤ f ℓ →
      -- the transported charge
      Tm.IsHermitian → Tp.IsHermitian →
      Tm ∈ supportedOperators X (graphNeighborhood G Bm (ℓ / 4)) →
      Tp ∈ supportedOperators X (graphNeighborhood G Bp (ℓ / 4)) →
      ‖Uᴴ * regionCharge q Γ * U - regionCharge q Γ - Tm - Tp‖ ≤ f ℓ →
      ‖hermitianUnitaryPath (regionCharge q Γ + Tm) (2 * Real.pi) - 1‖ ≤ f ℓ →
      ‖Tm‖ ≤ C * Fintype.card V →
      ∃ k : ℤ, ‖(P * Tm).trace - k‖ ≤ g ℓ := by
  obtain ⟨g, hg, h⟩ := exists_hasRapidDecay_trace_transportedCharge_of_hasChargeRange.{uV, uX, uk}
    hγ0 hγ hp1 R vR b₀ Kg |m| kg 0 hf C D
  refine ⟨g, hg, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ q P U Tm Tp Γ Bm Bp ℓ hΦ hHerm hq hm hcons hP hp hcard hgeo hdist hU
    hloc hUP hTm hTp hTmS hTpS hT hexp hTmn
  have hQ : totalCharge (onSiteCharge q) = regionCharge q := funext (totalCharge_onSiteCharge q)
  exact h hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge G q) (norm_onSiteCharge_le hm)
    (by rwa [hQ]) hP hp hcard (fun i ↦ by simpa using hgeo i) hdist hU hloc hUP hTm hTp hTmS hTpS
    (by rwa [hQ]) (by rwa [hQ]) hTmn

end ManyBody
