/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import QICLean.ManyBody.Sites.RegionState
public import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection

/-!
# Local indistinguishability of ground states

The condition of local topological quantum order says that the compression of an operator on a small
ball to the ground space of a larger ball is nearly a multiple of the ground projection. Up to
constants this means that all ground states of the larger ball have nearly the same reduced state on
the smaller one.

## Main results

* `Matrix.norm_le_two_mul_of_forall_norm_inner_le` — the norm of a matrix is at most twice its
  numerical radius.
* `Matrix.norm_compression_sub_trace_div_smul_le_of_forall_inner` — if the expectations of `O` in
  two unit vectors of the range of `P` differ by at most `ε`, then `P O P` is within `2 ε` of its
  normalized trace part.
* `ManyBody.Interaction.HasLocalTQO.traceNorm_regionState_sub_le`,
  `ManyBody.Interaction.hasLocalTQO_of_traceNorm_regionState_sub_le` — the two directions of the
  equivalence.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Corollary `cor:local_same` and its proof in Appendix
  `append:local_same`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The norm is at most twice the numerical radius.** -/
theorem norm_le_two_mul_of_forall_norm_inner_le {Z : Matrix n n ℂ} {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ v : EuclideanSpace ℂ n, ‖⟪v, toEuclideanLin Z v⟫_ℂ‖ ≤ w * ‖v‖ ^ 2) :
    ‖Z‖ ≤ 2 * w := by
  -- Polarization bounds `⟪u, Z v⟫` by `w (‖u‖ ^ 2 + ‖v‖ ^ 2)`.
  have key (u v : EuclideanSpace ℂ n) :
      ‖⟪toEuclideanLin Z v, u⟫_ℂ‖ ≤ w * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h' (v : EuclideanSpace ℂ n) : ‖⟪toEuclideanLin Z v, v⟫_ℂ‖ ≤ w * ‖v‖ ^ 2 := by
      rw [norm_inner_symm]; exact h v
    have h1 := parallelogram_law_with_norm ℂ u v
    have h2 := parallelogram_law_with_norm ℂ u (Complex.I • v)
    rw [norm_smul, Complex.norm_I, one_mul] at h2
    rw [inner_map_polarization, norm_div]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4, div_le_iff₀ (by norm_num)]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans
      ?_
    simp only [norm_mul, Complex.norm_I, one_mul]
    have e1 := h' (u + v)
    have e2 := h' (u - v)
    have e3 := h' (u + Complex.I • v)
    have e4 := h' (u - Complex.I • v)
    nlinarith
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (𝕜 := ℂ) (by positivity) fun v hv ↦ ?_
  change ‖toEuclideanLin Z v‖ ≤ 2 * w
  rcases eq_or_ne (toEuclideanLin Z v) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hpos : 0 < ‖toEuclideanLin Z v‖ := norm_pos_iff.mpr h0
  have hk := key ((‖toEuclideanLin Z v‖⁻¹ : ℂ) • toEuclideanLin Z v) v
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_smul, hv] at hk
  simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, norm_norm,
    Complex.coe_algebraMap] at hk
  rw [inv_mul_cancel₀ hpos.ne', sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne'] at hk
  linarith

/-- The expectation of a compression `P Z P` in a vector is that of `Z` in its projection. -/
theorem inner_toEuclideanLin_compression {P : Matrix n n ℂ} (hP : IsStarProjection P)
    (Z : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    ⟪v, toEuclideanLin (P * Z * P) v⟫_ℂ =
      ⟪toEuclideanLin P v, toEuclideanLin Z (toEuclideanLin P v)⟫_ℂ := by
  have hPh : Pᴴ = P := hP.isSelfAdjoint.star_eq
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hPh]
  simp [toLpLin_apply, mulVec_mulVec, Matrix.mul_assoc]

/-- If the expectations of `O` in two unit vectors of the range of an orthogonal projection `P`
differ by at most `ε`, then the compression `P O P` is within `2 ε` of its normalized trace part.
Michalakis and Zwolak, arXiv:1109.1588, Appendix `append:local_same`. -/
theorem norm_compression_sub_trace_div_smul_le_of_forall_inner {P : Matrix n n ℂ}
    (hP : IsStarProjection P) (O : Matrix n n ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ ψ φ : EuclideanSpace ℂ n, ‖ψ‖ = 1 → ‖φ‖ = 1 → toEuclideanLin P ψ = ψ →
      toEuclideanLin P φ = φ →
      ‖⟪ψ, toEuclideanLin O ψ⟫_ℂ - ⟪φ, toEuclideanLin O φ⟫_ℂ‖ ≤ ε) :
    ‖P * O * P - ((P * O).trace / P.trace) • P‖ ≤ 2 * ε := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPv (v : EuclideanSpace ℂ n) :
      toEuclideanLin P (toEuclideanLin P v) = toEuclideanLin P v := by
    simp [toLpLin_apply, mulVec_mulVec, hPP]
  have hP0 (v : EuclideanSpace ℂ n) :
      ⟪v, toEuclideanLin P v⟫_ℂ = ((‖toEuclideanLin P v‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := inner_toEuclideanLin_compression hP 1 v
    rw [Matrix.mul_one, hPP] at h1
    rw [h1, toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    simp
  -- A bound for unit vectors of the range is a bound for all vectors, by scaling.
  have hscale {Z : Matrix n n ℂ} (hZ : ∀ φ : EuclideanSpace ℂ n, ‖φ‖ = 1 → toEuclideanLin P φ = φ →
      ‖⟪φ, toEuclideanLin Z φ⟫_ℂ‖ ≤ ε) (v : EuclideanSpace ℂ n) :
      ‖⟪v, toEuclideanLin (P * Z * P) v⟫_ℂ‖ ≤ ε * ‖toEuclideanLin P v‖ ^ 2 := by
    rw [inner_toEuclideanLin_compression hP]
    set w := toEuclideanLin P v with hw
    rcases eq_or_ne w 0 with h0 | h0
    · simp [h0]
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
    have h1 := hZ ((‖w‖⁻¹ : ℂ) • w) (by simp [norm_smul, hpos.ne'])
      (by rw [map_smul, hw, hPv])
    rw [map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul] at h1
    simp only [map_inv₀, Complex.conj_ofReal, norm_inv, Complex.norm_real, norm_norm] at h1
    rwa [← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (by positivity), ← sq, mul_comm] at h1
  refine norm_le_two_mul_of_forall_norm_inner_le hε fun v ↦ ?_
  have hsub : P * O * P - ((P * O).trace / P.trace) • P =
      P * (O - ((P * O).trace / P.trace) • 1) * P := by
    simp [Matrix.mul_sub, Matrix.sub_mul, hPP]
  rw [hsub]
  refine (hscale (fun φ hφ hPφ ↦ ?_) v).trans ?_
  · -- The normalized trace is an average of expectations.
    set a := ⟪φ, toEuclideanLin O φ⟫_ℂ with ha
    have hO1 (c : ℂ) (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) :
        ⟪ψ, toEuclideanLin (O - c • 1) ψ⟫_ℂ = ⟪ψ, toEuclideanLin O ψ⟫_ℂ - c := by
      simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    rw [hO1 _ _ hφ]
    have htr : ‖(P * (O - a • 1) * P).trace‖ ≤ ε * P.trace.re := by
      have hsum (Z : Matrix n n ℂ) :
          Z.trace = ∑ i, ⟪EuclideanSpace.single i (1 : ℂ),
            toEuclideanLin Z (EuclideanSpace.single i 1)⟫_ℂ := by
        simp [trace, EuclideanSpace.inner_single_left, toLpLin_apply]
      rw [hsum, hsum P, Complex.re_sum, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [hP0, Complex.ofReal_re]
      exact hscale (fun ψ hψ hPψ ↦ by rw [hO1 _ _ hψ]; exact h ψ φ hψ hφ hPψ hPφ) _
    have hpos : P.PosSemidef := nonneg_iff_posSemidef.mp hP.nonneg
    have hre : (P.trace.re : ℂ) = P.trace :=
      Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp hpos.trace_nonneg).2)
    have hne : P.trace ≠ 0 := fun h0 ↦ by
      have : P = 0 := hpos.trace_eq_zero_iff.mp h0
      rw [this, map_zero, LinearMap.zero_apply] at hPφ
      simp [← hPφ] at hφ
    have hre0 : 0 < P.trace.re := lt_of_le_of_ne (Complex.nonneg_iff.mp hpos.trace_nonneg).1
      fun h0 ↦ hne (by rw [← hre, ← h0, Complex.ofReal_zero])
    have heq : (P * (O - a • 1) * P).trace = -((a - (P * O).trace / P.trace) * P.trace) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hPP, Matrix.mul_sub, trace_sub, Matrix.mul_smul,
        Matrix.mul_one, trace_smul, smul_eq_mul]
      field_simp
      ring
    rw [heq, norm_neg, norm_mul, ← hre, Complex.norm_real, Real.norm_of_nonneg hre0.le, hre] at htr
    exact le_of_mul_le_mul_right htr hre0
  · have h1 : ‖toEuclideanLin P v‖ ≤ ‖v‖ := by
      have h2 := P.l2_opNorm_mulVec v
      exact h2.trans (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)
    gcongr

end Matrix

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- **Compressions that are nearly scalar make the reduced states nearly equal.** Let `P` be an
orthogonal projection such that every operator `O` on `A` has a compression `P O P` within
`‖O‖ δ` of a multiple of `P`. Then the reduced states on `A` of two unit vectors in the range of `P`
have trace-norm distance at most `2 δ`. Michalakis and Zwolak, arXiv:1109.1588, Corollary
`cor:local_same`. -/
theorem traceNorm_regionState_sub_le_of_compression {A : Finset V}
    {P : Matrix (Config X) (Config X) ℂ} (hP : IsStarProjection P) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ O ∈ supportedOperators X A, ∃ c : ℂ, ‖P * O * P - c • P‖ ≤ ‖O‖ * δ)
    {ψ φ : EuclideanSpace ℂ (Config X)} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hPψ : toEuclideanLin P ψ = ψ) (hPφ : toEuclideanLin P φ = φ) :
    traceNorm (regionState ψ A - regionState φ A) ≤ 2 * δ := by
  refine Matrix.traceNorm_le_of_forall_contraction _ _ fun U hU ↦ ?_
  have hO : ‖place A U‖ ≤ 1 := (norm_place_le U).trans hU
  obtain ⟨c, hc⟩ := h _ (place_mem_supportedOperators U)
  have key {η : EuclideanSpace ℂ (Config X)} (hη : ‖η‖ = 1) (hPη : toEuclideanLin P η = η) :
      ‖(regionState η A * U).trace - c‖ ≤ δ := by
    have h1 : (regionState η A * U).trace - c =
        ⟪η, toEuclideanLin (P * place A U * P - c • P) η⟫_ℂ := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, inner_toEuclideanLin_compression hP, hPη,
        inner_place, map_smul, LinearMap.smul_apply, hPη, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hη]
      simp
    rw [h1]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hη, one_mul]
    refine ((P * place A U * P - c • P).l2_opNorm_mulVec η).trans ?_
    rw [hη, mul_one]
    exact hc.trans (mul_le_of_le_one_left hδ hO)
  rw [conjTranspose_sub, (regionState_isHermitian A ψ).eq, (regionState_isHermitian A φ).eq,
    Matrix.sub_mul, trace_sub]
  calc _ = ‖((regionState ψ A * U).trace - c) - ((regionState φ A * U).trace - c)‖ := by
        congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (key hψ hPψ) (key hφ hPφ))
    _ = 2 * δ := by ring

/-- **Nearly equal reduced states make compressions nearly scalar.** If the reduced states on `A` of
any two unit vectors in the range of `P` have trace-norm distance at most `δ`, then the compression
of an operator `O` on `A` is within `2 ‖O‖ δ` of its normalized trace part. Michalakis and Zwolak,
arXiv:1109.1588, Corollary `cor:local_same`. -/
theorem norm_compression_sub_le_of_traceNorm_regionState_sub_le {A : Finset V}
    {P : Matrix (Config X) (Config X) ℂ} (hP : IsStarProjection P) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ ψ φ : EuclideanSpace ℂ (Config X), ‖ψ‖ = 1 → ‖φ‖ = 1 → toEuclideanLin P ψ = ψ →
      toEuclideanLin P φ = φ → traceNorm (regionState ψ A - regionState φ A) ≤ δ)
    {O : Matrix (Config X) (Config X) ℂ} (hO : O ∈ supportedOperators X A) :
    ‖P * O * P - ((P * O).trace / P.trace) • P‖ ≤ ‖O‖ * (2 * δ) := by
  rcases isEmpty_or_nonempty (Config X) with hX | hX
  · have : P * O * P - ((P * O).trace / P.trace) • P = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]; positivity
  have (v : V) : Nonempty (X v) := ⟨hX.some v⟩
  obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hO
  refine (norm_compression_sub_trace_div_smul_le_of_forall_inner hP _
    (ε := ‖place A K‖ * δ) (by positivity) fun ψ φ hψ hφ hPψ hPφ ↦ ?_).trans_eq (by ring)
  rw [inner_place, inner_place, ← trace_sub, ← Matrix.sub_mul, norm_place]
  exact (norm_trace_mul_le_l2_opNorm_mul_traceNorm _ _).trans
    (mul_le_mul_of_nonneg_left (h ψ φ hψ hφ hPψ hPφ) (norm_nonneg _))

namespace Interaction

variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T} {G : SimpleGraph V}
  {Δ : ℕ → ℝ} {M : ℕ}

/-- **Local topological quantum order implies local indistinguishability.** The reduced states on
the ball of radius `r` of two ground states of the ball of radius `r + l` have trace-norm distance
at most `2 Δ l`. The ground states are vectors of the whole system annihilated by the terms in the
ball, so their restrictions to the ball may be mixed. Michalakis and Zwolak, arXiv:1109.1588,
Corollary `cor:local_same`. -/
theorem HasLocalTQO.traceNorm_regionState_sub_le (h : Φ.HasLocalTQO G Δ M) (hΔ : ∀ l, 0 ≤ Δ l)
    (u : V) {r l : ℕ} (hr : r ≤ M) (hl : 1 ≤ l) (hlM : l ≤ M)
    {ψ φ : EuclideanSpace ℂ (Config X)} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hPψ : toEuclideanLin (Φ.regionGroundProjection (graphBall G u (r + l))) ψ = ψ)
    (hPφ : toEuclideanLin (Φ.regionGroundProjection (graphBall G u (r + l))) φ = φ) :
    traceNorm (regionState ψ (graphBall G u r) - regionState φ (graphBall G u r)) ≤ 2 * Δ l :=
  traceNorm_regionState_sub_le_of_compression (Φ.isStarProjection_regionGroundProjection _) (hΔ l)
    (fun O hO ↦ ⟨_, h u r l hr hl hlM O hO⟩) hψ hφ hPψ hPφ

/-- **Local indistinguishability implies local topological quantum order**, with twice the bound.
Michalakis and Zwolak, arXiv:1109.1588, Corollary `cor:local_same`, "up to constant
pre-factors". -/
theorem hasLocalTQO_of_traceNorm_regionState_sub_le (hΔ : ∀ l, 0 ≤ Δ l)
    (h : ∀ (u : V) (r l : ℕ), r ≤ M → 1 ≤ l → l ≤ M → ∀ ψ φ : EuclideanSpace ℂ (Config X),
      ‖ψ‖ = 1 → ‖φ‖ = 1 →
      toEuclideanLin (Φ.regionGroundProjection (graphBall G u (r + l))) ψ = ψ →
      toEuclideanLin (Φ.regionGroundProjection (graphBall G u (r + l))) φ = φ →
      traceNorm (regionState ψ (graphBall G u r) - regionState φ (graphBall G u r)) ≤ Δ l) :
    Φ.HasLocalTQO G (fun l ↦ 2 * Δ l) M := fun u r l hr hl hlM _ hO ↦
  norm_compression_sub_le_of_traceNorm_regionState_sub_le
    (Φ.isStarProjection_regionGroundProjection _) (hΔ l) (h u r l hr hl hlM) hO

end Interaction

end ManyBody
