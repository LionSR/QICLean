/-
Copyright (c) 2026 Sirui Lu and TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import QICLean.Channel.Choi.Rectangular
public import QICLean.Channel.Schmidt.Rank
public import QICLean.Channel.Schwarz.TwoPositive
public import QICLean.Spectral.Eigenvalue.KyFanNorm
public import QICLean.Channel.Positive.Examples
import QICLean.Channel.Schmidt.MaximalOverlap
import QICLean.Channel.Schwarz.ChoiCompression
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Projection.PosSemidefSupport

/-!
# The positivity threshold of the reduction map

Wolf's Chapter 3 closes the discussion of the `n`-positivity hierarchy with the one-parameter
family of reduction maps `T_η(ρ) = tr(ρ) • 1 − η⁻¹ • ρ` on `M_D(ℂ)` (Wolf eq. (3.11)): for `η > 0`
and `k ≤ D`, the map `T_η` is `k`-positive if and only if `η ≥ k`. Choosing `η = k` gives a map that
is `k`-positive but not `(k+1)`-positive, so every inclusion in Wolf's chain (3.3)
`T_cp = T_D ⊆ T_{D-1} ⊆ ⋯ ⊆ T_1` is strict.

By the Schmidt-rank Choi criterion, `k`-positivity is the nonnegativity of the quadratic form of the
Choi matrix `D⁻¹ • 1 − η⁻¹ • |Ω⟩⟨Ω|` on vectors `ψ` of Schmidt rank at most `k`. With the
coefficient matrix `C` of `ψ` this form is `D⁻¹ (‖C‖² − η⁻¹ |tr C|²)` in the Hilbert–Schmidt norm,
and the Cauchy–Schwarz inequality on the range of `C` gives `|tr C|² ≤ rank C · ‖C‖²`, with equality
for a coordinate projection.

## Main results

* `Matrix.norm_trace_sq_le_rank_mul`: `|tr C|² ≤ rank C · tr(C† C)`.
* `Matrix.isNPositiveMap_reductionMap_of_le`: `T_η` is `k`-positive when `k ≤ η`, for every `k`.
* `Matrix.isNPositiveMap_reductionMap_iff`: **Wolf eq. (3.11)**, the threshold for `k ≤ D`.
* `Matrix.exists_isNPositiveMap_not_succ`: for `1 ≤ k < D` there is a `k`-positive map that is not
  `(k+1)`-positive.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 3,
  equation (3.11)][Wolf2012QChannels]
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix

namespace Matrix

variable {D : ℕ}

/-- The self inner product `star ψ ⬝ᵥ ψ` is a nonnegative real number. -/
theorem dotProduct_star_self_ofReal {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    star ψ ⬝ᵥ ψ = (((star ψ ⬝ᵥ ψ).re : ℝ) : ℂ) := by
  rw [Complex.ext_iff]
  refine ⟨by rw [Complex.ofReal_re], ?_⟩
  rw [Complex.ofReal_im, dotProduct, Complex.im_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]

/-- The expectation of `|Ω⟩⟨Ω|` in `ψ` is the squared overlap `|⟨Ω|ψ⟩|²`. -/
theorem omegaProj_quadraticForm (ψ : Fin D × Fin D → ℂ) :
    star ψ ⬝ᵥ (omegaProj D *ᵥ ψ)
      = ((‖star (omegaVec D) ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ) := by
  -- `omegaProj *ᵥ ψ = (star omegaVec ⬝ᵥ ψ) • omegaVec` (right action on the vector).
  have hmv : omegaProj D *ᵥ ψ
      = MulOpposite.op (star (omegaVec D) ⬝ᵥ ψ) • omegaVec D := by
    rw [omegaProj, vecMulVec_mulVec]
  rw [hmv]
  -- The op-scalar pulls out of the dot product as right multiplication.
  have hdp : star ψ ⬝ᵥ (MulOpposite.op (star (omegaVec D) ⬝ᵥ ψ) • omegaVec D)
      = (star ψ ⬝ᵥ omegaVec D) * (star (omegaVec D) ⬝ᵥ ψ) := by
    simp only [dotProduct, Pi.smul_apply, op_smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hdp]
  -- `(star ψ ⬝ᵥ omegaVec) = star (star omegaVec ⬝ᵥ ψ)` and `star omegaVec = omegaVec`.
  set z : ℂ := star (omegaVec D) ⬝ᵥ ψ with hz
  have h2 : star ψ ⬝ᵥ omegaVec D = star z := by
    rw [hz, dotProduct_comm, ← star_omegaVec (d := D)]
    simp [dotProduct, Pi.star_apply, mul_comm]
  rw [h2, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]

/-- The Choi quadratic form of `T_η` in a vector `ψ` is
`D⁻¹ ‖ψ‖² − η⁻¹ |⟨Ω|ψ⟩|²`. -/
theorem choiMatrix_reductionMap_quadraticForm (η : ℝ) (ψ : Fin D × Fin D → ℂ) :
    star ψ ⬝ᵥ (ChoiRectangular.choiMatrix (reductionMap D η) *ᵥ ψ)
      = (((D : ℝ)⁻¹ * (star ψ ⬝ᵥ ψ).re
          - η⁻¹ * ‖star (omegaVec D) ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [ChoiJamiolkowski.choiMatrix_reductionMap, Matrix.sub_mulVec, dotProduct_sub,
    smul_mulVec, smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    omegaProj_quadraticForm, dotProduct_star_self_ofReal]
  rw [Complex.ofReal_re]
  push_cast
  ring

/-- The squared overlap with the maximally entangled vector is `D⁻¹ |tr C|²`, where `C` is the
coefficient matrix of the vector. -/
theorem norm_star_omegaVec_dotProduct_sq (ψ : Fin D × Fin D → ℂ) :
    ‖star (omegaVec D) ⬝ᵥ ψ‖ ^ 2 = (D : ℝ)⁻¹ * ‖(schmidtCoeffMatrix ψ).trace‖ ^ 2 := by
  have h : star (omegaVec D) ⬝ᵥ ψ = (((D : ℝ).sqrt : ℂ)⁻¹) * (schmidtCoeffMatrix ψ).trace := by
    rw [star_omegaVec]
    simp [dotProduct, omegaVec, Fintype.sum_prod_type, Matrix.trace, Finset.mul_sum]
  rw [h, norm_mul, mul_pow, norm_inv, Complex.norm_real, inv_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg D)]

/-- **Trace against rank.** The squared modulus of the trace of `C` is at most `rank C` times its
squared Hilbert–Schmidt norm: the Cauchy–Schwarz inequality for `C` and the projection onto its
range. -/
theorem norm_trace_sq_le_rank_mul {n : Type*} [Fintype n] (C : Matrix n n ℂ) :
    ‖C.trace‖ ^ 2 ≤ C.rank * (Cᴴ * C).trace.re := by
  classical
  have hA := posSemidef_self_mul_conjTranspose C
  have hPC : hA.supportProj * C = C := by
    have h := (Matrix.mul_self_mul_conjTranspose_eq_zero C (1 - hA.supportProj)).mp
      hA.isHermitian.one_sub_supportProj_mul_self
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (toEuclid hA.supportProj) (toEuclid C)
  rw [inner_toEuclid, hA.supportProj_isHermitian.eq, hPC] at hcs
  have hP : ‖toEuclid hA.supportProj‖ ^ 2 = C.rank := by
    rw [normSq_toEuclid, hA.supportProj_isHermitian.eq, hA.supportProj_idem, hA.supportProj_trace,
      rank_self_mul_conjTranspose, Complex.natCast_re]
  rw [← normSq_toEuclid, ← hP, ← mul_pow]
  gcongr

open ChoiJamiolkowski in
/-- The reduction map `T_η` with `η > 0` is `k`-positive for every `k ≤ η`. This is the sufficiency
half of Wolf eq. (3.11); no relation between `k` and the dimension is needed. -/
theorem isNPositiveMap_reductionMap_of_le [NeZero D] {η : ℝ} (hη : 0 < η) {k : ℕ}
    (hk : (k : ℝ) ≤ η) : IsNPositiveMap k (reductionMap D η) := by
  rw [isNPositiveMap_iff_forall_hasSchmidtRankLE_choiMatrix_quadraticForm_nonneg_rectangular]
  intro ψ hψ
  rw [choiMatrix_reductionMap_quadraticForm, ← Complex.ofReal_zero, Complex.real_le_real,
    norm_star_omegaVec_dotProduct_sq]
  have hrank : ((schmidtCoeffMatrix ψ).rank : ℝ) ≤ η := (Nat.cast_le.mpr hψ).trans hk
  have hw : 0 ≤ (star ψ ⬝ᵥ ψ).re := by rw [dotProduct_star_self_re]; positivity
  have htr : ‖(schmidtCoeffMatrix ψ).trace‖ ^ 2 ≤ η * (star ψ ⬝ᵥ ψ).re := by
    rw [star_dotProduct_self_eq_trace_conjTranspose_mul] at hw ⊢
    exact (norm_trace_sq_le_rank_mul _).trans (mul_le_mul_of_nonneg_right hrank hw)
  have hD : (0 : ℝ) ≤ (D : ℝ)⁻¹ := by positivity
  have h := mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hη).mpr htr) hD
  linarith

open ChoiJamiolkowski in
/-- **Wolf eq. (3.11), the positivity threshold of the reduction map.** For `η > 0` and `k ≤ D`,
the map `T_η(ρ) = tr(ρ) • 1 − η⁻¹ • ρ` on `M_D(ℂ)` is `k`-positive if and only if `η ≥ k`. At
`k = D` this is the threshold of complete positivity. -/
theorem isNPositiveMap_reductionMap_iff [NeZero D] {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : k ≤ D) :
    IsNPositiveMap k (reductionMap D η) ↔ (k : ℝ) ≤ η := by
  classical
  refine ⟨fun hpos ↦ ?_, isNPositiveMap_reductionMap_of_le hη⟩
  rcases k.eq_zero_or_pos with rfl | hk0
  · simpa using hη.le
  rw [isNPositiveMap_iff_forall_hasSchmidtRankLE_choiMatrix_quadraticForm_nonneg_rectangular]
    at hpos
  -- The vector with coefficient matrix the projection onto the first `k` coordinates.
  let s : Finset (Fin D) := {i | (i : ℕ) < k}
  have hs : s.card = k := by simp [s, Fin.card_filter_val_lt, hk]
  let C : Matrix (Fin D) (Fin D) ℂ := diagonal fun i ↦ if i ∈ s then 1 else 0
  have hCtr : C.trace = k := by simp [C, trace_diagonal, hs]
  have hCC : Cᴴ * C = C := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  have hrank : HasSchmidtRankLE k fun p ↦ C p.1 p.2 := by
    change C.rank ≤ k
    rw [rank_diagonal, Fintype.card_subtype]
    exact (Finset.card_le_card fun i hi ↦ by simpa using hi).trans hs.le
  have h := hpos _ hrank
  rw [choiMatrix_reductionMap_quadraticForm, ← Complex.ofReal_zero, Complex.real_le_real,
    norm_star_omegaVec_dotProduct_sq, star_dotProduct_self_eq_trace_conjTranspose_mul,
    show schmidtCoeffMatrix (fun p : Fin D × Fin D ↦ C p.1 p.2) = C from rfl, hCC, hCtr,
    Complex.natCast_re, Complex.norm_natCast] at h
  have hD : (0 : ℝ) < (D : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.pos_of_neZero D)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have h' : 0 ≤ (D : ℝ)⁻¹ * k * (1 - η⁻¹ * k) := by linarith
  have h1 := nonneg_of_mul_nonneg_right h' (mul_pos hD hkR)
  rwa [sub_nonneg, inv_mul_le_iff₀ hη, mul_one] at h1

/-- **Strictness of every inclusion in Wolf's chain (3.3).** For `1 ≤ k < D` there is a map on
`M_D(ℂ)` that is `k`-positive but not `(k+1)`-positive, namely the reduction map `T_k`; hence the
cone of `k`-positive maps strictly contains the cone of `(k+1)`-positive maps. -/
theorem exists_isNPositiveMap_not_succ {k : ℕ} (hk1 : 1 ≤ k) (hk : k < D) :
    ∃ T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ,
      IsNPositiveMap k T ∧ ¬ IsNPositiveMap (k + 1) T := by
  have : NeZero D := ⟨by omega⟩
  have hη : (0 : ℝ) < k := by exact_mod_cast hk1
  refine ⟨reductionMap D k, isNPositiveMap_reductionMap_of_le hη le_rfl, ?_⟩
  rw [isNPositiveMap_reductionMap_iff hη hk]
  push_cast
  linarith

end Matrix
