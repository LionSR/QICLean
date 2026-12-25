/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.DFinsupp
public import QICLean.Init.EmptyIndex
import Mathlib.Tactic.Positivity.Finset
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Overlap of a subspace with a finite sum of subspaces

Nachtergaele's Lemma 9 bounds the overlap with a sum of subspaces in terms
of the pairwise overlaps. If \(B\) is the matrix of off-diagonal overlap bounds
and \(a\) bounds the overlaps with a distinguished subspace, the bound is
\(\|a\|/\sqrt{1-\|B\|}\), provided \(\|B\|<1\).

## References

* Nachtergaele, arXiv:cond-mat/9410110, Lemma 9, `overlapestimate`,
  equations `overlapineq` and `defB` (local source lines 2109--2175).

Moved from TNLean, `TNLean/MPS/ParentHamiltonian/BoundaryMap/BlockSubspaceOverlap.lean`,
`TNLean/MPS/ParentHamiltonian/BlockGroundSpace/JointGroundSpaceIntersection.lean`,
`TNLean/MPS/ParentHamiltonian/BoundaryMap/GroundSpaceIndependence.lean`,
`TNLean/MPS/ParentHamiltonian/BlockGroundSpace/Sector/PeriodicGroundSpaceIndependence.lean` at
commit `021ba0bd19` (Apache-2.0).
-/

@[expose] public section

section

open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace Submodule

/-- A vector in the sum of a finite family of submodules is a sum of one vector
from each member of the family. -/
theorem exists_sum_eq_of_mem_iSup {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] (V : ι → Submodule R M) {u : M} (hu : u ∈ ⨆ i, V i) :
    ∃ v : ∀ i, V i, ∑ i, (v i : M) = u :=
  (mem_iSup_finset_iff_exists_sum (s := Finset.univ) V u).mp (by simpa using hu)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι] [DecidableEq ι]

private theorem overlapMatrix_bilinear_le (B : Matrix ι ι ℝ)
    (v w : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, B i j * v i * w j ≤ ‖B‖ * ‖v‖ * ‖w‖ := by
  have h := (real_inner_le_norm v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) B w)).trans
    (mul_le_mul_of_nonneg_left
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) B).le_opNorm w) (norm_nonneg v))
  simpa [Matrix.inner_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Matrix.l2_opNorm_toEuclideanCLM, mul_assoc, mul_left_comm] using h

/-- The quadratic form of a real matrix is bounded by its operator norm:
\(\sum_{i,j}B_{ij}w_iw_j\leq\|B\|\,\|w\|^2\), by Cauchy--Schwarz. -/
private theorem overlapMatrix_quadratic_le (B : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, B i j * w i * w j ≤ ‖B‖ * ‖w‖ ^ 2 := by
  simpa only [pow_two, mul_assoc] using overlapMatrix_bilinear_le B w w

omit [DecidableEq ι] in
/-- The pairwise overlap bounds give the lower Gram estimate in the proof of
Nachtergaele, arXiv:cond-mat/9410110, Lemma 9, equation `overlapineq`.
The matrix \(B\) has zero diagonal and bounds the off-diagonal inner products. -/
private theorem sum_norm_sq_le_norm_sum_sq_add_overlapMatrix (v : ι → E) (B : Matrix ι ι ℝ)
    (hdiag : ∀ i, B i i = 0)
    (hpair : ∀ i j, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ≤ B i j * ‖v i‖ * ‖v j‖) :
    (∑ i, ‖v i‖ ^ 2) ≤ ‖∑ i, v i‖ ^ 2 + ∑ i, ∑ j, B i j * ‖v i‖ * ‖v j‖ := by
  classical
  have hEntry (i j : ι) :
      (if i = j then ‖v i‖ ^ 2 else 0) ≤
        (⟪v i, v j⟫_ℂ).re + B i j * ‖v i‖ * ‖v j‖ := by
    by_cases hij : i = j
    all_goals simp [hij, hdiag, ← Complex.ofReal_pow]
    linarith [hpair i j hij, (abs_le.mp (Complex.abs_re_le_norm ⟪v i, v j⟫_ℂ)).1]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hEntry i j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsum
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) (∑ i, v i), sum_inner]
  simpa only [inner_sum, map_sum, RCLike.re_eq_complex_re] using hsum

/-- The lower Gram estimate from Nachtergaele, arXiv:cond-mat/9410110,
Lemma 9: a matrix of pairwise overlap bounds controls the norm of a sum. -/
theorem norm_sum_sq_ge_of_overlapMatrix (v : ι → E) (B : Matrix ι ι ℝ)
    (hdiag : ∀ i, B i i = 0)
    (hpair : ∀ i j, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ≤ B i j * ‖v i‖ * ‖v j‖) :
    (1 - ‖B‖) * (∑ i, ‖v i‖ ^ 2) ≤ ‖∑ i, v i‖ ^ 2 := by
  have hB : (∑ i, ∑ j, B i j * ‖v i‖ * ‖v j‖) ≤ ‖B‖ * ∑ i, ‖v i‖ ^ 2 := by
    simpa only [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp] using
      overlapMatrix_quadratic_le B (WithLp.toLp 2 fun i ↦ ‖v i‖)
  linarith [sum_norm_sq_le_norm_sum_sq_add_overlapMatrix v B hdiag hpair]

omit [DecidableEq ι] [InnerProductSpace ℂ E] in
private theorem norm_norms_le_of_lower_bound (v : ι → E) {b : ℝ} (hb : b < 1)
    (hLower : (1 - b) * (∑ i, ‖v i‖ ^ 2) ≤ ‖∑ i, v i‖ ^ 2) :
    ‖(WithLp.toLp 2 (fun i ↦ ‖v i‖) : EuclideanSpace ℝ ι)‖ ≤
      ‖∑ i, v i‖ / Real.sqrt (1 - b) := by
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ‖v i‖
  have hSq : (‖w‖ * Real.sqrt (1 - b)) ^ 2 ≤ ‖∑ i, v i‖ ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt (sub_pos.mpr hb).le,
      EuclideanSpace.real_norm_sq_eq, w, WithLp.ofLp_toLp, mul_comm] using hLower
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hb))).mpr
    ((sq_le_sq₀ (mul_nonneg (norm_nonneg w) (Real.sqrt_nonneg _))
      (norm_nonneg _)).mp hSq)

omit [DecidableEq ι] in
/-- The final Cauchy--Schwarz step of Nachtergaele, arXiv:cond-mat/9410110,
Lemma 9: overlap bounds \(a_i\) with each summand and the lower Gram estimate
\((1-b)\sum_i\|v_i\|^2\leq\|\sum_i v_i\|^2\) give the bound
\(\|a\|/\sqrt{1-b}\) on the overlap of \(x\) with \(\sum_i v_i\). -/
private theorem norm_inner_sum_le_of_lower_bound (x : E) (v : ι → E)
    (a : EuclideanSpace ℝ ι) {b : ℝ} (hb : b < 1)
    (hLower : (1 - b) * (∑ i, ‖v i‖ ^ 2) ≤ ‖∑ i, v i‖ ^ 2)
    (hCross : ∀ i, ‖⟪x, v i⟫_ℂ‖ ≤ a i * ‖x‖ * ‖v i‖) :
    ‖⟪x, ∑ i, v i⟫_ℂ‖ ≤ ‖a‖ / Real.sqrt (1 - b) * ‖x‖ * ‖∑ i, v i‖ := by
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ‖v i‖
  have hw : ‖w‖ ≤ ‖∑ i, v i‖ / Real.sqrt (1 - b) :=
    norm_norms_le_of_lower_bound v hb hLower
  have hCauchy : ∑ i, a i * ‖v i‖ ≤ ‖a‖ * ‖w‖ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, w, mul_comm] using
      real_inner_le_norm a w
  have htri : ‖⟪x, ∑ i, v i⟫_ℂ‖ ≤ ‖x‖ * ∑ i, a i * ‖v i‖ := by
    simpa only [inner_sum, Finset.mul_sum, mul_assoc, mul_left_comm] using
      (norm_sum_le Finset.univ (fun i ↦ ⟪x, v i⟫_ℂ)).trans
        (Finset.sum_le_sum fun i _ ↦ hCross i)
  have hbound := htri.trans (mul_le_mul_of_nonneg_left
    (hCauchy.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg a))) (norm_nonneg x))
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hbound

/-- Nachtergaele, arXiv:cond-mat/9410110, Lemma 9 (`overlapestimate`):
the overlap of \(U\) with the sum of the \(V_i\) is bounded by
\(\|a\|/\sqrt{1-\|B\|}\). The entries of \(a\) bound the overlaps with
\(U\), and the zero-diagonal matrix \(B\) bounds the pairwise overlaps
among the \(V_i\). -/
theorem norm_inner_le_iSup_of_overlapMatrix (U : Submodule ℂ E)
    (V : ι → Submodule ℂ E) (a : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ)
    (hdiag : ∀ i, B i i = 0) (hB : ‖B‖ < 1)
    (hpair : ∀ i j, i ≠ j → ∀ u ∈ V i, ∀ v ∈ V j,
      ‖⟪u, v⟫_ℂ‖ ≤ B i j * ‖u‖ * ‖v‖)
    (hCross : ∀ i, ∀ x ∈ U, ∀ v ∈ V i,
      ‖⟪x, v⟫_ℂ‖ ≤ a i * ‖x‖ * ‖v‖)
    {x y : E} (hx : x ∈ U) (hy : y ∈ ⨆ i, V i) :
    ‖⟪x, y⟫_ℂ‖ ≤ ‖a‖ / Real.sqrt (1 - ‖B‖) * ‖x‖ * ‖y‖ := by
  obtain ⟨v, rfl⟩ := exists_sum_eq_of_mem_iSup V hy
  exact norm_inner_sum_le_of_lower_bound x (fun i ↦ (v i : E)) a hB
    (norm_sum_sq_ge_of_overlapMatrix _ B hdiag
      (fun i j hij ↦ hpair i j hij _ (v i).property _ (v j).property))
    (fun i ↦ hCross i x hx _ (v i).property)

omit [DecidableEq ι] in
/-- The lower Gram estimate for uniform pairwise overlaps at most \(\varepsilon\)
among \(m\) vectors: \((1-\varepsilon(m-1))\sum_i\|v_i\|^2\leq\|\sum_i v_i\|^2\),
by Cauchy--Schwarz \((\sum_i\|v_i\|)^2\leq m\sum_i\|v_i\|^2\). -/
private theorem norm_sum_sq_ge_of_uniform_overlap (v : ι → E) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hpair : ∀ i j, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ≤ ε * ‖v i‖ * ‖v j‖) :
    (1 - ε * ((Fintype.card ι : ℝ) - 1)) * (∑ i, ‖v i‖ ^ 2) ≤ ‖∑ i, v i‖ ^ 2 := by
  classical
  have hsum := sum_norm_sq_le_norm_sum_sq_add_overlapMatrix v
    (fun i j ↦ ε - if i = j then ε else 0) (by simp)
    (fun i j hij ↦ by simpa [hij] using hpair i j hij)
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Fintype.sum_ite_eq, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← pow_two] at hsum
  have hCS : (∑ i, ‖v i‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
  linarith [mul_le_mul_of_nonneg_left hCS hε]

omit [DecidableEq ι] in
/-- The uniform-overlap conclusion of Nachtergaele, arXiv:cond-mat/9410110,
Lemma 9. For \(m\) subspaces with pairwise overlaps at most \(\varepsilon\),
and the same bound on their overlaps with \(U\), the overlap with their sum
is at most \(\varepsilon\sqrt m/\sqrt{1-\varepsilon(m-1)}\). If
\(0\leq\varepsilon\) and \(\varepsilon m\leq1\), this coefficient is at most one. -/
theorem iSup_overlap_bound_of_uniform (U : Submodule ℂ E)
    (V : ι → Submodule ℂ E) {ε : ℝ} (hε : 0 ≤ ε)
    (hεcard : ε * (Fintype.card ι : ℝ) ≤ 1)
    (hpair : ∀ i j, i ≠ j → ∀ u ∈ V i, ∀ v ∈ V j,
      ‖⟪u, v⟫_ℂ‖ ≤ ε * ‖u‖ * ‖v‖)
    (hCross : ∀ i, ∀ x ∈ U, ∀ v ∈ V i, ‖⟪x, v⟫_ℂ‖ ≤ ε * ‖x‖ * ‖v‖) :
    let η := ε * Real.sqrt (Fintype.card ι) /
      Real.sqrt (1 - ε * ((Fintype.card ι : ℝ) - 1))
    η ≤ 1 ∧ ∀ x ∈ U, ∀ y ∈ ⨆ i, V i, ‖⟪x, y⟫_ℂ‖ ≤ η * ‖x‖ * ‖y‖ := by
  have hβ : ε * ((Fintype.card ι : ℝ) - 1) < 1 := by
    nlinarith
  have hcoefSq : (ε * Real.sqrt (Fintype.card ι)) ^ 2 ≤
      1 - ε * ((Fintype.card ι : ℝ) - 1) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι))]
    linarith [mul_le_mul_of_nonneg_left hεcard hε]
  refine ⟨(div_le_one₀ (Real.sqrt_pos.mpr (sub_pos.mpr hβ))).mpr
    (Real.le_sqrt_of_sq_le hcoefSq), ?_⟩
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ ε
  have ha : ‖a‖ = ε * Real.sqrt (Fintype.card ι) := by
    simp [a, EuclideanSpace.norm_eq, Real.norm_eq_abs, abs_of_nonneg hε,
      Real.sqrt_mul (Nat.cast_nonneg (Fintype.card ι)), Real.sqrt_sq hε, mul_comm]
  intro x hx y hy
  obtain ⟨v, rfl⟩ := exists_sum_eq_of_mem_iSup V hy
  simpa only [ha] using norm_inner_sum_le_of_lower_bound x (fun i ↦ (v i : E)) a hβ
    (norm_sum_sq_ge_of_uniform_overlap _ hε
      (fun i j hij ↦ hpair i j hij _ (v i).property _ (v j).property))
    (fun i ↦ hCross i x hx _ (v i).property)

/-- The off-diagonal pairing estimate in Nachtergaele,
arXiv:cond-mat/9410110, Lemma `commutation`, equation `5d`
(local source lines 2465--2500). The same matrix bounds the internal
overlaps of both families and their off-diagonal cross overlaps. -/
theorem sum_offDiagonal_norm_inner_le_of_overlapMatrix
    (v w : ι → E) (B : Matrix ι ι ℝ) (hdiag : ∀ i, B i i = 0) (hB : ‖B‖ < 1)
    (hv : ∀ i j, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ≤ B i j * ‖v i‖ * ‖v j‖)
    (hw : ∀ i j, i ≠ j → ‖⟪w i, w j⟫_ℂ‖ ≤ B i j * ‖w i‖ * ‖w j‖)
    (hcross : ∀ i j, i ≠ j → ‖⟪v i, w j⟫_ℂ‖ ≤ B i j * ‖v i‖ * ‖w j‖) :
    (∑ i, ∑ j, if i = j then 0 else ‖⟪v i, w j⟫_ℂ‖) ≤
      ‖B‖ / (1 - ‖B‖) * ‖∑ i, v i‖ * ‖∑ i, w i‖ := by
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ‖v i‖
  let b : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ‖w i‖
  have hab : (∑ i, ∑ j, if i = j then 0 else ‖⟪v i, w j⟫_ℂ‖) ≤
      ‖B‖ * ‖a‖ * ‖b‖ := by
    apply le_trans _ (overlapMatrix_bilinear_le B a b)
    apply Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij, hdiag]
    · simpa [hij, a, b] using hcross i j hij
  have ha : ‖a‖ ≤ ‖∑ i, v i‖ / Real.sqrt (1 - ‖B‖) :=
    norm_norms_le_of_lower_bound v hB (norm_sum_sq_ge_of_overlapMatrix v B hdiag hv)
  have hb : ‖b‖ ≤ ‖∑ i, w i‖ / Real.sqrt (1 - ‖B‖) :=
    norm_norms_le_of_lower_bound w hB (norm_sum_sq_ge_of_overlapMatrix w B hdiag hw)
  calc
    _ ≤ ‖B‖ * ‖a‖ * ‖b‖ := hab
    _ ≤ ‖B‖ * (‖∑ i, v i‖ / Real.sqrt (1 - ‖B‖)) *
        (‖∑ i, w i‖ / Real.sqrt (1 - ‖B‖)) := by gcongr
    _ = _ := by
      field_simp
      rw [Real.sq_sqrt (sub_pos.mpr hB).le]

end Submodule

end

section

open scoped BigOperators

namespace Submodule

variable {𝕜 E ι : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Two finite sums contained sectorwise in an independent family intersect
as the sum of the corresponding intersections. This is the decomposition
argument underlying Nachtergaele, arXiv:cond-mat/9410110, Section 4,
Lemma intersectionequivalence. -/
theorem iSup_inf_iSup_eq_of_le_independent [Finite ι]
    (U V W : ι → Submodule 𝕜 E) (hW : iSupIndep W)
    (hU : ∀ i, U i ≤ W i) (hV : ∀ i, V i ≤ W i) :
    (⨆ i, U i) ⊓ (⨆ i, V i) = ⨆ i, U i ⊓ V i := by
  classical
  let := Fintype.ofFinite ι
  apply le_antisymm
  · intro x hx
    obtain ⟨u, hu, hux⟩ := (mem_iSup_iff_exists_finsupp U x).mp hx.1
    obtain ⟨v, hv, hvx⟩ := (mem_iSup_iff_exists_finsupp V x).mp hx.2
    have huv : ∀ i, u i = v i := by
      intro i
      exact (iSupIndep_iff_finsetSum_eq_imp_eq W).mp hW Finset.univ u v
        (fun j _ => ⟨hU j (hu j), hV j (hv j)⟩)
        (by simpa [Finsupp.sum_fintype] using hux.trans hvx.symm) i (Finset.mem_univ i)
    rw [← hux]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i
      ⟨hu i, (huv i).symm ▸ hv i⟩
  · exact iSup_le fun i => le_inf
      ((inf_le_left.trans (le_iSup U i))) ((inf_le_right.trans (le_iSup V i)))

variable {F τ : Type*} [AddCommGroup F] [Module 𝕜 F]

/-- Independence is preserved when all vectors are determined by a family
of linear restrictions, and each restriction lies in the same sector.
Source: the middle-interval restriction argument of Nachtergaele,
arXiv:cond-mat/9410110, Section 4, Proposition forintersection. -/
theorem iSupIndep_iInf_comap_of_separating
    (W : ι → Submodule 𝕜 F) (hW : iSupIndep W) (f : τ → E →ₗ[𝕜] F)
    (hSep : ∀ x, (∀ t, f t x = 0) → x = 0) :
    iSupIndep (fun i => ⨅ t, (W i).comap (f t)) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  apply hSep
  intro t
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero W).mp hW s
    (fun j => f t (v j)) (fun j hj => (Submodule.mem_iInf _).mp (hv j hj) t)
    (by rw [← map_sum, hsum, map_zero]) i hi

end Submodule

end

section

open Filter

open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

namespace Submodule

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι] [DecidableEq ι]

/-- A matrix of pairwise overlap bounds with norm less than one gives an
independent family of subspaces. Source: Nachtergaele,
arXiv:cond-mat/9410110, Lemma overlapestimate, lines 2109--2175. -/
theorem iSupIndep_of_overlapMatrix (V : ι → Submodule ℂ E) (B : Matrix ι ι ℝ)
    (hdiag : ∀ i, B i i = 0) (hB : ‖B‖ < 1)
    (hpair : ∀ i j, i ≠ j → ∀ x ∈ V i, ∀ y ∈ V j,
      ‖⟪x, y⟫_ℂ‖ ≤ B i j * ‖x‖ * ‖y‖) :
    iSupIndep V := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  let w : ι → E := fun j => if j ∈ s then v j else 0
  have hw (j : ι) : w j ∈ V j := by
    by_cases hj : j ∈ s
    · simpa [w, hj] using hv j hj
    · simp [w, hj]
  have hwSum : ∑ j, w j = 0 := by
    simpa [w] using hsum
  have hLower := norm_sum_sq_ge_of_overlapMatrix w B hdiag
    (fun j k hjk => hpair j k hjk _ (hw j) _ (hw k))
  rw [hwSum, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hLower
  have hSumNonneg : 0 ≤ ∑ j, ‖w j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSumZero : ∑ j, ‖w j‖ ^ 2 = 0 := by
    nlinarith only [hB, hLower, hSumNonneg]
  have hiBound : ‖w i‖ ^ 2 ≤ ∑ j, ‖w j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ i)
  rw [hSumZero] at hiBound
  have hiZero : ‖w i‖ = 0 := by nlinarith only [hiBound]
  simpa [w, hi] using norm_eq_zero.mp hiZero

omit [Fintype ι] [DecidableEq ι] in
/-- Uniformly vanishing pairwise overlaps make a finite family of subspaces
eventually independent. Source: Nachtergaele, arXiv:cond-mat/9410110,
Lemma overlapestimate, lines 2109--2175. -/
theorem eventually_iSupIndep_of_pairwise_overlap
    [Finite ι]
    {κ : Type*} {l : Filter κ} {F : κ → Type*}
    [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℂ (F n)]
    (V : (n : κ) → ι → Submodule ℂ (F n))
    (hOverlap : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ i j, i ≠ j →
      ∀ x ∈ V n i, ∀ y ∈ V n j, ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖) :
    ∀ᶠ n in l, iSupIndep (V n) := by
  classical
  let _ := Fintype.ofFinite ι
  let C : Matrix ι ι ℝ := fun i j => if i = j then 0 else 1
  let ε : ℝ := 1 / (‖C‖ + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hSmall : ‖ε • C‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    dsimp [ε]
    rw [one_div_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hEntry (i j : ι) : (ε • C) i j = ε * C i j := rfl
  filter_upwards [hOverlap ε hε] with n hn
  refine iSupIndep_of_overlapMatrix (V n) (ε • C) ?_ hSmall ?_
  · intro i
    simp [hEntry, C]
  · intro i j hij x hx y hy
    simpa [hEntry, C, hij] using hn i j hij x hx y hy

end Submodule

end

section PeriodicGroundSpaceIndependence

section

open scoped BigOperators InnerProductSpace

namespace Submodule

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]

/-- Bounded preimages on finitely many subspaces and a lower Gram estimate
give bounded preimages on their joint space. The factor two is a convenient
relaxation of the lower Gram bound. Source: Nachtergaele,
arXiv:cond-mat/9410110, Lemma overlapestimate, lines 2109--2175. -/
theorem exists_norm_le_preimage_of_mem_iSup_of_lower_gram
    (T : E →ₗ[ℂ] F) (W : ι → Submodule ℂ F)
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hLower : ∀ v : ∀ i, W i,
      (1 / 2 : ℝ) * (∑ i, ‖(v i : F)‖ ^ 2) ≤ ‖∑ i, (v i : F)‖ ^ 2)
    (hLift : ∀ i, ∀ x ∈ W i, ∃ u, T u = x ∧ ‖u‖ ≤ C i * ‖x‖)
    {x : F} (hx : x ∈ ⨆ i, W i) :
    ∃ u, T u = x ∧ ‖u‖ ≤ 2 * (∑ i, C i) * ‖x‖ := by
  classical
  obtain ⟨v, hv⟩ := exists_sum_eq_of_mem_iSup W hx
  have hGram := hLower v
  rw [hv] at hGram
  have hSumBound : ∑ i, ‖(v i : F)‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    linarith
  have hvNorm (i : ι) : ‖(v i : F)‖ ≤ 2 * ‖x‖ := by
    have hi : ‖(v i : F)‖ ^ 2 ≤ ∑ j, ‖(v j : F)‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖(v j : F)‖) (Finset.mem_univ i)
    nlinarith only [hGram, hi, norm_nonneg x]
  choose u hu hNorm using fun i => hLift i (v i) (v i).property
  refine ⟨∑ i, u i, ?_, ?_⟩
  · simpa only [map_sum, hu] using hv
  · calc
      ‖∑ i, u i‖ ≤ ∑ i, ‖u i‖ := norm_sum_le _ _
      _ ≤ ∑ i, C i * (2 * ‖x‖) := Finset.sum_le_sum fun i _ =>
        (hNorm i).trans (mul_le_mul_of_nonneg_left (hvNorm i) (hC i))
      _ = 2 * (∑ i, C i) * ‖x‖ := by rw [← Finset.sum_mul]; ring

end Submodule

end

end PeriodicGroundSpaceIndependence
