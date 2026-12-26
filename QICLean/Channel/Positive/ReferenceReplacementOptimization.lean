/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Algebra.PartialTrace
public import QICLean.Analysis.Norm.SchattenNorm
public import QICLean.Channel.Basic
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Channel.KrausMap.LocalizedKrausCPTP
import QICLean.Channel.KrausMap.SupportCompletion
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Analysis.TraceNorm.Variational

/-!
# Attainment and stability of finite-reference replacement error

For a channel and a proposed constant output matrix, take the supremum of
the unhalved trace-norm error over all finite reference systems and joint
density inputs. The objective is one-Lipschitz in the center for the trace
norm. A lower bound in terms of the norm of the center forces an optimal
center to exist in every nonempty closed center class. The argument does
not assume that the center is Hermitian or has unit trace.

The trace-and-prepare and reference-extension conventions are those of
Watrous, *The Theory of Quantum Information*, Sections 2.3 and 3.3.
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker Matrix.Norms.Frobenius
open Set

noncomputable section

namespace Matrix

variable {a b k : ℕ}

local notation "Mat" d:max => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" d:max r:max => Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ

/-- A lifted trace-and-prepare map retains the reference marginal and
prepares the specified output on the other register. -/
theorem tensorMapId_tracePrepareMap_eq_kronecker_partialTraceLeft
    (ζ : Mat b) (ρ : Joint a k) :
    tensorMapId (tracePrepareMap (α := Fin a) ζ) ρ = ζ ⊗ₖ partialTraceLeft ρ := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [tensorMapId_apply, tracePrepareMap_apply, Matrix.smul_apply, smul_eq_mul,
    kroneckerMap_apply, partialTraceLeft_apply, trace, diag, bipartiteSlice_apply]
  exact mul_comm _ _

/-- A joint density input gives a lifted replacement of exactly the
trace norm of its proposed output, even for an arbitrary complex center. -/
theorem traceNorm_tensorMapId_tracePrepareMap (ζ : Mat b)
    {ρ : Joint a k} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    traceNorm (tensorMapId (tracePrepareMap (α := Fin a) ζ) ρ) =
      traceNorm ζ := by
  rw [tensorMapId_tracePrepareMap_eq_kronecker_partialTraceLeft, traceNorm_kronecker,
    traceNorm_eq_re_trace_of_posSemidef hρ.partialTraceLeft, trace_partialTraceLeft,
    ht, Complex.one_re, mul_one]

/-- Difference of two proposed replacement maps on any density input
has exactly the trace norm of the difference of the centers. -/
theorem traceNorm_tensorMapId_tracePrepareMap_sub (ζ η : Mat b)
    {ρ : Joint a k} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    traceNorm (tensorMapId (tracePrepareMap (α := Fin a) ζ) ρ -
      tensorMapId (tracePrepareMap (α := Fin a) η) ρ) = traceNorm (ζ - η) := by
  have he : tensorMapId (tracePrepareMap (α := Fin a) ζ) ρ -
      tensorMapId (tracePrepareMap (α := Fin a) η) ρ =
      tensorMapId (tracePrepareMap (α := Fin a) (ζ - η)) ρ := by
    simp only [tensorMapId_tracePrepareMap_eq_kronecker_partialTraceLeft]
    ext ⟨i, r⟩ ⟨j, s⟩
    simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  rw [he, traceNorm_tensorMapId_tracePrepareMap _ hρ ht]

/-- The trace-norm error of one constant replacement on a joint input. -/
def jointReplacementError (T : Mat a →ₗ[ℂ] Mat b) (ζ : Mat b) (ρ : Joint a k) : ℝ :=
  traceNorm (tensorMapId T ρ -
    tensorMapId (tracePrepareMap (α := Fin a) ζ) ρ)

/-- Joint replacement error can grow by at most the trace-norm movement
of the center, with a bound independent of the reference. -/
theorem jointReplacementError_le_add_traceNorm_sub
    (T : Mat a →ₗ[ℂ] Mat b) (ζ η : Mat b) {ρ : Joint a k}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    jointReplacementError T ζ ρ ≤ jointReplacementError T η ρ + traceNorm (η - ζ) := by
  let A := tensorMapId T ρ
  let B := tensorMapId (tracePrepareMap (α := Fin a) ζ) ρ
  let C := tensorMapId (tracePrepareMap (α := Fin a) η) ρ
  have hn : traceNorm (C - B) = traceNorm (η - ζ) :=
    traceNorm_tensorMapId_tracePrepareMap_sub η ζ hρ ht
  change traceNorm (A - B) ≤ traceNorm (A - C) + traceNorm (η - ζ)
  rw [show A - B = (A - C) + (C - B) by abel, ← hn]
  exact traceNorm_add_le _ _

private theorem traceNorm_tensorMapId_channel (T : Mat a →ₗ[ℂ] Mat b)
    (hT : IsChannel T) {ρ : Joint a k} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    traceNorm (tensorMapId T ρ) = 1 := by
  have hL : IsChannel (tensorMapIdLM (δ := Fin k) T) := tensorMapIdLM_isChannel hT
  exact (traceNorm_eq_re_trace_of_posSemidef (hL.map_posSemidef hρ)).trans
    (by rw [hL.tp, ht, Complex.one_re])

/-- For a channel all joint replacement errors lie between the norm of
the center minus one and the norm of the center plus one. Neither
positivity nor normalization of the center is assumed. -/
theorem jointReplacementError_bounds (T : Mat a →ₗ[ℂ] Mat b)
    (hT : IsChannel T) (ζ : Mat b) {ρ : Joint a k}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    traceNorm ζ - 1 ≤ jointReplacementError T ζ ρ ∧
      jointReplacementError T ζ ρ ≤ 1 + traceNorm ζ := by
  let A := tensorMapId T ρ
  let B := tensorMapId (tracePrepareMap (α := Fin a) ζ) ρ
  have hA : traceNorm A = 1 := traceNorm_tensorMapId_channel T hT hρ ht
  have hB : traceNorm B = traceNorm ζ :=
    traceNorm_tensorMapId_tracePrepareMap ζ hρ ht
  have hnB : traceNorm (-B) = traceNorm ζ := by
    rw [← neg_one_smul ℂ B, traceNorm_smul, norm_neg, norm_one, one_mul, hB]
  change traceNorm ζ - 1 ≤ traceNorm (A - B) ∧
    traceNorm (A - B) ≤ 1 + traceNorm ζ
  constructor
  · have h := traceNorm_add_le (A - B) (-A)
    rw [show A - B + -A = -B by abel, hnB, ← neg_one_smul ℂ A,
      traceNorm_smul, norm_neg, norm_one, one_mul, hA] at h
    linarith
  · rw [sub_eq_add_neg, ← hA, ← hnB]
    exact traceNorm_add_le _ _

/-- The joint objective is convex in the replacement center. -/
theorem jointReplacementError_convexOn (T : Mat a →ₗ[ℂ] Mat b) (ρ : Joint a k) :
    ConvexOn ℝ univ (fun ζ : Mat b ↦ jointReplacementError T ζ ρ) := by
  refine ⟨convex_univ, ?_⟩
  intro ζ _ η _ s t hs ht hst
  let R := partialTraceLeft ρ
  let Y := tensorMapId T ρ
  simp only [jointReplacementError, tensorMapId_tracePrepareMap_eq_kronecker_partialTraceLeft]
  change traceNorm (Y - (s • ζ + t • η) ⊗ₖ R) ≤
    s * traceNorm (Y - ζ ⊗ₖ R) + t * traceNorm (Y - η ⊗ₖ R)
  have he : Y - (s • ζ + t • η) ⊗ₖ R =
      (s : ℂ) • (Y - ζ ⊗ₖ R) + (t : ℂ) • (Y - η ⊗ₖ R) := by
    have hc : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    ext ⟨i, r⟩ ⟨j, l⟩
    simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul]
    linear_combination -Y (i, r) (j, l) * hc
  rw [he]
  refine (traceNorm_add_le _ _).trans ?_
  rw [traceNorm_smul, traceNorm_smul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]

/-- The errors realized by joint density inputs in all finite reference dimensions. -/
def finiteReferenceReplacementErrors (T : Mat a →ₗ[ℂ] Mat b) (ζ : Mat b) : Set ℝ :=
  {x | ∃ (k : ℕ) (ρ : Joint a k), ρ.PosSemidef ∧ ρ.trace = 1 ∧
    x = jointReplacementError T ζ ρ}

/-- The worst-case unhalved trace-norm replacement error, with no bound
on the finite reference dimension. The input ranges only over states,
also when the center is not Hermitian. -/
def finiteReferenceReplacementRadius (T : Mat a →ₗ[ℂ] Mat b) (ζ : Mat b) : ℝ :=
  sSup (finiteReferenceReplacementErrors T ζ)

private theorem finiteReferenceReplacementErrors_nonempty (ha : 0 < a)
    (T : Mat a →ₗ[ℂ] Mat b) (ζ : Mat b) :
    (finiteReferenceReplacementErrors T ζ).Nonempty := by
  obtain ⟨P, hP⟩ := densityMatrices_nonempty ha
  obtain ⟨R, hR⟩ := densityMatrices_nonempty (by decide : 0 < 1)
  exact ⟨_, 1, P ⊗ₖ R, hP.1.kronecker hR.1, by rw [trace_kronecker, hP.2, hR.2, one_mul], rfl⟩

private theorem finiteReferenceReplacementErrors_bddAbove
    (T : Mat a →ₗ[ℂ] Mat b) (hT : IsChannel T) (ζ : Mat b) :
    BddAbove (finiteReferenceReplacementErrors T ζ) := by
  refine ⟨1 + traceNorm ζ, ?_⟩
  rintro x ⟨k, ρ, hρ, ht, rfl⟩
  exact (jointReplacementError_bounds T hT ζ hρ ht).2

/-- The supremum bounds every finite-reference error. -/
theorem jointReplacementError_le_finiteReferenceReplacementRadius
    (T : Mat a →ₗ[ℂ] Mat b) (hT : IsChannel T) (ζ : Mat b) {ρ : Joint a k}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    jointReplacementError T ζ ρ ≤ finiteReferenceReplacementRadius T ζ :=
  le_csSup (finiteReferenceReplacementErrors_bddAbove T hT ζ) ⟨k, ρ, hρ, ht, rfl⟩

/-- The radius is exactly the least uniform bound on joint density inputs. -/
theorem finiteReferenceReplacementRadius_le_iff (ha : 0 < a)
    (T : Mat a →ₗ[ℂ] Mat b) (hT : IsChannel T) (ζ : Mat b) (C : ℝ) :
    finiteReferenceReplacementRadius T ζ ≤ C ↔
      ∀ (k : ℕ) (ρ : Joint a k), ρ.PosSemidef → ρ.trace = 1 → jointReplacementError T ζ ρ ≤ C := by
  constructor
  · intro h k ρ hρ ht
    exact (jointReplacementError_le_finiteReferenceReplacementRadius T hT ζ hρ ht).trans h
  · intro h
    apply csSup_le (finiteReferenceReplacementErrors_nonempty ha T ζ)
    rintro x ⟨k, ρ, hρ, ht, rfl⟩
    exact h k ρ hρ ht

/-- The worst-case reference-assisted objective is coercive in the
center's trace norm and finite everywhere. -/
theorem finiteReferenceReplacementRadius_bounds (ha : 0 < a)
    (T : Mat a →ₗ[ℂ] Mat b) (hT : IsChannel T) (ζ : Mat b) :
    traceNorm ζ - 1 ≤ finiteReferenceReplacementRadius T ζ ∧
      finiteReferenceReplacementRadius T ζ ≤ 1 + traceNorm ζ := by
  obtain ⟨x, ⟨k, ρ, hρ, ht, rfl⟩⟩ := finiteReferenceReplacementErrors_nonempty ha T ζ
  exact ⟨(jointReplacementError_bounds T hT ζ hρ ht).1.trans
      (jointReplacementError_le_finiteReferenceReplacementRadius T hT ζ hρ ht),
    (finiteReferenceReplacementRadius_le_iff ha T hT ζ _).2
      (fun _ _ hρ' ht' ↦ (jointReplacementError_bounds T hT ζ hρ' ht').2)⟩

/-- The reference-assisted objective is one-Lipschitz in the center's
trace norm, with arbitrary positive input dimension. -/
theorem abs_finiteReferenceReplacementRadius_sub_le (ha : 0 < a)
    (T : Mat a →ₗ[ℂ] Mat b) (hT : IsChannel T) (ζ η : Mat b) :
    |finiteReferenceReplacementRadius T ζ - finiteReferenceReplacementRadius T η| ≤
      traceNorm (ζ - η) := by
  have h (A B : Mat b) :
      finiteReferenceReplacementRadius T A ≤
        finiteReferenceReplacementRadius T B + traceNorm (B - A) := by
    apply (finiteReferenceReplacementRadius_le_iff ha T hT A _).2
    intro k ρ hρ ht
    exact (jointReplacementError_le_add_traceNorm_sub T A B hρ ht).trans
      (add_le_add_left (jointReplacementError_le_finiteReferenceReplacementRadius
        T hT B hρ ht) _)
  have he : traceNorm (η - ζ) = traceNorm (ζ - η) := by
    rw [show η - ζ = -(ζ - η) by abel, ← neg_one_smul ℂ (ζ - η),
      traceNorm_smul, norm_neg, norm_one, one_mul]
  rw [abs_le]
  exact ⟨by linarith [h η ζ], by linarith [h ζ η]⟩

/-- Taking the supremum over finite references preserves convexity in
the center. -/
theorem finiteReferenceReplacementRadius_convexOn (ha : 0 < a)
    (T : Mat a →ₗ[ℂ] Mat b) (hT : IsChannel T) :
    ConvexOn ℝ univ (finiteReferenceReplacementRadius T) := by
  refine ⟨convex_univ, ?_⟩
  intro ζ _ η _ s t hs ht hst
  apply (finiteReferenceReplacementRadius_le_iff ha T hT _ _).2
  intro k ρ hρ htr
  have hc := (jointReplacementError_convexOn T ρ).2
    (mem_univ ζ) (mem_univ η) hs ht hst
  change jointReplacementError T (s • ζ + t • η) ρ ≤
    s * jointReplacementError T ζ ρ + t * jointReplacementError T η ρ at hc
  exact hc.trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (jointReplacementError_le_finiteReferenceReplacementRadius T hT ζ hρ htr) hs)
    (mul_le_mul_of_nonneg_left
      (jointReplacementError_le_finiteReferenceReplacementRadius T hT η hρ htr) ht))

/-- The worst-case objective is continuous in the finite-dimensional
topology; the Frobenius Lipschitz bound is the square root of the output
dimension. -/
theorem lipschitzWith_finiteReferenceReplacementRadius (ha : 0 < a)
    (T : Mat a →ₗ[ℂ] Mat b) (hT : IsChannel T) :
    LipschitzWith ⟨Real.sqrt b, Real.sqrt_nonneg _⟩ (finiteReferenceReplacementRadius T) := by
  apply LipschitzWith.of_dist_le_mul
  intro ζ η
  rw [Real.dist_eq, dist_eq_norm]
  refine (abs_finiteReferenceReplacementRadius_sub_le ha T hT ζ η).trans ?_
  change (ζ - η).traceNorm ≤ Real.sqrt b * ‖ζ - η‖
  simpa only [Fintype.card_fin] using traceNorm_le_sqrt_dim_mul_frobenius_norm (ζ - η)

/-- The sublevel sets of the replacement objective are compact and convex. -/
theorem finiteReferenceReplacementRadius_sublevel (ha : 0 < a)
    (T : Mat a →ₗ[ℂ] Mat b) (hT : IsChannel T) (C : ℝ) :
    IsCompact {ζ : Mat b | finiteReferenceReplacementRadius T ζ ≤ C} ∧
      Convex ℝ {ζ : Mat b | finiteReferenceReplacementRadius T ζ ≤ C} := by
  let : ProperSpace (Mat b) := FiniteDimensional.proper_rclike ℂ _
  constructor
  · have hc : IsClosed {ζ : Mat b | finiteReferenceReplacementRadius T ζ ≤ C} :=
      isClosed_le (lipschitzWith_finiteReferenceReplacementRadius ha T hT).continuous
        continuous_const
    refine (isCompact_closedBall (0 : Mat b) (C + 1)).of_isClosed_subset hc ?_
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right]
    change finiteReferenceReplacementRadius T ζ ≤ C at hζ
    exact (frobenius_norm_le_traceNorm ζ).trans
      ((sub_le_iff_le_add.mp (finiteReferenceReplacementRadius_bounds ha T hT ζ).1).trans
        (add_le_add_left hζ 1))
  · simpa only [mem_univ, true_and] using
      (finiteReferenceReplacementRadius_convexOn ha T hT).convex_le C

/-- Every nonempty closed center class has a minimizer for the
finite-reference replacement objective, even if the class is unbounded. -/
theorem exists_isMinOn_finiteReferenceReplacementRadius (ha : 0 < a)
    (T : Mat a →ₗ[ℂ] Mat b) (hT : IsChannel T)
    {K : Set (Mat b)} (hK : IsClosed K) (hne : K.Nonempty) :
    ∃ ζ ∈ K, IsMinOn (finiteReferenceReplacementRadius T) K ζ := by
  obtain ⟨η, hη⟩ := hne
  let B := K ∩ {ξ : Mat b | finiteReferenceReplacementRadius T ξ ≤
    finiteReferenceReplacementRadius T η}
  have hB : IsCompact B :=
    (finiteReferenceReplacementRadius_sublevel ha T hT _).1.inter_left hK
  have hηB : η ∈ B := ⟨hη, show finiteReferenceReplacementRadius T η ≤ _ from le_rfl⟩
  obtain ⟨ζ, hζ, hmin⟩ := hB.exists_isMinOn ⟨η, hηB⟩
    (lipschitzWith_finiteReferenceReplacementRadius ha T hT).continuous.continuousOn
  refine ⟨ζ, hζ.1, ?_⟩
  intro ξ hξ
  by_cases hb : finiteReferenceReplacementRadius T ξ ≤ finiteReferenceReplacementRadius T η
  · exact hmin ⟨hξ, hb⟩
  · exact le_trans hζ.2 (le_of_not_ge hb)

/-- In particular, when the output dimension is nonzero, a density
matrix attains the best reference-assisted replacement error. -/
theorem exists_density_isMinOn_finiteReferenceReplacementRadius (ha : 0 < a) (hb : 0 < b)
    (T : Mat a →ₗ[ℂ] Mat b) (hT : IsChannel T) :
    ∃ ζ ∈ densityMatrices b,
      IsMinOn (finiteReferenceReplacementRadius T) (densityMatrices b) ζ :=
  exists_isMinOn_finiteReferenceReplacementRadius ha T hT
    densityMatrices_isCompact.isClosed (densityMatrices_nonempty hb)

/-- An optimal arbitrary complex center exists without a trace constraint. -/
theorem exists_isMin_finiteReferenceReplacementRadius (ha : 0 < a)
    (T : Mat a →ₗ[ℂ] Mat b) (hT : IsChannel T) :
    ∃ ζ : Mat b, ∀ η : Mat b,
      finiteReferenceReplacementRadius T ζ ≤ finiteReferenceReplacementRadius T η := by
  obtain ⟨ζ, _, hζ⟩ := exists_isMinOn_finiteReferenceReplacementRadius ha T hT
    isClosed_univ Set.univ_nonempty
  exact ⟨ζ, fun _ ↦ hζ (Set.mem_univ _)⟩

/-- A best center also exists at every prescribed real trace when the
output dimension is nonzero. The center is not required to be positive. -/
theorem exists_trace_isMinOn_finiteReferenceReplacementRadius (ha : 0 < a) (hb : 0 < b)
    (T : Mat a →ₗ[ℂ] Mat b) (hT : IsChannel T) (t : ℝ) :
    ∃ ζ : Mat b, ζ.trace = (t : ℂ) ∧ ∀ η : Mat b, η.trace = (t : ℂ) →
      finiteReferenceReplacementRadius T ζ ≤ finiteReferenceReplacementRadius T η := by
  let K : Set (Mat b) := {ζ | ζ.trace = (t : ℂ)}
  have hK : IsClosed K := isClosed_eq continuous_id.matrix_trace continuous_const
  obtain ⟨σ, hσ⟩ := densityMatrices_nonempty hb
  have hne : K.Nonempty := by
    refine ⟨(t : ℂ) • σ, ?_⟩
    change ((t : ℂ) • σ).trace = _
    simp [trace_smul, hσ.2]
  obtain ⟨ζ, hζ, hmin⟩ := exists_isMinOn_finiteReferenceReplacementRadius ha T hT hK hne
  exact ⟨ζ, hζ, fun _ hη ↦ hmin hη⟩

/-- Exact error for a channel which is itself a constant replacement.
In particular the center Lipschitz coefficient one can be attained. -/
theorem finiteReferenceReplacementRadius_tracePrepareMap (ha : 0 < a)
    (σ ζ : Mat b) (hσ : σ ∈ densityMatrices b) :
    finiteReferenceReplacementRadius (tracePrepareMap (α := Fin a) σ) ζ = traceNorm (σ - ζ) := by
  have hT : IsChannel (tracePrepareMap (α := Fin a) σ) :=
    tracePrepareMap_isChannel σ hσ.1 hσ.2
  obtain ⟨x, ⟨k, ρ, hρ, ht, rfl⟩⟩ :=
    finiteReferenceReplacementErrors_nonempty ha (tracePrepareMap (α := Fin a) σ) ζ
  apply le_antisymm
  · apply (finiteReferenceReplacementRadius_le_iff ha _ hT ζ _).2
    intro k' ρ' hρ' ht'
    exact (traceNorm_tensorMapId_tracePrepareMap_sub σ ζ hρ' ht').le
  · have hh := jointReplacementError_le_finiteReferenceReplacementRadius _ hT ζ hρ ht
    rwa [jointReplacementError, traceNorm_tensorMapId_tracePrepareMap_sub σ ζ hρ ht]
      at hh

end Matrix
