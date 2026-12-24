/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import QICLean.Init.EmptyIndex
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Coefficient-graph word spaces and orthogonal noise decompositions

A connected graph of coefficient vectors bounds their span by a space of
outer products along its edges, up to one dimension; a nonzero diagonal
outer product removes the extra dimension. In an inner product space,
projecting a family of coefficient vectors onto the span of an outside
family preserves outside cross correlations, splits the Gram matrix, and
adds the outside and residual span dimensions.

These are the subspace and noise-space identities used in the cyclic and
scalar-loop root-selection arguments for arXiv:1708.00029, Theorem 4.1.

Adapted and consolidated from TNLean:
* `TNLean/Algebra/ConnectedWordSpan.lean` at commit `fafb429332` (Apache-2.0)
* `TNLean/Algebra/OrthogonalNoiseDecomposition.lean` at commit `b2736b68b0` (Apache-2.0).
-/

@[expose] public section

open Module

namespace Matrix

private def skewContract {𝕜 n : Type*} [Field 𝕜]
    (f : (n → 𝕜) →ₗ[𝕜] 𝕜) : Matrix n n 𝕜 →ₗ[𝕜] (n → 𝕜) where
  toFun A i := f (fun j => A i j) - f (fun j => A j i)
  map_add' A B := by
    ext i
    change f ((fun j => A i j) + fun j => B i j) -
      f ((fun j => A j i) + fun j => B j i) = _
    simp only [map_add, Pi.add_apply]
    ring
  map_smul' c A := by
    ext i
    change f (c • fun j => A i j) - f (c • fun j => A j i) = _
    simp only [map_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sub]

private theorem skewContract_vecMulVec {𝕜 n : Type*} [Field 𝕜]
    (f : (n → 𝕜) →ₗ[𝕜] 𝕜) (x y : n → 𝕜) :
    skewContract f (vecMulVec x y) = f y • x - f x • y := by
  ext i
  change f (fun j => x i * y j) - f (fun j => x j * y i) = _
  have hCol : (fun j => x j * y i) = y i • x := by ext j; simp [mul_comm]
  rw [hCol]
  change f (x i • y) - f (y i • x) = _
  simp only [map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem connected_span_le_image_sup {𝕜 n ι : Type*} [Field 𝕜]
    (G : SimpleGraph ι) (hG : G.Preconnected) (v : ι → n → 𝕜)
    (i₀ : ι) (f : (n → 𝕜) →ₗ[𝕜] 𝕜) (hf : ∀ i, f (v i) ≠ 0)
    (W : Submodule 𝕜 (Matrix n n 𝕜))
    (hEdge : ∀ i j, G.Adj i j →
      vecMulVec (v i) (v j) ∈ W ∨ vecMulVec (v j) (v i) ∈ W) :
    Submodule.span 𝕜 (Set.range v) ≤
      W.map (skewContract f) ⊔ Submodule.span 𝕜 {v i₀} := by
  let M := W.map (skewContract f) ⊔ Submodule.span 𝕜 {v i₀}
  have hStep (i j : ι) (hij : G.Adj i j) (hi : v i ∈ M) : v j ∈ M := by
    have hDelta : f (v j) • v i - f (v i) • v j ∈ W.map (skewContract f) := by
      rcases hEdge i j hij with h | h
      · exact ⟨vecMulVec (v i) (v j), h, skewContract_vecMulVec f _ _⟩
      · have h' : f (v i) • v j - f (v j) • v i ∈ W.map (skewContract f) :=
          ⟨vecMulVec (v j) (v i), h, skewContract_vecMulVec f _ _⟩
        simpa only [neg_sub] using (W.map (skewContract f)).neg_mem h'
    have hDeltaM : f (v j) • v i - f (v i) • v j ∈ M :=
      (show W.map (skewContract f) ≤ M from le_sup_left) hDelta
    have hSub := M.sub_mem (M.smul_mem (f (v j)) hi) hDeltaM
    have hScaled : f (v i) • v j ∈ M := by
      convert hSub using 1
      abel
    exact (Submodule.smul_mem_iff M (hf i)).mp hScaled
  have hReach (i j : ι) (hij : G.Reachable i j) : v i ∈ M → v j ∈ M := by
    obtain ⟨p⟩ := hij
    induction p with
    | nil => exact id
    | @cons i j k hij p ih => exact fun hi => ih (hStep i j hij hi)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  have hBase : v i₀ ∈ M :=
    (show Submodule.span 𝕜 {v i₀} ≤ M from le_sup_right)
      (Submodule.subset_span (by simp))
  exact hReach i₀ i (hG i₀ i) hBase

private theorem connected_span_finrank_le_image_add_one {𝕜 n ι : Type*}
    [Field 𝕜] [Finite n]
    (G : SimpleGraph ι) (hG : G.Preconnected) (v : ι → n → 𝕜)
    (i₀ : ι) (f : (n → 𝕜) →ₗ[𝕜] 𝕜) (hf : ∀ i, f (v i) ≠ 0)
    (W : Submodule 𝕜 (Matrix n n 𝕜))
    (hEdge : ∀ i j, G.Adj i j →
      vecMulVec (v i) (v j) ∈ W ∨ vecMulVec (v j) (v i) ∈ W) :
    finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) ≤
      finrank 𝕜 (W.map (skewContract f)) + 1 := by
  have hv : v i₀ ≠ 0 := fun h => hf i₀ (by simp [h])
  have h := Submodule.finrank_mono (connected_span_le_image_sup G hG v i₀ f hf W hEdge)
  have hSup := Submodule.finrank_add_le_finrank_add_finrank
    (W.map (skewContract f)) (Submodule.span 𝕜 {v i₀})
  rw [finrank_span_singleton hv] at hSup
  exact h.trans hSup

private theorem range_restrict_skewContract {𝕜 n : Type*} [Field 𝕜]
    (f : (n → 𝕜) →ₗ[𝕜] 𝕜) (W : Submodule 𝕜 (Matrix n n 𝕜)) :
    LinearMap.range ((skewContract f).comp W.subtype) = W.map (skewContract f) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

/-- A connected graph of nonzero coefficient vectors bounds the dimension
of their span by the dimension of its oriented outer-product space plus
one. The functional is explicitly assumed nonzero on every coefficient;
this is the path-space ingredient for arXiv:1708.00029, Theorem 4.1. -/
theorem finrank_span_le_wordSpace_add_one {𝕜 n ι : Type*} [Field 𝕜] [Finite n]
    (G : SimpleGraph ι) (hG : G.Preconnected) (v : ι → n → 𝕜)
    (i₀ : ι) (f : (n → 𝕜) →ₗ[𝕜] 𝕜) (hf : ∀ i, f (v i) ≠ 0)
    (W : Submodule 𝕜 (Matrix n n 𝕜))
    (hEdge : ∀ i j, G.Adj i j →
      vecMulVec (v i) (v j) ∈ W ∨ vecMulVec (v j) (v i) ∈ W) :
    finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) ≤ finrank 𝕜 W + 1 := by
  have hSpan := connected_span_finrank_le_image_add_one G hG v i₀ f hf W hEdge
  have hRank := ((skewContract f).comp W.subtype).finrank_range_add_finrank_ker
  rw [range_restrict_skewContract] at hRank
  omega

/-- A diagonal outer product in a connected coefficient graph removes the
extra dimension in the word-space bound. This is the scalar-loop rank
comparison used in the paper argument for arXiv:1708.00029, Theorem 4.1;
the whole-channel root selector is a separate assertion. -/
theorem finrank_span_le_wordSpace_of_diagonal {𝕜 n ι : Type*}
    [Field 𝕜] [Finite n]
    (G : SimpleGraph ι) (hG : G.Preconnected) (v : ι → n → 𝕜)
    (i₀ : ι) (f : (n → 𝕜) →ₗ[𝕜] 𝕜) (hf : ∀ i, f (v i) ≠ 0)
    (W : Submodule 𝕜 (Matrix n n 𝕜))
    (hEdge : ∀ i j, G.Adj i j →
      vecMulVec (v i) (v j) ∈ W ∨ vecMulVec (v j) (v i) ∈ W)
    (hLoop : vecMulVec (v i₀) (v i₀) ∈ W) :
    finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) ≤ finrank 𝕜 W := by
  classical
  have hv : v i₀ ≠ 0 := fun h => hf i₀ (by simp [h])
  obtain ⟨j, hj⟩ : ∃ j, v i₀ j ≠ 0 := by
    simpa only [ne_eq, funext_iff, Pi.zero_apply, not_forall] using hv
  have hOuter : vecMulVec (v i₀) (v i₀) ≠ 0 := by
    intro h
    have hjj := congrArg (fun A : Matrix n n 𝕜 => A j j) h
    exact mul_ne_zero hj hj (by simpa [vecMulVec_apply] using hjj)
  let r := (skewContract f).comp W.subtype
  let z : W := ⟨vecMulVec (v i₀) (v i₀), hLoop⟩
  have hz : z ≠ 0 := fun h => hOuter (congrArg Subtype.val h)
  have hKer : z ∈ LinearMap.ker r := by
    change skewContract f (vecMulVec (v i₀) (v i₀)) = 0
    rw [skewContract_vecMulVec, sub_self]
  have hKerNe : LinearMap.ker r ≠ ⊥ := by
    intro h
    exact hz (by simpa only [h, Submodule.mem_bot] using hKer)
  have hDim : 1 ≤ finrank 𝕜 (LinearMap.ker r) :=
    Submodule.one_le_finrank_iff.mpr hKerNe
  have hSpan := connected_span_finrank_le_image_add_one G hG v i₀ f hf W hEdge
  have hRank := r.finrank_range_add_finrank_ker
  rw [range_restrict_skewContract] at hRank
  omega

/-- Over an infinite field, nonzero coefficients on a finite connected
graph admit the word-space bound without supplying a functional. This is
the finite coefficient case of the path comparison used for
arXiv:1708.00029, Theorem 4.1. -/
theorem finrank_span_le_wordSpace_add_one_of_nonzero {𝕜 n ι : Type*}
    [Field 𝕜] [Infinite 𝕜] [Finite n] [Finite ι]
    (G : SimpleGraph ι) (hG : G.Preconnected) (v : ι → n → 𝕜)
    (i₀ : ι) (hv : ∀ i, v i ≠ 0) (W : Submodule 𝕜 (Matrix n n 𝕜))
    (hEdge : ∀ i j, G.Adj i j →
      vecMulVec (v i) (v j) ∈ W ∨ vecMulVec (v j) (v i) ∈ W) :
    finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) ≤ finrank 𝕜 W + 1 := by
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := 𝕜) v hv
  exact finrank_span_le_wordSpace_add_one G hG v i₀ f hf W hEdge

/-- Over an infinite field, a finite connected coefficient graph with a
diagonal outer product gives the word-space bound without a functional
hypothesis. This is the scalar-loop comparison in the paper argument for
arXiv:1708.00029, Theorem 4.1; it is not a whole-channel selector. -/
theorem finrank_span_le_wordSpace_of_diagonal_of_nonzero {𝕜 n ι : Type*}
    [Field 𝕜] [Infinite 𝕜] [Finite n] [Finite ι]
    (G : SimpleGraph ι) (hG : G.Preconnected) (v : ι → n → 𝕜)
    (i₀ : ι) (hv : ∀ i, v i ≠ 0) (W : Submodule 𝕜 (Matrix n n 𝕜))
    (hEdge : ∀ i j, G.Adj i j →
      vecMulVec (v i) (v j) ∈ W ∨ vecMulVec (v j) (v i) ∈ W)
    (hLoop : vecMulVec (v i₀) (v i₀) ∈ W) :
    finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) ≤ finrank 𝕜 W := by
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := 𝕜) v hv
  exact finrank_span_le_wordSpace_of_diagonal G hG v i₀ f hf W hEdge hLoop

end Matrix

namespace KrausNoise

private theorem span_finrank_split {𝕜 E α β : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (u : α → E) (v v₀ v₁ : β → E)
    (hSum : ∀ j, v j = v₀ j + v₁ j)
    (h₀ : ∀ j, v₀ j ∈ Submodule.span 𝕜 (Set.range u))
    (h₁ : ∀ j, v₁ j ∈ (Submodule.span 𝕜 (Set.range u))ᗮ) :
    finrank 𝕜 (Submodule.span 𝕜 (Set.range (Sum.elim u v))) =
      finrank 𝕜 (Submodule.span 𝕜 (Set.range u)) +
        finrank 𝕜 (Submodule.span 𝕜 (Set.range v₁)) := by
  let W := Submodule.span 𝕜 (Set.range u)
  let R := Submodule.span 𝕜 (Set.range v₁)
  let T := Submodule.span 𝕜 (Set.range (Sum.elim u v))
  let _ : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  have hWT : W ≤ T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hRT : R ≤ T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hEq : v₁ j = v j - v₀ j := by rw [hSum j]; abel
    rw [hEq]
    exact T.sub_mem (Submodule.subset_span ⟨Sum.inr j, rfl⟩) (hWT (h₀ j))
  have hSpan : T = W ⊔ R := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i | j, rfl⟩
      · exact (show W ≤ W ⊔ R from le_sup_left) (Submodule.subset_span ⟨i, rfl⟩)
      · change v j ∈ W ⊔ R
        rw [hSum j]
        exact (W ⊔ R).add_mem ((show W ≤ W ⊔ R from le_sup_left) (h₀ j))
          ((show R ≤ W ⊔ R from le_sup_right) (Submodule.subset_span ⟨j, rfl⟩))
    · exact sup_le hWT hRT
  have hRorth : R ≤ Wᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact h₁ j
  have hDisjoint : Disjoint W R := W.isCompl_orthogonal.disjoint.mono_right hRorth
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq W R
  rw [hDisjoint.eq_bot, finrank_bot, add_zero] at hDim
  change finrank 𝕜 T = finrank 𝕜 W + finrank 𝕜 R
  rw [hSpan]
  exact hDim

/-- Projecting middle-block coefficient vectors onto the outside noise
span preserves the outside cross correlations and separates an
orthogonal residual Gram matrix. The dimensions add exactly. This is
the noise decomposition used in the written cyclic selection argument
for arXiv:1708.00029, Theorem 4.1; the completely positive channel
construction from these identities remains a separate obligation. -/
theorem exists_orthogonal_noise_decomposition {𝕜 E α β : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (u : α → E) (v : β → E) :
    ∃ v₀ v₁ : β → E,
      (∀ j, v j = v₀ j + v₁ j) ∧
      (∀ j, v₀ j ∈ Submodule.span 𝕜 (Set.range u)) ∧
      (∀ j, v₁ j ∈ (Submodule.span 𝕜 (Set.range u))ᗮ) ∧
      (∀ i j, inner 𝕜 (u i) (v j) = inner 𝕜 (u i) (v₀ j)) ∧
      (∀ i j, inner 𝕜 (v i) (v j) =
        inner 𝕜 (v₀ i) (v₀ j) + inner 𝕜 (v₁ i) (v₁ j)) ∧
      finrank 𝕜 (Submodule.span 𝕜 (Set.range (Sum.elim u v))) =
        finrank 𝕜 (Submodule.span 𝕜 (Set.range u)) +
          finrank 𝕜 (Submodule.span 𝕜 (Set.range v₁)) := by
  let W := Submodule.span 𝕜 (Set.range u)
  let _ : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  let v₀ : β → E := fun j => W.starProjection (v j)
  let v₁ : β → E := fun j => v j - v₀ j
  have hSum (j : β) : v j = v₀ j + v₁ j := by dsimp only [v₁]; abel
  have h₀ (j : β) : v₀ j ∈ W := W.starProjection_apply_mem (v j)
  have h₁ (j : β) : v₁ j ∈ Wᗮ := W.sub_starProjection_mem_orthogonal (v j)
  have hCross (i j : β) : inner 𝕜 (v₀ i) (v₁ j) = 0 := h₁ j (v₀ i) (h₀ i)
  have hCross' (i j : β) : inner 𝕜 (v₁ i) (v₀ j) = 0 :=
    inner_eq_zero_symm.mpr (hCross j i)
  refine ⟨v₀, v₁, hSum, h₀, h₁, ?_, ?_, span_finrank_split u v v₀ v₁ hSum h₀ h₁⟩
  · intro i j
    have hZero : inner 𝕜 (u i) (v₁ j) = 0 :=
      h₁ j (u i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [hSum j, inner_add_right, hZero, add_zero]
  · intro i j
    rw [hSum i, hSum j]
    simp only [inner_add_left, inner_add_right, hCross, hCross', add_zero, zero_add]

end KrausNoise
