/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Subspace.ViableSubspaceTensor
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Weights of a vector of `W ⊗ F` along an orthonormal basis of `W`

Let `W` be a subspace of `M` and `w ∈ W ⊗ F`. Writing `w = ∑_j x_j ⊗ e_j` along an orthonormal
basis `e_j` of `F`, the positive operator `G = ∑_j |x_j⟩⟨x_j|` on `W` has an orthonormal
eigenbasis `f_k` with eigenvalues `μ_k ≥ 0`, and for every subspace `W'`
`‖P_{W' ⊗ F} w‖² = ∑_k μ_k ‖P_{W'} f_k‖²`, with `∑_k μ_k = ‖w‖²`.

The basis and the weights depend on `w` but not on `W'`. Arad, Landau, Vazirani and Vidick use
this decomposition in the proof of Lemma `l:rs` (arXiv:1602.08828v2, `local_alg_arxiv_v2.tex`,
lines 539–541): a lower bound on `‖P_{W'} f_k‖²` for the `q = dim W` vectors `f_k` gives the
same lower bound on `‖P_{W' ⊗ F} w‖² / ‖w‖²`, which accounts for the factor `q` in the failure
probability.

## Main statements

* `TensorProduct.innerSlice`: the partial inner product `a ⊗ b ↦ ⟪v, b⟫ a`.
* `TensorProduct.norm_sq_sum_tmul`: `‖∑_j y_j ⊗ e_j‖² = ∑_j ‖y_j‖²`.
* `Submodule.exists_weights_norm_sq_starProjection_tensorProd`: the decomposition above.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace
open TensorProduct Module

namespace TensorProduct

variable {𝕜 M F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [FiniteDimensional 𝕜 M]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The partial inner product `a ⊗ b ↦ ⟪v, b⟫ a` against a vector `v` of the second factor. -/
noncomputable def innerSlice (v : F) : M ⊗[𝕜] F →ₗ[𝕜] M :=
  (TensorProduct.rid 𝕜 M).toLinearMap ∘ₗ (innerₛₗ 𝕜 v).lTensor M

omit [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 F] in
theorem innerSlice_tmul (v : F) (a : M) (b : F) : innerSlice v (a ⊗ₜ[𝕜] b) = ⟪v, b⟫_𝕜 • a := by
  simp [innerSlice]

omit [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 F] in
/-- A vector of `M ⊗ F` is the sum of its slices against an orthonormal basis of `F`. -/
theorem sum_innerSlice_tmul {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 F) (w : M ⊗[𝕜] F) :
    ∑ j, innerSlice (e j) w ⊗ₜ[𝕜] e j = w := by
  induction w with
  | tmul a b =>
    simp_rw [innerSlice_tmul, smul_tmul, ← tmul_sum, e.sum_repr']
  | add z z' hz hz' =>
    simp_rw [map_add, add_tmul, Finset.sum_add_distrib, hz, hz']

omit [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 F] in
/-- `‖∑_j y_j ⊗ e_j‖² = ∑_j ‖y_j‖²` for an orthonormal basis `e_j` of `F`. -/
theorem norm_sq_sum_tmul {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 F) (y : ι → M) :
    ‖∑ j, y j ⊗ₜ[𝕜] e j‖ ^ 2 = ∑ j, ‖y j‖ ^ 2 := by
  classical
  have h : ⟪∑ j, y j ⊗ₜ[𝕜] e j, ∑ j, y j ⊗ₜ[𝕜] e j⟫_𝕜 = ∑ j, ⟪y j, y j⟫_𝕜 := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    simp_rw [inner_tmul, orthonormal_iff_ite.mp e.orthonormal]
    simp
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), h, map_sum]
  simp_rw [inner_self_eq_norm_sq (𝕜 := 𝕜)]

omit [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 F] in
theorem innerSlice_mapL_one (P : M →L[𝕜] M) (v : F) (z : M ⊗[𝕜] F) :
    innerSlice v (mapL P (1 : F →L[𝕜] F) z) = P (innerSlice v z) := by
  induction z with
  | tmul a b => simp [innerSlice_tmul]
  | add z z' hz hz' => simp only [map_add, hz, hz']

end TensorProduct

namespace Submodule

variable {𝕜 M F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [FiniteDimensional 𝕜 M]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Weights along an eigenbasis.** For `w ∈ W ⊗ F` there are an orthonormal basis `f` of `W`
and weights `μ_k ≥ 0` with `∑_k μ_k = ‖w‖²` such that `‖P_{W' ⊗ F} w‖² = ∑_k μ_k ‖P_{W'} f_k‖²`
for every subspace `W'`. Proof of Lemma `l:rs` of arXiv:1602.08828v2 (lines 539–541). -/
theorem exists_weights_norm_sq_starProjection_tensorProd (W : Submodule 𝕜 M)
    {w : M ⊗[𝕜] F} (hw : w ∈ W.tensorProd (⊤ : Submodule 𝕜 F)) :
    ∃ (f : OrthonormalBasis (Fin (finrank 𝕜 W)) 𝕜 W) (μ : Fin (finrank 𝕜 W) → ℝ),
      (∀ k, 0 ≤ μ k) ∧ ∑ k, μ k = ‖w‖ ^ 2 ∧
      ∀ W' : Submodule 𝕜 M,
        ‖(W'.tensorProd (⊤ : Submodule 𝕜 F)).starProjection w‖ ^ 2 =
          ∑ k, μ k * ‖W'.starProjection (f k : M)‖ ^ 2 := by
  classical
  set e := stdOrthonormalBasis 𝕜 F
  set x : Fin (finrank 𝕜 F) → M := fun j => innerSlice (e j) w
  -- The slices lie in `W`.
  have hPw : (W.tensorProd (⊤ : Submodule 𝕜 F)).starProjection w = w :=
    starProjection_eq_self_iff.mpr hw
  have hx : ∀ j, x j ∈ W := by
    intro j
    have : x j = W.starProjection (x j) := by
      simp only [x]
      conv_lhs => rw [← hPw]
      rw [starProjection_tensorProd, starProjection_top', innerSlice_mapL_one]
    rw [this]
    exact W.starProjection_apply_mem _
  -- The projection of `w` slice by slice.
  have hproj : ∀ W' : Submodule 𝕜 M,
      ‖(W'.tensorProd (⊤ : Submodule 𝕜 F)).starProjection w‖ ^ 2 =
        ∑ j, ‖W'.starProjection (x j)‖ ^ 2 := by
    intro W'
    conv_lhs => rw [← sum_innerSlice_tmul e w]
    rw [starProjection_tensorProd, starProjection_top', map_sum]
    simp_rw [mapL_tmul, one_apply_eq_self]
    exact norm_sq_sum_tmul e _
  -- The operator `G = ∑_j |x_j⟩⟨x_j|` on `W`.
  set xW : Fin (finrank 𝕜 F) → W := fun j => ⟨x j, hx j⟩
  set G : W →ₗ[𝕜] W := ∑ j, (InnerProductSpace.rankOne 𝕜 (xW j) (xW j)).toLinearMap
  have hG : G.IsPositive := LinearMap.isPositive_sum _ fun j _ ↦
    (InnerProductSpace.isPositive_rankOne_self (xW j)).toLinearMap
  set f := hG.isSymmetric.eigenvectorBasis rfl
  set μ := hG.isSymmetric.eigenvalues rfl
  -- Both sides are the trace of `P_{W'} G`.
  have hkey (W' : Submodule 𝕜 M) :
      ∑ j, ‖W'.starProjection (x j)‖ ^ 2 = ∑ k, μ k * ‖W'.starProjection (f k : M)‖ ^ 2 := by
    let B : W →ₗ[𝕜] W :=
      W.orthogonalProjectionOnto.toLinearMap ∘ₗ W'.starProjection.toLinearMap ∘ₗ W.subtype
    have hB (a : W) : ⟪a, B a⟫_𝕜 = ((‖W'.starProjection (a : M)‖ ^ 2 : ℝ) : 𝕜) := by
      change ⟪a, W.orthogonalProjectionOnto (W'.starProjection a)⟫_𝕜 = _
      rw [inner_orthogonalProjectionOnto_eq_of_mem_left, ← starProjection_eq_self_iff.mpr
        (W'.starProjection_apply_mem (a : M)), ← inner_starProjection_left_eq_right,
        inner_self_eq_norm_sq_to_K, starProjection_eq_self_iff.mpr (W'.starProjection_apply_mem _)]
      push_cast
      rfl
    have hl : LinearMap.trace 𝕜 W (B * G) = ∑ j, ⟪xW j, B (xW j)⟫_𝕜 := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← InnerProductSpace.trace_rankOne]
      congr 1
      ext a
      simp
    have hr : LinearMap.trace 𝕜 W (B * G) = ∑ k, (μ k : 𝕜) * ⟪f k, B (f k)⟫_𝕜 := by
      rw [LinearMap.trace_eq_sum_inner _ f]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_apply_eq_comp, hG.isSymmetric.apply_eigenvectorBasis rfl, map_smul,
        inner_smul_right]
    have h := hl.symm.trans hr
    simp only [hB] at h
    exact_mod_cast h
  refine ⟨f, μ, hG.nonneg_eigenvalues rfl, ?_, fun W' ↦ (hproj W').trans (hkey W')⟩
  have h := (hproj W).trans (hkey W)
  rw [hPw] at h
  simp only [starProjection_eq_self_iff.mpr (f _).property, Submodule.norm_coe,
    f.orthonormal.1, one_pow, mul_one] at h
  exact h.symm

end Submodule
