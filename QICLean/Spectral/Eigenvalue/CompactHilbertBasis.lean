/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith

/-!
# An eigenbasis for an injective compact symmetric operator

The eigenspaces have finite dimension, including the zero space at
eigenvalue zero. Their orthonormal bases can therefore be combined
without choosing a basis for any infinite dimensional subspace.

For the multiplicity bound it is useful to isolate a more general
fact. Only finitely many coordinates can be large anywhere on a fixed
compact subset of a Hilbert space.
-/

@[expose] public section

open Set Filter Topology Submodule Module
open scoped InnerProductSpace

universe v

variable {𝕜 : Type v} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- On a compact set of vectors only finitely many coordinates in a
Hilbert basis can exceed a fixed positive threshold in modulus. -/
theorem HilbertBasis.finite_large_coordinates {ι : Type*} (b : HilbertBasis ι 𝕜 E)
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    {i | ∃ x ∈ K, ε ≤ ‖⟪b i, x⟫_𝕜‖}.Finite := by
  obtain ⟨F, _, hf, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (ε / 2) (half_pos hε)
  have he (y : E) : {i | ε / 2 ≤ ‖⟪b i, y⟫_𝕜‖}.Finite := by
    have H := (b.summable_norm_inner_sq y).tendsto_cofinite_zero
    have hl := H.eventually (gt_mem_nhds (sq_pos_of_pos (half_pos hε)))
    exact (mem_cofinite.mp hl).subset fun i hi hh ↦
      (not_lt.mpr (pow_le_pow_left₀ (half_pos hε).le hi 2)) hh
  refine (hf.biUnion (fun y _ ↦ he y)).subset ?_
  rintro i ⟨x, hx, hi⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
  have H := norm_sub_norm_le ⟪b i, x⟫_𝕜 ⟪b i, y⟫_𝕜
  rw [← inner_sub_right] at H
  have hl := H.trans (norm_inner_le_norm (b i) (x - y))
  rw [b.orthonormal.1, one_mul, ← dist_eq_norm] at hl
  change ε / 2 ≤ ‖⟪b i, y⟫_𝕜‖
  linarith only [hi, hl, Metric.mem_ball.mp hxy]

/-- A compact symmetric operator with trivial kernel admits a Hilbert
basis of eigenvectors with nonzero eigenvalues. Above each positive
threshold in modulus, multiplicity included, there are only finitely
many entries. -/
theorem IsCompactOperator.exists_injective_eigenbasis [CompleteSpace E]
    {T : E →L[𝕜] E} (hc : IsCompactOperator T) (hs : T.toLinearMap.IsSymmetric)
    (hi : Function.Injective T) :
    ∃ (ι : Type v) (b : HilbertBasis ι 𝕜 E) (d : ι → 𝕜),
      (∀ i, T (b i) = d i • b i) ∧ (∀ i, d i ≠ 0) ∧
      ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖d i‖}.Finite := by
  classical
  let F (a : 𝕜) := End.eigenspace T.toLinearMap a
  have hdim (a : 𝕜) : FiniteDimensional 𝕜 (F a) := by
    by_cases h : a = 0
    · have h₀ : F a = ⊥ := by
        unfold F
        rw [h, End.eigenspace_zero]
        exact LinearMap.ker_eq_bot.mpr hi
      rw [h₀]
      infer_instance
    exact T.finite_dimensional_eigenspace hc a h
  let e (a : 𝕜) := stdOrthonormalBasis 𝕜 (F a)
  let ι := Σ a : 𝕜, Fin (finrank 𝕜 (F a))
  let u : ι → E := fun i ↦ (e i.1 i.2 : E)
  have hu : Orthonormal 𝕜 u :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun a ↦ (e a).orthonormal
  have hspan : (⨆ a, F a) ≤ span 𝕜 (range u) := by
    refine iSup_le fun a x hx ↦ ?_
    have H := congrArg (F a).subtype ((e a).sum_repr ⟨x, hx⟩)
    rw [map_sum] at H
    change _ = x at H
    rw [← H]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (subset_span ⟨⟨a, j⟩, rfl⟩)
  have ht : (span 𝕜 (range u))ᗮ = ⊥ :=
    eq_bot_iff.mpr ((orthogonal_le hspan).trans_eq
      (T.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs))
  let b := HilbertBasis.mkOfOrthogonalEqBot hu ht
  have he (i : ι) : T (b i) = i.1 • b i := by
    simp only [b, HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact End.mem_eigenspace_iff.mp (e i.1 i.2).property
  refine ⟨ι, b, fun i ↦ i.1, he, fun i h ↦ b.orthonormal.ne_zero i (hi ?_), ?_⟩
  · change i.1 = 0 at h
    rw [he, h, zero_smul, map_zero]
  · intro ε hε
    obtain ⟨K, hK, hTK⟩ := hc.image_closedBall_subset_compact 1
    refine (b.finite_large_coordinates hK hε).subset fun i hi ↦
      ⟨T (b i), hTK ⟨b i, by simp [b.orthonormal.1], rfl⟩, ?_⟩
    simpa [he, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1] using hi
