/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Prod
public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
import QICLean.Spectral.LowEnergy.Basis.OffDiagonal
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Compressions to subspaces and spectral splits

Hastings, arXiv:cond-mat/0508554v3, lines 1695–1708, refines a basis of a ground space by
splitting the spectrum of one compression and compressing the remaining operators to each part.
This file works with an arbitrary closed subspace of an inner product space.

* `subspaceCompression`, `subspaceExtension`: the compression `P B P` to a subspace and its
  extension by zero; `exists_orthonormalBasis_orthogonal_sum`: bases of orthogonal parts combine.
* `basisSplitProjection`, `norm_basisSplitProjection_cross_le_commutator`: the projection onto
  the eigenvectors below a threshold and the bound of its cross blocks by commutators.
* `exists_selfAdjoint_spectral_split`, `exists_family_spectral_split`: a split at a gap of size
  at least the spread divided by the dimension, and `norm_commutator_compression_le_kernel`.

Moved from TNLean (`e113e005`): `TNLean/Lattice/LowEnergyBasisRefinement.lean` and
`LowEnergyBasisSpectralSplit.lean`. Changes: namespace `LowEnergyBasis`.
-/

@[expose] public section

noncomputable section

section Refinement

open scoped InnerProductSpace

namespace LowEnergyBasis

variable {𝕜 E α β : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype α] [Fintype β]

noncomputable local instance (K : Submodule 𝕜 E) : InnerProductSpace 𝕜 K := K.innerProductSpace

/-- Compression to a subspace, acting on that subspace itself. Hastings,
arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1695–1708. -/
noncomputable def subspaceCompression (K : Submodule 𝕜 E) (A : E →L[𝕜] E) : K →L[𝕜] K :=
  K.orthogonalProjectionOnto.comp (A.comp K.subtypeL)

/-- Extension by zero from a subspace to the ambient space. This identifies the compressed
operators occurring in Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1695–1708. -/
noncomputable def subspaceExtension (K : Submodule 𝕜 E) (A : K →L[𝕜] K) : E →L[𝕜] E :=
  K.subtypeL.comp (A.comp K.orthogonalProjectionOnto)

@[simp]
theorem coe_subspaceCompression_apply (K : Submodule 𝕜 E) (A : E →L[𝕜] E) (x : K) :
    (subspaceCompression K A x : E) = K.starProjection (A x) := rfl

@[simp]
theorem subspaceExtension_coe_apply (K : Submodule 𝕜 E) (A : K →L[𝕜] K) (x : K) :
    subspaceExtension K A x = (A x : E) := by
  simp [subspaceExtension]

@[simp]
theorem inner_subspaceCompression_right (K : Submodule 𝕜 E) (A : E →L[𝕜] E) (x y : K) :
    ⟪x, subspaceCompression K A y⟫_𝕜 = ⟪(x : E), A y⟫_𝕜 :=
  K.inner_orthogonalProjectionOnto_eq_of_mem_left x (A y)

@[simp]
theorem inner_subspaceCompression_left (K : Submodule 𝕜 E) (A : E →L[𝕜] E) (x y : K) :
    ⟪subspaceCompression K A x, y⟫_𝕜 = ⟪A x, (y : E)⟫_𝕜 :=
  K.inner_orthogonalProjectionOnto_eq_of_mem_right y (A x)

/-- Compression does not increase the operator norm. Hastings,
arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1695–1708. -/
theorem norm_subspaceCompression_le (K : Submodule 𝕜 E) (A : E →L[𝕜] E) :
    ‖subspaceCompression K A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact (K.norm_orthogonalProjectionOnto_apply_le (A x)).trans (A.le_opNorm x.val)

/-- Extending by zero preserves the operator norm. Hastings,
arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1695–1708. -/
theorem norm_subspaceExtension (K : Submodule 𝕜 E) (A : K →L[𝕜] K) :
    ‖subspaceExtension K A‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    calc ‖subspaceExtension K A x‖ ≤ ‖A‖ * ‖K.orthogonalProjectionOnto x‖ := A.le_opNorm _
      _ ≤ ‖A‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h := (subspaceExtension K A).le_opNorm x.val
    simpa only [subspaceExtension_coe_apply, Submodule.norm_coe] using h

@[simp]
theorem subspaceExtension_compression (K : Submodule 𝕜 E) (A : E →L[𝕜] E) :
    subspaceExtension K (subspaceCompression K A) = K.starProjection * A * K.starProjection := rfl

@[simp]
theorem subspaceExtension_mul (K : Submodule 𝕜 E) (A B : K →L[𝕜] K) :
    subspaceExtension K (A * B) = subspaceExtension K A * subspaceExtension K B := by
  ext x
  simp [subspaceExtension]

@[simp]
theorem subspaceExtension_sub (K : Submodule 𝕜 E) (A B : K →L[𝕜] K) :
    subspaceExtension K (A - B) = subspaceExtension K A - subspaceExtension K B := by
  ext x
  rfl

/-- Compression preserves symmetry of the inner-product pairing. Hastings,
arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1695–1708. -/
theorem isSymmetric_subspaceCompression (K : Submodule 𝕜 E) (A : E →L[𝕜] E)
    (hA : A.toLinearMap.IsSymmetric) : (subspaceCompression K A).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪subspaceCompression K A x, y⟫_𝕜 = ⟪x, subspaceCompression K A y⟫_𝕜
  rw [inner_subspaceCompression_left, inner_subspaceCompression_right]
  exact hA x.val y.val

/-- A compressed self-adjoint operator is self-adjoint on the subspace. Hastings,
arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1695–1708. -/
theorem isSelfAdjoint_subspaceCompression (K : Submodule 𝕜 E)
    [CompleteSpace E] [CompleteSpace K] (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (subspaceCompression K A) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isSymmetric_subspaceCompression K A hA.isSymmetric)

/-- Norm equality identifying a commutator on a subspace with its extension to the
ambient space. Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1695–1708. -/
theorem norm_subspaceCompression_commutator (K : Submodule 𝕜 E) (A B : E →L[𝕜] E) :
    ‖subspaceCompression K A * subspaceCompression K B -
        subspaceCompression K B * subspaceCompression K A‖ =
      ‖(K.starProjection * A * K.starProjection) * (K.starProjection * B * K.starProjection) -
        (K.starProjection * B * K.starProjection) * (K.starProjection * A * K.starProjection)‖ := by
  rw [← norm_subspaceExtension K (subspaceCompression K A * subspaceCompression K B -
    subspaceCompression K B * subspaceCompression K A)]
  rw [subspaceExtension_sub, subspaceExtension_mul, subspaceExtension_mul,
    subspaceExtension_compression, subspaceExtension_compression]

/-- Orthonormal bases on a subspace and its orthogonal complement combine without changing
their vectors. This is the basis refinement step of Hastings,
arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1695–1708. -/
theorem exists_orthonormalBasis_orthogonal_sum (K : Submodule 𝕜 E)
    (u : OrthonormalBasis α 𝕜 K) (v : OrthonormalBasis β 𝕜 Kᗮ) :
    ∃ b : OrthonormalBasis (α ⊕ β) 𝕜 E,
      (∀ a, b (Sum.inl a) = (u a : E)) ∧ (∀ c, b (Sum.inr c) = (v c : E)) := by
  classical
  let e := K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal
  let b := (u.toBasis.prod v.toBasis).map e
  have hl (a : α) : b (Sum.inl a) = (u a : E) := by
    simp [b, e, Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl']
  have hr (c : β) : b (Sum.inr c) = (v c : E) := by
    simp [b, e, Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl']
  have horth : Orthonormal 𝕜 b := by
    rw [orthonormal_iff_ite]
    intro a c
    rcases a with a | a <;> rcases c with c | c
    · simpa only [hl, Sum.inl.injEq, Submodule.coe_inner] using
        (orthonormal_iff_ite.mp u.orthonormal a c)
    · simp only [hl, hr, Sum.inl_ne_inr, ↓reduceIte]
      exact (K.mem_orthogonal _).mp (v c).property _ (u a).property
    · simp only [hl, hr, Sum.inr_ne_inl, ↓reduceIte]
      exact (K.mem_orthogonal' _).mp (v a).property _ (u c).property
    · simpa only [hr, Sum.inr.injEq, Submodule.coe_inner] using
        (orthonormal_iff_ite.mp v.orthonormal a c)
  refine ⟨b.toOrthonormalBasis horth, ?_, ?_⟩
  · simpa only [Module.Basis.coe_toOrthonormalBasis] using hl
  · simpa only [Module.Basis.coe_toOrthonormalBasis] using hr

/-- The same combined basis with finite-dimensional indices. The displayed equivalence
identifies each basis vector with its original vector on one of the two summands.
Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1695–1708. -/
theorem exists_orthonormalBasis_orthogonal_sum_fin (K : Submodule 𝕜 E)
    (u : OrthonormalBasis α 𝕜 K) (v : OrthonormalBasis β 𝕜 Kᗮ) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
      (e : Fin (Module.finrank 𝕜 E) ≃ α ⊕ β),
      ∀ a, b a = Sum.elim (fun c => (u c : E)) (fun c => (v c : E)) (e a) := by
  classical
  obtain ⟨b, hl, hr⟩ := exists_orthonormalBasis_orthogonal_sum K u v
  let e : α ⊕ β ≃ Fin (Module.finrank 𝕜 E) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b.toBasis).symm
  refine ⟨b.reindex e, e.symm, fun a => ?_⟩
  rw [OrthonormalBasis.reindex_apply]
  cases h : e.symm a with
  | inl c => exact hl c
  | inr c => exact hr c

/-- A matrix element between complementary orthogonal subspaces is bounded by the norm
of the corresponding cross compression. Hastings, arXiv:cond-mat/0508554v3,
`proj3new.tex`, lines 1695–1708. -/
theorem norm_inner_subspace_cross_le (K : Submodule 𝕜 E) (A : E →L[𝕜] E)
    (x : K) (y : Kᗮ) :
    ‖⟪(x : E), A y⟫_𝕜‖ ≤ ‖K.starProjection * A * Kᗮ.starProjection‖ * ‖x‖ * ‖y‖ := by
  have heq : ⟪(x : E), (K.starProjection * A * Kᗮ.starProjection) y⟫_𝕜 =
      ⟪(x : E), A y⟫_𝕜 := by
    change ⟪(x : E), K.starProjection (A (Kᗮ.starProjection y))⟫_𝕜 = _
    rw [Kᗮ.starProjection_mem_subspace_eq_self y, ← K.inner_starProjection_left_eq_right,
      K.starProjection_mem_subspace_eq_self x]
  rw [← heq]
  calc _ ≤ ‖x‖ * ‖(K.starProjection * A * Kᗮ.starProjection) y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖K.starProjection * A * Kᗮ.starProjection‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left
        ((K.starProjection * A * Kᗮ.starProjection).le_opNorm y.val) (norm_nonneg _)
    _ = _ := by ring

/-- Matrix-element bounds on the two subspaces and their cross compression combine in
the orthonormal basis formed from the two chosen bases. This retains all three errors in
the recursion of Hastings, arXiv:cond-mat/0508554v3, `proj3new.tex`, lines 1695–1708. -/
theorem norm_inner_le_of_orthogonal_sum (K : Submodule 𝕜 E)
    (u : OrthonormalBasis α 𝕜 K) (v : OrthonormalBasis β 𝕜 Kᗮ)
    (b : OrthonormalBasis (α ⊕ β) 𝕜 E)
    (hl : ∀ a, b (Sum.inl a) = (u a : E)) (hr : ∀ c, b (Sum.inr c) = (v c : E))
    (A : E →L[𝕜] E) (hA : A.toLinearMap.IsSymmetric) {L R X : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hX : 0 ≤ X)
    (hu : ∀ a c, a ≠ c → ‖⟪u a, subspaceCompression K A (u c)⟫_𝕜‖ ≤ L)
    (hv : ∀ a c, a ≠ c → ‖⟪v a, subspaceCompression Kᗮ A (v c)⟫_𝕜‖ ≤ R)
    (hcross : ‖K.starProjection * A * Kᗮ.starProjection‖ ≤ X)
    {a c : α ⊕ β} (hac : a ≠ c) : ‖⟪b a, A (b c)⟫_𝕜‖ ≤ L + R + X := by
  rcases a with a | a <;> rcases c with c | c
  · rw [hl, hl]
    have h := hu a c (fun h => hac (congrArg Sum.inl h))
    rw [inner_subspaceCompression_right] at h
    linarith
  · rw [hl, hr]
    have h := norm_inner_subspace_cross_le K A (u a) (v c)
    simp only [u.orthonormal.1 a, v.orthonormal.1 c, mul_one] at h
    linarith
  · rw [hr, hl, norm_inner_symm]
    have heq : ⟪A (u c), (v a : E)⟫_𝕜 = ⟪(u c : E), A (v a)⟫_𝕜 := hA (u c).val (v a).val
    rw [heq]
    have h := norm_inner_subspace_cross_le K A (u c) (v a)
    simp only [u.orthonormal.1 c, v.orthonormal.1 a, mul_one] at h
    linarith
  · rw [hr, hr]
    have h := hv a c (fun h => hac (congrArg Sum.inr h))
    rw [inner_subspaceCompression_right] at h
    linarith

end LowEnergyBasis

end Refinement

section SpectralSplit

open scoped InnerProductSpace

namespace LowEnergyBasis

section Compression

variable {A : Type*} [NormedRing A]

/-- The commutator of two compressions includes two cross terms.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem commutator_compression_eq (P B C : A) (hP : P * P = P) :
    P * B * P * (P * C * P) - P * C * P * (P * B * P) =
      P * (B * C - C * B) * P -
        (P * B * (1 - P)) * ((1 - P) * C * P) +
        (P * C * (1 - P)) * ((1 - P) * B * P) := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    noncomm_ring [hP]
  have h1 : P * B * P * (P * C * P) = P * B * (P * P) * C * P := by
    simp only [mul_assoc]
  have h2 : P * C * P * (P * B * P) = P * C * (P * P) * B * P := by
    simp only [mul_assoc]
  rw [h1, h2, hP]
  have h3 : (P * B * (1 - P)) * ((1 - P) * C * P) =
      P * B * ((1 - P) * (1 - P)) * C * P := by simp only [mul_assoc]
  have h4 : (P * C * (1 - P)) * ((1 - P) * B * P) =
      P * C * ((1 - P) * (1 - P)) * B * P := by simp only [mul_assoc]
  rw [h3, h4, hQ]
  noncomm_ring

/-- A contraction compression does not increase the operator norm.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem norm_compression_le (P B : A) (hP : ‖P‖ ≤ 1) : ‖P * B * P‖ ≤ ‖B‖ := by
  calc ‖P * B * P‖ ≤ ‖P‖ * ‖B‖ * ‖P‖ := norm_mul₃_le
    _ ≤ 1 * ‖B‖ * 1 := by gcongr
    _ = ‖B‖ := by ring

/-- A scalar centre contributes no cross-block operator. The hypothesis `P c Q = 0`
is satisfied by scalar multiples of the identity for orthogonal projections.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem norm_crossBlock_le_of_center (P Q B c : A) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (hc : P * c * Q = 0) {ρ : ℝ} (hB : ‖B - c‖ ≤ ρ) : ‖P * B * Q‖ ≤ ρ := by
  have hid : P * (B - c) * Q = P * B * Q := by
    rw [mul_sub, sub_mul, hc, sub_zero]
  rw [← hid]
  calc ‖P * (B - c) * Q‖ ≤ ‖P‖ * ‖B - c‖ * ‖Q‖ := norm_mul₃_le
    _ ≤ 1 * ‖B - c‖ * 1 := by gcongr
    _ ≤ ρ := by simpa using hB

/-- The two cross terms bound the change in a compressed commutator.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem norm_commutator_compression_le (P B C : A) (hPP : P * P = P)
    (hP : ‖P‖ ≤ 1) :
    ‖P * B * P * (P * C * P) - P * C * P * (P * B * P)‖ ≤
      ‖B * C - C * B‖ + ‖P * B * (1 - P)‖ * ‖(1 - P) * C * P‖ +
        ‖P * C * (1 - P)‖ * ‖(1 - P) * B * P‖ := by
  rw [commutator_compression_eq P B C hPP]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (norm_compression_le _ _ hP) (norm_mul_le _ _)))
    (norm_mul_le _ _))

end Compression

/-- Combining a spectral-spread bound and a commutator bound eliminates the spread
from the cross-block estimate. Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem le_sqrt_mul_of_le_spread {x ρ C f : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hf : 0 ≤ f) (hspread : x ≤ ρ) (hcomm : ρ * x ≤ C * f ^ 2) :
    x ≤ Real.sqrt C * f := by
  have hsq : x ^ 2 ≤ (Real.sqrt C * f) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]
    linarith [mul_le_mul_of_nonneg_right hspread hx]
  exact (pow_le_pow_iff_left₀ hx (mul_nonneg (Real.sqrt_nonneg _) hf) two_ne_zero).mp hsq

/-- The triangle inequality preserves exponential decay through the anchor of a split.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem exp_dist_half_mul_le {ι : Type*} [PseudoMetricSpace ι] {γ : ℝ}
    (hγ : 0 ≤ γ) (i j k : ι) :
    Real.exp (-(γ * dist i j) / 2) * Real.exp (-(γ * dist j k) / 2) ≤
      Real.exp (-(γ * dist i k) / 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (dist_triangle i j k) hγ]

/-- Compressing after a spectral split preserves a uniform exponential commutator
estimate, with half the decay rate. Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem norm_commutator_compression_le_exp {A ι : Type*} [NormedRing A]
    [PseudoMetricSpace ι] (P : A) (hPP : P * P = P) (hP : ‖P‖ ≤ 1)
    (B : ι → A) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {C D γ : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hγ : 0 ≤ γ) (j : ι)
    (hcomm : ∀ i k, ‖B i * B k - B k * B i‖ ≤
      C * w i * w k * Real.exp (-(γ * dist i k)))
    (hcross : ∀ i, ‖P * B i * (1 - P)‖ ≤
      D * w i * Real.exp (-(γ * dist i j) / 2))
    (hcross' : ∀ i, ‖(1 - P) * B i * P‖ ≤
      D * w i * Real.exp (-(γ * dist i j) / 2)) (i k : ι) :
    ‖P * B i * P * (P * B k * P) - P * B k * P * (P * B i * P)‖ ≤
      (C + 2 * D ^ 2) * w i * w k * Real.exp (-(γ * dist i k) / 2) := by
  have hprod (a b : ι) :
      ‖P * B a * (1 - P)‖ * ‖(1 - P) * B b * P‖ ≤
        D ^ 2 * w a * w b * Real.exp (-(γ * dist a b) / 2) := by
    have hwa := hw a
    have hwb := hw b
    calc
      _ ≤ (D * w a * Real.exp (-(γ * dist a j) / 2)) *
          (D * w b * Real.exp (-(γ * dist b j) / 2)) :=
        mul_le_mul (hcross a) (hcross' b) (norm_nonneg _) (by positivity)
      _ = (D ^ 2 * w a * w b) *
          (Real.exp (-(γ * dist a j) / 2) * Real.exp (-(γ * dist j b) / 2)) := by
        rw [dist_comm b j]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_dist_half_mul_le hγ a j b) (by positivity)
  have hwi := hw i
  have hwk := hw k
  have hdecay : Real.exp (-(γ * dist i k)) ≤ Real.exp (-(γ * dist i k) / 2) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_nonneg hγ (dist_nonneg (x := i) (y := k))]
  have hc := (hcomm i k).trans
    (mul_le_mul_of_nonneg_left hdecay (by positivity : 0 ≤ C * w i * w k))
  have h1 := hprod i k
  have h2 := hprod k i
  rw [dist_comm k i] at h2
  exact (norm_commutator_compression_le P (B i) (B k) hPP hP).trans (by linarith)

/-- An adjacent gap is at least the total spread divided by the number of gaps.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem exists_spread_div_le_adjacent_gap (r : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ k < n, (r 0 - r n) / n ≤ r k - r (k + 1) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨k, hk, hgap⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.mpr hn.ne')
    (f := fun _ ↦ (r 0 - r n) / n)
    (g := fun k ↦ r k - r (k + 1)) (by
      rw [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact le_of_eq (mul_div_cancel₀ _ hnR))
  exact ⟨k, Finset.mem_range.mp hk, hgap⟩

/-- The adjacent-gap estimate for a finite ordered spectrum.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem exists_adjacent_gap_fin {n : ℕ} (hn : 0 < n) (r : Fin (n + 1) → ℝ) :
    ∃ k : Fin n, (r 0 - r (Fin.last n)) / n ≤ r k.castSucc - r k.succ := by
  let g : ℕ → ℝ := fun k ↦ r ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩
  obtain ⟨k, hk, hgap⟩ := exists_spread_div_le_adjacent_gap g hn
  refine ⟨⟨k, hk⟩, ?_⟩
  simpa [g, Fin.last, Nat.min_eq_left (Nat.le_of_lt hk),
    Nat.min_eq_left (Nat.succ_le_of_lt hk)] using hgap

/-- An antitone nonconstant spectrum admits a nontrivial binary split whose cross
spectral gaps are at least the spread divided by the dimension minus one.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem exists_antitone_spectral_split {n : ℕ} (hn : 0 < n)
    (r : Fin (n + 1) → ℝ) (hr : Antitone r) (hspread : r (Fin.last n) < r 0) :
    ∃ k : Fin n, 0 < (r 0 - r (Fin.last n)) / n ∧
      ∀ a b : Fin (n + 1), a.val ≤ k.val → k.val < b.val →
        (r 0 - r (Fin.last n)) / n ≤ r a - r b := by
  obtain ⟨k, hk⟩ := exists_adjacent_gap_fin hn r
  refine ⟨k, div_pos (sub_pos.mpr hspread) (by exact_mod_cast hn), ?_⟩
  intro a b ha hb
  have ha' : a ≤ k.castSucc := ha
  have hb' : k.succ ≤ b := by change k.val + 1 ≤ b.val; omega
  exact hk.trans (sub_le_sub (hr ha') (hr hb'))

section BasisProjection

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Fintype ι] [DecidableEq ι]

/-- The orthogonal projection onto selected vectors of an orthonormal basis.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
noncomputable def basisSplitProjection (b : OrthonormalBasis ι ℂ E) (s : Finset ι) :
    E →L[ℂ] E := ∑ i ∈ s, InnerProductSpace.rankOne ℂ (b i) (b i)

omit [CompleteSpace E] [DecidableEq ι] in
open Classical in
/-- The selected-basis projection is the orthogonal projection onto its span.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem basisSplitProjection_eq_starProjection (b : OrthonormalBasis ι ℂ E)
    (s : Finset ι) :
    basisSplitProjection b s = (Submodule.span ℂ (s.image b : Set E)).starProjection := by
  classical
  have h := (OrthonormalBasis.span b.orthonormal s).starProjection_eq_sum_rankOne
  unfold basisSplitProjection
  rw [← Finset.sum_coe_sort s (fun i ↦ InnerProductSpace.rankOne ℂ (b i) (b i))]
  simpa only [OrthonormalBasis.span_apply] using h.symm

omit [CompleteSpace E] [DecidableEq ι] in
/-- Spectral splitting gives a contraction projection, without an assumed norm bound.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem norm_basisSplitProjection_le (b : OrthonormalBasis ι ℂ E) (s : Finset ι) :
    ‖basisSplitProjection b s‖ ≤ 1 := by
  classical
  rw [basisSplitProjection_eq_starProjection]
  exact Submodule.starProjection_norm_le _

omit [CompleteSpace E] in
/-- The selected projection keeps exactly its recorded basis vectors.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
@[simp] theorem basisSplitProjection_apply_basis (b : OrthonormalBasis ι ℂ E)
    (s : Finset ι) (i : ι) :
    basisSplitProjection b s (b i) = if i ∈ s then b i else 0 := by
  simp [basisSplitProjection, _root_.sum_apply, InnerProductSpace.rankOne_apply,
    b.inner_eq_ite]

omit [DecidableEq ι] in
/-- The selected-basis projection is an orthogonal projection.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem isStarProjection_basisSplitProjection (b : OrthonormalBasis ι ℂ E)
    (s : Finset ι) : IsStarProjection (basisSplitProjection b s) := by
  classical
  rw [basisSplitProjection_eq_starProjection]
  exact isStarProjection_starProjection

omit [CompleteSpace E] in
/-- The remaining basis vectors span the orthogonal complementary projection.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem basisSplitProjection_compl (b : OrthonormalBasis ι ℂ E) (s : Finset ι) :
    basisSplitProjection b sᶜ = 1 - basisSplitProjection b s := by
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  change basisSplitProjection b sᶜ (b i) = (1 - basisSplitProjection b s) (b i)
  by_cases hi : i ∈ s <;> simp [hi]

omit [CompleteSpace E] in
/-- The cross-block operator is the sum of its matrix coefficients.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem basisSplitProjection_mul_mul_compl (b : OrthonormalBasis ι ℂ E)
    (s : Finset ι) (B : E →L[ℂ] E) :
    basisSplitProjection b s * B * (1 - basisSplitProjection b s) =
      ∑ a ∈ s, ∑ c ∈ sᶜ, ⟪b a, B (b c)⟫_ℂ •
        InnerProductSpace.rankOne ℂ (b a) (b c) := by
  rw [← basisSplitProjection_compl]
  have hterm (a c : ι) :
      InnerProductSpace.rankOne ℂ (b a) (b a) * B *
          InnerProductSpace.rankOne ℂ (b c) (b c) =
        ⟪b a, B (b c)⟫_ℂ • InnerProductSpace.rankOne ℂ (b a) (b c) := by
    ext x
    simp [mul_apply_eq_comp, InnerProductSpace.rankOne_apply,
      smul_smul, mul_comm]
  simp only [basisSplitProjection, Finset.sum_mul, Finset.mul_sum, hterm]
  exact Finset.sum_comm

omit [CompleteSpace E] in
/-- Separated spectral coefficients control the norm of the cross-block operator.
The dimension factor is the number of matrix coefficients across the cut.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem norm_basisSplitProjection_mul_mul_compl_le (b : OrthonormalBasis ι ℂ E)
    (s : Finset ι) (B : E →L[ℂ] E) {m : ℝ}
    (hcoeff : ∀ a ∈ s, ∀ c ∈ sᶜ, ‖⟪b a, B (b c)⟫_ℂ‖ ≤ m) :
    ‖basisSplitProjection b s * B * (1 - basisSplitProjection b s)‖ ≤
      (s.card : ℝ) * (sᶜ.card : ℝ) * m := by
  rw [basisSplitProjection_mul_mul_compl]
  calc
    _ ≤ ∑ a ∈ s, ∑ c ∈ sᶜ,
        ‖⟪b a, B (b c)⟫_ℂ • InnerProductSpace.rankOne ℂ (b a) (b c)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _a ∈ s, ∑ _c ∈ sᶜ, m := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro c hc
      simpa only [norm_smul, InnerProductSpace.norm_rankOne,
        b.orthonormal.1 a, b.orthonormal.1 c, one_mul, mul_one] using hcoeff a ha c hc
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- A separated spectral cut bounds its cross-block operator by the commutator.
Repeated eigenvalues on either side of the cut are allowed.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem norm_basisSplitProjection_cross_le_commutator {A : E →L[ℂ] E}
    (hA : IsSelfAdjoint A) (b : OrthonormalBasis ι ℂ E) (r : ι → ℝ)
    (hAv : ∀ a, A (b a) = (r a : ℂ) • b a) (s : Finset ι)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ a ∈ s, ∀ c ∈ sᶜ, δ ≤ |r a - r c|)
    (B : E →L[ℂ] E) :
    ‖basisSplitProjection b s * B * (1 - basisSplitProjection b s)‖ ≤
      (s.card : ℝ) * (sᶜ.card : ℝ) * (‖A * B - B * A‖ / δ) := by
  apply norm_basisSplitProjection_mul_mul_compl_le
  intro a ha c hc
  have hne : r a ≠ r c := by
    intro heq
    have hg := hgap a ha c hc
    rw [heq, sub_self, abs_zero] at hg
    linarith
  calc
    ‖⟪b a, B (b c)⟫_ℂ‖ ≤ ‖A * B - B * A‖ / |r a - r c| := by
      simpa only [b.orthonormal.1 a, b.orthonormal.1 c, mul_one] using
        norm_inner_le_norm_commutator_div hA B (hAv a) (hAv c) hne
    _ ≤ _ := div_le_div_of_nonneg_left (norm_nonneg _) hδ (hgap a ha c hc)

/-- A nonconstant self-adjoint operator has a nontrivial spectral projection
with a dimension-controlled commutator estimate across its two spectral blocks.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem exists_selfAdjoint_spectral_split [FiniteDimensional ℂ E]
    {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {n : ℕ} (hn : 0 < n)
    (hdim : Module.finrank ℂ E = n + 1)
    (hspread : hA.isSymmetric.eigenvalues hdim (Fin.last n) <
      hA.isSymmetric.eigenvalues hdim 0) :
    ∃ P : E →L[ℂ] E, IsStarProjection P ∧ ‖P‖ ≤ 1 ∧ ‖1 - P‖ ≤ 1 ∧
      P ≠ 0 ∧ P ≠ 1 ∧ ∀ B : E →L[ℂ] E,
        ‖P * B * (1 - P)‖ ≤
          (n : ℝ) ^ 3 * ‖A * B - B * A‖ /
            (hA.isSymmetric.eigenvalues hdim 0 -
              hA.isSymmetric.eigenvalues hdim (Fin.last n)) := by
  classical
  let b := hA.isSymmetric.eigenvectorBasis hdim
  let r := hA.isSymmetric.eigenvalues hdim
  obtain ⟨k, hδ, hcut⟩ := exists_antitone_spectral_split hn r
    (hA.isSymmetric.eigenvalues_antitone hdim) hspread
  let s : Finset (Fin (n + 1)) := Finset.univ.filter fun a ↦ a.val ≤ k.val
  have h0 : (0 : Fin (n + 1)) ∈ s := by simp [s]
  have hlast : Fin.last n ∉ s := by simp only [s, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.val_last]; omega
  refine ⟨basisSplitProjection b s, isStarProjection_basisSplitProjection b s,
    norm_basisSplitProjection_le b s, ?_, ?_, ?_, ?_⟩
  · rw [← basisSplitProjection_compl]
    exact norm_basisSplitProjection_le b sᶜ
  · intro heq
    have hvec : b 0 = 0 := by
      simpa [h0] using congrArg (fun T : E →L[ℂ] E ↦ T (b 0)) heq
    have hnorm := b.orthonormal.1 0
    rw [hvec, norm_zero] at hnorm
    norm_num at hnorm
  · intro heq
    have hvec : b (Fin.last n) = 0 := by
      have he := congrArg (fun T : E →L[ℂ] E ↦ T (b (Fin.last n))) heq
      simpa [hlast] using he.symm
    have hnorm := b.orthonormal.1 (Fin.last n)
    rw [hvec, norm_zero] at hnorm
    norm_num at hnorm
  · intro B
    have hg : ∀ a ∈ s, ∀ c ∈ sᶜ, (r 0 - r (Fin.last n)) / n ≤ |r a - r c| := by
      intro a ha c hc
      have ha' := (Finset.mem_filter.mp ha).2
      have hc' : k.val < c.val := by
        have : c ∉ s := Finset.mem_compl.mp hc
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
        exact this
      exact (hcut a c ha' hc').trans (le_abs_self _)
    have hb := norm_basisSplitProjection_cross_le_commutator hA b r
      (hA.isSymmetric.apply_eigenvectorBasis hdim) s hδ hg B
    have hs_lt : s.card < n + 1 := by
      have hss : s ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h ↦ by
        rw [h] at hlast
        exact hlast (Finset.mem_univ _)
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
    have hsc_lt : sᶜ.card < n + 1 := by
      have hss : sᶜ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h ↦ by
        have : (0 : Fin (n + 1)) ∈ sᶜ := by rw [h]; exact Finset.mem_univ _
        exact (Finset.mem_compl.mp this) h0
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
    have hs : (s.card : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hs_lt
    have hsc : (sᶜ.card : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hsc_lt
    have hd : 0 < r 0 - r (Fin.last n) := sub_pos.mpr hspread
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    calc
      _ ≤ (s.card : ℝ) * (sᶜ.card : ℝ) * (‖A * B - B * A‖ / ((r 0 - r (Fin.last n)) / n)) := hb
      _ ≤ (n : ℝ) ^ 2 * (‖A * B - B * A‖ / ((r 0 - r (Fin.last n)) / n)) := by
        gcongr
        linarith [mul_le_mul hs hsc (Nat.cast_nonneg sᶜ.card) (Nat.cast_nonneg n)]
      _ = _ := by
        dsimp only [r]
        field_simp

omit [CompleteSpace E] in
/-- A diagonal operator is bounded by the largest modulus of its diagonal entries.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem norm_le_of_diagonal_basis {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℂ E)
    (T : E →L[ℂ] E) (r : Fin (n + 1) → ℂ) (hT : ∀ a, T (b a) = r a • b a)
    {M : ℝ} (hM : 0 ≤ M) (hr : ∀ a, ‖r a‖ ≤ M) : ‖T‖ ≤ M := by
  have heq : shiftPart b T 0 = T := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro a
    change shiftPart b T 0 (b a) = T (b a)
    simp [shiftPart_apply, b.inner_eq_ite, hT, inner_smul_right]
  rw [← heq]
  apply norm_shiftPart_le b.orthonormal T 0 hM
  intro a
  simpa [hT, inner_smul_right] using hr a

/-- Subtracting the least eigenvalue leaves norm at most the full spectral spread.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem norm_sub_min_eigenvalue_le_spread [FiniteDimensional ℂ E]
    {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {n : ℕ}
    (hdim : Module.finrank ℂ E = n + 1) :
    ‖A - (hA.isSymmetric.eigenvalues hdim (Fin.last n) : ℂ) • 1‖ ≤
      hA.isSymmetric.eigenvalues hdim 0 - hA.isSymmetric.eigenvalues hdim (Fin.last n) := by
  let b := hA.isSymmetric.eigenvectorBasis hdim
  let r := hA.isSymmetric.eigenvalues hdim
  have hr := hA.isSymmetric.eigenvalues_antitone hdim
  have hlast (a : Fin (n + 1)) : r (Fin.last n) ≤ r a := hr (Fin.le_last a)
  have hfirst (a : Fin (n + 1)) : r a ≤ r 0 := hr (Fin.zero_le a)
  apply norm_le_of_diagonal_basis b _ (fun a ↦ ((r a - r (Fin.last n) : ℝ) : ℂ))
  · intro a
    have hab : A (b a) = (r a : ℂ) • b a :=
      hA.isSymmetric.apply_eigenvectorBasis hdim a
    change A (b a) - (r (Fin.last n) : ℂ) • b a =
      ((r a - r (Fin.last n) : ℝ) : ℂ) • b a
    rw [hab, Complex.ofReal_sub, sub_smul]
  · exact sub_nonneg.mpr (hfirst (Fin.last n))
  · intro a
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hlast a))]
      using sub_le_sub_right (hfirst a) (r (Fin.last n))

/-- A finite normalized Hermitian family either consists of scalars or admits a
proper spectral split with a uniform square-root commutator bound. No inverse spectral
spread occurs in the conclusion. Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem exists_family_spectral_split [FiniteDimensional ℂ E]
    {κ : Type*} [Finite κ] (B : κ → E →L[ℂ] E) (hB : ∀ i, IsSelfAdjoint (B i))
    {n : ℕ} (hn : 0 < n) (hdim : Module.finrank ℂ E = n + 1)
    {C : ℝ} (hC : 0 ≤ C) (f : κ → κ → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (hsymm : ∀ i j, f i j = f j i)
    (hcomm : ∀ i j, ‖B i * B j - B j * B i‖ ≤ C * f i j) :
    (∀ i, ∃ c : ℝ, B i = (c : ℂ) • 1) ∨
      ∃ (P : E →L[ℂ] E) (j : κ), IsStarProjection P ∧ ‖P‖ ≤ 1 ∧ ‖1 - P‖ ≤ 1 ∧
        P ≠ 0 ∧ P ≠ 1 ∧ ∀ i,
          ‖P * B i * (1 - P)‖ ≤
            Real.sqrt ((n : ℝ) ^ 3 * C) * Real.sqrt (f i j) ∧
          ‖(1 - P) * B i * P‖ ≤
            Real.sqrt ((n : ℝ) ^ 3 * C) * Real.sqrt (f i j) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  by_cases hκ : Nonempty κ
  · let _ := hκ
    let r (i : κ) := (hB i).isSymmetric.eigenvalues hdim
    let spread (i : κ) := r i 0 - r i (Fin.last n)
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ spread Finset.univ_nonempty
    have hmax (i : κ) : spread i ≤ spread j := hj i (Finset.mem_univ i)
    have hcenter (i : κ) : ‖B i - (r i (Fin.last n) : ℂ) • 1‖ ≤ spread j :=
      (norm_sub_min_eigenvalue_le_spread (hB i) hdim).trans (hmax i)
    by_cases hρ : 0 < spread j
    · right
      obtain ⟨P, hP, hPn, hQn, hP0, hP1, hcross⟩ :=
        exists_selfAdjoint_spectral_split (hB j) hn hdim (sub_pos.mp hρ)
      have hPP : P * P = P := hP.isIdempotentElem.eq
      have hbound (i : κ) : ‖P * B i * (1 - P)‖ ≤
          Real.sqrt ((n : ℝ) ^ 3 * C) * Real.sqrt (f i j) := by
        have hc : P * ((r i (Fin.last n) : ℂ) • 1) * (1 - P) = 0 := by
          ext x
          have hPx : P (P x) = P x := congrArg (fun T : E →L[ℂ] E ↦ T x) hPP
          change P ((r i (Fin.last n) : ℂ) • (x - P x)) = 0
          rw [map_smul, map_sub, hPx, sub_self, smul_zero]
        have hsmall := norm_crossBlock_le_of_center P (1 - P) (B i)
          ((r i (Fin.last n) : ℂ) • 1) hPn hQn hc (hcenter i)
        have hlarge : spread j * ‖P * B i * (1 - P)‖ ≤
            ((n : ℝ) ^ 3 * C) * f i j := by
          have h := (le_div_iff₀ hρ).mp (hcross (B i))
          have hcomm' := hcomm j i
          rw [hsymm j i] at hcomm'
          calc
            _ ≤ (n : ℝ) ^ 3 * ‖B j * B i - B i * B j‖ := by
              simpa only [mul_comm, spread, r] using h
            _ ≤ (n : ℝ) ^ 3 * (C * f i j) :=
              mul_le_mul_of_nonneg_left hcomm' (by positivity)
            _ = _ := by ring
        apply le_sqrt_mul_of_le_spread (norm_nonneg _) (by positivity) (Real.sqrt_nonneg _)
          hsmall
        simpa only [Real.sq_sqrt (hf i j)] using hlarge
      refine ⟨P, j, hP, hPn, hQn, hP0, hP1, fun i ↦ ⟨hbound i, ?_⟩⟩
      have hrev : (1 - P) * B i * P = star (P * B i * (1 - P)) := by
        simp only [star_mul, star_sub, star_one, hP.isSelfAdjoint.star_eq, (hB i).star_eq]
        simp only [mul_assoc]
      rw [hrev, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]
      exact hbound i
    · left
      intro i
      refine ⟨r i (Fin.last n), sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
      exact le_antisymm ((hcenter i).trans (le_of_not_gt hρ)) (norm_nonneg _)
  · left
    intro i
    exact (hκ ⟨i⟩).elim

end BasisProjection

/-- Compression preserves a symmetric decay kernel after taking its square root.
The multiplicative triangle inequality also covers disconnected graph metrics.
Hastings, arXiv:cond-mat/0508554v3, lines 1698–1708. -/
theorem norm_commutator_compression_le_kernel {A ι : Type*} [NormedRing A]
    (P : A) (hPP : P * P = P) (hP : ‖P‖ ≤ 1) (B : ι → A)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (f : ι → ι → ℝ)
    (hf0 : ∀ i k, 0 ≤ f i k) (hf1 : ∀ i k, f i k ≤ 1)
    (hsymm : ∀ i k, f i k = f k i)
    (htriangle : ∀ i j k, f i j * f j k ≤ f i k) (j : ι)
    (hcomm : ∀ i k, ‖B i * B k - B k * B i‖ ≤ C * f i k)
    (hcross : ∀ i, ‖P * B i * (1 - P)‖ ≤ D * Real.sqrt (f i j))
    (hcross' : ∀ i, ‖(1 - P) * B i * P‖ ≤ D * Real.sqrt (f i j)) (i k : ι) :
    ‖P * B i * P * (P * B k * P) - P * B k * P * (P * B i * P)‖ ≤
      (C + 2 * D ^ 2) * Real.sqrt (f i k) := by
  have hprod (a b : ι) :
      ‖P * B a * (1 - P)‖ * ‖(1 - P) * B b * P‖ ≤
        D ^ 2 * Real.sqrt (f a b) := by
    calc
      _ ≤ (D * Real.sqrt (f a j)) * (D * Real.sqrt (f b j)) :=
        mul_le_mul (hcross a) (hcross' b) (norm_nonneg _) (by positivity)
      _ = D ^ 2 * Real.sqrt (f a j * f j b) := by
        rw [hsymm b j, Real.sqrt_mul (hf0 a j)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (htriangle a j b)) (sq_nonneg D)
  have hc := (hcomm i k).trans
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_self_iff.mpr (hf1 i k)) hC)
  have h1 := hprod i k
  have h2 := hprod k i
  rw [hsymm k i] at h2
  exact (norm_commutator_compression_le P (B i) (B k) hPP hP).trans (by linarith)

end LowEnergyBasis

end SpectralSplit

section ConjugateCompression

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- **Compression of a conjugate by an operator fixing the subspace.** If the adjoint `U†`
leaves every vector of `K` unchanged, then `P (U W U†) P = P W P`, where `P` is the orthogonal
projection onto `K`: indeed `U† P = P`, and so `P U = P` on taking adjoints. -/
theorem Submodule.starProjection_mul_conj_mul_starProjection {K : Submodule 𝕜 E}
    [K.HasOrthogonalProjection] {U : E →L[𝕜] E} (hU : ∀ v ∈ K, U.adjoint v = v)
    (W : E →L[𝕜] E) :
    K.starProjection * (U * W * U.adjoint) * K.starProjection =
      K.starProjection * W * K.starProjection := by
  have hP : U.adjoint * K.starProjection = K.starProjection := by
    ext1 x
    exact hU _ (K.starProjection_apply_mem x)
  have hP' : K.starProjection * U = K.starProjection := by
    have hsa : K.starProjection.adjoint = K.starProjection :=
      (isSelfAdjoint_starProjection K).adjoint_eq
    have h := congrArg star hP
    simpa only [star_mul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint,
      hsa] using h
  calc K.starProjection * (U * W * U.adjoint) * K.starProjection
      = K.starProjection * U * W * (U.adjoint * K.starProjection) := by simp only [mul_assoc]
    _ = K.starProjection * W * K.starProjection := by rw [hP', hP]

end ConjugateCompression
