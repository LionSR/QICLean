/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.FixedPoint.Algebra.FullRankFixedPointAlgebra
public import QICLean.Channel.FixedPoint.DensityBlock.SupportCompressedDensityBlocks
public import QICLean.Channel.FixedPoint.DirectSum.DirectSumBlockPermutation
public import QICLean.Channel.Peripheral.Asymptotic.RecurrentInverse
public import QICLean.Channel.FixedPoint.DirectSum.DensityBlockMap
import QICLean.Channel.Peripheral.Projection.CesaroRecurrence
import QICLean.Algebra.Unitary.MatrixGramUnitary
import QICLean.Channel.FixedPoint.MeanErgodic.MeanErgodicAdjoint

/-!
# Structure of cycles

Let `T` be a positive trace-preserving map on `M_D(ℂ)` and let `X_T` be its asymptotic image, the
span of the eigenvectors with eigenvalues of modulus one. If `T` or its trace adjoint satisfies the
Schwarz inequality, then there are an isometry `W`, density matrices `σₖ`, unitaries `Vₖ`, and a
permutation `π` of the blocks preserving the dimensions `d k`, such that

`X_T = {W (⨁ₖ σₖ ⊗ Xₖ) W†}` and
`T (W (⨁ₖ σₖ ⊗ Xₖ) W†) = W (⨁ₖ σₖ ⊗ Vₖ X_{π(k)} Vₖ†) W†`.

This is Wolf's Theorem 6.16. The orthogonal complement of the range of `W` is the zero summand of
Equation (6.66), and `X_{π(k)}` is read in dimension `d k` through `d (π k) = d k`.

* If the trace adjoint of `T` is a Schwarz map, for instance if `T` is a quantum channel, the `σₖ`
  are arbitrary positive definite density matrices.
* If `T` itself is a Schwarz map, then `W` is unitary, the `σₖ` are proportional to identities, and
  `π` preserves the multiplicities as well; the asymptotic image is a star-subalgebra on which `T`
  acts as a star-automorphism.

In both cases `T` has an inverse `S` on `X_T` which is a limit of powers of `T`. Read in the block
coordinates, `T` and `S`, respectively their trace adjoints, are mutually inverse Schwarz maps of
`⨁ₖ M_{d k}(ℂ)`, hence star-automorphisms. Wolf's proof instead follows the extreme points of the
set of states, and excludes transpositions by the Schwarz inequality.

## Main definitions and results

* `IsPositiveMap.exists_peripheralSubspace_blocks_of_isSchwarzMap`: Theorem 6.16 for a Schwarz map.
* `IsPositiveMap.exists_peripheralSubspace_densityBlocks`: the version for a map whose trace adjoint
  is a Schwarz map.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 6.16 and Equations (6.66)--(6.68),
  local source `Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1597--1664.
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {D : ℕ} {T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

/-- The maps induced in block coordinates by `T` and by its inverse on the asymptotic image are
mutually inverse, and the coordinate map intertwines them with `T` and its inverse. -/
private theorem blockDynamics {A : Type*} [AddCommGroup A] [Module ℂ A]
    {S : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} {ι : A →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    {Φ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] A} (hΦ : ∀ X, Φ (ι X) = X)
    (hι : ∀ B, B ∈ T.peripheralSubspace ↔ ∃ X, B = ι X) (hST : S ∘ₗ T = T.peripheralProjection)
    (hTS : T ∘ₗ S = T.peripheralProjection) (hPS : T.peripheralProjection ∘ₗ S = S) :
    (∀ X, ι (Φ (T (ι X))) = T (ι X)) ∧ (∀ X, Φ (S (ι (Φ (T (ι X))))) = X) ∧
      ∀ X, Φ (T (ι (Φ (S (ι X))))) = X := by
  have hιΦ {B} (hB : B ∈ T.peripheralSubspace) : ι (Φ B) = B := by
    obtain ⟨X, rfl⟩ := (hι B).1 hB
    rw [hΦ]
  have hP (X) : T.peripheralProjection (ι X) = ι X :=
    T.peripheralProjection_apply_of_mem ((hι _).2 ⟨X, rfl⟩)
  have hT (X) : ι (Φ (T (ι X))) = T (ι X) :=
    hιΦ (T.map_peripheralSubspace_le ⟨_, (hι _).2 ⟨X, rfl⟩, rfl⟩)
  have hS (X) : ι (Φ (S (ι X))) = S (ι X) :=
    hιΦ (LinearMap.congr_fun hPS (ι X) ▸ T.peripheralProjection_apply_mem _)
  refine ⟨hT, fun X ↦ ?_, fun X ↦ ?_⟩
  · rw [hT, ← LinearMap.comp_apply S T, hST, hP, hΦ]
  · rw [hS, ← LinearMap.comp_apply T S, hTS, hP, hΦ]

/-- **Wolf Theorem 6.16 (structure of cycles).** Let `T` be a positive trace-preserving map which
satisfies the Schwarz inequality. Then there are a unitary `W` from `⨁ₖ ℂ^{m k} ⊗ ℂ^{d k}` to `ℂ^D`,
a permutation `π` with `d (π k) = d k` and `m (π k) = m k`, and unitaries `V k`, such that the
asymptotic image of `T` consists of the matrices `W (⨁ₖ 1 ⊗ Xₖ) W†`, and `T` replaces the family
`(Xₖ)` by `(Vₖ X_{π(k)} Vₖ†)`.

The density matrices of Equation (6.67) are thus the normalized identities, and there is no zero
summand. Wolf writes the tensor factors in the opposite order.

Source: Wolf, Theorem 6.16 and Equations (6.66)--(6.68), local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1597--1664. -/
theorem IsPositiveMap.exists_peripheralSubspace_blocks_of_isSchwarzMap [NeZero D]
    (hT : IsPositiveMap T) (hTP : IsTracePreservingMap T) (hSchwarz : IsSchwarzMap T) :
    ∃ (K : ℕ) (d m : Fin K → ℕ) (W : Matrix (Fin D) ((k : Fin K) × (Fin (m k) × Fin (d k))) ℂ)
      (π : Equiv.Perm (Fin K)) (hπ : ∀ k, d (π k) = d k)
      (V : ∀ k, Matrix.unitaryGroup (Fin (d k)) ℂ),
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ (∀ k, 0 < d k) ∧ (∀ k, 0 < m k) ∧ (∀ k, m (π k) = m k) ∧
        (∀ B, B ∈ T.peripheralSubspace ↔ ∃ X, B = densityBlockMap W 1 X) ∧
        ∀ X, T (densityBlockMap W 1 X) = densityBlockMap W 1 fun k ↦
          (V k : Matrix (Fin (d k)) (Fin (d k)) ℂ) *
            reindex (finCongr (hπ k)) (finCongr (hπ k)) (X (π k)) * (V k).valᴴ := by
  obtain ⟨S, ⟨n, hn⟩, hS, hSTP, hST, hTS, -, hPS⟩ := hT.exists_peripheralRestrictedInverse hTP
  obtain ⟨p, -, -, hp⟩ := hT.exists_strictMono_tendsto_pow_peripheralProjection hTP
  have hP := hT.peripheralProjection_isPositiveMap hTP
  have hPTP := hT.peripheralProjection_isTracePreservingMap hTP
  have hPS' : IsSchwarzMap T.peripheralProjection := hSchwarz.of_tendsto_pow hT hp
  obtain ⟨K, d, m, e, U, hU, hd, hm, hfix⟩ :=
    SchwarzMap.exists_unitary_conj_blockDiagonal_iff_fixedPoint_of_isUnit T.peripheralProjection hP
      (hP.map_one_eq_one_of_tracePreserving_of_isSchwarzMap hPTP hPS') hPS' isUnit_one
      (isTracePreservingMap_iff_traceAdjointMap_one.1 hPTP)
  let W := U.submatrix id e
  have hW : Wᴴ * W = 1 := conjTranspose_mul_self_submatrix_id (mem_unitaryGroup_iff'.1 hU) e
  have hW' : W * Wᴴ = 1 := by
    have h := submatrix_id_mul_mul_conjTranspose U e 1
    rw [Matrix.mul_one, reindex_apply, submatrix_one_equiv, Matrix.mul_one] at h
    exact h.trans (mem_unitaryGroup_iff.1 hU)
  have hmem (B) : B ∈ T.peripheralSubspace ↔ ∃ X, B = densityBlockMap W 1 X := by
    rw [← T.peripheralProjection_apply_eq_self_iff, hfix]
    exact exists_congr fun X ↦ star_mul_mul_eq_reindex_iff hU e _ _
  have := fun k ↦ NeZero.of_pos (hd k)
  have := fun k ↦ NeZero.of_pos (hm k)
  let σ (k : Fin K) : Matrix (Fin (m k)) (Fin (m k)) ℂ := (m k : ℂ)⁻¹ • 1
  have hσ (k) : (σ k).PosSemidef := PosSemidef.one.smul (by positivity)
  have hσ₁ (k) : (σ k).trace = 1 := by simp [σ, NeZero.ne]
  let Φ := densityBlockAdjoint W σ
  let ι := densityBlockMap (δ := fun k ↦ Fin (d k)) W 1
  have hΦ (X) : Φ (ι X) = X := densityBlockAdjoint_densityBlockMap hW (fun k ↦ by simp [hσ₁]) X
  obtain ⟨hTι, hGF, hFG⟩ := blockDynamics hΦ hmem hST hTS hPS
  let E := StarAlgEquiv.ofSchwarz (Φ ∘ₗ T ∘ₗ ι) (Φ ∘ₗ S ∘ₗ ι) hGF hFG
    (densityBlockAdjoint_schwarz hW hσ hσ₁ hT hSchwarz)
    (densityBlockAdjoint_schwarz hW hσ hσ₁ hS (hSchwarz.of_tendsto_pow hT hn))
  obtain ⟨π, hπ, V, hV⟩ := exists_perm_unitary_of_starAlgEquiv_pi_matrix E
  have hact (X) : T (ι X) = ι fun k ↦ (V k : Matrix (Fin (d k)) (Fin (d k)) ℂ) *
      reindex (finCongr (hπ k)) (finCongr (hπ k)) (X (π k)) * (V k).valᴴ := by
    rw [← hTι]
    exact congrArg ι (funext (hV X))
  refine ⟨K, d, m, W, π, hπ, V, hW, hW', hd, hm, fun k ↦ ?_, hmem, hact⟩
  -- Compare the traces of `1 ⊗ X` and of its image, for `X` the identity of the block `π k`.
  have htr (X : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ) :
      ∑ j, (m j : ℂ) * (X (π j)).trace = ∑ j, (m j : ℂ) * (X j).trace := by
    have h := hTP (ι X)
    rw [hact, trace_densityBlockMap hW, trace_densityBlockMap hW] at h
    have hV' (j) : (V j).valᴴ * (V j).val = 1 := mem_unitaryGroup_iff'.1 (V j).property
    simpa only [trace_mul_comm _ (_ᴴ), ← Matrix.mul_assoc, hV', Matrix.one_mul, trace_reindex,
      Pi.one_apply, trace_one, Fintype.card_fin] using h
  have h := htr (Pi.single (π k) 1)
  rw [Finset.sum_eq_single k (fun j _ hj ↦ ?_) (by simp),
    Finset.sum_eq_single (π k) (fun j _ hj ↦ ?_) (by simp)] at h
  · simpa [NeZero.ne] using h.symm
  · rw [Pi.single_eq_of_ne hj, trace_zero, mul_zero]
  · rw [Pi.single_eq_of_ne (π.injective.ne hj), trace_zero, mul_zero]

/-- **Structure of cycles for maps with a Schwarz trace adjoint.** Let `T` be a positive
trace-preserving map whose trace adjoint satisfies the Schwarz inequality; every quantum channel is
of this kind. Then there are an isometry `W` from `⨁ₖ ℂ^{m k} ⊗ ℂ^{d k}` to `ℂ^D`, positive definite
density matrices `σ k`, a permutation `π` with `d (π k) = d k`, and unitaries `V k`, such that the
asymptotic image of `T` consists of the matrices `W (⨁ₖ σₖ ⊗ Xₖ) W†`, and `T` replaces the family
`(Xₖ)` by `(Vₖ X_{π(k)} Vₖ†)`.

These are Equations (6.66)--(6.68) of Wolf's Theorem 6.16 with general density matrices and a zero
summand on the orthogonal complement of the range of `W`; the multiplicities `m k` may differ within
a cycle of `π`. -/
theorem IsPositiveMap.exists_peripheralSubspace_densityBlocks [NeZero D]
    (hT : IsPositiveMap T) (hTP : IsTracePreservingMap T)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap T)) :
    ∃ (K : ℕ) (d m : Fin K → ℕ) (W : Matrix (Fin D) ((k : Fin K) × (Fin (m k) × Fin (d k))) ℂ)
      (σ : ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℂ)
      (π : Equiv.Perm (Fin K)) (hπ : ∀ k, d (π k) = d k)
      (V : ∀ k, Matrix.unitaryGroup (Fin (d k)) ℂ),
      Wᴴ * W = 1 ∧ (∀ k, 0 < d k) ∧ (∀ k, 0 < m k) ∧ (∀ k, (σ k).PosDef) ∧
        (∀ k, (σ k).trace = 1) ∧
        (∀ B, B ∈ T.peripheralSubspace ↔ ∃ X, B = densityBlockMap W σ X) ∧
        ∀ X, T (densityBlockMap W σ X) = densityBlockMap W σ fun k ↦
          (V k : Matrix (Fin (d k)) (Fin (d k)) ℂ) *
            reindex (finCongr (hπ k)) (finCongr (hπ k)) (X (π k)) * (V k).valᴴ := by
  obtain ⟨S, ⟨n, hn⟩, hS, hSTP, hST, hTS, -, hPS⟩ := hT.exists_peripheralRestrictedInverse hTP
  obtain ⟨p, -, -, hp⟩ := hT.exists_strictMono_tendsto_pow_peripheralProjection hTP
  obtain ⟨K, d, m, W, σ, hW, hd, hm, hσ, hσ₁, hfix⟩ :=
    (hT.peripheralProjection_isPositiveMap hTP).exists_fixedPoints_densityBlocks_isometry
      (hT.peripheralProjection_isTracePreservingMap hTP)
      (hSchwarz.traceAdjointMap_of_tendsto_pow hT hp)
  have hmem (B) : B ∈ T.peripheralSubspace ↔ ∃ X, B = densityBlockMap W σ X := by
    rw [← T.peripheralProjection_apply_eq_self_iff, hfix]
    rfl
  have := fun k ↦ NeZero.of_pos (hd k)
  let Φ := densityBlockAdjoint (δ := fun k ↦ Fin (d k)) W 1
  let ι := densityBlockMap (δ := fun k ↦ Fin (d k)) W σ
  have hΦ (X) : Φ (ι X) = X := densityBlockAdjoint_densityBlockMap hW (fun k ↦ by simp [hσ₁]) X
  obtain ⟨hTι, hGF, hFG⟩ := blockDynamics hΦ hmem hST hTS hPS
  have hadj (Θ : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) (Y) :
      directSumTraceAdjointMap (Φ ∘ₗ Θ ∘ₗ ι) Y =
        densityBlockAdjoint W σ (Matrix.traceAdjointMap Θ (densityBlockMap W 1 Y)) :=
    eq_of_sum_trace_mul_eq fun X ↦ by
      rw [sum_trace_directSumTraceAdjointMap_mul, sum_trace_densityBlockAdjoint_mul,
        trace_traceAdjointMap_mul, trace_mul_comm, ← sum_trace_densityBlockAdjoint_mul]
      exact Finset.sum_congr rfl fun k _ ↦ trace_mul_comm _ _
  obtain ⟨E, hE, -⟩ := exists_starAlgEquiv_of_traceAdjoint_schwarz (T := Φ ∘ₗ T ∘ₗ ι)
    (S := Φ ∘ₗ S ∘ₗ ι)
    (fun Y ↦ by
      simpa only [hadj] using densityBlockAdjoint_schwarz hW (fun k ↦ (hσ k).posSemidef) hσ₁
        hT.traceAdjointMap hSchwarz Y)
    (fun Y ↦ by
      simpa only [hadj] using densityBlockAdjoint_schwarz hW (fun k ↦ (hσ k).posSemidef) hσ₁
        hS.traceAdjointMap (hSchwarz.traceAdjointMap_of_tendsto_pow hT hn) Y)
    (LinearMap.ext hGF) (LinearMap.ext hFG)
  obtain ⟨π, hπ, V, hV⟩ := exists_perm_unitary_of_starAlgEquiv_pi_matrix E
  refine ⟨K, d, m, W, σ, π, hπ, V, hW, hd, hm, hσ, hσ₁, hmem, fun X ↦ ?_⟩
  exact (hTι X).symm.trans (congrArg ι ((hE X).symm.trans (funext (hV X))))
