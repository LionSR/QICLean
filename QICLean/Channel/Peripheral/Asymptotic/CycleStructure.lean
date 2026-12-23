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

* `Matrix.densityBlockMap`: the map `X ↦ W (⨁ₖ σₖ ⊗ Xₖ) W†`.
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

namespace Matrix

variable {n κ : Type*} [Fintype κ] [DecidableEq κ] {μ δ : κ → Type*}
  [∀ k, Fintype (μ k)] [∀ k, Fintype (δ k)]

/-- The matrix `W (⨁ₖ σₖ ⊗ Xₖ) W†` with density blocks `σₖ ⊗ Xₖ` in the coordinates given by
`W`, as a linear function of the family `X`. -/
def densityBlockMap (W : Matrix n ((k : κ) × (μ k × δ k)) ℂ) (σ : ∀ k, Matrix (μ k) (μ k) ℂ) :
    (∀ k, Matrix (δ k) (δ k) ℂ) →ₗ[ℂ] Matrix n n ℂ where
  toFun X := W * blockDiagonal' (fun k ↦ σ k ⊗ₖ X k) * Wᴴ
  map_add' X Y := by
    simp only [Pi.add_apply, kronecker_add]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← blockDiagonal'_add]
    rfl
  map_smul' c X := by
    simp only [Pi.smul_apply, kronecker_smul, RingHom.id_apply]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← blockDiagonal'_smul]
    rfl

variable {W : Matrix n ((k : κ) × (μ k × δ k)) ℂ} {σ τ : ∀ k, Matrix (μ k) (μ k) ℂ}

theorem densityBlockMap_apply (X : ∀ k, Matrix (δ k) (δ k) ℂ) :
    densityBlockMap W σ X = W * blockDiagonal' (fun k ↦ σ k ⊗ₖ X k) * Wᴴ :=
  rfl

theorem densityBlockMap_conjTranspose (X : ∀ k, Matrix (δ k) (δ k) ℂ) :
    (densityBlockMap W σ X)ᴴ = densityBlockMap W (star σ) (star X) := by
  simp only [densityBlockMap_apply, conjTranspose_mul, conjTranspose_conjTranspose,
    blockDiagonal'_conjTranspose, conjTranspose_kronecker, Matrix.mul_assoc]
  rfl

theorem densityBlockMap_posSemidef [Finite n] (hσ : ∀ k, (σ k).PosSemidef)
    {X : ∀ k, Matrix (δ k) (δ k) ℂ} (hX : ∀ k, (X k).PosSemidef) :
    (densityBlockMap W σ X).PosSemidef := by
  classical
  exact (PosSemidef.blockDiagonal' _ fun k ↦ (hσ k).kronecker (hX k)).mul_mul_conjTranspose_same W

variable [Fintype n]

/-- The trace adjoint of `densityBlockMap W σ`: in the block coordinates it sends `B` to the partial
traces `tr₁ ((σₖ ⊗ 1) Bₖₖ)`. -/
def densityBlockAdjoint (W : Matrix n ((k : κ) × (μ k × δ k)) ℂ)
    (σ : ∀ k, Matrix (μ k) (μ k) ℂ) : Matrix n n ℂ →ₗ[ℂ] ∀ k, Matrix (δ k) (δ k) ℂ :=
  LinearMap.pi fun k ↦ traceAdjointMap
    (densityBlockMap W σ ∘ₗ LinearMap.single ℂ (fun k ↦ Matrix (δ k) (δ k) ℂ) k)

theorem sum_trace_densityBlockAdjoint_mul (B : Matrix n n ℂ) (X : ∀ k, Matrix (δ k) (δ k) ℂ) :
    ∑ k, (densityBlockAdjoint W σ B k * X k).trace = (B * densityBlockMap W σ X).trace := by
  simp only [densityBlockAdjoint, LinearMap.pi_apply, trace_traceAdjointMap_mul,
    LinearMap.comp_apply, LinearMap.coe_single]
  rw [← trace_sum, ← Finset.mul_sum, ← map_sum, Finset.univ_sum_single]

theorem densityBlockAdjoint_monotone (hσ : ∀ k, (σ k).PosSemidef) :
    Monotone (densityBlockAdjoint W σ) := by
  intro A B hAB k
  rw [Matrix.le_iff, ← Pi.sub_apply, ← map_sub]
  have hpos : IsPositiveMap
      (densityBlockMap W σ ∘ₗ LinearMap.single ℂ (fun k ↦ Matrix (δ k) (δ k) ℂ) k) := by
    intro X hX
    refine densityBlockMap_posSemidef hσ fun j ↦ ?_
    obtain rfl | hj := eq_or_ne j k
    · simpa using hX
    · simpa [Pi.single_eq_of_ne hj] using PosSemidef.zero
  exact hpos.traceAdjointMap _ (Matrix.le_iff.1 hAB)

variable [∀ k, DecidableEq (μ k)] [∀ k, DecidableEq (δ k)]

theorem densityBlockMap_mul (hW : Wᴴ * W = 1) (X Y : ∀ k, Matrix (δ k) (δ k) ℂ) :
    densityBlockMap W σ X * densityBlockMap W τ Y = densityBlockMap W (σ * τ) (X * Y) := by
  simp only [densityBlockMap_apply, Pi.mul_apply, mul_kronecker_mul]
  rw [blockDiagonal'_mul, Matrix.mul_assoc _ Wᴴ, ← Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Wᴴ, hW,
    Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem trace_densityBlockMap (hW : Wᴴ * W = 1) (X : ∀ k, Matrix (δ k) (δ k) ℂ) :
    (densityBlockMap W σ X).trace = ∑ k, (σ k).trace * (X k).trace := by
  rw [densityBlockMap_apply, trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul,
    trace_blockDiagonal']
  simp only [trace_kronecker]

theorem densityBlockAdjoint_densityBlockMap (hW : Wᴴ * W = 1)
    (hστ : ∀ k, (τ k * σ k).trace = 1) (X : ∀ k, Matrix (δ k) (δ k) ℂ) :
    densityBlockAdjoint W σ (densityBlockMap W τ X) = X :=
  eq_of_sum_trace_mul_eq fun Y ↦ by
    simp only [sum_trace_densityBlockAdjoint_mul, densityBlockMap_mul hW, trace_densityBlockMap hW,
      Pi.mul_apply, hστ, one_mul]

theorem densityBlockAdjoint_mul_densityBlockMap (hW : Wᴴ * W = 1) (B : Matrix n n ℂ)
    (Y : ∀ k, Matrix (δ k) (δ k) ℂ) :
    densityBlockAdjoint W σ (B * densityBlockMap W 1 Y) = densityBlockAdjoint W σ B * Y :=
  eq_of_sum_trace_mul_eq fun X ↦ by
    simp only [Pi.mul_apply, Matrix.mul_assoc]
    rw [sum_trace_densityBlockAdjoint_mul, Matrix.mul_assoc, densityBlockMap_mul hW, one_mul]
    exact (sum_trace_densityBlockAdjoint_mul B (Y * X)).symm

/-- A positive Schwarz map `Θ`, read in block coordinates, satisfies the Schwarz inequality. -/
theorem densityBlockAdjoint_schwarz (hW : Wᴴ * W = 1) (hσ : ∀ k, (σ k).PosSemidef)
    (hσ₁ : ∀ k, (σ k).trace = 1) {Θ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΘ : IsPositiveMap Θ)
    (hS : IsSchwarzMap Θ) (Y : ∀ k, Matrix (δ k) (δ k) ℂ) :
    star (densityBlockAdjoint W σ (Θ (densityBlockMap W 1 Y))) *
        densityBlockAdjoint W σ (Θ (densityBlockMap W 1 Y)) ≤
      densityBlockAdjoint W σ (Θ (densityBlockMap W 1 (star Y * Y))) := by
  classical
  have hmono := densityBlockAdjoint_monotone (W := W) hσ
  have hstar (B : Matrix n n ℂ) : densityBlockAdjoint W σ (star B) = _ :=
    LinearMap.map_star_of_monotone hmono B
  set Φ := densityBlockAdjoint W σ
  set A := Θ (densityBlockMap W 1 Y)
  have h₁ : Aᴴ * A ≤ Θ (densityBlockMap W 1 (star Y * Y)) := by
    have h := hS (densityBlockMap W 1 Y)
    rw [IsPositiveMap.map_conjTranspose hΘ, densityBlockMap_conjTranspose, densityBlockMap_mul hW,
      star_one, one_mul] at h
    exact Matrix.le_iff.2 h
  refine le_trans ?_ (hmono h₁)
  -- `0 ≤ Φ (C† C)` for `C = A - Φ(A)` embedded as `1 ⊗ Φ(A)`.
  have h₂ := hmono (star_mul_self_nonneg (A - densityBlockMap W 1 (Φ A)))
  have hΦ (Z) : Φ (densityBlockMap W 1 Z) = Z :=
    densityBlockAdjoint_densityBlockMap hW (fun k ↦ by simpa using hσ₁ k) Z
  have hr (B Z) : Φ (B * densityBlockMap W 1 Z) = Φ B * Z :=
    densityBlockAdjoint_mul_densityBlockMap hW B Z
  have hl : Φ (star (densityBlockMap W 1 (Φ A)) * A) = star (Φ A) * Φ A := by
    rw [← star_star A, ← star_mul, hstar, star_star, hr, hstar, star_mul, star_star]
  rw [map_zero, star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, hr, hr, hl, hstar,
    hstar, hΦ, sub_self, sub_zero, sub_nonneg] at h₂
  exact h₂

end Matrix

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
