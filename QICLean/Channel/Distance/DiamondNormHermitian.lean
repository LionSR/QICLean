/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Distance.DiamondNorm
public import QICLean.Channel.Schmidt.HermitianReferenceReduction
public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
public import QICLean.Analysis.TraceNorm.RectangularTraceNormContinuity

/-!
# The diamond norm of a Hermiticity-preserving map is attained on pure states

For a super-operator `T` on the matrices indexed by `m` that sends Hermitian matrices to
Hermitian matrices,
$$\lVert T\rVert_\diamond=\sup_{\psi\in\mathbb C^m\otimes\mathbb C^m,\ \lVert\psi\rVert=1}
\lVert(T\otimes\mathrm{id}_m)(|\psi\rangle\langle\psi|)\rVert_1,$$
with an ancilla of the same size as the system, and the supremum is a maximum.

The proof has three steps. A rank-one test `|u⟩⟨v|` and its adjoint are placed in the two
off-diagonal blocks of a Hermitian matrix on an ancilla of twice the size; for an adjoint
preserving map this doubles the input and output trace norms alike
(`Matrix.tensorMapId_bound_of_doubleReference_density_bound`). The positive and negative
parts of that Hermitian matrix reduce the test to density matrices, and the spectral
decomposition with convexity of the trace norm reduces density matrices to pure states.
Finally, a pure state on the doubled ancilla has Schmidt rank at most `|m|`, so it is
isometric to a pure state on an ancilla of size `|m|`
(`Matrix.exists_unit_rectangularTraceNorm_tensorMapIdLM_eq`).

## Main results

* `Matrix.diamondNorm_le_iff_pure` — for `c ≥ 0`, $\lVert T\rVert_\diamond\le c$ if and only
  if every pure-state output has trace norm at most `c` (Property 5).
* `Matrix.diamondNorm_eq_iSup_pure` — Property 5 as an equality with the supremum.
* `Matrix.exists_pure_diamondNorm_eq` — the supremum is attained on a pure state.
* `Matrix.exists_pure_diamondNorm_sub_eq_of_isPositiveMap` — for two positive maps, in
  particular two channels, the diamond distance is attained on a pure input.

## References

* R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
  Preliminaries: Quantum Information, Section 2.2, Properties of the diamond norm, item 5
  (a tutorial problem).
* J. Watrous, *The Theory of Quantum Information*, Lemma 3.50 and Theorem 3.51.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

set_option linter.unusedFintypeInType false in
omit [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- **Hermiticity preservation is adjoint preservation**: if `T` sends Hermitian matrices to
Hermitian matrices, then $T(X^\dagger)=T(X)^\dagger$ for every `X`. Split `X` into its
Hermitian real and imaginary parts. -/
theorem map_conjTranspose_of_map_isHermitian {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : ∀ X : Matrix m m ℂ, X.IsHermitian → (T X).IsHermitian) (X : Matrix m m ℂ) :
    T Xᴴ = (T X)ᴴ := by
  set H := Matrix.matrixHermitianPart X
  set K := Matrix.matrixHermitianPart (-Complex.I • X)
  have hH : H.IsHermitian := Matrix.matrixHermitianPart_isHermitian X
  have hK : K.IsHermitian := Matrix.matrixHermitianPart_isHermitian _
  have hX : X = H + Complex.I • K := Matrix.eq_matrixHermitianPart_add_I_smul X
  have hXH : Xᴴ = H - Complex.I • K := by
    rw [hX, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, hK.eq,
      Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
  rw [hXH, hX, map_sub, map_add, map_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, (hT H hH).eq, (hT K hK).eq,
    Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]

omit [DecidableEq m] in
/-- **Pure inputs control density inputs.** If a linear map sends every unit-vector pure
state to an output of trace norm at most `c`, then it does so for every density matrix: by the
spectral decomposition a density matrix is a convex combination of pure states, and the trace
norm is convex. No positivity or Hermiticity preservation of the map is assumed.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Properties of the diamond norm,
item 5 (the convexity step). -/
theorem rectangularTraceNorm_map_le_of_pure_bound {k : Type*} [Fintype k]
    (L : Matrix k k ℂ →ₗ[ℂ] Matrix n n ℂ) {c : ℝ}
    (h : ∀ u : EuclideanSpace ℂ k, ‖u‖ = 1 →
      rectangularTraceNorm (L (euclideanOuterProduct u u)) ≤ c)
    {X : Matrix k k ℂ} (hX : X.PosSemidef) (ht : X.trace = 1) :
    rectangularTraceNorm (L X) ≤ c := by
  classical
  let w := hX.isHermitian.eigenvalues
  let u (i : k) := hX.isHermitian.eigenvectorBasis i
  have hw (i : k) : 0 ≤ w i := hX.eigenvalues_nonneg i
  have hu (i : k) : ‖u i‖ = 1 := hX.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i
  have hsum : ∑ i, w i = 1 := by
    have h := hX.isHermitian.trace_eq_sum_eigenvalues
    change X.trace = ∑ i, (w i : ℂ) at h
    rw [ht, ← Complex.ofReal_sum] at h
    exact_mod_cast h.symm
  have hspec : X = ∑ i, (w i : ℂ) • euclideanOuterProduct (u i) (u i) :=
    hX.eq_sum_eigenvalue_smul_eigenprojector
  rw [hspec, map_sum]
  simp only [map_smul]
  refine (rectangularTraceNorm_sum_smul_le _ _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * c := by
      apply Finset.sum_le_sum
      intro i _
      rw [Complex.norm_real, Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (h (u i) (hu i)) (hw i)
    _ = c := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **Pure tests on a larger ancilla.** A bound on the pure-state outputs of `T ⊗ id_m`
bounds the pure-state outputs of `T ⊗ id_r` for an ancilla of any finite size `r`: a unit
vector on `m × r` has Schmidt rank at most `|m|`.

Source: Trivedi, NAT3045 (2026), Preliminaries, Remark after Definition 2.4, for pure
inputs. -/
theorem rectangularTraceNorm_tensorMapIdLM_pure_le {r : Type*} [Fintype r] [DecidableEq r]
    (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {c : ℝ}
    (h : ∀ ψ : EuclideanSpace ℂ (m × m), ‖ψ‖ = 1 →
      rectangularTraceNorm (tensorMapIdLM (δ := m) T (euclideanOuterProduct ψ ψ)) ≤ c)
    (u : EuclideanSpace ℂ (m × r)) (hu : ‖u‖ = 1) :
    rectangularTraceNorm (tensorMapIdLM (δ := r) T (euclideanOuterProduct u u)) ≤ c := by
  obtain ⟨w, z, hw, -, hwz, heq⟩ := exists_unit_rectangularTraceNorm_tensorMapIdLM_eq T u u hu hu
  rw [heq, ← hwz rfl]
  exact h w hw

/-- **Property 5 of the diamond norm.** For a Hermiticity-preserving super-operator `T` and
`c ≥ 0`, $\lVert T\rVert_\diamond\le c$ if and only if
$\lVert(T\otimes\mathrm{id}_m)(|\psi\rangle\langle\psi|)\rVert_1\le c$ for every unit vector
$\psi$ on the system and an ancilla of the same size.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Properties of the diamond norm,
item 5; the proof is that of Watrous, Theorem 3.51. -/
theorem diamondNorm_le_iff_pure {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : ∀ X : Matrix m m ℂ, X.IsHermitian → (T X).IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    diamondNorm T ≤ c ↔ ∀ ψ : EuclideanSpace ℂ (m × m), ‖ψ‖ = 1 →
      rectangularTraceNorm (tensorMapIdLM (δ := m) T (euclideanOuterProduct ψ ψ)) ≤ c := by
  constructor
  · intro hle ψ hψ
    have h := rectangularTraceNorm_map_le_superopTraceNorm (tensorMapIdLM (δ := m) T)
      (euclideanOuterProduct ψ ψ)
    rw [rectangularTraceNorm_euclideanOuterProduct_of_unit _ _ hψ hψ, mul_one] at h
    exact h.trans hle
  · intro h
    rw [diamondNorm]
    apply superopTraceNorm_le _ hc
    intro X
    rw [tensorMapIdLM_apply]
    refine tensorMapId_bound_of_doubleReference_density_bound T
      (map_conjTranspose_of_map_isHermitian hT) (fun Y hY ht ↦ ?_) X
    have hY' := rectangularTraceNorm_map_le_of_pure_bound (tensorMapIdLM (δ := m ⊕ m) T)
      (fun u hu ↦ rectangularTraceNorm_tensorMapIdLM_pure_le T h u hu) hY ht
    rwa [tensorMapIdLM_apply] at hY'

/-- **Property 5 of the diamond norm**, as an equality: for a Hermiticity-preserving
super-operator `T`,
$\lVert T\rVert_\diamond=\sup_{\lVert\psi\rVert=1}
\lVert(T\otimes\mathrm{id}_m)(|\psi\rangle\langle\psi|)\rVert_1$, the supremum over unit
vectors on the system and an ancilla of the same size. When the system is empty both sides
are `0`.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Properties of the diamond norm,
item 5. -/
theorem diamondNorm_eq_iSup_pure {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : ∀ X : Matrix m m ℂ, X.IsHermitian → (T X).IsHermitian) :
    diamondNorm T = ⨆ ψ : Metric.sphere (0 : EuclideanSpace ℂ (m × m)) 1,
      rectangularTraceNorm (tensorMapIdLM (δ := m) T
        (euclideanOuterProduct (ψ : EuclideanSpace ℂ (m × m)) ψ)) := by
  have hmem (ψ : Metric.sphere (0 : EuclideanSpace ℂ (m × m)) 1) :
      ‖(ψ : EuclideanSpace ℂ (m × m))‖ = 1 := by
    simp
  have hle := (diamondNorm_le_iff_pure hT (diamondNorm_nonneg T)).1 le_rfl
  apply le_antisymm
  · rw [diamondNorm_le_iff_pure hT (Real.iSup_nonneg fun _ ↦ rectangularTraceNorm_nonneg _)]
    intro ψ hψ
    refine le_ciSup (f := fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (m × m)) 1 ↦
      rectangularTraceNorm (tensorMapIdLM (δ := m) T
        (euclideanOuterProduct (ψ : EuclideanSpace ℂ (m × m)) ψ)))
      ⟨diamondNorm T, ?_⟩ ⟨ψ, by simpa using hψ⟩
    rintro _ ⟨φ, rfl⟩
    exact hle φ (hmem φ)
  · exact Real.iSup_le (fun ψ ↦ hle ψ (hmem ψ)) (diamondNorm_nonneg T)

/-- The pure-state output trace norm depends continuously on the input vector. -/
private theorem continuous_rectangularTraceNorm_tensorMapIdLM_pure
    (T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Continuous fun ψ : EuclideanSpace ℂ (m × m) ↦
      rectangularTraceNorm (tensorMapIdLM (δ := m) T (euclideanOuterProduct ψ ψ)) := by
  refine continuous_rectangularTraceNorm.comp
    ((tensorMapIdLM (δ := m) T).continuous_of_finiteDimensional.comp ?_)
  unfold euclideanOuterProduct
  fun_prop

/-- **The supremum in Property 5 is attained.** For a Hermiticity-preserving super-operator
`T` on a nonempty system, some unit vector `ψ` on the system and an ancilla of the same size
has $\lVert T\rVert_\diamond=\lVert(T\otimes\mathrm{id}_m)(|\psi\rangle\langle\psi|)\rVert_1$:
the unit sphere is compact.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Properties of the diamond norm,
item 5. -/
theorem exists_pure_diamondNorm_eq [Nonempty m] {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : ∀ X : Matrix m m ℂ, X.IsHermitian → (T X).IsHermitian) :
    ∃ ψ : EuclideanSpace ℂ (m × m), ‖ψ‖ = 1 ∧
      diamondNorm T =
        rectangularTraceNorm (tensorMapIdLM (δ := m) T (euclideanOuterProduct ψ ψ)) := by
  obtain ⟨i⟩ := ‹Nonempty m›
  have hne : (Metric.sphere (0 : EuclideanSpace ℂ (m × m)) 1).Nonempty :=
    ⟨EuclideanSpace.single (i, i) 1, by simp⟩
  obtain ⟨ψ, hψ, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (m × m)) 1).exists_isMaxOn hne
    (continuous_rectangularTraceNorm_tensorMapIdLM_pure T).continuousOn
  have hψ1 : ‖ψ‖ = 1 := by simpa using hψ
  refine ⟨ψ, hψ1, le_antisymm ?_ ((diamondNorm_le_iff_pure hT (diamondNorm_nonneg T)).1
    le_rfl ψ hψ1)⟩
  rw [diamondNorm_le_iff_pure hT (rectangularTraceNorm_nonneg _)]
  intro φ hφ
  exact hmax (show φ ∈ Metric.sphere (0 : EuclideanSpace ℂ (m × m)) 1 by simpa using hφ)

set_option linter.unusedFintypeInType false in
omit [DecidableEq m] [DecidableEq n] in
/-- The difference of two positive maps, in particular of two channels, preserves
Hermiticity. -/
theorem IsPositiveMap.sub_map_isHermitian {S T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hS : IsPositiveMap S) (hT : IsPositiveMap T) (X : Matrix m m ℂ) (hX : X.IsHermitian) :
    ((S - T) X).IsHermitian := by
  rw [LinearMap.sub_apply]
  exact (hS.map_isHermitian hX).sub (hT.map_isHermitian hX)

/-- **The diamond distance of two channels is attained on a pure input.** For two positive
maps `S, T` (for instance two completely positive maps, by `IsKrausCP.isPositiveMap`) on a
nonempty system, some unit vector `ψ` on the system and an ancilla of the same size has
$\lVert S-T\rVert_\diamond=
\lVert((S-T)\otimes\mathrm{id}_m)(|\psi\rangle\langle\psi|)\rVert_1$.

Source: Trivedi, NAT3045 (2026), Preliminaries, Section 2.2, Properties of the diamond norm,
item 5, applied to the Hermiticity-preserving difference of two channels. -/
theorem exists_pure_diamondNorm_sub_eq_of_isPositiveMap [Nonempty m]
    {S T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hS : IsPositiveMap S) (hT : IsPositiveMap T) :
    ∃ ψ : EuclideanSpace ℂ (m × m), ‖ψ‖ = 1 ∧
      diamondNorm (S - T) =
        rectangularTraceNorm (tensorMapIdLM (δ := m) (S - T) (euclideanOuterProduct ψ ψ)) :=
  exists_pure_diamondNorm_eq (IsPositiveMap.sub_map_isHermitian hS hT)

end Matrix
