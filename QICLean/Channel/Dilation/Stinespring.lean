/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.Basic
import QICLean.Channel.KrausMap.KrausFamily
import QICLean.Channel.KrausMap.KrausRepresentation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import QICLean.Algebra.Unitary.MatrixGramUnitary
import QICLean.Channel.KrausMap.KrausFamilyEncoding
import QICLean.Channel.KrausMap.KrausFamilyProd
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.TraceNorm.RectangularTraceNormContraction

/-!
# Stinespring representation theorem (Wolf Section 2.1, Theorem 2.2)

This file states and proves the Stinespring dilation theorem:
every completely positive map can be written as `T*(A) = V†(A ⊗ 𝟙)V`
for an explicit isometry `V` constructed from the Kraus operators (Wolf Eq. (2.11)).

## Main definitions

* `stinespringV`: the Stinespring matrix `V = ∑ⱼ Kⱼ ⊗ |j⟩` for a possibly
  rectangular Kraus family, satisfying `V(i, j) k = (Kⱼ)_{ik}`
* `stinespringV_apply`: entrywise evaluation lemma for `stinespringV`
* `stinespringPi`: the concrete finite-dimensional representation `π(A) = A ⊗ 𝟙_r`

## Main results (Wolf Theorem 2.2)

* `stinespringV_conjTranspose_mul` — `V†V = ∑ⱼ Kⱼ†Kⱼ`
* `stinespringV_isometry_iff_kraus_normalized` — `V†V = 𝟙` ↔ `∑ⱼ Kⱼ†Kⱼ = 𝟙`
* `stinespring_dual_representation` — `T*(A) = V†(A ⊗ 𝟙)V` (Heisenberg picture)
* `stinespring_schrodinger_representation` — `T(ρ) = tr_r(VρV†)` (Schrödinger picture)
* `exists_stinespring_dilation` — existential Heisenberg-form dilation witness for CP maps
* `exists_stinespring_isometry_of_cptp` — existential isometric dilation witness for CPTP maps
* `KrausFamily.stinespringVGen_conjTranspose_mul`, `KrausFamily.map_eq_partialTraceRight` — the
  same two identities for a finite Kraus family: `VᴴV` is its effect, and its map is
  `ρ ↦ tr_Ω(VρVᴴ)`, the partial trace over the Kraus index `Ω = K.Index`
* `KrausFamily.IsTP.exists_unitary_dilation`: the unitary dilation of a trace-preserving Kraus
  family.
* `KrausFamily.IsTP.rectangularTraceNorm_map_le`: trace-norm contraction of trace-preserving Kraus
  families.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 2.2][Wolf2012QChannels]
-/

section Stinespring

section Stinespring

open scoped Matrix Kronecker
open Matrix Finset BigOperators

variable {D : ℕ}

/-! ### Stinespring matrix construction -/

/-- The Stinespring matrix `V : ℂ^α → ℂ^β ⊗ ℂ^r` constructed from a possibly
rectangular Kraus family.

Concretely, `V` is defined by `V (i, j) k = (Kⱼ)_{ik}`.
This encodes `V = ∑ⱼ Kⱼ ⊗ |j⟩`, where `|j⟩` is the `j`-th standard basis vector. -/
noncomputable def stinespringV {r : ℕ} {α β : Type*}
    (K : Fin r → Matrix β α ℂ) :
    Matrix (β × Fin r) α ℂ :=
  fun ⟨i, j⟩ k => K j i k

@[simp]
theorem stinespringV_apply {r : ℕ} {α β : Type*}
    (K : Fin r → Matrix β α ℂ) (i : β)
    (j : Fin r) (k : α) :
    stinespringV K (i, j) k = K j i k := rfl

/-- `V†V = ∑ⱼ Kⱼ†Kⱼ` for the Stinespring matrix. -/
theorem stinespringV_conjTranspose_mul {r : ℕ} {α β : Type*} [Fintype β]
    (K : Fin r → Matrix β α ℂ) :
    (stinespringV K)ᴴ * stinespringV K =
      ∑ j : Fin r, (K j)ᴴ * K j := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, stinespringV_apply,
    Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Tensor a Stinespring matrix with the identity on an untouched finite
factor. -/
noncomputable def localStinespringV
    {α β δ : Type*} [Fintype δ] [DecidableEq δ]
    (V : Matrix β α ℂ) : Matrix (β × δ) (α × δ) ℂ :=
  V ⊗ₖ (1 : Matrix δ δ ℂ)

/-- Tensoring an isometry with an identity matrix again gives an isometry. -/
theorem localStinespringV_conjTranspose_mul
    {α β δ : Type*} [DecidableEq α] [Fintype β]
    [Fintype δ] [DecidableEq δ] (V : Matrix β α ℂ)
    (hV : Vᴴ * V = 1) :
    (localStinespringV (δ := δ) V)ᴴ * localStinespringV (δ := δ) V = 1 := by
  rw [localStinespringV, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hV,
    Matrix.one_mul, Matrix.one_kronecker_one]

/-- **Stinespring isometry condition** (Wolf Theorem 2.2):
`V†V = 𝟙` if and only if `∑ⱼ Kⱼ†Kⱼ = 𝟙`, i.e., the Kraus operators are normalized
(equivalently, the map is trace-preserving). -/
theorem stinespringV_isometry_iff_kraus_normalized {r : ℕ}
    (K : Fin r → Matrix (Fin D) (Fin D) ℂ) :
    (stinespringV K)ᴴ * stinespringV K = 1 ↔
      ∑ j : Fin r, (K j)ᴴ * K j = 1 := by
  rw [stinespringV_conjTranspose_mul]

/-! ### Stinespring representation of the dual and Schrödinger maps -/

/-- **Stinespring representation, Heisenberg picture** (Wolf Theorem 2.2,
Eq. (2.11)): \(T^*(A) = V^\dagger (A \otimes \mathbb 1_r) V\), where \(V\) is
the Stinespring isometry. This matches the Kraus form
\(T^*(A) = \sum_j K_j^\dagger A K_j\). In this file, \(T^*\) is the Heisenberg
dual acting on observables, while the Schrödinger map uses adjoints in the
opposite order.

The two index types are unrelated: for Kraus operators \(K_j\) of matrix type
`Matrix β α ℂ`, the observable \(A\) lives on the output space
\(\mathbb C^{\beta}\) and the displayed identity lives on the input space
\(\mathbb C^{\alpha}\). The symbols \(\alpha\) and \(\beta\) are index types:
in Wolf's rectangular shape \(T : M_d \to M_{d'}\) one takes
\(\alpha = \mathrm{Fin}\ d\) and \(\beta = \mathrm{Fin}\ d'\), and the square
case is \(\alpha = \beta\). -/
theorem stinespring_dual_representation {r : ℕ} {α β : Type*} [Fintype β]
    (K : Fin r → Matrix β α ℂ) (A : Matrix β β ℂ) :
    (stinespringV K)ᴴ *
      -- This is `stinespringPi A` (defined below); kept inline to avoid forward reference.
      (kroneckerMap (· * ·) A (1 : Matrix (Fin r) (Fin r) ℂ)) *
      stinespringV K =
      ∑ j : Fin r, (K j)ᴴ * A * K j := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    stinespringV_apply, kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]

/-! ### Finite-index Stinespring compression lemmas -/

/-- The Stinespring matrix for a Kraus family indexed by an arbitrary finite type.

This is the same coordinate construction as `stinespringV`; the latter is kept
`Fin`-indexed because most channel declarations use a natural number as Kraus
rank. Wolf's Radon--Nikodym theorem for instruments naturally groups Kraus
operators by a finite outcome type. -/
noncomputable def stinespringVGen {η α β : Type*}
    (K : η → Matrix β α ℂ) :
    Matrix (β × η) α ℂ :=
  fun ⟨i, j⟩ k => K j i k

@[simp]
theorem stinespringVGen_apply {η α β : Type*}
    (K : η → Matrix β α ℂ) (i : β) (j : η) (k : α) :
    stinespringVGen K (i, j) k = K j i k := rfl

/-- Stinespring dual representation for a Kraus family indexed by an arbitrary
finite type. -/
theorem stinespring_dual_representation_gen
    {η α β : Type*} [Fintype η] [DecidableEq η] [Fintype β]
    (K : η → Matrix β α ℂ) (A : Matrix β β ℂ) :
    (stinespringVGen K)ᴴ *
      (kroneckerMap (· * ·) A (1 : Matrix η η ℂ)) *
      stinespringVGen K =
      ∑ j : η, (K j)ᴴ * A * K j := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    stinespringVGen_apply, kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_comm

/-- A linear combination of Kraus blocks is obtained by left-multiplying the
Stinespring matrix by `1 ⊗ C`. -/
theorem stinespringVGen_linear_combination
    {r : ℕ} {η α β : Type*} [Fintype β] [DecidableEq β]
    (K : Fin r → Matrix β α ℂ)
    (C : Matrix η (Fin r) ℂ) :
    stinespringVGen (fun α : η => ∑ j : Fin r, C α j • K j) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix β β ℂ) C *
        stinespringV K := by
  ext x b
  rcases x with ⟨a, α⟩
  simp only [stinespringVGen_apply, stinespringV_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    have haa' : a ≠ a' := fun h => ha' h.symm
    simp [haa']
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The Kronecker identity
`A ⊗ (CᴴC) = (𝟙 ⊗ C)ᴴ (A ⊗ 𝟙)(𝟙 ⊗ C)` for an arbitrary finite row type. -/
theorem Matrix.kroneckerMap_conjTranspose_mul_kroneckerMap_gen
    {r : ℕ} {η β : Type*} [Fintype η] [DecidableEq η] [Fintype β] [DecidableEq β]
    (A : Matrix β β ℂ) (C : Matrix η (Fin r) ℂ) :
    (Matrix.kroneckerMap (· * ·) (1 : Matrix β β ℂ) C)ᴴ *
        Matrix.kroneckerMap (· * ·) A (1 : Matrix η η ℂ) *
        Matrix.kroneckerMap (· * ·) (1 : Matrix β β ℂ) C =
      Matrix.kroneckerMap (· * ·) A (Cᴴ * C) := by
  rw [Matrix.conjTranspose_kronecker]
  rw [show (1 : Matrix β β ℂ)ᴴ = 1 from Matrix.conjTranspose_one]
  rw [← Matrix.mul_kronecker_mul (A := (1 : Matrix β β ℂ)) (B := A)
      (A' := Cᴴ) (B' := (1 : Matrix η η ℂ))]
  rw [← Matrix.mul_kronecker_mul (A := (1 * A : Matrix β β ℂ))
      (B := (1 : Matrix β β ℂ)) (A' := Cᴴ * 1) (B' := C)]
  simp

/-- **Stinespring representation, Schrödinger picture** (Wolf Theorem 2.2):

  `T(ρ)_{ij} = ∑_k (V ρ V†)_{(i,k),(j,k)} = tr_r(V ρ V†)`

where `tr_r` denotes partial trace over the dilation space `ℂ^r`. -/
theorem stinespring_schrodinger_representation {r : ℕ} {α β : Type*}
    [Fintype α]
    (K : Fin r → Matrix β α ℂ)
    (X : Matrix α α ℂ)
    (i j : β) :
    (∑ l : Fin r, K l * X * (K l)ᴴ) i j =
    ∑ k : Fin r,
      (stinespringV K * X * (stinespringV K)ᴴ) (i, k) (j, k) := by
  -- Unfold stinespringV and match matrix entries on both sides.
  simp only [Matrix.mul_apply, Matrix.sum_apply,
    stinespringV_apply, Matrix.conjTranspose_apply]

/-! ### `π` as a concrete `*`-representation and existential Stinespring statements -/

/-- The concrete representation \(\pi(A) = A \otimes \mathbb 1_r\) used in the
finite-dimensional Stinespring construction.

The observable index type is arbitrary, so that \(\pi\) also covers Wolf's
rectangular setting, where \(A\) ranges over the output algebra \(M_{d'}\)
while the Stinespring matrix has input space \(\mathbb C^d\). -/
noncomputable def stinespringPi {r : ℕ} {β : Type*}
    (A : Matrix β β ℂ) :
    Matrix (β × Fin r) (β × Fin r) ℂ :=
  kroneckerMap (· * ·) A (1 : Matrix (Fin r) (Fin r) ℂ)

@[simp]
theorem stinespringPi_apply {r : ℕ} {β : Type*}
    (A : Matrix β β ℂ) (i j : β) (a b : Fin r) :
    stinespringPi (r := r) A (i, a) (j, b) = A i j * (1 : Matrix (Fin r) (Fin r) ℂ) a b := rfl

@[simp]
theorem stinespringPi_one {r : ℕ} {β : Type*} [DecidableEq β] :
    stinespringPi (r := r) (1 : Matrix β β ℂ) = 1 := by
  unfold stinespringPi
  exact Matrix.one_kronecker_one (m := β) (n := Fin r) (α := ℂ)

@[simp]
theorem stinespringPi_mul {r : ℕ} {β : Type*} [Fintype β]
    (A B : Matrix β β ℂ) :
    stinespringPi (r := r) (A * B) = stinespringPi (r := r) A * stinespringPi (r := r) B := by
  unfold stinespringPi
  convert Matrix.mul_kronecker_mul (A := A) (B := B)
      (A' := (1 : Matrix (Fin r) (Fin r) ℂ)) (B' := (1 : Matrix (Fin r) (Fin r) ℂ)) using 1
  simp

@[simp]
theorem stinespringPi_conjTranspose {r : ℕ} {β : Type*}
    (A : Matrix β β ℂ) :
    (stinespringPi (r := r) A)ᴴ = stinespringPi (r := r) Aᴴ := by
  unfold stinespringPi
  convert Matrix.conjTranspose_kronecker (x := A) (y := (1 : Matrix (Fin r) (Fin r) ℂ)) using 1
  simp

/-- **Stinespring dilation (existential form, Wolf Theorem 2.2)**:
every CP map `E` admits an ancilla dimension `r`, a Kraus family `K`,
and the concrete `*`-representation `π(A) = A ⊗ 𝟙_r` such that
`E(A) = V† π(A) V` with `V = stinespringV K`.

Convention: the returned witness `K` is in the Heisenberg orientation
(i.e. conjugated relative to a Schrödinger-form Kraus family). -/
theorem exists_stinespring_dilation
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hE : IsCPMap E) :
    ∃ (r : ℕ) (K : Fin r → Matrix (Fin D) (Fin D) ℂ),
      ∀ A, E A = (stinespringV K)ᴴ * stinespringPi (r := r) A * stinespringV K := by
  rcases hE with ⟨r, K, hK⟩
  -- Witness convention: we return the conjugate-transposed family `fun j => (K j)ᴴ`
  -- so the theorem matches the Heisenberg-form identity `Φ(X) = ∑ j, Kⱼᴴ * X * Kⱼ`.
  refine ⟨r, fun j => (K j)ᴴ, ?_⟩
  intro A
  calc
    E A = ∑ i : Fin r, K i * A * (K i)ᴴ := hK A
    _ = ∑ i : Fin r, ((K i)ᴴ)ᴴ * A * (K i)ᴴ := by
      simp [Matrix.conjTranspose_conjTranspose]
    _ = (stinespringV (fun j => (K j)ᴴ))ᴴ * stinespringPi (r := r) A *
          stinespringV (fun j => (K j)ᴴ) :=
      (stinespring_dual_representation (K := fun j => (K j)ᴴ) (A := A)).symm

/-- **Stinespring dilation with isometry (CPTP case)**:
if `E` is CP and trace-preserving, the Stinespring witness can be chosen so that
`V†V = 𝟙`, i.e. `V` is an isometry, and `E` is recovered by partial trace:
`E(ρ)_{ij} = ∑ₖ (VρV†)_{(i,k),(j,k)}`.

Unlike `exists_stinespring_dilation` (Heisenberg picture, conjugated Kraus witness),
this theorem keeps the original Schrödinger-picture Kraus family. -/
theorem exists_stinespring_isometry_of_cptp
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hEcp : IsCPMap E) (hEtp : IsTracePreservingMap E) :
    ∃ (r : ℕ) (K : Fin r → Matrix (Fin D) (Fin D) ℂ),
      (∀ A i j, (E A) i j =
        ∑ k : Fin r, (stinespringV K * A * (stinespringV K)ᴴ) (i, k) (j, k)) ∧
      (stinespringV K)ᴴ * stinespringV K = 1 := by
  rcases hEcp with ⟨r, K, hK⟩
  refine ⟨r, K, ?_, ?_⟩
  · intro A i j
    rw [hK A]
    exact stinespring_schrodinger_representation (K := K) (X := A) (i := i) (j := j)
  · rw [stinespringV_conjTranspose_mul]
    exact kraus_sum_conjTranspose_mul_of_tp K E hK hEtp

namespace KrausFamily

variable {α β : Type} [Fintype β]

/-- The Stinespring matrix of a finite Kraus family has `VᴴV` equal to its effect. -/
theorem stinespringVGen_conjTranspose_mul (K : KrausFamily α β) :
    (stinespringVGen K.op)ᴴ * stinespringVGen K.op = K.effect := by
  ext a a'
  simp [effect, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_comm (γ := β)]

omit [Fintype β] in
/-- The map of a finite Kraus family is the partial trace of the conjugation by its
Stinespring matrix. -/
theorem map_eq_partialTraceRight [Fintype α] (K : KrausFamily α β) (X : Matrix α α ℂ) :
    K.map X = partialTraceRight (stinespringVGen K.op * X * (stinespringVGen K.op)ᴴ) := by
  classical
  ext b b'
  simp [map_apply, mul_apply, Matrix.sum_apply]

end KrausFamily

end Stinespring

section KrausFamilyDilation

/-!
## The unitary dilation of a trace-preserving Kraus family

A trace-preserving finite Kraus family `K` from `α` to `β` is a unitary channel on an enlarged
system followed by a partial trace: with the environments `E = β × K.Index` on the input and
`F = α × K.Index` on the output, there are a basis vector `e₀` of `E` and a unitary `U` from
`α × E` to `β × F` with `K(ρ) = tr_F (U (ρ ⊗ |e₀⟩⟨e₀|) Uᴴ)`. The two enlarged systems have the
same dimension `|α| |β| |K.Index|`, and the environments are given by the family itself.

This is the Stinespring construction used in the proof of Wolf, *Quantum Channels &
Operations*, Thm. 2.5, not that theorem's statement: Wolf's theorem fixes an environment of
dimension `d (d')²`, independent of the Kraus representation, at the price of a general normalized
vector instead of a basis vector (`Channel.IsKrausCPTP.exists_openSystem_unitary`). Here the
environment depends on the family and its initial state is a basis vector, which is what a
circuit of local gates needs; `Matrix.exists_rectangular_unitary_dilation` is the same
construction for a channel on `Fin`-indexed spaces with an unspecified Kraus rank.

The construction: for a basis vector `a₀` of `α`, the Stinespring isometry
`V : |a⟩ ↦ ∑ᵢ Kᵢ|a⟩ ⊗ |i⟩` followed by the inclusion `|i⟩ ↦ |a₀, i⟩` is an isometry `W` from
`α` to `β × F`, because `K` is trace-preserving, and `tr_F (W ρ Wᴴ) = K(ρ)`. It is extended
from the inclusion `a ↦ (a, e₀)` to a unitary.

### Main results

* `KrausFamily.IsTP.exists_unitary_dilation` — the unitary dilation.
-/

open Matrix
open scoped Kronecker

namespace KrausFamily

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A trace-preserving Kraus family on a nonempty basis is a unitary family on the system and
the environment `β × K.Index`, started in a basis vector `e₀` of the environment, followed by
the partial trace over the environment `α × K.Index` (the construction in the proof of Wolf,
Thm. 2.5). The basis vector `a₀` of `α` that the construction needs comes from `[Nonempty α]`,
which also makes the environment nonempty. -/
theorem IsTP.exists_unitary_dilation [Nonempty α] {K : KrausFamily α β} [DecidableEq K.Index]
    (hK : K.IsTP) :
    ∃ (e₀ : β × K.Index) (U : KrausFamily (α × (β × K.Index)) (β × (α × K.Index))),
      U.IsUnitary ∧ K.map = (traceRight β (α × K.Index)).map ∘ₗ U.map ∘ₗ
        (embed (Function.Embedding.sectL α e₀)).map := by
  obtain ⟨i₀⟩ := hK.nonempty_index
  obtain ⟨b₀⟩ := hK.nonempty_target
  let e₀ : β × K.Index := (b₀, i₀)
  let σ : α × (β × K.Index) ≃ β × (α × K.Index) :=
    ((Equiv.prodAssoc α β K.Index).symm.trans
      ((Equiv.prodComm α β).prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc β α K.Index)
  let B := basisInclusion (Function.Embedding.sectR (Classical.arbitrary α) K.Index)
  have hB : Bᴴ * B = 1 := basisInclusion_isIsometry _
  -- the Stinespring isometry, with the environment `α` in the basis vector `a₀`
  let W := ((1 : Matrix β β ℂ) ⊗ₖ B) * stinespringVGen K.op
  let J := basisInclusion ((Function.Embedding.sectL α e₀).trans σ.toEmbedding)
  have hW : Wᴴ * W = Jᴴ * J := by
    rw [basisInclusion_isIsometry, ← isTP_iff_effect_eq_one.mp hK,
      ← stinespringVGen_conjTranspose_mul]
    simp only [W, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 ⊗ₖ Bᴴ), ← mul_kronecker_mul, Matrix.one_mul, hB, one_kronecker_one,
      Matrix.one_mul]
  obtain ⟨U₀, hU₀⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq W J hW
  let U := Matrix.reindex (Equiv.refl _) σ.symm U₀.1
  let ι := basisInclusion (Function.Embedding.sectL α e₀)
  have hUJ : U * ι = W := by
    rw [hU₀]
    ext q a
    simp only [U, J, ι, mul_basisInclusion_apply]
    rfl
  refine ⟨e₀, single U, ⟨⟨inferInstanceAs (Unique Unit)⟩, fun _ ↦ IsUnitaryBetween.reindex _
    ⟨mem_unitaryGroup_iff'.mp U₀.2, mem_unitaryGroup_iff.mp U₀.2⟩ _ _⟩, LinearMap.ext fun ρ ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_embed_apply, map_single, map_traceRight,
    show U * (ι * ρ * ιᴴ) * Uᴴ = W * ρ * Wᴴ by
      rw [← hUJ, conjTranspose_mul]; simp only [Matrix.mul_assoc],
    show W * ρ * Wᴴ = (1 ⊗ₖ B) * (stinespringVGen K.op * ρ * (stinespringVGen K.op)ᴴ) *
      (1 ⊗ₖ B)ᴴ by simp only [W, conjTranspose_mul, Matrix.mul_assoc],
    partialTraceRight_kronecker_conj_of_right_isometry _ _ hB, Matrix.one_mul, conjTranspose_one,
    Matrix.mul_one, map_eq_partialTraceRight]

end KrausFamily

end KrausFamilyDilation

end Stinespring

section KrausFamilyTraceNorm

/-!
## Trace-norm contraction of trace-preserving Kraus families

A trace-preserving finite Kraus family `K` from `α` to `β` contracts the trace norm of every
matrix, Hermitian or not, on any finite index types. The Stinespring matrix
`B = stinespringVGen K.op`, with `B (b, i) a = (K.op i) b a`, is a contraction, since
`Bᴴ B = ∑ᵢ Kᵢᴴ Kᵢ = 1`, and the map of `K` is `X ↦ Tr_K (B X Bᴴ)`; the partial trace of such
a compression contracts the trace norm.

### Main results

* `KrausFamily.IsTP.rectangularTraceNorm_map_le` — `‖K.map X‖₁ ≤ ‖X‖₁`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace KrausFamily

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A trace-preserving finite Kraus family contracts the trace norm of every matrix. -/
theorem IsTP.rectangularTraceNorm_map_le {K : KrausFamily α β} (hK : K.IsTP)
    (X : Matrix α α ℂ) : rectangularTraceNorm (K.map X) ≤ rectangularTraceNorm X := by
  classical
  have hB : ‖stinespringVGen K.op‖ ≤ 1 :=
    l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
      ((stinespringVGen_conjTranspose_mul K).trans hK)
  rw [map_eq_partialTraceRight]
  exact rectangularTraceNorm_partialTraceRight_mul_conjTranspose_le X _ _ hB hB

end KrausFamily

end KrausFamilyTraceNorm
