/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Dilation.OrderedCP
public import QICLean.Algebra.PartialTrace

/-!
# Radon–Nikodym theorem for CP maps and open-system representation
(Wolf Section 2.1, Theorem 2.4 and Theorem 2.5)

This file formalizes the Radon–Nikodym theorem for completely positive maps
(Wolf, *Quantum Channels & Operations*, Theorem 2.4) and the open-system
representation theorem (Wolf, *Quantum Channels & Operations*, Theorem 2.5,
Eq. (2.14)).

Wolf's Radon–Nikodym theorem says: if a finite family of CP maps `Tᵢ` sums
to a map `T` with a supplied Stinespring representation
`T(A) = V†(A ⊗ 𝟙_r)V`, then there are PSD operators `Pᵢ` on that same
dilation space, summing to `𝟙_r`, such that `Tᵢ(A) = V†(A ⊗ Pᵢ)V`.
Wolf presents this as a simple corollary of the preceding comparison theorem
for ordered completely positive maps. The proof below follows that route: the
concatenated Kraus families of the `Tᵢ` give a dilation on which the maps are
selected by coordinate projections `Qᵢ`; it factors through the supplied
dilation by a contraction `C`, so `Tᵢ(A) = V†(A ⊗ CᴴQᵢC)V`, and the residual
`𝟙_r - CᴴC` is assigned to one outcome.

For two CP maps `T₁, T₂` that concatenated dilation gives the binary form with
a constructed `V`.

The open-system representation says: every CPTP map `T` can be written as
`T(ρ) = tr_r(V ρ V†)` for an isometry `V`, i.e. as the reduced unitary
evolution on a system-plus-environment.

## Main results

* `IsCPMap.radon_nikodym_of_stinespring`
  (Wolf, *Quantum Channels & Operations*, Theorem 2.4):
  the exact rectangular Heisenberg form for maps `M_{d'}(ℂ) → M_d(ℂ)` and a
  supplied `V : ℂ^d → ℂ^{d'} ⊗ ℂ^r`.
* `IsCPMap.exists_radon_nikodym`
  (Wolf, *Quantum Channels & Operations*, Theorem 2.4, binary form):
  for CP `T₁, T₂`, there exist a Stinespring matrix `V` and two PSD
  operators `P₁, P₂` with `P₁ + P₂ = 𝟙` such that `Tᵢ(A) = V†(A ⊗ Pᵢ)V`.
* `IsChannel.exists_stinespring_open_system`
  (Wolf, *Quantum Channels & Operations*, Theorem 2.5, reduced form):
  every CPTP map admits an isometric Stinespring dilation realizing it as
  the reduced dynamics `T(ρ) = tr_r(V ρ V†)`.

## References

* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorems 2.4, 2.5]
  [Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Finset BigOperators

variable {D r : ℕ}

/-! ### A dilation adapted to a family of maps -/

/-- Compressing `A ⊗ diag(w)` by the Stinespring matrix of `K` weights the `j`-th Kraus term
by `w j`. -/
private theorem stinespringV_kronecker_diagonal {η α β : Type*} [Fintype η] [DecidableEq η]
    [Fintype β] (K : η → Matrix β α ℂ) (w : η → ℂ) (A : Matrix β β ℂ) :
    (stinespringV K)ᴴ * Matrix.kroneckerMap (· * ·) A (diagonal w) * stinespringV K =
      ∑ j, w j • ((K j)ᴴ * A * K j) := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, stinespringV_apply, kroneckerMap_apply,
    diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A finite family of completely positive maps has a common dilation on which the maps are
selected by coordinate projections of the ancilla: concatenate their Kraus families. -/
private theorem exists_labeled_dilation {ι : Type*} [Fintype ι] {d d' : ℕ}
    (T : ι → Matrix (Fin d') (Fin d') ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hT : ∀ i, IsCPMap (T i)) :
    ∃ (m : ℕ) (K : Fin m → Matrix (Fin d') (Fin d) ℂ) (Q : ι → Matrix (Fin m) (Fin m) ℂ),
      (∀ i, (Q i).PosSemidef) ∧ ∑ i, Q i = 1 ∧
      ∀ i A, T i A =
        (stinespringV K)ᴴ * Matrix.kroneckerMap (· * ·) A (Q i) * stinespringV K := by
  classical
  choose s B hB using hT
  let e := (Fintype.equivFin (Σ i, Fin (s i))).symm
  refine ⟨_, fun α ↦ (B (e α).1 (e α).2)ᴴ, fun i ↦ diagonal fun α ↦ if (e α).1 = i then 1 else 0,
    fun i ↦ posSemidef_diagonal_iff.mpr fun α ↦ by split_ifs <;> simp, ?_, fun i A ↦ ?_⟩
  · ext α β
    simp only [Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  · rw [stinespringV_kronecker_diagonal, hB, e.sum_comp fun x ↦
      (if x.1 = i then (1 : ℂ) else 0) • ((B x.1 x.2)ᴴᴴ * A * (B x.1 x.2)ᴴ), Fintype.sum_sigma]
    simp [ite_smul]

/-- Compressing `A ⊗ Q` by `(1 ⊗ C) V` is compressing `A ⊗ CᴴQC` by `V`. -/
private theorem conjTranspose_mul_kronecker_mul_of_factor {α β η κ : Type*} [Fintype β]
    [DecidableEq β] [Fintype η] [Fintype κ] (V : Matrix (β × κ) α ℂ) (C : Matrix η κ ℂ)
    (A : Matrix β β ℂ) (Q : Matrix η η ℂ) :
    (Matrix.kroneckerMap (· * ·) (1 : Matrix β β ℂ) C * V)ᴴ *
        Matrix.kroneckerMap (· * ·) A Q * (Matrix.kroneckerMap (· * ·) 1 C * V) =
      Vᴴ * Matrix.kroneckerMap (· * ·) A (Cᴴ * Q * C) * V := by
  have h : Matrix.kroneckerMap (· * ·) A (Cᴴ * Q * C) =
      (Matrix.kroneckerMap (· * ·) (1 : Matrix β β ℂ) C)ᴴ *
        Matrix.kroneckerMap (· * ·) A Q * Matrix.kroneckerMap (· * ·) 1 C := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [h, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! ### Wolf Theorem 2.4 (finite-family supplied Stinespring form) -/

/-- **Wolf Theorem 2.4 (rectangular Radon--Nikodym for quantum instruments).**

Let a finite nonempty family of completely positive linear maps
`Tᵢ : M_{d'}(ℂ) → M_d(ℂ)` sum to `T`, and let
`V : ℂ^d → ℂ^{d'} ⊗ ℂ^r` supply the Stinespring representation
`T(A) = Vᴴ (A ⊗ 𝟙_r) V`. Then there are positive semidefinite operators `Pᵢ`
on `ℂ^r`, summing to `𝟙_r`, such that
`Tᵢ(A) = Vᴴ (A ⊗ Pᵢ) V`.

No minimality of the supplied Stinespring representation is assumed. The proof
uses Wolf's preceding ordered-map comparison theorem and completes the
preliminary effects by its positive contraction residual. The nonempty-family
hypothesis is necessary uniformly in the supplied dilation dimension, because
an empty sum cannot equal the identity when the dilation space is nonzero. -/
theorem IsCPMap.radon_nikodym_of_stinespring
    {ι : Type*} [Fintype ι] [Nonempty ι] {d d' : ℕ}
    {T : Matrix (Fin d') (Fin d') ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (Tᵢ : ι → Matrix (Fin d') (Fin d') ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hTᵢ : ∀ i, IsCPMap (Tᵢ i))
    (V : Matrix (Fin d' × Fin r) (Fin d) ℂ)
    (hV : ∀ A, T A =
      Vᴴ * Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin r) (Fin r) ℂ) * V)
    (hsum : (∑ i, Tᵢ i) = T) :
    ∃ P : ι → Matrix (Fin r) (Fin r) ℂ,
      (∀ i, (P i).PosSemidef) ∧
      (∑ i, P i = 1) ∧
      ∀ i A,
        Tᵢ i A = Vᴴ * Matrix.kroneckerMap (· * ·) A (P i) * V := by
  classical
  by_cases hd' : d' = 0
  · subst d'
    let i₀ : ι := Classical.choice ‹Nonempty ι›
    refine ⟨fun i ↦ if i = i₀ then 1 else 0, fun i ↦ ?_, by simp,
      fun i A ↦ by simp [Subsingleton.elim A 0]⟩
    dsimp only
    split_ifs
    exacts [.one, .zero]
  · let _ : NeZero d' := ⟨hd'⟩
    obtain ⟨m, K, Q, hQ, hQsum, hTQ⟩ := exists_labeled_dilation Tᵢ hTᵢ
    have hK : ∀ A, T A = (stinespringV K)ᴴ * stinespringPi (r := m) A * stinespringV K := by
      intro A
      have h : stinespringPi (r := m) A = ∑ i, Matrix.kroneckerMap (· * ·) A (Q i) := by
        ext x y
        simp only [stinespringPi, ← hQsum, Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
      simp only [h, Matrix.mul_sum, Matrix.sum_mul, ← hsum, LinearMap.sum_apply, hTQ]
    have hT : IsCPMap T := ⟨m, fun j ↦ (K j)ᴴ, fun A ↦ by
      simp only [hK, stinespringPi, stinespring_dual_representation, conjTranspose_conjTranspose]⟩
    obtain ⟨C, hC, hfactor, -⟩ :=
      CPDominates.exists_supplied_stinespring_contraction hT hT (CPDominates.refl T)
        (stinespringV K) V hK hV
    have hE : ∀ i A, Tᵢ i A = Vᴴ * Matrix.kroneckerMap (· * ·) A (Cᴴ * Q i * C) * V :=
      fun i A ↦ by rw [hTQ, hfactor, conjTranspose_mul_kronecker_mul_of_factor]
    have hR : ∀ A : Matrix (Fin d') (Fin d') ℂ,
        Vᴴ * Matrix.kroneckerMap (· * ·) A (1 - Cᴴ * C) * V = 0 := by
      intro A
      have h := hK A
      rw [hfactor, stinespringPi, conjTranspose_mul_kronecker_mul_of_factor, Matrix.mul_one,
        hV] at h
      have hsub : Matrix.kroneckerMap (· * ·) A (1 - Cᴴ * C) =
          Matrix.kroneckerMap (· * ·) A 1 - Matrix.kroneckerMap (· * ·) A (Cᴴ * C) := by
        ext
        simp [mul_sub]
      rw [hsub, Matrix.mul_sub, Matrix.sub_mul, h, sub_self]
    let i₀ : ι := Classical.choice ‹Nonempty ι›
    refine ⟨fun i ↦ Cᴴ * Q i * C + if i = i₀ then 1 - Cᴴ * C else 0, fun i ↦ ?_, ?_, fun i A ↦ ?_⟩
    · refine ((hQ i).conjTranspose_mul_mul_same C).add ?_
      split_ifs
      exacts [Matrix.le_iff.mp hC, .zero]
    · rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, hQsum]
      simp
    · rw [Matrix.kroneckerMap_add_right _ mul_add, Matrix.mul_add, Matrix.add_mul, ← hE]
      split_ifs <;> simp [hR]

/-! ### Wolf Theorem 2.4 (Radon–Nikodym, binary form) -/

/-- **Wolf Theorem 2.4 (Radon–Nikodym for CP maps, binary form)**.

For completely positive maps `T₁, T₂`, there exist:

* an ancilla dimension `m`,
* a Kraus family `K : Fin m → M_D(ℂ)` with associated Stinespring matrix
  `V = stinespringV K`,
* two **positive operators** `P₁, P₂ : M_m(ℂ)` on the dilation space,
* with `P₁ + P₂ = 𝟙_m`,

such that each `Tᵢ` is recovered by the weighted Stinespring formula
`Tᵢ(A) = V† (A ⊗ Pᵢ) V`. -/
theorem IsCPMap.exists_radon_nikodym
    {T₁ T₂ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hT₁ : IsCPMap T₁) (hT₂ : IsCPMap T₂) :
    ∃ (m : ℕ) (K : Fin m → Matrix (Fin D) (Fin D) ℂ)
      (P₁ P₂ : Matrix (Fin m) (Fin m) ℂ),
      P₁.PosSemidef ∧ P₂.PosSemidef ∧ P₁ + P₂ = 1 ∧
      (∀ A, T₁ A =
        (stinespringV K)ᴴ *
          Matrix.kroneckerMap (· * ·) A P₁ *
          stinespringV K) ∧
      (∀ A, T₂ A =
        (stinespringV K)ᴴ *
          Matrix.kroneckerMap (· * ·) A P₂ *
          stinespringV K) := by
  obtain ⟨m, K, Q, hQ, hQsum, hT⟩ :=
    exists_labeled_dilation ![T₁, T₂] (by simp [Fin.forall_fin_two, hT₁, hT₂])
  exact ⟨m, K, Q 0, Q 1, hQ 0, hQ 1, by simpa using hQsum, hT 0, hT 1⟩

/-! ### Wolf Theorem 2.5 (open-system representation) -/

/-- **Wolf Theorem 2.5 (open-system representation, reduced form, Eq. (2.14))**.

Every CPTP quantum channel `T` admits a Stinespring isometric dilation `V`
realizing `T` as the reduced dynamics
  `T(ρ)_{ij} = ∑ₖ (V ρ V†)_{(i,k),(j,k)}`
on a system-plus-environment Hilbert space. Equivalently `T(ρ) = tr_r(VρV†)`.

This is the "reduced" form of Wolf's Theorem 2.5; the full system-plus-environment
unitary form follows by extending `V` to a unitary `U` on `ℂ^D ⊗ ℂ^r` and
writing `V = U(𝟙 ⊗ |0⟩)`, which requires an orthonormal basis extension.
The isometric form here already carries the essential physical content:
`T` arises from coupling the system to an environment and tracing it out. -/
theorem IsChannel.exists_stinespring_open_system
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hT : IsChannel T) :
    ∃ (r : ℕ) (V : Matrix (Fin D × Fin r) (Fin D) ℂ),
      Vᴴ * V = 1 ∧
      ∀ (ρ : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D),
        (T ρ) i j = ∑ k : Fin r, (V * ρ * Vᴴ) (i, k) (j, k) := by
  obtain ⟨r, K, hkSchr, hVisom⟩ := exists_stinespring_isometry_of_cptp T hT.cp hT.tp
  refine ⟨r, stinespringV K, hVisom, ?_⟩
  intro ρ i j
  exact hkSchr ρ i j

/-- **Wolf Theorem 2.5, partial-trace form**.

Equivalent reformulation of the open-system representation expressed via
`Matrix.partialTraceRight`, matching Wolf's statement
`T(ρ) = tr_E[V ρ V†]`. -/
theorem IsChannel.exists_stinespring_open_system_traceRight
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hT : IsChannel T) :
    ∃ (r : ℕ) (V : Matrix (Fin D × Fin r) (Fin D) ℂ),
      Vᴴ * V = 1 ∧
      ∀ ρ : Matrix (Fin D) (Fin D) ℂ, T ρ = (V * ρ * Vᴴ).partialTraceRight := by
  obtain ⟨r, V, hiso, hschr⟩ := hT.exists_stinespring_open_system
  refine ⟨r, V, hiso, ?_⟩
  intro ρ
  ext i j
  rw [hschr ρ i j]
  simp [Matrix.partialTraceRight]
