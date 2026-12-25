/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.BipartiteChoi
public import QICLean.Channel.Entanglement.BipartiteCopies

/-!
# Orthogonal local flags for two-copy extraction

The local spaces are direct sums, allowing different input dimensions.
The flag string 01 on two copies extracts one quarter of the tensor product.
This matrix identity does not assert positive asymptotic distillation rate.
-/

@[expose] public section

open Matrix
open scoped BigOperators Kronecker ComplexOrder
namespace QuantumInfo
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- Embed into the left local-flag sector. -/
def flagLeft (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix ((A ⊕ C) × (B ⊕ D)) ((A ⊕ C) × (B ⊕ D)) ℂ :=
  fun p q => match p, q with
    | (.inl a, .inl b), (.inl a', .inl b') => ρ (a, b) (a', b')
    | _, _ => 0

/-- Embed into the right local-flag sector. -/
def flagRight (σ : Matrix (C × D) (C × D) ℂ) :
    Matrix ((A ⊕ C) × (B ⊕ D)) ((A ⊕ C) × (B ⊕ D)) ℂ :=
  fun p q => match p, q with
    | (.inr c, .inr d), (.inr c', .inr d') => σ (c, d) (c', d')
    | _, _ => 0

/-- Equally weighted mixture with perfectly correlated orthogonal local flags. -/
noncomputable def flaggedHalf (ρ : Matrix (A × B) (A × B) ℂ)
    (σ : Matrix (C × D) (C × D) ℂ) :=
  (1 / 2 : ℂ) • flagLeft (C := C) (D := D) ρ +
    (1 / 2 : ℂ) • flagRight (A := A) (B := B) σ

@[simp] theorem trace_flagLeft (ρ : Matrix (A × B) (A × B) ℂ) :
    (flagLeft (C := C) (D := D) ρ).trace = ρ.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, flagLeft]

@[simp] theorem trace_flagRight (σ : Matrix (C × D) (C × D) ℂ) :
    (flagRight (A := A) (B := B) σ).trace = σ.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, flagRight]

/-- Normalized inputs give a normalized flagged mixture. -/
theorem trace_flaggedHalf (ρ : Matrix (A × B) (A × B) ℂ)
    (σ : Matrix (C × D) (C × D) ℂ) (hρ : ρ.trace = 1) (hσ : σ.trace = 1) :
    (flaggedHalf ρ σ).trace = 1 := by
  simp [flaggedHalf, Matrix.trace_add, Matrix.trace_smul, hρ, hσ]
  norm_num

/-- Zero extension into the left local-flag sector. -/
def flagLeftVec (v : A × B → ℂ) : (A ⊕ C) × (B ⊕ D) → ℂ :=
  fun p => match p with
    | (.inl a, .inl b) => v (a, b)
    | _ => 0

/-- Zero extension into the right local-flag sector. -/
def flagRightVec (v : C × D → ℂ) : (A ⊕ C) × (B ⊕ D) → ℂ :=
  fun p => match p with
    | (.inr c, .inr d) => v (c, d)
    | _ => 0

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
/-- Left orthogonal flag embeddings preserve positivity. -/
theorem flagLeft_posSemidef [Finite A] [Finite B] [Finite C] [Finite D]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) :
    (flagLeft (C := C) (D := D) ρ).PosSemidef := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  obtain ⟨n, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  have h : flagLeft (C := C) (D := D) (∑ i, Matrix.vecMulVec (v i) (star (v i))) =
      ∑ i, Matrix.vecMulVec (flagLeftVec (C := C) (D := D) (v i))
        (star (flagLeftVec (C := C) (D := D) (v i))) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp [flagLeft, flagLeftVec, Matrix.vecMulVec_apply, Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_iff_eq_sum_vecMulVec.mpr ⟨n, _, rfl⟩

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
/-- Right orthogonal flag embeddings preserve positivity. -/
theorem flagRight_posSemidef [Finite A] [Finite B] [Finite C] [Finite D]
    {σ : Matrix (C × D) (C × D) ℂ} (hσ : σ.PosSemidef) :
    (flagRight (A := A) (B := B) σ).PosSemidef := by
  let := Fintype.ofFinite C
  let := Fintype.ofFinite D
  obtain ⟨n, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hσ
  have h : flagRight (A := A) (B := B) (∑ i, Matrix.vecMulVec (v i) (star (v i))) =
      ∑ i, Matrix.vecMulVec (flagRightVec (A := A) (B := B) (v i))
        (star (flagRightVec (A := A) (B := B) (v i))) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp [flagRight, flagRightVec, Matrix.vecMulVec_apply, Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_iff_eq_sum_vecMulVec.mpr ⟨n, _, rfl⟩

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
/-- Positive inputs give a positive flagged mixture. -/
theorem flaggedHalf_posSemidef [Finite A] [Finite B] [Finite C] [Finite D]
    {ρ : Matrix (A × B) (A × B) ℂ}
    {σ : Matrix (C × D) (C × D) ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (flaggedHalf ρ σ).PosSemidef := by
  exact ((flagLeft_posSemidef hρ).smul (by rw [Complex.le_def]; norm_num : (0 : ℂ) ≤ 1 / 2)).add
    ((flagRight_posSemidef hσ).smul (by rw [Complex.le_def]; norm_num : (0 : ℂ) ≤ 1 / 2))

/-- Include a local pair into two copies with fixed flag string 01. -/
def flag01 (a : A × C) : Fin 2 → A ⊕ C :=
  ![Sum.inl a.1, Sum.inr a.2]

omit [Fintype A] [Fintype C] in
/-- The flag string inclusion is injective, also for empty spaces. -/
theorem flag01_injective : Function.Injective (flag01 (A := A) (C := C)) := by
  intro ⟨a, c⟩ ⟨a', c'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [flag01, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Sum.inl.injEq, Sum.inr.injEq] at h0 h1
  exact Prod.ext h0 h1

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
/-- Postselection of flag string 01 in party-major order extracts exactly
one quarter of the tensor product, without positivity assumptions. -/
theorem flaggedHalf_twoCopies_extract01
    (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (C × D) (C × D) ℂ) :
    (bipartiteCopies 2 (flaggedHalf ρ σ)).submatrix
      (Prod.map flag01 flag01) (Prod.map flag01 flag01) =
      (1 / 4 : ℂ) • bipartiteTensor ρ σ := by
  ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
  simp [Matrix.submatrix_apply, bipartiteCopies_apply, Fin.prod_univ_two,
    flag01, flaggedHalf, flagLeft, flagRight, bipartiteTensor_apply]
  ring

end QuantumInfo
