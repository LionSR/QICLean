/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.SeparableOperation
public import QICLean.Channel.Entanglement.Separable

/-!
# Preservation by unrestricted separable operations

Finite product-Kraus operations preserve the positive semidefinite cone, the
separable cone, and positivity of the partial transpose. Input and output local
dimensions may differ (and may be zero). No trace normalization, trace bound,
or LOCC realization is assumed or asserted.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace QuantumInfo.SeparableOperation

variable {dA dB dAout dBout : ℕ}

/-- An unrestricted finite product-Kraus operation preserves positivity. -/
theorem map_posSemidef
    (S : SeparableOperation (Fin dA) (Fin dB) (Fin dAout) (Fin dBout))
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) : (S.map ρ).PosSemidef := by
  rw [map_apply]
  exact Matrix.posSemidef_sum Finset.univ fun i _ =>
    hρ.mul_mul_conjTranspose_same (S.left i ⊗ₖ S.right i)

/-- An unrestricted finite product-Kraus operation preserves the separable cone. -/
theorem map_isSeparable
    (S : SeparableOperation (Fin dA) (Fin dB) (Fin dAout) (Fin dBout))
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.IsSeparable) : (S.map ρ).IsSeparable := by
  obtain ⟨ι, _, A, B, hAB, rfl⟩ := hρ
  rw [map_sum]
  apply Matrix.isSeparable_sum
  intro i _
  rw [map_kronecker]
  apply Matrix.isSeparable_sum
  intro j _
  exact Matrix.isSeparable_kronecker
    ((hAB i).1.mul_mul_conjTranspose_same (S.left j))
    ((hAB i).2.mul_mul_conjTranspose_same (S.right j))

/-- Partial transpose of the output is a sum of conjugated local sandwiches. -/
theorem partialTransposeLeft_map
    (S : SeparableOperation (Fin dA) (Fin dB) (Fin dAout) (Fin dBout))
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTransposeLeft (S.map ρ) = ∑ i,
      ((S.left i).map star ⊗ₖ S.right i) * partialTransposeLeft ρ *
        ((S.left i).map star ⊗ₖ S.right i)ᴴ := by
  rw [map_apply, Matrix.partialTransposeLeft_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Matrix.partialTransposeLeft_product_sandwich (S.left i) (S.right i) ρ

/-- Positivity of the partial transpose is preserved without normalization.
`Matrix.IsPPT` means positivity of the partial transpose alone; ordinary
positivity is preserved separately by `map_posSemidef`. -/
theorem map_isPPT
    (S : SeparableOperation (Fin dA) (Fin dB) (Fin dAout) (Fin dBout))
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.IsPPT) : (S.map ρ).IsPPT := by
  rw [Matrix.IsPPT, partialTransposeLeft_map]
  exact Matrix.posSemidef_sum Finset.univ fun i _ =>
    hρ.mul_mul_conjTranspose_same ((S.left i).map star ⊗ₖ S.right i)

section Depolarizing

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Bipartite local replacement (depolarizing) separable operation mixing `X` with
`tr(X) • I / (|A| * |B|)` via product-Kraus operators. -/
noncomputable def depolarizing (A B : Type) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (t : ℝ) : SeparableOperation A B A B where
  Index := Unit ⊕ ((A × B) × (A × B))
  left
    | .inl _ => (Real.sqrt t : ℂ) • 1
    | .inr (u, v) =>
        (Real.sqrt ((1 - t) / ((Fintype.card A : ℝ) * Fintype.card B)) : ℂ) •
          Matrix.single u.1 v.1 1
  right
    | .inl _ => 1
    | .inr (u, v) => Matrix.single u.2 v.2 1

omit [DecidableEq A] [DecidableEq B] in
private theorem scaled_branch_eq (t : ℝ) (ht : 0 ≤ t)
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    (((Real.sqrt t : ℂ) • M) ⊗ₖ N) * X * (((Real.sqrt t : ℂ) • M) ⊗ₖ N)ᴴ =
      (t : ℂ) • ((M ⊗ₖ N) * X * (M ⊗ₖ N)ᴴ) := by
  rw [Matrix.smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  congr 1
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt ht]

private theorem sum_single_sandwich (X : Matrix (A × B) (A × B) ℂ) :
    (∑ z : (A × B) × (A × B),
      Matrix.single z.1 z.2 (1 : ℂ) * X * (Matrix.single z.1 z.2 1)ᴴ) =
      X.trace • 1 := by
  apply Matrix.ext
  intro a b
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
  by_cases h : a = b
  · simp [h, Matrix.single_apply, Matrix.trace, Matrix.diag]
  · have hn (u : A × B) : ¬(u = a ∧ u = b) := fun e => h (e.1.symm.trans e.2)
    simp [h, hn]

/-- Action of the bipartite local replacement operation `depolarizing A B t` for `0 ≤ t ≤ 1`. -/
theorem depolarizing_map (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (X : Matrix (A × B) (A × B) ℂ) :
    (depolarizing A B t).map X =
      (t : ℂ) • X +
        (((1 - t) / ((Fintype.card A : ℝ) * Fintype.card B) : ℝ) : ℂ) • (X.trace • 1) := by
  rw [SeparableOperation.map_apply]
  let K (i : Unit ⊕ ((A × B) × (A × B))) : Matrix (A × B) (A × B) ℂ :=
    (depolarizing A B t).left i ⊗ₖ (depolarizing A B t).right i
  change (∑ i : Unit ⊕ ((A × B) × (A × B)), K i * X * (K i)ᴴ) = _
  rw [Fintype.sum_sum_type]
  have hq : 0 ≤ (1 - t) / ((Fintype.card A : ℝ) * Fintype.card B) := by
    have hsub : 0 ≤ 1 - t := sub_nonneg.mpr h1
    positivity
  simp only [K, depolarizing, scaled_branch_eq t h0, scaled_branch_eq _ hq,
    Matrix.one_kronecker_one, Matrix.conjTranspose_one, one_mul, mul_one,
    Finset.univ_unique, Finset.sum_singleton, Matrix.single_kronecker_single,
    ← Finset.smul_sum, sum_single_sandwich]

end Depolarizing

end QuantumInfo.SeparableOperation
