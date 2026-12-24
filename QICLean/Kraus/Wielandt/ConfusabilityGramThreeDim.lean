/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Hermitian.HermitianPartSum
public import QICLean.Kraus.Wielandt.ConfusabilityGramBlocks
public import QICLean.Kraus.Wielandt.ConfusabilityGramIrreducible
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Gram spans of matrix spaces of dimension three

Let \(K \subseteq M_{2n \times n}(\mathbb{C})\) be a subspace of dimension at least \(3\) whose
nonzero elements have rank \(n\). For \(n = 3\) its Gram span
\(T = \operatorname{span}\{A^\dagger B : A, B \in K\}\) has dimension at least \(4\). For \(n = 4\)
the same bound holds if \(T\) contains no matrix of rank \(1\) or \(2\).

If \(\dim T \le 3\), then \(K\) contains two nonzero elements with \(A_0^\dagger A_1 = 0\), and in
suitable coordinates \([I_n; 0]\) and \([0; P]\) with a positive diagonal \(P\) belong to \(K\).
Every further element \([U; V] \in K\) gives a relation
\(U^\dagger U + V^\dagger V \in T\) with \(U, PV \in T\). The relation provides a common
eigenvector of \(U\) and \(P^{-1} V\), and then a combination of the three elements has rank less
than \(n\). For a scalar matrix \(P\) the relation is treated in
`QICLean.Kraus.Wielandt.ConfusabilityGramIrreducible`. Otherwise \(T\) is spanned by
\(1, D = P^2\) and a Hermitian matrix \(H\), and the relation says that a matrix
\(Y = W^{1/2} H W^{1/2} + C\) with \(W\) and \(C\) functions of \(D\) satisfies a quadratic equation
with scalar coefficients.

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_common_eigenvector_of_finrank_gramSpan_le_three`
* `Kraus.four_le_finrank_gramSpan_of_three_le_finrank`

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Kraus

/-! ### The weighted quadratic relation -/

section Space

variable {n : ℕ} {T : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}

/-- A matrix \(Y\) with diagonal \(Y^\dagger Y\) and diagonal \(Y - Y^\dagger\) is normal, and it
commutes with these two diagonal matrices: \(K = [Y, Y^\dagger]\) has zero diagonal, and
\(\operatorname{tr}(Y Y^\dagger)^2 = \operatorname{tr}(Y^\dagger Y)^2\) gives
\(\operatorname{tr} K^2 = 0\). -/
private lemma commute_diagonal_of_conjTranspose_mul_self {Y : Matrix (Fin n) (Fin n) ℂ}
    {g δ : Fin n → ℂ} (h₁ : Yᴴ * Y = diagonal g) (h₂ : Y - Yᴴ = diagonal δ) :
    Commute Y (diagonal g) ∧ Commute Y (diagonal δ) := by
  have hYh : Yᴴ = Y - diagonal δ := by rw [← h₂, sub_sub_cancel]
  have hK : Y * Yᴴ - Yᴴ * Y = diagonal δ * Y - Y * diagonal δ := by
    rw [hYh, Matrix.mul_sub, Matrix.sub_mul]; abel
  have hKg : ((Y * Yᴴ - Yᴴ * Y) * diagonal g).trace = 0 := by
    rw [hK]; simp [trace, mul_comm]
  have hK0 : Y * Yᴴ - Yᴴ * Y = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff]
    have h : (Y * Yᴴ - Yᴴ * Y)ᴴ * (Y * Yᴴ - Yᴴ * Y) =
        (Y * Yᴴ * (Y * Yᴴ) - Yᴴ * Y * (Yᴴ * Y)) - (Y * Yᴴ - Yᴴ * Y) * (Yᴴ * Y) -
          Yᴴ * Y * (Y * Yᴴ - Yᴴ * Y) := by
      simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose]
      noncomm_ring
    have htr : (Y * Yᴴ * (Y * Yᴴ)).trace = (Yᴴ * Y * (Yᴴ * Y)).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [h₁] at hKg
    rw [h, trace_sub, trace_sub, trace_sub, htr, trace_mul_comm (Yᴴ * Y) (_ - _), h₁, hKg]
    simp
  refine ⟨?_, (sub_eq_zero.mp (hK.symm.trans hK0)).symm⟩
  rw [← h₁]
  change Y * (Yᴴ * Y) = Yᴴ * Y * Y
  rw [← Matrix.mul_assoc, sub_eq_zero.mp hK0]

/-- A Laurent polynomial \(\alpha d + \beta d^{-1} + \gamma\) with three distinct positive zeros
vanishes. -/
private lemma eq_zero_of_three_zeros {d : Fin n → ℝ} (hd : ∀ j, 0 < d j)
    (hinj : Function.Injective d) (hn : 3 ≤ n) {α β γ : ℂ} (h : ∀ j, α * d j + β / d j + γ = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have h' : ∀ j, α * d j ^ 2 + γ * d j + β = 0 := fun j ↦ by
    have hj : (d j : ℂ) ≠ 0 := by exact_mod_cast (hd j).ne'
    have := h j
    field_simp at this
    linear_combination this
  have hne : ∀ {i j : Fin n}, i ≠ j → (d i : ℂ) - d j ≠ 0 := fun hij ↦
    sub_ne_zero.mpr (by exact_mod_cast hinj.ne hij)
  have h2 : ∀ {i j : Fin n}, i ≠ j → α * (d i + d j) + γ = 0 := fun {i j} hij ↦
    (mul_eq_zero.mp (by linear_combination h' i - h' j : ((d i : ℂ) - d j) * _ = 0)).resolve_left
      (hne hij)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂]
  have hα : α = 0 := (mul_eq_zero.mp (by linear_combination h2 h01 - h2 h02 :
    α * ((d i₁ : ℂ) - d i₂) = 0)).resolve_right (hne h12)
  have hγ : γ = 0 := by linear_combination h2 h01 - (d i₀ + d i₁ : ℂ) * hα
  exact ⟨hα, by linear_combination h' i₀ - (d i₀ : ℂ) ^ 2 * hα - d i₀ * hγ, hγ⟩

/-- **The weighted relation.** Let \(T\) be irreducible and spanned by \(1, D, H\) with a positive
diagonal \(D\) and a Hermitian \(H\), and let
\[ (u_1 D + u_2 H)^\dagger (u_1 D + u_2 H) + (v_0 + v_2 H)^\dagger D^{-1} (v_0 + v_2 H)
  = a + b D + h H . \]
Put \(W = |u_2|^2 + |v_2|^2 D^{-1}\) and \(C = u_1 \bar u_2 D + v_0 \bar v_2 D^{-1} - h/2\). Then
\(Y = W^{1/2} H W^{1/2} + C\) has scalar \(Y^\dagger Y\) and scalar \(Y - Y^\dagger\). -/
private lemma exists_scalar_relation [NeZero n]
    (hirr : ∀ V : Submodule ℂ (Fin n → ℂ), (∀ X ∈ T, ∀ v ∈ V, X *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    {d : Fin n → ℝ} (hd : ∀ j, 0 < d j) {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H)
    (hexp : ∀ X ∈ T, ∃ a b c : ℂ, X = a • 1 + b • diagonal (fun j ↦ (d j : ℂ)) + c • H)
    {u₁ u₂ v₀ v₂ : ℂ} (h2 : u₂ ≠ 0 ∨ v₂ ≠ 0) {a b h : ℝ}
    (hQ : (u₁ • diagonal (fun j ↦ (d j : ℂ)) + u₂ • H)ᴴ *
        (u₁ • diagonal (fun j ↦ (d j : ℂ)) + u₂ • H) +
      (v₀ • 1 + v₂ • H)ᴴ * diagonal (fun j ↦ (d j : ℂ)⁻¹) * (v₀ • 1 + v₂ • H) =
        (a : ℂ) • 1 + (b : ℂ) • diagonal (fun j ↦ (d j : ℂ)) + (h : ℂ) • H)
    {w : Fin n → ℝ} (hw : w = fun j ↦ √(Complex.normSq u₂ + Complex.normSq v₂ / d j))
    {c : Fin n → ℂ} (hc : c = fun j ↦ u₁ * star u₂ * d j + v₀ * star v₂ / d j - h / 2)
    {Y : Matrix (Fin n) (Fin n) ℂ}
    (hY : Y = diagonal (fun j ↦ (w j : ℂ)) * H * diagonal (fun j ↦ (w j : ℂ)) + diagonal c) :
    (∀ j, 0 < w j) ∧ (∀ j, (w j : ℂ) * w j = u₂ * star u₂ + v₂ * star v₂ / d j) ∧
      ∃ η ρ : ℂ, Y * Y = η • Y + ρ • 1 ∧ (∀ j, c j - star (c j) = η) ∧
      ∀ j, (u₂ * star u₂ + v₂ * star v₂ / d j) *
        (a + b * d j - u₁ * star u₁ * d j ^ 2 - v₀ * star v₀ / d j) + star (c j) * c j = ρ := by
  have hdC : ∀ j, (d j : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast (hd j).ne'
  have hwpos : ∀ j, 0 < w j := fun j ↦ by
    rw [hw]
    refine Real.sqrt_pos.mpr ?_
    have h₁ := Complex.normSq_nonneg u₂
    have h₂ := div_nonneg (Complex.normSq_nonneg v₂) (hd j).le
    rcases h2 with h0 | h0
    · have := Complex.normSq_pos.mpr h0; positivity
    · have := div_pos (Complex.normSq_pos.mpr h0) (hd j); linarith
  have hww : ∀ j, (w j : ℂ) * w j = u₂ * star u₂ + v₂ * star v₂ / d j := fun j ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, hw]
    have : 0 ≤ Complex.normSq u₂ + Complex.normSq v₂ / d j :=
      add_nonneg (Complex.normSq_nonneg _) (div_nonneg (Complex.normSq_nonneg _) (hd j).le)
    exact_mod_cast Real.mul_self_sqrt this
  let g : Fin n → ℂ := fun j ↦ (u₂ * star u₂ + v₂ * star v₂ / d j) *
    (a + b * d j - u₁ * star u₁ * d j ^ 2 - v₀ * star v₀ / d j) + star (c j) * c j
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ (d j : ℂ)
  let D' : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ (d j : ℂ)⁻¹
  let W : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ (w j : ℂ)
  have hDh : Dᴴ = D := by simp [D]
  have hDh' : D'ᴴ = D' := by
    rw [diagonal_conjTranspose]; congr 1; ext j; simp
  have hWh : Wᴴ = W := by simp [W]
  have hC : diagonal c = (u₁ * star u₂) • D + (v₀ * star v₂) • D' - (h / 2 : ℂ) • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [D, D', hc, hij, div_eq_mul_inv]
  have hC' : (diagonal c)ᴴ = (star u₁ * u₂) • D + (star v₀ * v₂) • D' - (h / 2 : ℂ) • 1 := by
    rw [hC]
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, hDh, hDh',
      conjTranspose_one]
    simp [mul_comm]
  have hWW : W * W = (u₂ * star u₂) • 1 + (v₂ * star v₂) • D' := by
    ext i j
    by_cases hij : i = j <;> simp [W, D', hww, hij, div_eq_mul_inv]
  have hYh : Yᴴ = W * H * W + (diagonal c)ᴴ := by
    rw [hY, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hH, hWh, Matrix.mul_assoc]
  have h₂ : Y - Yᴴ = diagonal fun j ↦ c j - star (c j) := by
    rw [hYh, hY, add_sub_add_left_eq_sub, diagonal_conjTranspose, diagonal_sub]; rfl
  have h₁ : Yᴴ * Y = diagonal g := by
    have hcomm : ∀ x : Fin n → ℂ, W * diagonal x = diagonal x * W := fun x ↦ by
      simp [W, mul_comm]
    have hquad : H * (W * W) * H + H * diagonal c + (diagonal c)ᴴ * H =
        (a : ℂ) • 1 + (b : ℂ) • D - (u₁ * star u₁) • (D * D) - (v₀ * star v₀) • D' := by
      change (u₁ • D + u₂ • H)ᴴ * (u₁ • D + u₂ • H) + (v₀ • 1 + v₂ • H)ᴴ * D' * (v₀ • 1 + v₂ • H) =
        (a : ℂ) • 1 + (b : ℂ) • D + (h : ℂ) • H at hQ
      rw [hWW, hC', hC]
      simp only [conjTranspose_add, conjTranspose_smul, hDh, hH, conjTranspose_one, Matrix.add_mul,
        Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one] at hQ ⊢
      rw [← sub_eq_zero] at hQ ⊢
      rw [← hQ]
      module
    have hexpand : Yᴴ * Y = W * (H * (W * W) * H + H * diagonal c + (diagonal c)ᴴ * H) * W +
        (diagonal c)ᴴ * diagonal c := by
      have h1 := hcomm c
      have h2 := hcomm (star c)
      rw [hYh, hY]
      change (W * H * W + (diagonal c)ᴴ) * (W * H * W + diagonal c) = _
      rw [diagonal_conjTranspose]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, h1]
      rw [← Matrix.mul_assoc W (diagonal (star c)), h2]
      simp only [Matrix.mul_assoc]
      abel
    rw [hexpand, hquad]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [g, ← hww]
      simp [W, D, D']
      ring
    · simp [W, D, D', hij]
  obtain ⟨hYg, hYδ⟩ := commute_diagonal_of_conjTranspose_mul_self h₁ h₂
  -- A diagonal matrix commuting with `Y` commutes with `T`, hence is scalar.
  have hscal : ∀ x : Fin n → ℂ, Commute Y (diagonal x) → ∀ j, x j = x 0 := fun x hx ↦ by
    have hHx : H * diagonal x = diagonal x * H := by
      ext i j
      have h := congrFun₂ hx.eq i j
      rw [hY, Matrix.add_mul, Matrix.mul_add, diagonal_mul_diagonal, diagonal_mul_diagonal,
        Matrix.add_apply, Matrix.add_apply, mul_diagonal, mul_diagonal, diagonal_mul, diagonal_mul,
        mul_diagonal, diagonal_mul] at h
      have hc : (diagonal fun k ↦ c k * x k) i j = (diagonal fun k ↦ x k * c k) i j := by
        simp [mul_comm]
      rw [hc, add_left_inj] at h
      rw [mul_diagonal, diagonal_mul]
      have hwi : (w i : ℂ) ≠ 0 := by exact_mod_cast (hwpos i).ne'
      have hwj : (w j : ℂ) ≠ 0 := by exact_mod_cast (hwpos j).ne'
      refine mul_left_cancel₀ hwi (mul_right_cancel₀ hwj ?_)
      linear_combination h
    obtain ⟨μ, hμ⟩ := eq_smul_one_of_commute_of_irreducible hirr (C := diagonal x) fun X hX ↦ by
      obtain ⟨a, b, c, rfl⟩ := hexp X hX
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, hHx, diagonal_mul_diagonal, mul_comm]
    have hj : ∀ j, x j = μ := fun j ↦ by simpa using congrFun₂ hμ j j
    exact fun j ↦ (hj j).trans (hj 0).symm
  refine ⟨hwpos, hww, c 0 - star (c 0), g 0, ?_, hscal _ hYδ, hscal g hYg⟩
  have hη : (diagonal fun j ↦ c j - star (c j)) = (c 0 - star (c 0)) • (1 : Matrix _ _ ℂ) := by
    rw [smul_one_eq_diagonal]; exact congrArg diagonal (funext (hscal _ hYδ))
  have hρ : diagonal g = g 0 • (1 : Matrix _ _ ℂ) := by
    rw [smul_one_eq_diagonal]; exact congrArg diagonal (funext (hscal g hYg))
  have hY' : Y = Yᴴ + (c 0 - star (c 0)) • 1 := by rw [← hη, ← h₂]; abel
  rw [← hρ, ← h₁]
  conv_lhs => rw [hY']
  conv_lhs => enter [2]; rw [← hY']
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, add_comm]

/-- In the situation of `exists_scalar_relation`, let \(D\) have \(n \ge 3\) distinct entries, or
let \(n = 3\). Then \(u_1 D + u_2 H\) has an eigenvector \(v\) for which
\((v_0 + v_2 H) v\) is a multiple of \(D v\). -/
private lemma exists_common_eigenvector_of_weighted_relation [NeZero n]
    (hirr : ∀ V : Submodule ℂ (Fin n → ℂ), (∀ X ∈ T, ∀ v ∈ V, X *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    {d : Fin n → ℝ} (hd : ∀ j, 0 < d j) (hn : 3 ≤ n ∧ Function.Injective d ∨ n = 3)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H)
    (hexp : ∀ X ∈ T, ∃ a b c : ℂ, X = a • 1 + b • diagonal (fun j ↦ (d j : ℂ)) + c • H)
    {u₁ u₂ v₀ v₂ : ℂ} (h2 : u₂ ≠ 0 ∨ v₂ ≠ 0) {a b h : ℝ}
    (hQ : (u₁ • diagonal (fun j ↦ (d j : ℂ)) + u₂ • H)ᴴ *
        (u₁ • diagonal (fun j ↦ (d j : ℂ)) + u₂ • H) +
      (v₀ • 1 + v₂ • H)ᴴ * diagonal (fun j ↦ (d j : ℂ)⁻¹) * (v₀ • 1 + v₂ • H) =
        (a : ℂ) • 1 + (b : ℂ) • diagonal (fun j ↦ (d j : ℂ)) + (h : ℂ) • H) :
    ∃ v ≠ 0, ∃ μ ν : ℂ, (u₁ • diagonal (fun j ↦ (d j : ℂ)) + u₂ • H) *ᵥ v = μ • v ∧
      (v₀ • 1 + v₂ • H) *ᵥ v = ν • diagonal (fun j ↦ (d j : ℂ)) *ᵥ v := by
  have hdC : ∀ j, (d j : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast (hd j).ne'
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ,
    w = fun j ↦ √(Complex.normSq u₂ + Complex.normSq v₂ / d j) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℂ,
    c = fun j ↦ u₁ * star u₂ * d j + v₀ * star v₂ / d j - h / 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin n) (Fin n) ℂ,
    Y = diagonal (fun j ↦ (w j : ℂ)) * H * diagonal (fun j ↦ (w j : ℂ)) + diagonal c := ⟨_, rfl⟩
  obtain ⟨hwpos, hww, η, ρ, hYY, hη, hρ⟩ := exists_scalar_relation hirr hd hH hexp h2 hQ hw hc hY
  have hwC : ∀ j, (w j : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast (hwpos j).ne'
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ (d j : ℂ)
  let W : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ (w j : ℂ)
  -- A common eigenvector of `D` and `H` suffices.
  have hdone : ∀ v ≠ 0, ∀ i, D *ᵥ v = (d i : ℂ) • v → ∀ κ : ℂ, H *ᵥ v = κ • v →
      ∃ v ≠ 0, ∃ μ ν : ℂ, (u₁ • D + u₂ • H) *ᵥ v = μ • v ∧
        (v₀ • 1 + v₂ • H) *ᵥ v = ν • D *ᵥ v := fun v hv i hDv κ hHv ↦
    ⟨v, hv, u₁ * d i + u₂ * κ, (v₀ + v₂ * κ) * (d i : ℂ)⁻¹,
      by rw [add_mulVec, smul_mulVec, smul_mulVec, hDv, hHv]; module,
      by
        rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hDv, hHv, smul_smul (_ * _),
          mul_assoc, inv_mul_cancel₀ (hdC i)]
        module⟩
  by_cases hinj : Function.Injective d
  · have hn3 : 3 ≤ n := hn.elim (·.1) (·.ge)
    obtain ⟨hx, hy, hη0⟩ := eq_zero_of_three_zeros hd hinj hn3
      (α := u₁ * star u₂ - star u₁ * u₂) (β := v₀ * star v₂ - star v₀ * v₂) (γ := -η) fun j ↦ by
        rw [← hη j, hc]
        simp
        ring
    obtain ⟨hA, hB, hG⟩ := eq_zero_of_three_zeros hd hinj hn3
      (α := b * (u₂ * star u₂) - v₂ * star v₂ * (u₁ * star u₁) -
        h / 2 * (u₁ * star u₂ + star u₁ * u₂))
      (β := a * (v₂ * star v₂) - u₂ * star u₂ * (v₀ * star v₀) -
        h / 2 * (v₀ * star v₂ + star v₀ * v₂))
      (γ := a * (u₂ * star u₂) + b * (v₂ * star v₂) + h ^ 2 / 4 + star u₁ * u₂ * (v₀ * star v₂) +
        star v₀ * v₂ * (u₁ * star u₂) - ρ) fun j ↦ by
        have hcj : star (c j) = star u₁ * u₂ * d j + star v₀ * v₂ / d j - h / 2 := by
          rw [hc]; simp
        have hj := hρ j
        rw [hcj, hc] at hj
        rw [← hj]
        have := hdC j
        field_simp
        ring
    by_cases hu : u₂ = 0
    · have hv : v₂ ≠ 0 := h2.resolve_left (not_not.mpr hu)
      have hu₁ : u₁ = 0 := by simpa [hu, hv] using hA
      obtain ⟨v, hv0, ν, hν⟩ :=
        (diagonal (fun j ↦ (d j : ℂ)⁻¹) * (v₀ • 1 + v₂ • H)).exists_mulVec_eq_smul
      refine ⟨v, hv0, 0, ν, by simp [hu, hu₁], ?_⟩
      rw [← mulVec_smul, ← hν, mulVec_mulVec, ← Matrix.mul_assoc, diagonal_mul_diagonal]
      simp [hdC]
    by_cases hv : v₂ = 0
    · have hv₀ : v₀ = 0 := by simpa [hv, hu] using hB
      obtain ⟨v, hv0, μ, hμ⟩ := (u₁ • D + u₂ • H).exists_mulVec_eq_smul
      exact ⟨v, hv0, μ, 0, hμ, by simp [hv, hv₀]⟩
    obtain ⟨x, rfl⟩ : ∃ x, u₁ = x * u₂ := ⟨u₁ / u₂, by field_simp⟩
    obtain ⟨y, rfl⟩ : ∃ y, v₀ = y * v₂ := ⟨v₀ / v₂, by field_simp⟩
    have hP : u₂ * star u₂ ≠ 0 := mul_ne_zero hu (star_ne_zero.mpr hu)
    have hQ' : v₂ * star v₂ ≠ 0 := mul_ne_zero hv (star_ne_zero.mpr hv)
    have hx' : star x = x := by
      rw [star_mul'] at hx
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hx :
        (x - star x) * (u₂ * star u₂) = 0)).resolve_right hP)).symm
    have hy' : star y = y := by
      rw [star_mul'] at hy
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hy :
        (y - star y) * (v₂ * star v₂) = 0)).resolve_right hQ')).symm
    simp only [star_mul', hx', hy'] at hA hB hG
    have hb : (b : ℂ) = v₂ * star v₂ * x ^ 2 + h * x := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination hA :
        ((b : ℂ) - (v₂ * star v₂ * x ^ 2 + h * x)) * (u₂ * star u₂) = 0)).resolve_right hP)
    have ha : (a : ℂ) = u₂ * star u₂ * y ^ 2 + h * y := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination hB :
        ((a : ℂ) - (u₂ * star u₂ * y ^ 2 + h * y)) * (v₂ * star v₂) = 0)).resolve_right hQ')
    let ℓ : ℂ := h / 2 + y * (u₂ * star u₂) + x * (v₂ * star v₂)
    have hρℓ : ρ = ℓ * ℓ := by
      simp only [ℓ]
      linear_combination -hG + (u₂ * star u₂) * ha + (v₂ * star v₂) * hb
    have hS : Y + ℓ • 1 = W * (H + y • 1 + x • D) * W := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [hY, W, D, hc, Matrix.add_apply, diagonal_mul, mul_diagonal, diagonal_apply_eq,
          Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, ℓ]
        linear_combination (-y - x * d i) * hww i - x * (v₂ * star v₂) * mul_inv_cancel₀ (hdC i)
      · simp [hY, W, D, hij, Matrix.mul_add]
    have hzero : (Y + ℓ • 1) * (Y - ℓ • 1) = 0 := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hYY, neg_eq_zero.mp hη0, hρℓ]
      module
    by_cases hYℓ : Y - ℓ • 1 = 0
    · refine hdone (Pi.single 0 1) (by simp) 0
        (funext fun i ↦ by by_cases hi : i = 0 <;> simp [D, mulVec_diagonal, hi]) (H 0 0)
        (funext fun i ↦ ?_)
      by_cases hi : i = 0
      · subst hi; simp
      · have h0 := congrFun₂ hYℓ i 0
        simp only [hY, Matrix.sub_apply, Matrix.add_apply, diagonal_mul, mul_diagonal,
          diagonal_apply_ne _ hi, Matrix.smul_apply, one_apply_ne hi, smul_zero, add_zero, sub_zero,
          Matrix.zero_apply, mul_eq_zero, hwC, false_or, or_false] at h0
        simp [h0, hi]
    · obtain ⟨j, hj⟩ : ∃ j, (Y - ℓ • 1) *ᵥ Pi.single j 1 ≠ 0 := by
        by_contra! h0
        exact hYℓ (Matrix.ext_of_mulVec_single fun j ↦ by rw [h0, zero_mulVec])
      have hWinj : ∀ v, W *ᵥ v = 0 → v = 0 := fun v hv ↦ funext fun i ↦ by
        simpa [W, mulVec_diagonal, hwC] using congrFun hv i
      let v := W *ᵥ (Y - ℓ • 1) *ᵥ Pi.single j 1
      have hv : (H + y • 1 + x • D) *ᵥ v = 0 := hWinj _ <| by
        simp only [v]
        rw [mulVec_mulVec, mulVec_mulVec, ← hS, mulVec_mulVec, hzero, zero_mulVec]
      have hHv : H *ᵥ v = -(y • v) - x • D *ᵥ v := by
        simp only [add_mulVec, smul_mulVec, one_mulVec] at hv
        rw [← sub_eq_zero, ← hv]; abel
      refine ⟨v, fun h0 ↦ hj (hWinj _ h0), -(u₂ * y), -(v₂ * x), ?_, ?_⟩
      · rw [add_mulVec, smul_mulVec, smul_mulVec, hHv]; module
      · rw [add_mulVec, smul_mulVec, smul_mulVec, hHv, one_mulVec]; module
  · -- Two equal entries of `D`, so that `n = 3`.
    obtain rfl := hn.resolve_left fun h ↦ hinj h.2
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
    obtain ⟨r, hr⟩ : ∃ r : ℂ, (Y - r • 1).rank ≤ 1 := by
      obtain ⟨r, hr⟩ := exists_quadratic_eq_zero (a := 1) (b := -η) (c := -ρ) one_ne_zero
        (IsAlgClosed.isSquare _)
      have h0 : (Y - r • 1) * (Y - (η - r) • 1) = 0 := by
        calc _ = (ρ + η * r - r * r) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.one_mul, Matrix.mul_one, hYY]
              module
          _ = 0 := by rw [show ρ + η * r - r * r = 0 by linear_combination -hr, zero_smul]
      have := Matrix.rank_add_rank_le_card_of_mul_eq_zero h0
      rw [Fintype.card_fin] at this
      by_cases h1 : (Y - r • 1).rank ≤ 1
      exacts [⟨r, h1⟩, ⟨η - r, by omega⟩]
    have hrD : (diagonal fun k ↦ (d k : ℂ) - d i).rank + 2 ≤ 3 :=
      rank_diagonal_add_two_le hne (sub_self _) (by rw [hij, sub_self])
    have hk₁ := Matrix.rank_add_finrank_ker (Y - r • 1)
    have hk₂ := Matrix.rank_add_finrank_ker (diagonal fun k ↦ (d k : ℂ) - d i)
    have hinf := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (Y - r • 1).mulVecLin)
      (LinearMap.ker (diagonal fun k ↦ (d k : ℂ) - d i).mulVecLin)
    have hsup := (LinearMap.ker (Y - r • 1).mulVecLin ⊔
      LinearMap.ker (diagonal fun k ↦ (d k : ℂ) - d i).mulVecLin).finrank_le
    rw [Module.finrank_fin_fun] at hsup
    obtain ⟨v, ⟨hYv, hDv⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.mp (by omega :
        1 ≤ Module.finrank ℂ ↥(LinearMap.ker (Y - r • 1).mulVecLin ⊓
          LinearMap.ker (diagonal fun k ↦ (d k : ℂ) - d i).mulVecLin)))
    -- Functions of `D` act on `v` as scalars.
    have hf : ∀ f : Fin 3 → ℂ, (∀ k, d k = d i → f k = f i) → ∀ k, f k * v k = f i * v k :=
      fun f hf k ↦ by
        have h : ((d k : ℂ) - d i) * v k = 0 := by
          simpa [mulVec_diagonal] using congrFun (show diagonal _ *ᵥ v = 0 from hDv) k
        rcases mul_eq_zero.mp h with h | h
        · rw [hf k (by exact_mod_cast sub_eq_zero.mp h)]
        · rw [h, mul_zero, mul_zero]
    have hwf : ∀ k, d k = d i → (w k : ℂ) = w i := fun k hk ↦ by simp only [hw, hk]
    have hWv : W *ᵥ v = (w i : ℂ) • v := funext fun k ↦ by
      simpa [W, mulVec_diagonal] using hf (fun k ↦ w k) hwf k
    refine hdone v hv0 i (funext fun k ↦ by
      simpa [D, mulVec_diagonal] using hf (fun k ↦ d k) (fun k hk ↦ by simp only [hk]) k)
      ((r - c i) * ((w i : ℂ)⁻¹ * (w i : ℂ)⁻¹)) (funext fun k ↦ ?_)
    have hYv' : Y *ᵥ v = r • v := by
      have h : (Y - r • 1) *ᵥ v = 0 := hYv
      simpa [sub_mulVec, smul_mulVec, sub_eq_zero] using h
    have h1 : (w k : ℂ) * (w i * (H *ᵥ v) k) + c k * v k = r * v k := by
      have h := congrFun hYv' k
      rw [hY, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at h
      change (W *ᵥ H *ᵥ W *ᵥ v + diagonal c *ᵥ v) k = _ at h
      rw [hWv, mulVec_smul] at h
      simpa [W, mulVec_diagonal] using h
    have h2 := hf c (fun k hk ↦ by simp only [hc, hk]) k
    have h3 := hf (fun k ↦ (w k : ℂ)⁻¹) (fun k hk ↦ by simp only [hwf k hk]) k
    have h4 : (H *ᵥ v) k = (w k : ℂ)⁻¹ * ((w i : ℂ)⁻¹ * ((r - c i) * v k)) := by
      rw [eq_inv_mul_iff_mul_eq₀ (hwC k), eq_inv_mul_iff_mul_eq₀ (hwC i)]
      linear_combination h1 - h2
    rw [h4, Pi.smul_apply, smul_eq_mul]
    linear_combination (w i : ℂ)⁻¹ * (r - c i) * h3

end Space

/-! ### Dimension of the Gram span -/

/-- Let \(K\) be a space of \(2n \times n\) matrices that contains \([I_n; 0]\) and \([0; P]\) with
a positive diagonal \(P\), and let its Gram span have dimension at most \(3\), where \(n = 3\), or
\(n = 4\) and the Gram span contains no matrix of rank \(1\) or \(2\). For every \([U; V] \in K\)
the matrices \(U\) and \(P^{-1} V\) have a common eigenvector. -/
theorem exists_common_eigenvector_of_finrank_gramSpan_le_three {n : ℕ}
    {K : Submodule ℂ (Matrix (Fin n ⊕ Fin n) (Fin n) ℂ)}
    (hn : n = 3 ∨ n = 4 ∧ ∀ X ∈ gramSpan K, X ≠ 0 → 3 ≤ X.rank)
    (hT : Module.finrank ℂ (gramSpan K) ≤ 3) {p : Fin n → ℝ} (hp : ∀ j, 0 < p j)
    (h₀ : fromRows 1 0 ∈ K) (h₁ : fromRows 0 (diagonal fun j ↦ (p j : ℂ)) ∈ K)
    {U V : Matrix (Fin n) (Fin n) ℂ} (hUV : fromRows U V ∈ K) :
    ∃ v ≠ 0, ∃ μ ν : ℂ, U *ᵥ v = μ • v ∧ V *ᵥ v = ν • diagonal (fun j ↦ (p j : ℂ)) *ᵥ v := by
  have : NeZero n := ⟨by omega⟩
  by_contra hpair
  have hpC : ∀ j, (p j : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast (hp j).ne'
  set P : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ (p j : ℂ)
  let P' : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ (p j : ℂ)⁻¹
  have hPh : Pᴴ = P := by simp [P]
  have hP'P : P' * P = 1 := by simp [P, P', hpC]
  let T := gramSpan K
  have hadj : ∀ X ∈ T, Xᴴ ∈ T := fun X ↦ conjTranspose_mem_gramSpan
  have h1 : 1 ∈ T := by simpa using fromRows_gram_mem h₀ h₀
  have hPP : P * P ∈ T := by simpa [hPh] using fromRows_gram_mem h₁ h₁
  have hU : U ∈ T := by simpa using fromRows_gram_mem h₀ hUV
  have hPV : P * V ∈ T := by simpa [hPh] using fromRows_gram_mem h₁ hUV
  have hquad : Uᴴ * U + Vᴴ * V ∈ T := fromRows_gram_mem hUV hUV
  have hV : ∀ v, ∀ ν : ℂ, (P * V) *ᵥ v = ν • (P * P) *ᵥ v → V *ᵥ v = ν • P *ᵥ v :=
    fun v ν h ↦ by
      have := congrArg (P' *ᵥ ·) h
      simpa only [mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hP'P, Matrix.one_mul] using this
  have hno : ¬∃ v ≠ 0, ∀ X ∈ T, ∃ μ : ℂ, X *ᵥ v = μ • v := by
    rintro ⟨v, hv, h⟩
    obtain ⟨μ, hμ⟩ := h U hU
    obtain ⟨ν, hν⟩ := h _ hPV
    obtain ⟨δ, hδ⟩ := h _ hPP
    have hδ0 : δ ≠ 0 := fun h0 ↦ hv <| funext fun j ↦ by
      simpa [P, h0, mulVec_diagonal, hpC] using congrFun hδ j
    exact hpair ⟨v, hv, μ, ν * δ⁻¹, hμ, hV v _ (by
      rw [hν, hδ, smul_smul, mul_assoc, inv_mul_cancel₀ hδ0, mul_one])⟩
  have hirr := fun W (hW : ∀ X ∈ T, ∀ v ∈ W, X *ᵥ v ∈ W) ↦
    irreducible_of_no_common_eigenvector hn h1 hadj hno hW
  by_cases hscal : ∀ j, p j = p 0
  · -- `P` is a scalar matrix.
    have hP : P = (p 0 : ℂ) • 1 := by simp only [P, hscal _, ← smul_one_eq_diagonal]
    have hV' : ∀ v, ∀ ν : ℂ, V *ᵥ v = ν • v → V *ᵥ v = (ν * (p 0 : ℂ)⁻¹) • P *ᵥ v :=
      fun v ν h ↦ by
        rw [h, hP, smul_mulVec, one_mulVec, smul_smul, mul_assoc, inv_mul_cancel₀ (hpC 0), mul_one]
    have hVT : V ∈ T := by
      have := T.smul_mem (p 0 : ℂ)⁻¹ hPV
      rwa [hP, Matrix.smul_mul, Matrix.one_mul, inv_smul_smul₀ (hpC 0)] at this
    refine conjTranspose_mul_self_add_not_mem_of_linearIndependent hT hadj hirr
      (fun N ↦ eq_zero_of_mul_self_eq_zero_of_no_common_eigenvector hn hT h1 hadj hno)
      h1 hU hVT ?_ hquad
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • 1 + c 1 • U + c 2 • V = 0 := by simpa [Fin.sum_univ_three] using hc
    have h2 : c 2 = 0 := by
      by_contra h2
      obtain ⟨v, hv, μ, hμ⟩ := U.exists_mulVec_eq_smul
      refine hpair ⟨v, hv, μ, _, hμ, hV' v (-(c 2)⁻¹ * (c 0 + c 1 * μ)) ?_⟩
      have h := congrArg (· *ᵥ v) hc'
      simp only [add_mulVec, smul_mulVec, one_mulVec, hμ, zero_mulVec] at h
      rw [mul_smul, neg_smul, ← smul_neg, eq_inv_smul_iff₀ h2, ← sub_eq_zero, ← h]
      module
    have h3 : c 1 = 0 := by
      by_contra h3
      obtain ⟨v, hv, ν, hν⟩ := V.exists_mulVec_eq_smul
      refine hpair ⟨v, hv, -(c 1)⁻¹ * c 0, _, ?_, hV' v ν hν⟩
      have h := congrArg (· *ᵥ v) hc'
      simp only [add_mulVec, smul_mulVec, one_mulVec, h2, zero_smul, add_zero, zero_mulVec] at h
      rw [mul_smul, neg_smul, ← smul_neg, eq_inv_smul_iff₀ h3, ← sub_eq_zero, ← h]
      module
    have h4 : c 0 = 0 := by simpa [h2, h3] using hc'
    intro j
    fin_cases j <;> assumption
  · -- `P` is not a scalar matrix.
    let d : Fin n → ℝ := fun j ↦ p j ^ 2
    have hd : ∀ j, 0 < d j := fun j ↦ pow_pos (hp j) 2
    set D : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ (d j : ℂ) with hDdef
    have hDP : P * P = D := by simp [P, D, d, sq]
    have hDh : Dᴴ = D := by simp [D]
    rw [hDP] at hPP
    simp only [hDP] at hV
    have hinj : 3 ≤ n ∧ Function.Injective d ∨ n = 3 := by
      rcases hn with h | ⟨rfl, hr⟩
      · exact .inr h
      · push Not at hscal
        obtain ⟨j, hj⟩ := hscal
        have := distinct_diag_of_nonscalar_gramSpan_rank_ge_three hr hp ⟨j, 0, hj⟩ h1 hPP
        exact .inl ⟨by norm_num, fun i j h ↦
          this ((pow_left_inj₀ (hp i).le (hp j).le two_ne_zero).mp h)⟩
    -- A Hermitian element outside the span of `1` and `D`.
    obtain ⟨H, hHT, hH, hH'⟩ : ∃ H ∈ T, H.IsHermitian ∧
        H ∉ Submodule.span ℂ (Set.range ![1, D]) := by
      by_contra! h
      refine hno ⟨Pi.single 0 1, by simp, fun X hX ↦ ?_⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
        (Submodule.le_of_forall_isSelfAdjoint_mem hadj h hX)
      refine ⟨c 0 + c 1 * d 0, funext fun i ↦ ?_⟩
      by_cases hi : i = 0 <;>
        simp [Fin.sum_univ_two, D, hi]
    have hli : LinearIndependent ℂ ![1, D] := by
      refine LinearIndependent.pair_iff.mpr fun x y hxy ↦ ?_
      push Not at hscal
      obtain ⟨j, hj⟩ := hscal
      have hx : ∀ i, x + y * d i = 0 := fun i ↦ by simpa [D] using congrFun₂ hxy i i
      have hy : y = 0 := by
        have h : y * (d j - d 0) = 0 := by linear_combination hx j - hx 0
        refine (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ?_)
        exact_mod_cast fun h ↦ hj ((pow_left_inj₀ (hp j).le (hp 0).le two_ne_zero).mp h)
      exact ⟨by simpa [hy] using hx 0, hy⟩
    have hspan : Submodule.span ℂ (Set.range (Fin.snoc ![1, D] H : Fin 3 → _)) = T :=
      (linearIndependent_finSnoc.mpr ⟨hli, hH'⟩).span_range_eq_of_finrank_le
        (fun j ↦ by fin_cases j; exacts [h1, hPP, hHT]) (by simpa using hT)
    have hexp : ∀ X ∈ T, ∃ a b c : ℂ, X = a • 1 + b • D + c • H := fun X hX ↦ by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan ▸ hX)
      exact ⟨c 0, c 1, c 2, by rw [← hc, Fin.sum_univ_three]; rfl⟩
    obtain ⟨u₀, u₁, u₂, hUe⟩ := hexp U hU
    obtain ⟨v₀, v₁, v₂, hVe⟩ := hexp _ hPV
    have hVe' : V = P' * (P * V) := by rw [← Matrix.mul_assoc, hP'P, Matrix.one_mul]
    -- Subtract multiples of `[1; 0]` and `[0; P]`.
    have hsub : fromRows (u₁ • D + u₂ • H) (P' * (v₀ • 1 + v₂ • H)) ∈ K := by
      have h := K.sub_mem (K.sub_mem hUV (K.smul_mem u₀ h₀)) (K.smul_mem v₁ h₁)
      have hP'D : P' * D = P := by rw [← hDP, ← Matrix.mul_assoc, hP'P, Matrix.one_mul]
      convert h using 1
      rw [smul_fromRows, smul_fromRows, fromRows_sub, fromRows_sub, smul_zero, smul_zero, sub_zero,
        sub_zero]
      congr 1
      · rw [hUe]; module
      · rw [hVe', hVe]
        simp only [Matrix.mul_add, Matrix.mul_smul, hP'D]
        module
    obtain ⟨a, b, h, hQ⟩ : ∃ a b h : ℝ, (u₁ • D + u₂ • H)ᴴ * (u₁ • D + u₂ • H) +
        (v₀ • 1 + v₂ • H)ᴴ * diagonal (fun j ↦ (d j : ℂ)⁻¹) * (v₀ • 1 + v₂ • H) =
          (a : ℂ) • 1 + (b : ℂ) • D + (h : ℂ) • H := by
      have hP'h : P'ᴴ * P' = diagonal fun j ↦ (d j : ℂ)⁻¹ := by simp [P', d, sq]
      have hmem := fromRows_gram_mem hsub hsub
      rw [conjTranspose_mul, Matrix.mul_assoc _ P'ᴴ, ← Matrix.mul_assoc P'ᴴ, hP'h,
        ← Matrix.mul_assoc _ (diagonal _)] at hmem
      set Q := (u₁ • D + u₂ • H)ᴴ * (u₁ • D + u₂ • H) +
        (v₀ • 1 + v₂ • H)ᴴ * diagonal (fun j ↦ (d j : ℂ)⁻¹) * (v₀ • 1 + v₂ • H)
      obtain ⟨a, b, c, habc⟩ := hexp Q hmem
      have hQh : Qᴴ = Q := by
        have hdh : (diagonal fun j ↦ (d j : ℂ)⁻¹)ᴴ = diagonal fun j ↦ (d j : ℂ)⁻¹ := by
          rw [← hP'h, conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [Q, conjTranspose_add (_ * _), conjTranspose_mul, conjTranspose_conjTranspose,
          hdh, Matrix.mul_assoc]
      have hQ2 : Q = (2⁻¹ : ℂ) • (Q + Qᴴ) := by rw [hQh]; module
      refine ⟨a.re, b.re, c.re, ?_⟩
      rw [hQ2, habc]
      simp only [conjTranspose_add, conjTranspose_smul, hDh, hH.eq, conjTranspose_one,
        Complex.re_eq_add_conj, Complex.star_def]
      module
    obtain ⟨v, hv, μ, ν, hμ, hν⟩ : ∃ v ≠ 0, ∃ μ ν : ℂ, (u₁ • D + u₂ • H) *ᵥ v = μ • v ∧
        (v₀ • 1 + v₂ • H) *ᵥ v = ν • D *ᵥ v := by
      by_cases h2 : u₂ ≠ 0 ∨ v₂ ≠ 0
      · exact exists_common_eigenvector_of_weighted_relation hirr hd hinj hH hexp h2 hQ
      · obtain ⟨rfl, rfl⟩ : u₂ = 0 ∧ v₂ = 0 := by tauto
        have hd0 : (d 0 : ℂ) ≠ 0 := by exact_mod_cast (hd 0).ne'
        refine ⟨Pi.single 0 1, by simp, u₁ * d 0, v₀ * (d 0 : ℂ)⁻¹, ?_, ?_⟩ <;>
          funext i <;> by_cases hi : i = 0 <;> simp [D, hi, hd0]
    refine hpair ⟨v, hv, u₀ + μ, v₁ + ν, ?_, hV v _ ?_⟩
    · rw [hUe, add_assoc, add_mulVec, hμ, smul_mulVec, one_mulVec, add_smul]
    · rw [hVe, add_right_comm, add_mulVec, hν, smul_mulVec, add_smul, add_comm]

/-- **Lower bound for the Gram span.** Let \(K \subseteq M_{2n \times n}(\mathbb{C})\) have
dimension at least \(3\) and let its nonzero elements have rank \(n\), where \(n = 3\), or
\(n = 4\) and the Gram span contains no matrix of rank \(1\) or \(2\). Then the Gram span
\(\operatorname{span}\{A^\dagger B : A, B \in K\}\) has dimension at least \(4\). -/
theorem four_le_finrank_gramSpan_of_three_le_finrank {m : Type*} [Fintype m] {n : ℕ}
    (hm : Fintype.card m = n + n) {K : Submodule ℂ (Matrix m (Fin n) ℂ)}
    (hn : n = 3 ∨ n = 4 ∧ ∀ X ∈ gramSpan K, X ≠ 0 → 3 ≤ X.rank)
    (hdim : 3 ≤ Module.finrank ℂ K) (hrank : ∀ A ∈ K, A ≠ 0 → A.rank = n) :
    4 ≤ Module.finrank ℂ (gramSpan K) := by
  by_contra hlt
  obtain ⟨A₀, hA₀, A₁, hA₁, hA₀ne, hA₁ne, h₀₁⟩ :=
    exists_orthogonal_pair_of_gramSpan_le_finrank (K := K) (by omega) (by omega)
  obtain ⟨K', p, hdim', hrank', hT', hs', hp, h₀, h₁⟩ :=
    exists_block_coordinates_of_orthogonal_pair hm hrank hA₀ hA₁ hA₀ne hA₁ne h₀₁
      (s := if n = 3 then 0 else 3) fun X hX hX0 ↦ by
        split_ifs with h
        exacts [Nat.zero_le _, (hn.resolve_left h).2 X hX hX0]
  obtain ⟨A, hA, hAnot⟩ := K'.exists_mem_notMem_span_range
    ![fromRows 1 0, fromRows 0 (diagonal fun j ↦ (p j : ℂ))] (by rw [Fintype.card_fin]; omega)
  obtain ⟨U, V, rfl⟩ : ∃ U V, A = fromRows U V := ⟨_, _, (fromRows_toRows A).symm⟩
  obtain ⟨v, hv, μ, ν, hμ, hν⟩ := exists_common_eigenvector_of_finrank_gramSpan_le_three
    (hn.imp_right fun h ↦ ⟨h.1, by simpa [h.1] using hs'⟩) (by omega) hp h₀ h₁ hA
  obtain ⟨rfl, rfl⟩ := eq_smul_of_common_eigenvector hrank' h₀ h₁ hA hv hμ hν
  exact hAnot <| (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    ⟨![μ, ν], by simp [smul_fromRows, fromRows_add]⟩

end Kraus

end
