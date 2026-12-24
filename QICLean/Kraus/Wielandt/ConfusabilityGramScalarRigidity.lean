/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import QICLean.Init.EmptyIndex
import QICLean.Kraus.Wielandt.ConfusabilityGramDiagonalRigidity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Scalar \(3\)-dimensional Gram-span rigidity in \(M_3(\mathbb{C})\)

This file proves the scalar branch of the \(3\)-dimensional Gram-span common-eigenvector
theorem:

1. **Multiplicity forcing for square-scalar Hermitian matrices:** every Hermitian matrix
   \(L \in M_3(\mathbb{C})\) with \(L^2 = \alpha I_3\) admits an eigenspace of dimension at
   least \(2\).
2. **Skew-commutator quadratic rigidity:** Hermitian matrices \(L_1, L_2 \in M_3(\mathbb{C})\)
   satisfying \(L_1^2 + L_2^2 + i s (L_1 L_2 - L_2 L_1) = c I_3\) with \(|s| < 1\) share a common
   eigenvector in \(\mathbb{C}^3\).
3. **Scalar \(3\)-dimensional Gram-span common-eigenvector theorem:** if a self-adjoint subspace
   \(T \subseteq M_3(\mathbb{C})\) of dimension at most \(3\) contains
   \(I_3, U, V, U^\dagger U + V^\dagger V\), then \(U\) and \(V\) share a common eigenvector.

**Scope restriction (general dimension \(D \ge 6\)):** supplies the scalar \(M_3(\mathbb{C})\)
common-eigenvector theorem consumed by `ConfusabilityGramCompression.lean` for the
\(D = 6, r \ge 12\) collapse; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_common_eigenvector_of_comm`
* `Kraus.exists_eigenspace_finrank_ge_two_of_sq_smul`
* `Kraus.exists_common_eigenvector_of_skew_quad`
* `Kraus.exists_common_eigenvector_of_scalar_gramSpan_le_three`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open Matrix

namespace Kraus

local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℂ

/-- Any two commuting \(D \times D\) complex matrices (\(D \ge 1\)) share a nonzero common
eigenvector. -/
theorem exists_common_eigenvector_of_comm {D : ℕ} [NeZero D]
    {A B : Matrix (Fin D) (Fin D) ℂ} (hcomm : A * B = B * A) :
    ∃ v : Fin D → ℂ, v ≠ 0 ∧ (∃ μ : ℂ, A *ᵥ v = μ • v) ∧ (∃ ν : ℂ, B *ᵥ v = ν • v) := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A.mulVecLin
  let E := Module.End.eigenspace A.mulVecLin μ
  have hB_inv : ∀ v ∈ E, B.mulVecLin v ∈ E := fun v hv ↦ by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change A *ᵥ v = μ • v at hv
    change A *ᵥ (B *ᵥ v) = μ • (B *ᵥ v)
    rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hv, mulVec_smul]
  let f : Module.End ℂ E := B.mulVecLin.restrict hB_inv
  have : Nontrivial E := (Submodule.nontrivial_iff_ne_bot).mpr hμ
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue f
  obtain ⟨⟨v, hvE⟩, hveig⟩ := hν.exists_hasEigenvector
  refine ⟨v, fun h0 ↦ hveig.2 (Subtype.ext h0), ⟨μ, Module.End.mem_eigenspace_iff.mp hvE⟩,
    ⟨ν, by simpa [f] using congrArg Subtype.val hveig.apply_eq_smul⟩⟩

/-- Every Hermitian matrix \(L \in M_3(\mathbb{C})\) whose square is a real scalar multiple of
the identity admits an eigenspace of dimension at least \(2\). -/
theorem exists_eigenspace_finrank_ge_two_of_sq_smul {L : Mat3} (hLh : L.IsHermitian)
    {α : ℝ} (hL2 : L * L = (α : ℂ) • (1 : Mat3)) :
    ∃ μ : ℂ, 2 ≤ Module.finrank ℂ (Module.End.eigenspace L.mulVecLin μ) := by
  let U : Mat3 := hLh.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hLh.eigenvectorUnitary.property
  have hLspec : L = U * diagonal (RCLike.ofReal ∘ hLh.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hLh.spectral_theorem
  have heig_sq : ∀ j : Fin 3, (hLh.eigenvalues j) ^ 2 = α := fun j ↦ by
    have hdiag : diagonal (RCLike.ofReal ∘ hLh.eigenvalues) *
        diagonal (RCLike.ofReal ∘ hLh.eigenvalues) = (α : ℂ) • (1 : Mat3) := by
      calc _ = Uᴴ * (L * L) * U := by
              conv_rhs => rw [hLspec]
              simp only [mul_assoc, ← mul_assoc Uᴴ U, hUhU, one_mul, mul_one]
        _ = (α : ℂ) • (1 : Mat3) := by rw [hL2, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUhU]
    have hent := congrFun (congrFun hdiag j) j
    simp only [diagonal_mul_diagonal, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul, mul_one, Function.comp_apply, Complex.coe_algebraMap] at hent
    have hR : hLh.eigenvalues j * hLh.eigenvalues j = α := by exact_mod_cast hent
    linarith [sq (hLh.eigenvalues j)]
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : Fin 3, i ≠ j ∧ hLh.eigenvalues i = hLh.eigenvalues j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((heig_sq 0).trans (heig_sq 1).symm) with h | h
    · exact ⟨0, 1, by decide, h⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((heig_sq 0).trans (heig_sq 2).symm) with h' | h'
      · exact ⟨0, 2, by decide, h'⟩
      · exact ⟨1, 2, by decide, by linarith⟩
  refine ⟨(hLh.eigenvalues i : ℂ), ?_⟩
  have hcol_eig : ∀ a : Fin 3, L *ᵥ U.col a = (hLh.eigenvalues a : ℂ) • U.col a := fun a ↦ by
    have hLU : L * U = U * diagonal (RCLike.ofReal ∘ hLh.eigenvalues) := by
      conv_lhs => rw [hLspec]; simp only [mul_assoc, hUhU, mul_one]
    have h1 := congrArg (· *ᵥ Pi.single a (1 : ℂ)) hLU
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one] at h1
    rw [h1, show diagonal (RCLike.ofReal ∘ hLh.eigenvalues) *ᵥ Pi.single a (1 : ℂ) =
        (hLh.eigenvalues a : ℂ) • Pi.single a (1 : ℂ) by
      ext b; simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hba : b = a <;> simp [hba], mulVec_smul, mulVec_single_one]
  let S : Submodule ℂ (Fin 3 → ℂ) := Submodule.span ℂ {U.col i, U.col j}
  have hS_le : S ≤ Module.End.eigenspace L.mulVecLin (hLh.eigenvalues i : ℂ) := by
    rw [Submodule.span_le]; intro v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact Module.End.mem_eigenspace_iff.mpr (hcol_eig i)
    · exact Module.End.mem_eigenspace_iff.mpr (by change L *ᵥ U.col j = _; rw [hcol_eig j, heq])
  have hli : LinearIndependent ℂ ![U.col i, U.col j] := by
    rw [Fintype.linearIndependent_iff]; intro c hc t
    have hmul : U *ᵥ (c 0 • Pi.single i (1 : ℂ) + c 1 • Pi.single j (1 : ℂ)) = 0 := by
      simpa [Fin.sum_univ_two, mulVec_add, mulVec_smul, mulVec_single_one] using hc
    have hzero := congrArg (Uᴴ *ᵥ ·) hmul
    rw [mulVec_mulVec, hUhU, one_mulVec, mulVec_zero] at hzero
    fin_cases t
    · simpa [hij.symm] using congrFun hzero i
    · simpa [hij] using congrFun hzero j
  have hS_dim : Module.finrank ℂ S = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ ({U.col i, U.col j} : Set (Fin 3 → ℂ))) = 2
    rw [show ({U.col i, U.col j} : Set (Fin 3 → ℂ)) = Set.range ![U.col i, U.col j] by
      ext x; simp [or_comm], finrank_span_eq_card hli, Fintype.card_fin]
  exact hS_dim ▸ Submodule.finrank_mono hS_le

/-- **Skew-commutator quadratic rigidity on \(M_3(\mathbb{C})\).**
If Hermitian matrices \(L_1, L_2 \in M_3(\mathbb{C})\) satisfy
\(L_1^2 + L_2^2 + i s (L_1 L_2 - L_2 L_1) = c I_3\) with \(s, c \in \mathbb{R}\) and \(|s| < 1\),
then \(L_1\) and \(L_2\) share a common eigenvector in \(\mathbb{C}^3\). -/
theorem exists_common_eigenvector_of_skew_quad {L₁ L₂ : Mat3} (hL₁h : L₁ᴴ = L₁) (hL₂h : L₂ᴴ = L₂)
    {s c : ℝ} (hs : |s| < 1)
    (heq : L₁ * L₁ + L₂ * L₂ + ((s : ℂ) * Complex.I) • (L₁ * L₂ - L₂ * L₁) = (c : ℂ) • (1 : Mat3)) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (∃ μ : ℂ, L₁ *ᵥ v = μ • v) ∧ (∃ ν : ℂ, L₂ *ᵥ v = ν • v) := by
  by_cases hs0 : s = 0
  · rw [hs0, Complex.ofReal_zero, zero_mul, zero_smul, add_zero] at heq
    have hL2sq_h : (L₂ * L₂).IsHermitian := by simp [IsHermitian, conjTranspose_mul, hL₂h]
    by_cases hscalar : ∃ α : ℝ, L₂ * L₂ = (α : ℂ) • (1 : Mat3)
    · obtain ⟨α, hα⟩ := hscalar
      have hL1sq : L₁ * L₁ = ((c - α : ℝ) : ℂ) • (1 : Mat3) := by
        rw [hα] at heq
        ext i j; have h := congrFun (congrFun heq i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub] at h ⊢
        linear_combination h
      obtain ⟨μ₁, hμ₁⟩ := exists_eigenspace_finrank_ge_two_of_sq_smul hL₁h hL1sq
      obtain ⟨μ₂, hμ₂⟩ := exists_eigenspace_finrank_ge_two_of_sq_smul hL₂h hα
      set E₁ := Module.End.eigenspace L₁.mulVecLin μ₁
      set E₂ := Module.End.eigenspace L₂.mulVecLin μ₂
      have hinter_pos : 0 < Module.finrank ℂ ↥(E₁ ⊓ E₂) := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq E₁ E₂
        have htop : Module.finrank ℂ ↥(E₁ ⊔ E₂) ≤ 3 :=
          (Submodule.finrank_le (E₁ ⊔ E₂)).trans_eq (by simp)
        omega
      have hne_bot : (E₁ ⊓ E₂ : Submodule ℂ (Fin 3 → ℂ)) ≠ ⊥ := fun hbot ↦ by
        rw [hbot, finrank_bot] at hinter_pos; omega
      obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨v, hvne, ⟨μ₁, Module.End.mem_eigenspace_iff.mp hv.1⟩,
        ⟨μ₂, Module.End.mem_eigenspace_iff.mp hv.2⟩⟩
    · let U : Mat3 := hL2sq_h.eigenvectorUnitary
      have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hL2sq_h.eigenvectorUnitary.property
      have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hL2sq_h.eigenvectorUnitary.property
      have hspec : L₂ * L₂ = U * diagonal (RCLike.ofReal ∘ hL2sq_h.eigenvalues) * Uᴴ := by
        simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
          hL2sq_h.spectral_theorem
      have hnot_const : ¬ (∀ j : Fin 3, hL2sq_h.eigenvalues j = hL2sq_h.eigenvalues 0) :=
        fun hc ↦ hscalar ⟨hL2sq_h.eigenvalues 0, by
          have hd0 : diagonal (RCLike.ofReal ∘ hL2sq_h.eigenvalues) =
              (hL2sq_h.eigenvalues 0 : ℂ) • (1 : Mat3) := by
            ext i j; by_cases hij : i = j
            · subst hij; simp [hc i]
            · simp [hij]
          conv_lhs => rw [hspec]
          rw [hd0, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUUh]⟩
      obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin 3, ∀ j : Fin 3, j ≠ a₀ →
          hL2sq_h.eigenvalues j ≠ hL2sq_h.eigenvalues a₀ := by
        by_cases h01 : hL2sq_h.eigenvalues 0 = hL2sq_h.eigenvalues 1
        · refine ⟨2, fun j hj ↦ ?_⟩
          have h02 : hL2sq_h.eigenvalues 0 ≠ hL2sq_h.eigenvalues 2 := fun h ↦
            hnot_const fun k ↦ by fin_cases k; exacts [rfl, h01.symm, h.symm]
          fin_cases j; exacts [h02, h01 ▸ h02, absurd rfl hj]
        · by_cases h02 : hL2sq_h.eigenvalues 0 = hL2sq_h.eigenvalues 2
          · refine ⟨1, fun j hj ↦ ?_⟩
            fin_cases j; exacts [h01, absurd rfl hj, h02 ▸ h01]
          · refine ⟨0, fun j hj ↦ ?_⟩
            fin_cases j; exacts [absurd rfl hj, Ne.symm h01, Ne.symm h02]
      let lam₀ : ℂ := (hL2sq_h.eigenvalues a₀ : ℂ)
      let v : Fin 3 → ℂ := U.col a₀
      have hvne : v ≠ 0 := fun h0 ↦ one_ne_zero <| by
        have := congrFun (congrFun hUhU a₀) a₀
        simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at this
        rw [← this]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [show U r a₀ = 0 by simpa [v, col_apply] using congrFun h0 r]
      have hL2sq_v : (L₂ * L₂) *ᵥ v = lam₀ • v := by
        have h1 : (L₂ * L₂) * U = U * diagonal (RCLike.ofReal ∘ hL2sq_h.eigenvalues) := by
          conv_lhs => rw [hspec]; simp only [mul_assoc, hUhU, mul_one]
        have h2 := congrArg (· *ᵥ Pi.single a₀ (1 : ℂ)) h1
        rw [← mulVec_mulVec _ (L₂ * L₂) U, mulVec_single_one, ← mulVec_mulVec _ U] at h2
        rw [h2, show diagonal (RCLike.ofReal ∘ hL2sq_h.eigenvalues) *ᵥ Pi.single a₀ (1 : ℂ) =
            lam₀ • Pi.single a₀ (1 : ℂ) by
          ext b; simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
          by_cases hba : b = a₀ <;> simp [hba, lam₀], mulVec_smul, mulVec_single_one]
      have heig_uniq : ∀ w : Fin 3 → ℂ, (L₂ * L₂) *ᵥ w = lam₀ • w → ∃ μ : ℂ, w = μ • v :=
        fun w hw ↦ by
          let y : Fin 3 → ℂ := Uᴴ *ᵥ w
          have hy : ∀ j : Fin 3, j ≠ a₀ → y j = 0 := fun j hja ↦ by
            have h1 := congrArg (Uᴴ *ᵥ ·) hw
            rw [mulVec_mulVec, mulVec_smul, show Uᴴ * (L₂ * L₂) =
                diagonal (RCLike.ofReal ∘ hL2sq_h.eigenvalues) * Uᴴ by
              conv_lhs => rw [hspec]; simp only [mul_assoc, ← mul_assoc Uᴴ U, hUhU, one_mul],
              ← mulVec_mulVec] at h1
            have hj := congrFun h1 j
            simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
              Complex.coe_algebraMap, lam₀] at hj
            have hne : (hL2sq_h.eigenvalues j : ℂ) - (hL2sq_h.eigenvalues a₀ : ℂ) ≠ 0 :=
              sub_ne_zero.mpr (by exact_mod_cast ha₀ j hja)
            exact (mul_eq_zero.mp (by linear_combination hj :
              ((hL2sq_h.eigenvalues j : ℂ) - (hL2sq_h.eigenvalues a₀ : ℂ)) * y j = 0)).resolve_left
              hne
          let c₀ : ℂ := y a₀
          refine ⟨c₀, ?_⟩
          have hy_eq : y = c₀ • Pi.single a₀ (1 : ℂ) := by
            ext j; by_cases hja : j = a₀
            · subst hja; simp [c₀]
            · simp [hja, hy j hja]
          rw [show w = U *ᵥ y by simp [y, mulVec_mulVec, hUUh], hy_eq, mulVec_smul,
            mulVec_single_one]
      have hcomm1 : (L₂ * L₂) * L₁ = L₁ * (L₂ * L₂) := by
        rw [show L₂ * L₂ = (c : ℂ) • (1 : Mat3) - L₁ * L₁ from eq_sub_of_add_eq' heq,
          sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, mul_assoc]
      exact ⟨v, hvne,
        heig_uniq (L₁ *ᵥ v) (by rw [mulVec_mulVec, hcomm1, ← mulVec_mulVec, hL2sq_v, mulVec_smul]),
        heig_uniq (L₂ *ᵥ v)
          (by rw [mulVec_mulVec, mul_assoc, ← mulVec_mulVec, hL2sq_v, mulVec_smul])⟩
  · let Z : Mat3 := L₁ + Complex.I • L₂
    let A : Mat3 := Zᴴ * Z; let B : Mat3 := Z * Zᴴ
    have hZh : Zᴴ = L₁ - Complex.I • L₂ := by
      simp [Z, conjTranspose_add, conjTranspose_smul, hL₁h, hL₂h, Complex.conj_I, sub_eq_add_neg]
    have hA_eq : A = L₁ * L₁ + L₂ * L₂ + Complex.I • (L₁ * L₂ - L₂ * L₁) := by
      ext i j; simp only [A, Z, hZh, sub_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(L₂ * L₂) i j * Complex.I_sq
    have hB_eq : B = L₁ * L₁ + L₂ * L₂ - Complex.I • (L₁ * L₂ - L₂ * L₁) := by
      ext i j; simp only [B, Z, hZh, add_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(L₂ * L₂) i j * Complex.I_sq
    let p : ℝ := (1 + s) / 2; let q : ℝ := (1 - s) / 2
    have hp_pos : 0 < p := by simp only [p]; linarith [(abs_lt.mp hs).1]
    have hlin : (p : ℂ) • (A - (c : ℂ) • (1 : Mat3)) +
        (q : ℂ) • (B - (c : ℂ) • (1 : Mat3)) = 0 := by
      ext i j; have h := congrFun (congrFun heq i) j
      simp only [hA_eq, hB_eq, p, q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat] at h ⊢
      linear_combination h
    let β : ℝ := -(q / p)
    set M : Mat3 := B - (c : ℂ) • (1 : Mat3)
    have hAc_eq : A - (c : ℂ) • (1 : Mat3) = (β : ℂ) • M := by
      have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      ext i j; have h := congrFun (congrFun hlin i) j
      simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul, β, Complex.ofReal_neg, Complex.ofReal_div] at h ⊢
      field_simp [hpC]; linear_combination h
    have htr_eq : ((A - (c : ℂ) • (1 : Mat3)) * (A - (c : ℂ) • (1 : Mat3))).trace =
        (M * M).trace := by
      have htr1 : A.trace = B.trace := trace_mul_comm Zᴴ Z
      have htr2 : (A * A).trace = (B * B).trace := by
        simpa [A, B, mul_assoc] using trace_mul_comm Zᴴ (Z * Zᴴ * Z)
      simp only [M, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, mul_one,
        one_mul, trace_sub, trace_smul, htr1, htr2]
    have hβ2_ne : ((1 - β ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have hne : 1 - β ^ 2 ≠ 0 := fun h0 ↦ hs0 <| by
        have h1 : p ^ 2 = q ^ 2 := by simp only [β] at h0; field_simp [hp_pos.ne'] at h0; linarith
        simp only [p, q] at h1; linarith
      exact_mod_cast hne
    have htrM2 : (M * M).trace = 0 := by
      have h1 : ((A - (c : ℂ) • (1 : Mat3)) * (A - (c : ℂ) • (1 : Mat3))).trace =
          ((β ^ 2 : ℝ) : ℂ) * (M * M).trace := by
        rw [hAc_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul]
        push_cast; ring
      have h2 : ((1 - β ^ 2 : ℝ) : ℂ) * (M * M).trace = 0 := by
        push_cast at h1 ⊢; linear_combination h1 - htr_eq
      exact (mul_eq_zero.mp h2).resolve_left hβ2_ne
    have hMh : Mᴴ = M := by
      simp [M, B, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_one]
    have hM0 : M = 0 := by
      have hsumR : ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2 = 0 := by
        have hC : ((∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2 : ℝ) : ℂ) = 0 := by
          rw [← htrM2, trace]; simp only [diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hMji : M j i = star (M i j) := by
            simpa [conjTranspose_apply] using congrFun (congrFun hMh.symm j) i
          change ((‖M i j‖ ^ 2 : ℝ) : ℂ) = M i j * M j i
          rw [hMji, mul_comm, star_mul_self_eq_norm_sq]
        exact_mod_cast hC
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsumR i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)))
    have hAB : A = B :=
      (sub_eq_zero.mp (by rw [hAc_eq, hM0, smul_zero])).trans (sub_eq_zero.mp hM0).symm
    have hcomm : L₁ * L₂ = L₂ * L₁ := by
      have hdiff : (2 * Complex.I) • (L₁ * L₂ - L₂ * L₁) = 0 := by
        ext i j; have h := congrFun (congrFun hAB i) j
        simp only [hA_eq, hB_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.zero_apply, smul_eq_mul] at h ⊢
        linear_combination h
      exact sub_eq_zero.mp
        ((smul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    exact exists_common_eigenvector_of_comm hcomm

private theorem exists_hermitian_slice_generators {T : Submodule ℂ Mat3}
    (hT3 : Module.finrank ℂ T ≤ 3) (hTadj : ∀ X ∈ T, Xᴴ ∈ T) (hI : (1 : Mat3) ∈ T) :
    let TH := hermitianSlice T
    ∃ E₁ E₂ : Mat3, E₁ᴴ = E₁ ∧ E₂ᴴ = E₂ ∧
      (∀ X ∈ TH, ∃ r₀ r₁ r₂ : ℝ, X = (r₀ : ℂ) • (1 : Mat3) + (r₁ : ℂ) • E₁ + (r₂ : ℂ) • E₂) ∧
      (∀ X ∈ T, ∃ c₀ c₁ c₂ : ℂ, X = c₀ • (1 : Mat3) + c₁ • E₁ + c₂ • E₂) := by
  intro TH
  have hTH_le3 : Module.finrank ℝ TH ≤ 3 := by rw [finrank_hermitianSlice T hTadj]; exact hT3
  have hI_TH : (1 : Mat3) ∈ TH := ⟨hI, conjTranspose_one⟩
  set S1 : Submodule ℝ ↥TH := Submodule.span ℝ {(⟨1, hI_TH⟩ : ↥TH)}
  have hS1_dim : Module.finrank ℝ S1 = 1 :=
    finrank_span_singleton (fun h0 ↦ (one_ne_zero : (1 : Mat3) ≠ 0) (congrArg Subtype.val h0))
  have hex_step : ∀ S : Submodule ℝ ↥TH, ∃ E : ↥TH,
      S ≠ ⊤ → Module.finrank ℝ S < Module.finrank ℝ ↥(S ⊔ Submodule.span ℝ ({E} : Set ↥TH)) :=
    fun S ↦ by
      by_cases htop : S = ⊤
      · exact ⟨0, fun h ↦ absurd htop h⟩
      · obtain ⟨E, hEnot⟩ : ∃ E : ↥TH, E ∉ S := by
          by_contra hall; push Not at hall; exact htop (eq_top_iff.mpr fun x _ ↦ hall x)
        refine ⟨E, fun _ ↦ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left ?_)⟩
        exact fun h ↦ hEnot (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self E))
  obtain ⟨E₁, hE₁⟩ := hex_step S1
  set S2 : Submodule ℝ ↥TH := S1 ⊔ Submodule.span ℝ ({E₁} : Set ↥TH)
  obtain ⟨E₂, hE₂⟩ := hex_step S2
  set S3 : Submodule ℝ ↥TH := S2 ⊔ Submodule.span ℝ ({E₂} : Set ↥TH)
  have hS3_top : S3 = ⊤ := by
    by_cases h1 : S1 = ⊤
    · exact eq_top_iff.mpr (h1 ▸ le_trans le_sup_left le_sup_left)
    · by_cases h2 : S2 = ⊤
      · exact eq_top_iff.mpr (h2 ▸ le_sup_left)
      · have hd1 := hE₁ h1; have hd2 := hE₂ h2; have hle := Submodule.finrank_le S3
        exact Submodule.eq_top_of_finrank_eq (by omega)
  have hgen : ∀ X : ↥TH, ∃ r₀ r₁ r₂ : ℝ,
      X.val = (r₀ : ℂ) • (1 : Mat3) + (r₁ : ℂ) • E₁.val + (r₂ : ℂ) • E₂.val := fun X ↦ by
    obtain ⟨y, hy, z₂, hz₂, hyz⟩ :=
      Submodule.mem_sup.mp (hS3_top.symm ▸ Submodule.mem_top : X ∈ S3)
    obtain ⟨z₀, hz₀, z₁, hz₁, hz01⟩ := Submodule.mem_sup.mp hy
    obtain ⟨r₀, rfl⟩ := Submodule.mem_span_singleton.mp hz₀
    obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
    obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
    refine ⟨r₀, r₁, r₂, ?_⟩
    have hval := congrArg Subtype.val (hz01.symm ▸ hyz)
    ext i j; simpa [Complex.real_smul] using congrFun (congrFun hval.symm i) j
  refine ⟨E₁.val, E₂.val, E₁.property.2, E₂.property.2, fun X hX ↦ hgen ⟨X, hX⟩, fun X hX ↦ ?_⟩
  obtain ⟨hA, hB, hXeq⟩ := hermitianSlice_decomp hTadj X hX
  obtain ⟨a₀, a₁, a₂, hAe⟩ := hgen ⟨_, hA⟩; obtain ⟨b₀, b₁, b₂, hBe⟩ := hgen ⟨_, hB⟩
  dsimp only at hAe hBe
  refine ⟨a₀ + Complex.I * b₀, a₁ + Complex.I * b₁, a₂ + Complex.I * b₂, ?_⟩
  rw [hXeq, hAe, hBe]; ext i j; simp; ring

/-- **Scalar \(3\)-dimensional Gram-span common-eigenvector theorem.**
If a self-adjoint subspace \(T \subseteq M_3(\mathbb{C})\) of dimension at most \(3\) contains
\(I_3\), \(U\), \(V\), and \(U^\dagger U + V^\dagger V\), then \(U\) and \(V\) share a common
eigenvector in \(\mathbb{C}^3\). -/
theorem exists_common_eigenvector_of_scalar_gramSpan_le_three {T : Submodule ℂ Mat3}
    (hT3 : Module.finrank ℂ T ≤ 3) (hTadj : ∀ X ∈ T, Xᴴ ∈ T) {U V : Mat3}
    (hI : (1 : Mat3) ∈ T) (hU : U ∈ T) (hV : V ∈ T) (hquad : Uᴴ * U + Vᴴ * V ∈ T) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (∃ μ : ℂ, U *ᵥ v = μ • v) ∧ (∃ ν : ℂ, V *ᵥ v = ν • v) := by
  set TH := hermitianSlice T
  obtain ⟨E₁, E₂, hE₁h, hE₂h, hTH_span, hT_span⟩ :=
    exists_hermitian_slice_generators hT3 hTadj hI
  obtain ⟨u₀, a₁, a₂, hUeq⟩ := hT_span U hU
  obtain ⟨v₀, b₁, b₂, hVeq⟩ := hT_span V hV
  let U' : Mat3 := a₁ • E₁ + a₂ • E₂; let V' : Mat3 := b₁ • E₁ + b₂ • E₂
  have hU'eq : U' = U - u₀ • (1 : Mat3) := by simp only [U', hUeq]; abel
  have hV'eq : V' = V - v₀ • (1 : Mat3) := by simp only [V', hVeq]; abel
  suffices h : ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (∃ μ : ℂ, U' *ᵥ v = μ • v) ∧ (∃ ν : ℂ, V' *ᵥ v = ν • v) by
    obtain ⟨v, hvne, ⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := h
    exact ⟨v, hvne,
      ⟨μ + u₀, by rw [show U = U' + u₀ • (1 : Mat3) by rw [hU'eq]; abel,
        add_mulVec, hμ, smul_mulVec, one_mulVec, add_smul]⟩,
      ⟨ν + v₀, by rw [show V = V' + v₀ • (1 : Mat3) by rw [hV'eq]; abel,
        add_mulVec, hν, smul_mulVec, one_mulVec, add_smul]⟩⟩
  by_cases hdet : a₁ * b₂ - a₂ * b₁ = 0
  · apply exists_common_eigenvector_of_comm
    ext i j
    simp only [U', V', add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((E₁ * E₂) i j - (E₂ * E₁) i j) * hdet
  · have hquad'_TH : U'ᴴ * U' + V'ᴴ * V' ∈ TH := by
      have hsub : ∀ (X : Mat3) (c : ℂ), (X - c • (1 : Mat3))ᴴ * (X - c • (1 : Mat3)) =
          Xᴴ * X - star c • X - c • Xᴴ + (star c * c) • (1 : Mat3) := fun X c ↦ by
        simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, sub_mul, mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one, mul_comm c (star c)]; abel
      refine ⟨?_, by simp [conjTranspose_add, conjTranspose_mul]⟩
      rw [hU'eq, hV'eq, hsub U u₀, hsub V v₀,
        show (Uᴴ * U - star u₀ • U - u₀ • Uᴴ + (star u₀ * u₀) • (1 : Mat3)) +
            (Vᴴ * V - star v₀ • V - v₀ • Vᴴ + (star v₀ * v₀) • (1 : Mat3)) =
            (Uᴴ * U + Vᴴ * V) - star u₀ • U - u₀ • Uᴴ - star v₀ • V - v₀ • Vᴴ +
            (star u₀ * u₀ + star v₀ * v₀) • (1 : Mat3) by rw [add_smul]; abel]
      exact T.add_mem (T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem hquad (T.smul_mem _ hU))
        (T.smul_mem _ (hTadj U hU))) (T.smul_mem _ hV)) (T.smul_mem _ (hTadj V hV)))
        (T.smul_mem _ hI)
    obtain ⟨d₀, d₁, d₂, hstar⟩ := hTH_span _ hquad'_TH
    let g₁₁ : ℝ := ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2; let g₂₂ : ℝ := ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2
    let w₁₂ : ℂ := star a₁ * a₂ + star b₁ * b₂
    let g₁₂ : ℝ := w₁₂.re; let s : ℝ := w₁₂.im
    have hΔ_eq : g₁₁ * g₂₂ - g₁₂ ^ 2 - s ^ 2 = ‖a₁ * b₂ - a₂ * b₁‖ ^ 2 := by
      have hC : ((g₁₁ * g₂₂ - g₁₂ ^ 2 - s ^ 2 : ℝ) : ℂ) = ((‖a₁ * b₂ - a₂ * b₁‖ ^ 2 : ℝ) : ℂ) := by
        have hw_sq : ((g₁₂ ^ 2 + s ^ 2 : ℝ) : ℂ) = star w₁₂ * w₁₂ := by
          rw [star_mul_self_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [g₁₂, s, sq]
        rw [← star_mul_self_eq_norm_sq]
        have h1 : ((‖a₁‖ ^ 2 : ℝ) : ℂ) = star a₁ * a₁ := (star_mul_self_eq_norm_sq _).symm
        have h2 : ((‖b₁‖ ^ 2 : ℝ) : ℂ) = star b₁ * b₁ := (star_mul_self_eq_norm_sq _).symm
        have h3 : ((‖a₂‖ ^ 2 : ℝ) : ℂ) = star a₂ * a₂ := (star_mul_self_eq_norm_sq _).symm
        have h4 : ((‖b₂‖ ^ 2 : ℝ) : ℂ) = star b₂ * b₂ := (star_mul_self_eq_norm_sq _).symm
        have h5 : ((g₁₂ ^ 2 : ℝ) : ℂ) + ((s ^ 2 : ℝ) : ℂ) = star w₁₂ * w₁₂ := by
          simpa [Complex.ofReal_add] using hw_sq
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, g₁₁, g₂₂, Complex.ofReal_add,
          h1, h2, h3, h4]
        have hlag : (star a₁ * a₁ + star b₁ * b₁) * (star a₂ * a₂ + star b₂ * b₂) -
            star w₁₂ * w₁₂ = star (a₁ * b₂ - a₂ * b₁) * (a₁ * b₂ - a₂ * b₁) := by
          simp only [w₁₂, star_sub, star_add, star_mul', star_star]; ring
        linear_combination hlag - h5
      exact_mod_cast hC
    let Δ : ℝ := g₁₁ * g₂₂ - g₁₂ ^ 2
    have hΔ_gt : s ^ 2 < Δ := by
      have hpos : 0 < ‖a₁ * b₂ - a₂ * b₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdet)
      simp only [Δ]; linarith
    have hΔ_pos : 0 < Δ := lt_of_le_of_lt (sq_nonneg s) hΔ_gt
    have hg11_pos : 0 < g₁₁ := by
      by_contra h0; push Not at h0
      have hg11_0 : g₁₁ = 0 := le_antisymm h0 (by positivity)
      simp only [Δ, hg11_0, zero_mul] at hΔ_pos; linarith [sq_nonneg g₁₂]
    let r₁ : ℝ := Real.sqrt g₁₁; let r₂ : ℝ := Real.sqrt (Δ / g₁₁); let t : ℝ := g₁₂ / r₁
    have hr1_pos : 0 < r₁ := Real.sqrt_pos.mpr hg11_pos
    have hr2_pos : 0 < r₂ := Real.sqrt_pos.mpr (div_pos hΔ_pos hg11_pos)
    have hr1_sq : r₁ ^ 2 = g₁₁ := Real.sq_sqrt hg11_pos.le
    have hr2_sq : r₂ ^ 2 = Δ / g₁₁ := Real.sq_sqrt (div_pos hΔ_pos hg11_pos).le
    have hr1r2_sq : (r₁ * r₂) ^ 2 = Δ := by
      rw [mul_pow, hr1_sq, hr2_sq, mul_div_cancel₀ _ hg11_pos.ne']
    have hr1r2_pos : 0 < r₁ * r₂ := mul_pos hr1_pos hr2_pos
    let K₁ : Mat3 := (r₁ : ℂ) • E₁ + (t : ℂ) • E₂; let K₂ : Mat3 := (r₂ : ℂ) • E₂
    have hK₁h : K₁ᴴ = K₁ := by simp [K₁, conjTranspose_add, conjTranspose_smul, hE₁h, hE₂h]
    have hK₂h : K₂ᴴ = K₂ := by simp [K₂, conjTranspose_smul, hE₂h]
    let s' : ℝ := s / (r₁ * r₂)
    have hs'_lt : |s'| < 1 := by
      rw [abs_lt]; constructor <;>
        nlinarith only [show s' ^ 2 < 1 by
          rw [show s' ^ 2 = s ^ 2 / Δ by rw [div_pow, hr1r2_sq], div_lt_one hΔ_pos]; exact hΔ_gt]
    let c₁ : ℝ := d₁ / r₁; let c₂ : ℝ := (d₂ - c₁ * t) / r₂
    have hK_eq : K₁ * K₁ + K₂ * K₂ + ((s' : ℂ) * Complex.I) • (K₁ * K₂ - K₂ * K₁) =
        (d₀ : ℂ) • (1 : Mat3) + (c₁ : ℂ) • K₁ + (c₂ : ℂ) • K₂ := by
      have hquad_exp : U'ᴴ * U' + V'ᴴ * V' =
          (g₁₁ : ℂ) • (E₁ * E₁) + (g₂₂ : ℂ) • (E₂ * E₂) + (g₁₂ : ℂ) • (E₁ * E₂ + E₂ * E₁) +
            ((s : ℂ) * Complex.I) • (E₁ * E₂ - E₂ * E₁) := by
        have hw_reim : w₁₂ = (g₁₂ : ℂ) + (s : ℂ) * Complex.I := (Complex.re_add_im w₁₂).symm
        have hw_conj : star w₁₂ = (g₁₂ : ℂ) - (s : ℂ) * Complex.I := by
          rw [hw_reim, Complex.star_def]; simp [Complex.conj_I, sub_eq_add_neg]
        ext i j
        simp only [U', V', conjTranspose_add, conjTranspose_smul, hE₁h, hE₂h, add_mul, mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, g₁₁, g₂₂, Complex.ofReal_add, ← star_mul_self_eq_norm_sq]
        have h1 : (star a₁ * a₂ + star b₁ * b₂) = (g₁₂ : ℂ) + (s : ℂ) * Complex.I := hw_reim
        have h2 : (a₁ * star a₂ + b₁ * star b₂) = (g₁₂ : ℂ) - (s : ℂ) * Complex.I := by
          simpa [w₁₂, star_add, star_mul', mul_comm] using hw_conj
        linear_combination (E₁ * E₂) i j * h1 + (E₂ * E₁) i j * h2
      have hLHS : K₁ * K₁ + K₂ * K₂ + ((s' : ℂ) * Complex.I) • (K₁ * K₂ - K₂ * K₁) =
          U'ᴴ * U' + V'ᴴ * V' := by
        rw [hquad_exp]
        have ht_r1 : t * r₁ = g₁₂ := div_mul_cancel₀ g₁₂ hr1_pos.ne'
        have ht2_r22 : t ^ 2 + r₂ ^ 2 = g₂₂ := by
          have : t ^ 2 = g₁₂ ^ 2 / g₁₁ := by rw [div_pow, hr1_sq]
          rw [this, hr2_sq, ← add_div]; simp only [Δ]; field_simp [hg11_pos.ne']; ring
        have hs'_mul : s' * (r₁ * r₂) = s := div_mul_cancel₀ s hr1r2_pos.ne'
        ext i j
        simp only [K₁, K₂, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        have hr1C : (r₁ : ℂ) * (r₁ : ℂ) = (g₁₁ : ℂ) := by exact_mod_cast (by linarith [sq r₁])
        have htC : (t : ℂ) * (r₁ : ℂ) = (g₁₂ : ℂ) := by exact_mod_cast ht_r1
        have hg22C : (t : ℂ) * (t : ℂ) + (r₂ : ℂ) * (r₂ : ℂ) = (g₂₂ : ℂ) := by
          exact_mod_cast (by linarith [sq t, sq r₂])
        have hsC : (s' : ℂ) * ((r₁ : ℂ) * (r₂ : ℂ)) = (s : ℂ) := by exact_mod_cast hs'_mul
        linear_combination (E₁ * E₁) i j * hr1C + (E₂ * E₂) i j * hg22C +
          ((E₁ * E₂) i j + (E₂ * E₁) i j) * htC +
          ((E₁ * E₂) i j - (E₂ * E₁) i j) * Complex.I * hsC
      have hRHS : (d₀ : ℂ) • (1 : Mat3) + (c₁ : ℂ) • K₁ + (c₂ : ℂ) • K₂ =
          (d₀ : ℂ) • (1 : Mat3) + (d₁ : ℂ) • E₁ + (d₂ : ℂ) • E₂ := by
        have hc1_r1 : c₁ * r₁ = d₁ := div_mul_cancel₀ d₁ hr1_pos.ne'
        have hc2_r2 : c₁ * t + c₂ * r₂ = d₂ := by rw [div_mul_cancel₀ _ hr2_pos.ne']; ring
        ext i j; simp only [K₁, K₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have h1C : (c₁ : ℂ) * (r₁ : ℂ) = (d₁ : ℂ) := by exact_mod_cast hc1_r1
        have h2C : (c₁ : ℂ) * (t : ℂ) + (c₂ : ℂ) * (r₂ : ℂ) = (d₂ : ℂ) := by exact_mod_cast hc2_r2
        linear_combination E₁ i j * h1C + E₂ i j * h2C
      rw [hLHS, hstar, hRHS]
    let L₁ : Mat3 := K₁ - ((c₁ / 2 : ℝ) : ℂ) • (1 : Mat3)
    let L₂ : Mat3 := K₂ - ((c₂ / 2 : ℝ) : ℂ) • (1 : Mat3)
    have hL₁h : L₁ᴴ = L₁ := by
      simp [L₁, conjTranspose_sub, conjTranspose_smul, hK₁h, conjTranspose_one]
    have hL₂h : L₂ᴴ = L₂ := by
      simp [L₂, conjTranspose_sub, conjTranspose_smul, hK₂h, conjTranspose_one]
    have hL_eq : L₁ * L₁ + L₂ * L₂ + ((s' : ℂ) * Complex.I) • (L₁ * L₂ - L₂ * L₁) =
        ((d₀ + c₁ ^ 2 / 4 + c₂ ^ 2 / 4 : ℝ) : ℂ) • (1 : Mat3) := by
      ext i j; have h := congrFun (congrFun hK_eq i) j
      simp only [L₁, L₂, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] at h ⊢
      linear_combination h
    obtain ⟨v, hvne, ⟨μ₁, hμ₁⟩, ⟨μ₂, hμ₂⟩⟩ :=
      exists_common_eigenvector_of_skew_quad hL₁h hL₂h hs'_lt hL_eq
    have hK₁v : K₁ *ᵥ v = (μ₁ + ((c₁ / 2 : ℝ) : ℂ)) • v := by
      rw [show K₁ = L₁ + ((c₁ / 2 : ℝ) : ℂ) • (1 : Mat3) by simp only [L₁]; abel,
        add_mulVec, hμ₁, smul_mulVec, one_mulVec, add_smul]
    have hK₂v : K₂ *ᵥ v = (μ₂ + ((c₂ / 2 : ℝ) : ℂ)) • v := by
      rw [show K₂ = L₂ + ((c₂ / 2 : ℝ) : ℂ) • (1 : Mat3) by simp only [L₂]; abel,
        add_mulVec, hμ₂, smul_mulVec, one_mulVec, add_smul]
    let lam₂ : ℂ := ((r₂ : ℂ))⁻¹ * (μ₂ + ((c₂ / 2 : ℝ) : ℂ))
    have hE₂v : E₂ *ᵥ v = lam₂ • v := by
      have hr2C : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr2_pos.ne'
      rw [show E₂ = ((r₂ : ℂ))⁻¹ • K₂ by
            simp only [K₂, smul_smul, inv_mul_cancel₀ hr2C, one_smul],
        smul_mulVec, hK₂v, smul_smul]
    let lam₁ : ℂ := ((r₁ : ℂ))⁻¹ * (μ₁ + ((c₁ / 2 : ℝ) : ℂ) - (t : ℂ) * lam₂)
    have hE₁v : E₁ *ᵥ v = lam₁ • v := by
      have hr1C : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr1_pos.ne'
      rw [show E₁ = ((r₁ : ℂ))⁻¹ • (K₁ - (t : ℂ) • E₂) by
            simp only [K₁, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hr1C, one_smul],
        smul_mulVec, sub_mulVec, hK₁v, smul_mulVec, hE₂v, smul_smul, ← sub_smul, smul_smul]
    exact ⟨v, hvne,
      ⟨a₁ * lam₁ + a₂ * lam₂, by
        rw [show U' = a₁ • E₁ + a₂ • E₂ from rfl, add_mulVec, smul_mulVec, smul_mulVec,
          hE₁v, hE₂v, smul_smul, smul_smul, ← add_smul]⟩,
      ⟨b₁ * lam₁ + b₂ * lam₂, by
        rw [show V' = b₁ • E₁ + b₂ • E₂ from rfl, add_mulVec, smul_mulVec, smul_mulVec,
          hE₁v, hE₂v, smul_smul, smul_smul, ← add_smul]⟩⟩

end Kraus

end
