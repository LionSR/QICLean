/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourDimThree

/-!
# Traceless Pauli normalization in the scalar \((8, 4)\) branch

Establishes the common-eigenvector obstruction, block linear-independence criterion, and traceless
Pauli normalization \([I_4; 0], [0; I_4], [M; N], [L; M]\) for a \(4\)-dimensional
constant-rank-\(4\) subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) in the scalar
\(P = I_4, \dim_{\mathbb{C}} T \le 4\) branch:

1. **Common-eigenvector obstruction:** linear independence of
   \([I_4; 0], [0; I_4], [U_2; V_2], [U_3; V_3]\) in a constant-rank-\(4\) subspace rules out any
   nontrivial common eigenvector of \((\alpha U_2 + \beta U_3, \alpha V_2 + \beta V_3)\).
2. **Block linear independence:** linear independence of
   \([I_4; 0], [0; I_4], [M; N], [L; M]\) in a constant-rank-\(4\) subspace forces
   \(L, M, N\) to be linearly independent.
3. **Traceless Pauli normalization:** every \(4\)-dimensional constant-rank-\(4\) subspace
   containing \([I_4; 0]\) and \([0; I_4]\) whose Gram span \(T\) has \(\dim_{\mathbb{C}} T \le 4\)
   and avoids ranks \(1\) and \(2\) contains linearly independent
   \([I_4; 0], [0; I_4], [M; N], [L; M]\) with traceless linearly independent \(L, M, N \in T\).

**Scope restriction (general dimension \(D \ge 6\)):** supplies the traceless Pauli normalization
for the scalar \((8, 4)\) Gram-span closure; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.topBlock4`
* `Kraus.botBlock4`
* `Kraus.stackMat4_top_bot`
* `Kraus.stackMat4_smul_add`
* `Kraus.no_common_eig_of_pauli_li`
* `Kraus.linearIndependent_pauliBlocks_of_scalar_li`
* `Kraus.exists_pauli_normalized_of_scalar_gramSpan_eq_four`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### Block extraction and common-eigenvector obstruction -/

/-- Top \(4 \times 4\) block of an \(8 \times 4\) complex matrix. -/
def topBlock4 (A : Mat84) : Mat4 := Matrix.of fun i j ↦ A ⟨i.val, by omega⟩ j

/-- Bottom \(4 \times 4\) block of an \(8 \times 4\) complex matrix. -/
def botBlock4 (A : Mat84) : Mat4 := Matrix.of fun i j ↦ A ⟨i.val + 4, by omega⟩ j

/-- Reassembling the top and bottom \(4 \times 4\) blocks of \(A \in M_{8 \times 4}(\mathbb{C})\)
via `stackMat4` recovers \(A\). -/
lemma stackMat4_top_bot (A : Mat84) :
    stackMat4 (topBlock4 A) (botBlock4 A) = A := by
  ext i j; by_cases hi : i.val < 4
  · simp [stackMat4, topBlock4, hi]
  · have hsub : i.val - 4 + 4 = i.val := by omega
    simp [stackMat4, botBlock4, hi, hsub]

/-- Linearity of vertical block stacking under \(2\)-term linear combinations. -/
lemma stackMat4_smul_add (c d : ℂ) (U₁ V₁ U₂ V₂ : Mat4) :
    c • stackMat4 U₁ V₁ + d • stackMat4 U₂ V₂ =
      stackMat4 (c • U₁ + d • U₂) (c • V₁ + d • V₂) := by
  ext i j; by_cases hi : i.val < 4 <;> simp [stackMat4, hi]

private lemma gram_top_bot (A : Mat84) :
    (stackMat4 1 0)ᴴ * A = topBlock4 A ∧ (stackMat4 0 1)ᴴ * A = botBlock4 A := by
  constructor <;> (conv_lhs => rw [← stackMat4_top_bot A, stackMat4_conjTranspose_mul]) <;> simp

private lemma finrank_span_pair_of_li {E : Type*} [AddCommGroup E] [Module ℂ E] {x y : E}
    (hli : LinearIndependent ℂ ![x, y]) :
    Module.finrank ℂ (Submodule.span ℂ ({x, y} : Set E)) = 2 := by
  rw [show ({x, y} : Set E) = Set.range ![x, y] by ext z; simp [or_comm],
    finrank_span_eq_card hli, Fintype.card_fin]

/-- **Common-eigenvector obstruction for scalar-normalized \((8, 4)\) subspaces.** Linear
independence of \([I_4; 0], [0; I_4], [U_2; V_2], [U_3; V_3]\) in a constant-rank-\(4\) subspace
\(K \subseteq M_{8 \times 4}(\mathbb{C})\) rules out any nontrivial common eigenvector of
\((\alpha U_2 + \beta U_3, \alpha V_2 + \beta V_3)\). -/
theorem no_common_eig_of_pauli_li {Ksub : Submodule ℂ Mat84} {U₂ V₂ U₃ V₃ : Mat4}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 1 ∈ Ksub)
    (hA₂ : stackMat4 U₂ V₂ ∈ Ksub) (hA₃ : stackMat4 U₃ V₃ ∈ Ksub)
    (hli : LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 1, stackMat4 U₂ V₂, stackMat4 U₃ V₃]) :
    ∀ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) → ∀ v : Fin 4 → ℂ, v ≠ 0 →
      ¬ ((∃ μ : ℂ, (α • U₂ + β • U₃) *ᵥ v = μ • v) ∧
         (∃ ν : ℂ, (α • V₂ + β • V₃) *ᵥ v = ν • v)) := by
  rintro α β hab v hvne ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩
  let Dcomb := α • stackMat4 U₂ V₂ + β • stackMat4 U₃ V₃ -
    μ • stackMat4 1 0 - ν • stackMat4 0 1
  have hDmem : Dcomb ∈ Ksub := Ksub.sub_mem (Ksub.sub_mem (Ksub.add_mem (Ksub.smul_mem α hA₂)
    (Ksub.smul_mem β hA₃)) (Ksub.smul_mem μ hA₀)) (Ksub.smul_mem ν hA₁)
  have hDne : Dcomb ≠ 0 := fun h0 ↦ by
    have hlin := Fintype.linearIndependent_iff.mp hli ![-μ, -ν, α, β] (by
      simpa [Fin.sum_univ_four, Dcomb, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h0)
    rcases hab with hα | hβ; exacts [hα (hlin 2), hβ (hlin 3)]
  have hDeq : Dcomb =
      stackMat4 (α • U₂ + β • U₃ - μ • 1) (α • V₂ + β • V₃ - ν • 1) := by
    ext i j; by_cases hi : i.val < 4 <;> simp [Dcomb, stackMat4, hi]
  have hkill : Dcomb *ᵥ v = 0 := by
    rw [hDeq, stackMat4_mulVec_eq_zero_iff]
    exact ⟨by rw [sub_mulVec, hμ, smul_mulVec, one_mulVec, sub_self],
      by rw [sub_mulVec, hν, smul_mulVec, one_mulVec, sub_self]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker Dcomb.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  simp only [Matrix.finrank_range_mulVecLin] at hrn; change Dcomb.rank + _ = 4 at hrn; rw [hrank
      Dcomb hDmem hDne] at hrn
  exact hvne ((Submodule.mem_bot ℂ).mp
    ((Submodule.finrank_eq_zero.mp (by omega) : LinearMap.ker Dcomb.mulVecLin = ⊥) ▸ hkill))

/-- **Linear independence of Pauli blocks.** If \([I_4; 0], [0; I_4], [M; N], [L; M]\) are linearly
independent inside a constant-rank-\(4\) subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\), then
the three \(4 \times 4\) blocks \(L, M, N\) are linearly independent. -/
theorem linearIndependent_pauliBlocks_of_scalar_li {Ksub : Submodule ℂ Mat84} {L M N : Mat4}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 1 ∈ Ksub)
    (hA₂ : stackMat4 M N ∈ Ksub) (hA₃ : stackMat4 L M ∈ Ksub)
    (hli : LinearIndependent ℂ ![stackMat4 1 0, stackMat4 0 1, stackMat4 M N, stackMat4 L M]) :
    LinearIndependent ℂ ![L, M, N] := by
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
  obtain ⟨c, hcsum, k₀, hck₀⟩ := hdep
  have hrel : c 0 • L + c 1 • M + c 2 • N = 0 := by simpa [Fin.sum_univ_three] using hcsum
  let S3 : Submodule ℂ Mat4 := Submodule.span ℂ ({(1 : Mat4), L, M, N} : Set Mat4)
  have hS3_le : Module.finrank ℂ S3 ≤ 3 := by
    have hsolve : ∀ (a₀ a₁ a₂ : ℂ) (X₀ X₁ X₂ : Mat4), a₀ ≠ 0 →
        a₀ • X₀ + a₁ • X₁ + a₂ • X₂ = 0 →
        X₀ ∈ Submodule.span ℂ ({(1 : Mat4), X₁, X₂} : Set Mat4) := by
      intro a₀ a₁ a₂ X₀ X₁ X₂ ha₀ h
      have hEq : X₀ = (-(a₁ / a₀)) • X₁ + (-(a₂ / a₀)) • X₂ := by
        ext i j; have hij := congrFun (congrFun h i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
        field_simp [ha₀]; linear_combination hij
      rw [hEq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hdrop : ∃ A B : Mat4, S3 ≤ Submodule.span ℂ ({(1 : Mat4), A, B} : Set Mat4) := by
      fin_cases k₀
      · refine ⟨M, N, Submodule.span_le.mpr fun Z hZ ↦ ?_⟩
        rcases hZ with h | h | h | h <;> rw [h]
        exacts [Submodule.subset_span (by simp), hsolve (c 0) (c 1) (c 2) L M N hck₀ hrel,
          Submodule.subset_span (by simp), Submodule.subset_span (by simp)]
      · refine ⟨L, N, Submodule.span_le.mpr fun Z hZ ↦ ?_⟩
        rcases hZ with h | h | h | h <;> rw [h]
        exacts [Submodule.subset_span (by simp), Submodule.subset_span (by simp),
          hsolve (c 1) (c 0) (c 2) M L N hck₀ (by rw [← hrel]; module),
          Submodule.subset_span (by simp)]
      · refine ⟨L, M, Submodule.span_le.mpr fun Z hZ ↦ ?_⟩
        rcases hZ with h | h | h | h <;> rw [h]
        exacts [Submodule.subset_span (by simp), Submodule.subset_span (by simp),
          Submodule.subset_span (by simp),
          hsolve (c 2) (c 0) (c 1) N L M hck₀ (by rw [← hrel]; module)]
    obtain ⟨A, B, hle⟩ := hdrop
    have h3 : Module.finrank ℂ (Submodule.span ℂ ({(1 : Mat4), A, B} : Set Mat4)) ≤ 3 := by
      rw [show Submodule.span ℂ ({(1 : Mat4), A, B} : Set Mat4) =
            LinearMap.range (Fintype.linearCombination ℂ ![(1 : Mat4), A, B]) by
          rw [Fintype.range_linearCombination]; congr 1; ext x
          simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
            Set.mem_singleton_iff, eq_comm]]
      exact (LinearMap.finrank_range_le _).trans (by simp)
    exact (Submodule.finrank_mono hle).trans h3
  have h1S : (1 : Mat4) ∈ S3 := Submodule.subset_span (by simp)
  have hLS : L ∈ S3 := Submodule.subset_span (by simp)
  have hMS : M ∈ S3 := Submodule.subset_span (by simp)
  have hNS : N ∈ S3 := Submodule.subset_span (by simp)
  obtain ⟨α, β, hab, v, hvne, hμ, hν⟩ :=
    exists_common_eigenvector_of_quotient_le_two h1S hS3_le hMS hLS hNS hMS
  exact no_common_eig_of_pauli_li hrank hA₀ hA₁ hA₂ hA₃ hli α β hab v hvne ⟨hμ, hν⟩

/-! ### Traceless Pauli normalization -/

/-- Subtracting the trace parts of both blocks of a stacked matrix. -/
private lemma stackMat4_traceless_eq_sp (B : Mat84) :
    stackMat4 (topBlock4 B - ((topBlock4 B).trace / 4) • 1)
        (botBlock4 B - ((botBlock4 B).trace / 4) • 1) =
      B - ((topBlock4 B).trace / 4) • stackMat4 1 0 -
        ((botBlock4 B).trace / 4) • stackMat4 0 1 := by
  conv_rhs => rw [← stackMat4_top_bot B]
  ext i j; by_cases hi : i.val < 4 <;> simp [stackMat4, topBlock4, botBlock4, hi]

/-- The traceless parts of two vectors outside the successive spans stay independent. -/
private lemma linearIndependent_traceless_stack_sp {B₂ B₃ : Mat84}
    (hli01 : LinearIndependent ℂ ![stackMat4 1 0, stackMat4 0 1])
    (hB₂not : B₂ ∉ Submodule.span ℂ ({stackMat4 1 0, stackMat4 0 1} : Set Mat84))
    (hB₃not : B₃ ∉ Submodule.span ℂ ({stackMat4 1 0, stackMat4 0 1} : Set Mat84) ⊔
      Submodule.span ℂ {B₂}) :
    LinearIndependent ℂ ![stackMat4 1 0, stackMat4 0 1,
      stackMat4 (topBlock4 B₂ - ((topBlock4 B₂).trace / 4) • 1)
        (botBlock4 B₂ - ((botBlock4 B₂).trace / 4) • 1),
      stackMat4 (topBlock4 B₃ - ((topBlock4 B₃).trace / 4) • 1)
        (botBlock4 B₃ - ((botBlock4 B₃).trace / 4) • 1)] := by
  set S01 : Submodule ℂ Mat84 :=
    Submodule.span ℂ ({stackMat4 1 0, stackMat4 0 1} : Set Mat84)
  set S012 : Submodule ℂ Mat84 := S01 ⊔ Submodule.span ℂ {B₂}
  have hUV_eq := stackMat4_traceless_eq_sp
  let U₂ : Mat4 := topBlock4 B₂ - ((topBlock4 B₂).trace / 4) • (1 : Mat4)
  let V₂ : Mat4 := botBlock4 B₂ - ((botBlock4 B₂).trace / 4) • (1 : Mat4)
  let U₃ : Mat4 := topBlock4 B₃ - ((topBlock4 B₃).trace / 4) • (1 : Mat4)
  let V₃ : Mat4 := botBlock4 B₃ - ((botBlock4 B₃).trace / 4) • (1 : Mat4)
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hsum : c 0 • stackMat4 1 0 + c 1 • stackMat4 0 1 +
      c 2 • stackMat4 U₂ V₂ + c 3 • stackMat4 U₃ V₃ = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hc
  have hmem01 : ∀ a b : ℂ, a • stackMat4 1 0 + b • stackMat4 0 1 ∈ S01 := fun a b ↦
    S01.add_mem (S01.smul_mem a (Submodule.subset_span (Or.inl rfl)))
      (S01.smul_mem b (Submodule.subset_span (Or.inr rfl)))
  rw [hUV_eq B₂, hUV_eq B₃] at hsum
  have hrew : c 3 • B₃ + c 2 • B₂ +
      (c 0 - c 2 * ((topBlock4 B₂).trace / 4) - c 3 * ((topBlock4 B₃).trace / 4)) •
        stackMat4 1 0 +
      (c 1 - c 2 * ((botBlock4 B₂).trace / 4) - c 3 * ((botBlock4 B₃).trace / 4)) •
        stackMat4 0 1 = 0 := by rw [← hsum]; module
  have hc3 : c 3 = 0 := by
    by_contra hne
    have hB₃mem : c 3 • B₃ ∈ S012 := by
      rw [show c 3 • B₃ = -(c 2 • B₂ +
          ((c 0 - c 2 * ((topBlock4 B₂).trace / 4) - c 3 * ((topBlock4 B₃).trace / 4)) •
            stackMat4 1 0 +
          (c 1 - c 2 * ((botBlock4 B₂).trace / 4) - c 3 * ((botBlock4 B₃).trace / 4)) •
            stackMat4 0 1)) from eq_neg_of_add_eq_zero_left (by rw [← hrew]; abel)]
      exact S012.neg_mem (S012.add_mem
        (Submodule.mem_sup_right
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self B₂)))
        (Submodule.mem_sup_left (hmem01 _ _)))
    exact hB₃not (by simpa [inv_smul_smul₀ hne] using S012.smul_mem (c 3)⁻¹ hB₃mem)
  rw [hc3, zero_smul, zero_add, zero_mul, sub_zero, zero_mul, sub_zero] at hrew
  have hc2 : c 2 = 0 := by
    by_contra hne
    have hB₂mem : c 2 • B₂ ∈ S01 := by
      rw [show c 2 • B₂ = -((c 0 - c 2 * ((topBlock4 B₂).trace / 4)) • stackMat4 1 0 +
          (c 1 - c 2 * ((botBlock4 B₂).trace / 4)) • stackMat4 0 1) from
        eq_neg_of_add_eq_zero_left (by rw [← hrew]; abel)]
      exact S01.neg_mem (hmem01 _ _)
    exact hB₂not (by simpa [inv_smul_smul₀ hne] using S01.smul_mem (c 2)⁻¹ hB₂mem)
  rw [hc2, zero_smul, zero_add, zero_mul, sub_zero, zero_mul, sub_zero] at hrew
  have h01 := Fintype.linearIndependent_iff.mp hli01 ![c 0, c 1]
    (by simpa [Fin.sum_univ_two] using hrew)
  fin_cases j; exacts [h01 0, h01 1, hc2, hc3]

/-- Linear independence survives an invertible change of the last two stacked matrices. -/
private lemma linearIndependent_stack_change_sp {U₂ V₂ U₃ V₃ L M N : Mat4}
    {α₂ β₂ α₃ β₃ : ℂ}
    (hli_init : LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 1, stackMat4 U₂ V₂, stackMat4 U₃ V₃])
    (hA₂_eq : stackMat4 M N = α₂ • stackMat4 U₂ V₂ + β₂ • stackMat4 U₃ V₃)
    (hA₃_eq : stackMat4 L M = α₃ • stackMat4 U₂ V₂ + β₃ • stackMat4 U₃ V₃)
    (hdet_ne : α₂ * β₃ - β₂ * α₃ ≠ 0) :
    LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 1, stackMat4 M N, stackMat4 L M] := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have h1 : c 0 • stackMat4 1 0 + c 1 • stackMat4 0 1 +
      c 2 • stackMat4 M N + c 3 • stackMat4 L M = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hc
  rw [hA₂_eq, hA₃_eq] at h1
  have h1' : c 0 • stackMat4 1 0 + c 1 • stackMat4 0 1 +
      (c 2 * α₂ + c 3 * α₃) • stackMat4 U₂ V₂ +
      (c 2 * β₂ + c 3 * β₃) • stackMat4 U₃ V₃ = 0 := by rw [← h1]; module
  have hlin := Fintype.linearIndependent_iff.mp hli_init
    ![c 0, c 1, c 2 * α₂ + c 3 * α₃, c 2 * β₂ + c 3 * β₃]
    (by simpa [Fin.sum_univ_four, add_assoc] using h1')
  have hl2 : c 2 * α₂ + c 3 * α₃ = 0 := hlin 2
  have hl3 : c 2 * β₂ + c 3 * β₃ = 0 := hlin 3
  have hc2 : c 2 = 0 := (mul_eq_zero.mp (by
    linear_combination β₃ * hl2 - α₃ * hl3 :
      c 2 * (α₂ * β₃ - β₂ * α₃) = 0)).resolve_right hdet_ne
  have hc3 : c 3 = 0 := (mul_eq_zero.mp (by
    linear_combination α₂ * hl3 - β₂ * hl2 :
      c 3 * (α₂ * β₃ - β₂ * α₃) = 0)).resolve_right hdet_ne
  fin_cases j; exacts [hlin 0, hlin 1, hc2, hc3]

/-- **Traceless Pauli normalization in the scalar \((8, 4)\) branch.** If
\(K \subseteq M_{8 \times 4}(\mathbb{C})\) has dimension at least \(4\), constant rank \(4\) on
\(K \setminus \{0\}\), contains \([I_4; 0]\) and \([0; I_4]\), and has Gram span \(T\) of
dimension at most \(4\) avoiding ranks \(1\) and \(2\), then there exist traceless linearly
independent matrices \(L, M, N \in T\) such that \([I_4; 0], [0; I_4], [M; N], [L; M]\) are
linearly independent in \(K\). -/
theorem exists_pauli_normalized_of_scalar_gramSpan_eq_four {Ksub : Submodule ℂ Mat84}
    (hdim : 4 ≤ Module.finrank ℂ Ksub) (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 1 ∈ Ksub)
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤ 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank) :
    let T : Submodule ℂ Mat4 :=
      Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}
    ∃ L M N : Mat4, L ∈ T ∧ M ∈ T ∧ N ∈ T ∧
      L.trace = 0 ∧ M.trace = 0 ∧ N.trace = 0 ∧
      LinearIndependent ℂ ![L, M, N] ∧
      stackMat4 M N ∈ Ksub ∧ stackMat4 L M ∈ Ksub ∧
      LinearIndependent ℂ
        ![stackMat4 1 0, stackMat4 0 1, stackMat4 M N, stackMat4 L M] := by
  intro T
  have hTeq4 : Module.finrank ℂ T = 4 :=
    le_antisymm hT4 (four_le_finrank_gramSpan_of_eq_eight_four hdim hrank hTno2)
  have hI_T : (1 : Mat4) ∈ T := Submodule.subset_span
    ⟨stackMat4 1 0, hA₀, stackMat4 1 0, hA₀, by rw [stackMat4_conjTranspose_mul]; simp⟩
  let S01 : Submodule ℂ Mat84 := Submodule.span ℂ ({stackMat4 1 0, stackMat4 0 1} : Set Mat84)
  have hli01 : LinearIndependent ℂ ![stackMat4 1 0, stackMat4 0 1] := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have h0 : c 0 • stackMat4 1 0 + c 1 • stackMat4 0 1 = 0 := by
      simpa [Fin.sum_univ_two] using hc
    fin_cases j
    · have htop : c 0 * (1 : Mat4) 0 0 + c 1 * (0 : Mat4) 0 0 = 0 :=
        congrFun (congrFun h0 ⟨0, by decide⟩) 0
      simpa using htop
    · have hbot : c 0 * (0 : Mat4) 0 0 + c 1 * (1 : Mat4) 0 0 = 0 :=
        congrFun (congrFun h0 ⟨4, by decide⟩) 0
      simpa using hbot
  have hS01_dim : Module.finrank ℂ S01 = 2 := finrank_span_pair_of_li hli01
  obtain ⟨B₂, hB₂K, hB₂not⟩ : ∃ B₂ ∈ Ksub, B₂ ∉ S01 := by
    by_contra h; push Not at h; have := Submodule.finrank_mono (show Ksub ≤ S01 from h); omega
  let S012 : Submodule ℂ Mat84 := S01 ⊔ Submodule.span ℂ {B₂}
  have hS012_dim : Module.finrank ℂ S012 = 3 := by
    have hdisj : S01 ⊓ Submodule.span ℂ {B₂} = ⊥ := by
      rw [eq_bot_iff]; rintro X ⟨hX01, hX2⟩; rw [Submodule.mem_bot]
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hX2
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (by simpa [inv_smul_smul₀ hc] using S01.smul_mem c⁻¹ hX01) hB₂not
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq S01 (Submodule.span ℂ {B₂})
    have hB₂ne : B₂ ≠ 0 := fun h0 ↦ hB₂not (h0 ▸ S01.zero_mem)
    rw [hdisj, finrank_bot, add_zero, hS01_dim, finrank_span_singleton hB₂ne] at hgr; exact hgr
  obtain ⟨B₃, hB₃K, hB₃not⟩ : ∃ B₃ ∈ Ksub, B₃ ∉ S012 := by
    by_contra h; push Not at h; have := Submodule.finrank_mono (show Ksub ≤ S012 from h); omega
  let U₂ : Mat4 := topBlock4 B₂ - ((topBlock4 B₂).trace / 4) • (1 : Mat4)
  let V₂ : Mat4 := botBlock4 B₂ - ((botBlock4 B₂).trace / 4) • (1 : Mat4)
  let U₃ : Mat4 := topBlock4 B₃ - ((topBlock4 B₃).trace / 4) • (1 : Mat4)
  let V₃ : Mat4 := botBlock4 B₃ - ((botBlock4 B₃).trace / 4) • (1 : Mat4)
  have htr0 : ∀ X : Mat4, (X - (X.trace / 4) • (1 : Mat4)).trace = 0 := fun X ↦ by
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]; ring
  have hUV_eq := stackMat4_traceless_eq_sp
  have hA₂K : stackMat4 U₂ V₂ ∈ Ksub := by
    rw [hUV_eq B₂]
    exact Ksub.sub_mem (Ksub.sub_mem hB₂K (Ksub.smul_mem _ hA₀)) (Ksub.smul_mem _ hA₁)
  have hA₃K : stackMat4 U₃ V₃ ∈ Ksub := by
    rw [hUV_eq B₃]
    exact Ksub.sub_mem (Ksub.sub_mem hB₃K (Ksub.smul_mem _ hA₀)) (Ksub.smul_mem _ hA₁)
  have hli_init : LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 1, stackMat4 U₂ V₂, stackMat4 U₃ V₃] :=
    linearIndependent_traceless_stack_sp hli01 hB₂not hB₃not
  have hno := no_common_eig_of_pauli_li hrank hA₀ hA₁ hA₂K hA₃K hli_init
  have hmemT_block : ∀ U V : Mat4, stackMat4 U V ∈ Ksub → U ∈ T ∧ V ∈ T := by
    intro U V hUV
    have ht : topBlock4 (stackMat4 U V) = U := by ext i j; simp [topBlock4, stackMat4]
    have hb : botBlock4 (stackMat4 U V) = V := by
      ext i j; simp [botBlock4, stackMat4]
    exact ⟨Submodule.subset_span ⟨stackMat4 1 0, hA₀, stackMat4 U V, hUV,
        (ht ▸ (gram_top_bot (stackMat4 U V)).1).symm⟩,
      Submodule.subset_span ⟨stackMat4 0 1, hA₁, stackMat4 U V, hUV,
        (hb ▸ (gram_top_bot (stackMat4 U V)).2).symm⟩⟩
  obtain ⟨hU₂T, hV₂T⟩ := hmemT_block U₂ V₂ hA₂K
  obtain ⟨hU₃T, hV₃T⟩ := hmemT_block U₃ V₃ hA₃K
  let T₀ : Submodule ℂ Mat4 :=
    { carrier := {X | X ∈ T ∧ X.trace = 0}
      zero_mem' := ⟨T.zero_mem, by simp⟩
      add_mem' := fun h1 h2 ↦ ⟨T.add_mem h1.1 h2.1, by rw [trace_add, h1.2, h2.2, add_zero]⟩
      smul_mem' := fun c X h ↦ ⟨T.smul_mem c h.1, by rw [trace_smul, h.2, smul_zero]⟩ }
  have hT₀_le3 : Module.finrank ℂ T₀ ≤ 3 := by
    have hlt : T₀ < T := lt_of_le_of_ne (fun _ h ↦ h.1) fun hEq ↦ by
      have htr := (hEq.symm ▸ hI_T : (1 : Mat4) ∈ T₀).2
      simp only [trace_one, Fintype.card_fin] at htr; norm_num at htr
    have := Submodule.finrank_lt_finrank_of_lt hlt; omega
  have hliU : LinearIndependent ℂ ![U₂, U₃] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    by_contra hnot; push Not at hnot; obtain ⟨j₀, hj₀⟩ := hnot
    obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (c 0 • V₂ + c 1 • V₃).mulVecLin
    obtain ⟨v, hveig⟩ := hν.exists_hasEigenvector
    have hU0 : c 0 • U₂ + c 1 • U₃ = 0 := by simpa [Fin.sum_univ_two] using hc
    exact hno (c 0) (c 1) (by fin_cases j₀; exacts [Or.inl hj₀, Or.inr hj₀]) v hveig.2
      ⟨⟨0, by simp [hU0]⟩, ⟨ν, hveig.apply_eq_smul⟩⟩
  have hliV : LinearIndependent ℂ ![V₂, V₃] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    by_contra hnot; push Not at hnot; obtain ⟨j₀, hj₀⟩ := hnot
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (c 0 • U₂ + c 1 • U₃).mulVecLin
    obtain ⟨v, hveig⟩ := hμ.exists_hasEigenvector
    have hV0 : c 0 • V₂ + c 1 • V₃ = 0 := by simpa [Fin.sum_univ_two] using hc
    exact hno (c 0) (c 1) (by fin_cases j₀; exacts [Or.inl hj₀, Or.inr hj₀]) v hveig.2
      ⟨⟨μ, hveig.apply_eq_smul⟩, ⟨0, by simp [hV0]⟩⟩
  let SU : Submodule ℂ Mat4 := Submodule.span ℂ ({U₂, U₃} : Set Mat4)
  let SV : Submodule ℂ Mat4 := Submodule.span ℂ ({V₂, V₃} : Set Mat4)
  have hsup_le : SU ⊔ SV ≤ T₀ :=
    sup_le
      (Submodule.span_le.mpr (by
        rintro _ (rfl | rfl); exacts [⟨hU₂T, htr0 _⟩, ⟨hU₃T, htr0 _⟩]))
      (Submodule.span_le.mpr (by
        rintro _ (rfl | rfl); exacts [⟨hV₂T, htr0 _⟩, ⟨hV₃T, htr0 _⟩]))
  have hinf_ne : (SU ⊓ SV : Submodule ℂ Mat4) ≠ ⊥ := fun h0 ↦ by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq SU SV
    rw [h0, finrank_bot, add_zero, finrank_span_pair_of_li hliU,
      finrank_span_pair_of_li hliV] at hgr
    have := (Submodule.finrank_mono hsup_le).trans hT₀_le3; omega
  obtain ⟨M, ⟨hMSU, hMSV⟩, hMne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  obtain ⟨α₂, β₂, hM_U⟩ := Submodule.mem_span_pair.mp hMSU
  obtain ⟨α₃, β₃, hM_V⟩ := Submodule.mem_span_pair.mp hMSV
  let N : Mat4 := α₂ • V₂ + β₂ • V₃; let L : Mat4 := α₃ • U₂ + β₃ • U₃
  have hA₂_eq :
      stackMat4 M N = α₂ • stackMat4 U₂ V₂ + β₂ • stackMat4 U₃ V₃ := by
    rw [stackMat4_smul_add, hM_U]
  have hA₃_eq :
      stackMat4 L M = α₃ • stackMat4 U₂ V₂ + β₃ • stackMat4 U₃ V₃ := by
    rw [stackMat4_smul_add, hM_V]
  have hA₂' : stackMat4 M N ∈ Ksub :=
    hA₂_eq ▸ Ksub.add_mem (Ksub.smul_mem α₂ hA₂K) (Ksub.smul_mem β₂ hA₃K)
  have hA₃' : stackMat4 L M ∈ Ksub :=
    hA₃_eq ▸ Ksub.add_mem (Ksub.smul_mem α₃ hA₂K) (Ksub.smul_mem β₃ hA₃K)
  have hα₂β₂ : α₂ ≠ 0 ∨ β₂ ≠ 0 := by
    by_contra h0; push Not at h0; exact hMne (by rw [← hM_U, h0.1, h0.2]; simp)
  have hdet_ne : α₂ * β₃ - β₂ * α₃ ≠ 0 := fun hdet0 ↦ by
    have hNprop : ∃ c : ℂ, N = c • M := by
      have hα₃β₃ : α₃ ≠ 0 ∨ β₃ ≠ 0 := by
        by_contra h0; push Not at h0; exact hMne (by rw [← hM_V, h0.1, h0.2]; simp)
      rcases hα₃β₃ with hα₃ | hβ₃
      · refine ⟨α₂ / α₃, ?_⟩; rw [← hM_V]; simp only [N, smul_add, smul_smul]; congr 1
        · congr 1; field_simp [hα₃]
        · congr 1; field_simp [hα₃]; linear_combination -hdet0
      · refine ⟨β₂ / β₃, ?_⟩; rw [← hM_V]; simp only [N, smul_add, smul_smul]; congr 1
        · congr 1; field_simp [hβ₃]; linear_combination hdet0
        · congr 1; field_simp [hβ₃]
    obtain ⟨c, hNc⟩ := hNprop
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue M.mulVecLin
    obtain ⟨v, hveig⟩ := hμ.exists_hasEigenvector
    exact hno α₂ β₂ hα₂β₂ v hveig.2
      ⟨⟨μ, by rw [hM_U]; exact hveig.apply_eq_smul⟩,
       ⟨c * μ, by
         change N *ᵥ v = (c * μ) • v
         rw [hNc, smul_mulVec]
         simpa [smul_smul] using congrArg (c • ·) hveig.apply_eq_smul⟩⟩
  have hli_new := linearIndependent_stack_change_sp hli_init hA₂_eq hA₃_eq hdet_ne
  have hLMN_T₀ : L ∈ T₀ ∧ M ∈ T₀ ∧ N ∈ T₀ :=
    ⟨T₀.add_mem (T₀.smul_mem α₃ ⟨hU₂T, htr0 _⟩)
        (T₀.smul_mem β₃ ⟨hU₃T, htr0 _⟩),
     hsup_le (Submodule.mem_sup_left hMSU),
     T₀.add_mem (T₀.smul_mem α₂ ⟨hV₂T, htr0 _⟩)
        (T₀.smul_mem β₂ ⟨hV₃T, htr0 _⟩)⟩
  have hli_LMN := linearIndependent_pauliBlocks_of_scalar_li hrank hA₀ hA₁ hA₂' hA₃' hli_new
  exact ⟨L, M, N, hLMN_T₀.1.1, hLMN_T₀.2.1.1, hLMN_T₀.2.2.1,
    hLMN_T₀.1.2, hLMN_T₀.2.1.2, hLMN_T₀.2.2.2, hli_LMN, hA₂', hA₃', hli_new⟩

end Kraus

end
