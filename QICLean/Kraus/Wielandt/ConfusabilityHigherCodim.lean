/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilitySpan
public import QICLean.Algebra.Matrix.TraceFormDuality
public import QICLean.Algebra.Matrix.RankOneFactorization
public import QICLean.Analysis.TraceNorm.JordanSupport
public import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
public import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.BlockingTransfer
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Rank and inertia obstructions in \(S(K)^\perp\), and codimension bounds

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) whose map \(E_K\) is
positivity-improving (without assuming trace preservation), this file bounds the ranks of the
matrices orthogonal to the one-letter span \(S_1(K)\) and to the confusability span \(S(K)\):

1. **Products with a fixed matrix:** nonzero matrices trace-orthogonal to \(S_1(K)\) have rank at
   least \(2\), so the determinantal bound gives
   \(\dim_{\mathbb{C}} S_1(K) X \ge D + \operatorname{rank}(X) - 1\) for every \(X \ne 0\).
2. **Rank obstruction:** every nonzero \(Z \in S(K)^\perp\) has rank at least \(3\); hence
   \(\dim_{\mathbb{C}} S(K)^\perp \le (D - 2)^2\).
3. **Inertia obstruction:** a nonzero Hermitian \(H \in S(K)^\perp\) with \(p\) positive and \(q\)
   negative eigenvalues satisfies \(D + p + q - 1 \le D \min(p, q)\); hence \(p, q \ge 2\).
4. **Two-shot vanishing:** nonzero reshaped two-shot witnesses \(X, Y\) satisfy
   \(\operatorname{rank}(X)\operatorname{rank}(Y) \le 2(\operatorname{rank}(X) - 2)
   (\operatorname{rank}(Y) - 2)\), so that there is no two-shot zero-error bit when
   \(\dim_{\mathbb{C}} S(K)^\perp \le 23\).
5. **Multi-shot vanishing:** reshaping \((k + 1)\)-copy orthogonal vectors along the first tensor
   factor gives nonzero \(X, Y \in M_{D \times D^k}(\mathbb{C})\) whose ranks \(x, y\) satisfy
   \(xy \le (x - 1)(y - 1) + (x - 2)(y - 2)\), hence \(\max(x, y) \ge 5\), \(xy \ge 25\) and
   \(\dim_{\mathbb{C}} S(K)^\perp \ge 9\) when there is no \(k\)-shot bit; induction on \(k\)
   closes all tensor powers, and \(C_0(E_K) = 0\), when
   \(\operatorname{codim}_{\mathbb{C}} S(K) \le 8\).

If \(K\) is trace-preserving and the Hermitian matrices in \(S(K)^\perp\) are simultaneously
unitarily diagonalizable, in particular if they commute pairwise, then \(C_0(E_K) = 0\).

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main definitions

* `Kraus.conjKrausSpan`: the span \(\operatorname{span}_{\mathbb{C}}\{K_i^\dagger : i \in \iota\}\).

## Main results

* `Kraus.one_lt_rank_of_mem_orth_wordSpan_one`, `Kraus.one_lt_rank_of_mem_orth_conjKrausSpan`,
  `Kraus.mul_mem_orth_conjKrausSpan`: matrices orthogonal to the one-letter spans.
* `Kraus.add_rank_le_finrank_map_mulRight_wordSpan_one`: the lower bound on
  \(\dim_{\mathbb{C}} S_1(K) X\).
* `Kraus.rank_ge_three_of_mem_orthogonal_confusabilitySpan`,
  `Kraus.finrank_orthogonal_confusabilitySpan_le_sub_two_sq`: the rank obstruction and the
  codimension bound.
* `Kraus.mul_posPart_eq_zero_iff_mul_negPart_eq_zero`, `Kraus.add_rank_le_mul_rank_posPart_negPart`,
  `Kraus.two_le_rank_posPart_negPart`: the inertia obstruction.
* `Kraus.rank_bounds_of_twoShot_ortho`,
  `Kraus.not_hasKShotZeroErrorBit_two_of_codim_le_twentyThree`: two-shot vanishing.
* `Kraus.not_hasRegularizedZeroErrorCapacity_of_unitary_diag_orth_confusabilitySpan`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_commute_orth_confusabilitySpan`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_codim_le_one`: regularized vanishing for
  simultaneously diagonalizable and commuting \(S(K)^\perp\), and in codimension at most one.
* `Kraus.exists_reshaped_succShot_rank_bounds`: the \((k + 1)\)-shot witness rank and
  codimension bounds.
* `Kraus.not_hasKShotZeroErrorBit_of_codim_le_eight`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_codim_le_eight`: all-shot and regularized
  vanishing through codimension 8 in all dimensions.

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators Kronecker InnerProductSpace
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### The adjoint one-letter span and rank-two obstructions -/

/-- The conjugate-transposed one-letter Kraus span
\(\operatorname{span}_{\mathbb{C}}\{K_i^\dagger : i \in \iota\} \subseteq M_D(\mathbb{C})\). -/
def conjKrausSpan {ι : Type*} (K : ι → Mat) : Submodule ℂ Mat :=
  Submodule.span ℂ (Set.range fun i ↦ (K i)ᴴ)

/-- Membership in `conjKrausSpan K` is equivalent to conjugate-transpose membership in
`wordSpan K 1`. -/
lemma mem_conjKrausSpan_iff {ι : Type*} (K : ι → Mat) (M : Mat) :
    M ∈ conjKrausSpan K ↔ Mᴴ ∈ wordSpan K 1 := by
  rw [wordSpan_one]
  constructor <;> intro hM
  · refine Matrix.conjTranspose_mem_of_mem_span ?_ hM
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, by simp⟩
  · rw [← Matrix.conjTranspose_conjTranspose M]
    refine Matrix.conjTranspose_mem_of_mem_span ?_ hM
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩

/-- The adjoint one-letter Kraus span has dimension equal to the Kraus rank. -/
lemma finrank_conjKrausSpan {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ (conjKrausSpan K) = krausRank K :=
  finrank_eq_of_conjTranspose_iff
    (fun M hM ↦ (mem_conjKrausSpan_iff K Mᴴ).mpr (by simpa using hM))
    (fun M hM ↦ (mem_conjKrausSpan_iff K M).mp hM)

/-- For a positivity-improving Kraus family \(K\), every nonzero matrix trace-orthogonal to
\(S_1(K)\) has rank at least two: if \(\operatorname{tr}(K_i u w^\dagger) = 0\) for all \(i\), then
\(E_K(u u^\dagger) w = 0\). -/
theorem one_lt_rank_of_mem_orth_wordSpan_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {Z : Mat} (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (wordSpan K 1))
    (hZne : Z ≠ 0) :
    1 < Z.rank := by
  by_contra hle
  obtain ⟨u, w, hu, hw, rfl⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one Z
    (le_antisymm (not_lt.1 hle) (one_le_rank_of_ne_zero hZne))
  have hi (i : ι) : (K i *ᵥ u) ⬝ᵥ w = 0 := by
    have h := LinearMap.BilinForm.mem_orthogonal_iff.1 hZ (K i)
      (by rw [wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩)
    rw [Matrix.traceBilinForm_apply, mul_vecMulVec, trace_vecMulVec] at h
    exact h
  have hE : mapLM K (vecMulVec u (star u)) *ᵥ star w = 0 := by
    rw [mapLM_apply, map_apply, sum_mulVec]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, vecMulVec_mulVec, star_dotProduct_star,
      dotProduct_comm, hi, star_zero]
    simp
  exact star_ne_zero.2 hw (mulVec_injective_of_isUnit
    (hPI _ (posSemidef_vecMulVec_self_star u) (vecMulVec_ne_zero hu (star_ne_zero.2 hu))).isUnit
    (hE.trans (mulVec_zero _).symm))

/-- **Rank-two obstruction in \((S_1(K)^\dagger)^\perp\) (without trace preservation).**
For every positivity-improving Kraus family \(K\) on \(M_D(\mathbb{C})\), every nonzero matrix
trace-orthogonal to `conjKrausSpan K` has rank at least two. -/
theorem one_lt_rank_of_mem_orth_conjKrausSpan {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {X : Mat} (hX : X ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K))
    (hXne : X ≠ 0) :
    1 < X.rank := by
  rw [← rank_conjTranspose]
  refine one_lt_rank_of_mem_orth_wordSpan_one K hPI
    (LinearMap.BilinForm.mem_orthogonal_iff.2 fun M hM ↦ ?_) (mt conjTranspose_eq_zero.1 hXne)
  have h := LinearMap.BilinForm.mem_orthogonal_iff.1 hX Mᴴ
    ((mem_conjKrausSpan_iff K _).2 (by rwa [conjTranspose_conjTranspose]))
  rw [Matrix.traceBilinForm_apply] at h ⊢
  rw [show M * Xᴴ = (X * Mᴴ)ᴴ by simp, trace_conjTranspose, trace_mul_comm, h, star_zero]

/-- Left multiplication by any \(B \in S_1(K)\) sends \(S(K)^\perp\) into
\((S_1(K)^\dagger)^\perp\). -/
lemma mul_mem_orth_conjKrausSpan {ι : Type*} (K : ι → Mat)
    {B Z : Mat} (hB : B ∈ wordSpan K 1)
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    B * Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (conjKrausSpan K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro Y hY
  have h := (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ _
    (conjTranspose_mul_mem_confusabilitySpan K ((mem_conjKrausSpan_iff K Y).mp hY) hB)
  rw [Matrix.traceBilinForm_apply] at h ⊢
  rwa [conjTranspose_conjTranspose, Matrix.mul_assoc] at h

/-! ### Products of the one-letter span with a fixed matrix -/

/-- **Dimension of \(S_1(K) X\).** For a positivity-improving Kraus family \(K\) on
\(M_D(\mathbb{C})\) and any \(X \ne 0\),
\(\dim_{\mathbb{C}} S_1(K) X \ge D + \operatorname{rank}(X) - 1\): the matrices \(X C\)
trace-orthogonal to \(S_1(K)\) avoid rank one. -/
theorem add_rank_le_finrank_map_mulRight_wordSpan_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {X : Mat} (hX : X ≠ 0) :
    D + X.rank ≤ Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ X)) + 1 := by
  have hsum := finrank_map_add_finrank_inf_range_rect_eq (wordSpan K 1) X (1 : Mat)
  have hle := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := X) (B := (1 : Mat)ᴴ) (t := 1)
    (U := (Matrix.traceBilinForm (Fin D)).orthogonal (wordSpan K 1) ⊓
      LinearMap.range (rectTwoSidedMul X (1 : Mat)ᴴ)) inf_le_right
    fun M hM hne ↦ one_lt_rank_of_mem_orth_wordSpan_one K hPI hM.1 hne
  have hmul : rectTwoSidedMul (1 : Mat)ᴴ X = LinearMap.mulRight ℂ X :=
    LinearMap.ext fun A ↦ by simp [rectTwoSidedMul]
  dsimp only at hsum
  rw [hmul, rank_one_mat] at hsum
  rw [rank_conjTranspose, rank_one_mat] at hle
  have h1 := one_le_rank_of_ne_zero hX
  have hD : 1 ≤ D := h1.trans X.rank_le_height
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h1
  rw [hk] at hsum hle ⊢
  rw [Nat.add_sub_cancel, Nat.mul_sub_one] at hle
  have := Nat.le_mul_of_pos_right k hD
  rw [Nat.add_mul, Nat.one_mul] at hsum
  omega

/-- For \(Z \in S(K)^\perp\), the nonzero products \(B Z\) with \(B \in S_1(K)\) have rank at least
two, so \(\dim_{\mathbb{C}} S_1(K) Z \le (D - 1)(\operatorname{rank}(Z) - 1)\). -/
lemma finrank_map_mulRight_wordSpan_one_le {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {Z : Mat}
    (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    Module.finrank ℂ ((wordSpan K 1).map (LinearMap.mulRight ℂ Z)) ≤ (D - 1) * (Z.rank - 1) := by
  have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := (1 : Mat)) (B := Z) (t := 1)
    (U := (wordSpan K 1).map (LinearMap.mulRight ℂ Z))
    (by rintro _ ⟨B, _, rfl⟩; exact ⟨B, by simp [rectTwoSidedMul]⟩)
    (by
      rintro _ ⟨B, hB, rfl⟩ hne
      exact one_lt_rank_of_mem_orth_conjKrausSpan K hPI (mul_mem_orth_conjKrausSpan K hB hZ) hne)
  rwa [rank_one_mat] at h

/-- **Universal rank-three obstruction in \(S(K)^\perp\) (all dimensions).** For any finite Kraus
family \(K\) whose channel \(E_K\) is positivity-improving (without assuming trace preservation),
every nonzero matrix \(Z \in M_D(\mathbb{C})\) trace-orthogonal to the confusability span \(S(K)\)
has rank at least three: \(D + \operatorname{rank}(Z) - 1 \le \dim_{\mathbb{C}} S_1(K) Z \le
(D - 1)(\operatorname{rank}(Z) - 1)\). -/
theorem rank_ge_three_of_mem_orthogonal_confusabilitySpan {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {Z : Mat} (hZne : Z ≠ 0)
    (hZorth : ∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) :
    3 ≤ Z.rank := by
  have h₁ := add_rank_le_finrank_map_mulRight_wordSpan_one K hPI hZne
  have h₂ := finrank_map_mulRight_wordSpan_one_le K hPI
    (LinearMap.BilinForm.mem_orthogonal_iff.mpr hZorth)
  have h₃ := one_le_rank_of_ne_zero hZne
  have hD := h₃.trans Z.rank_le_height
  by_contra hlt
  rcases (by omega : Z.rank = 1 ∨ Z.rank = 2) with h | h <;> rw [h] at h₁ h₂ <;> omega

/-! ### Positive and negative parts of the Hermitian matrices in \(S(K)^\perp\) -/

/-- For Hermitian \(H \in S(K)^\perp\) with positive and negative parts \(H^\pm\) and
\(A \in S_1(K)\), \(\operatorname{tr}(A^\dagger A H) = 0\) gives \(A H^+ = 0\) if and only if
\(A H^- = 0\). -/
lemma mul_posPart_eq_zero_iff_mul_negPart_eq_zero {ι : Type*} (K : ι → Mat) {H : Mat}
    (hH : H.IsHermitian) (hHorth : ∀ X ∈ confusabilitySpan K, (X * H).trace = 0)
    {A : Mat} (hA : A ∈ wordSpan K 1) : A * H⁺ = 0 ↔ A * H⁻ = 0 := by
  have htr : (Aᴴ * A * H⁺).trace = (Aᴴ * A * H⁻).trace := by
    rw [← sub_eq_zero, ← trace_sub, ← Matrix.mul_sub, CFC.posPart_sub_negPart H hH]
    exact hHorth _ (conjTranspose_mul_mem_confusabilitySpan K hA hA)
  have hA' := posSemidef_conjTranspose_mul_self A
  rw [← conjTranspose_mul_self_mul_eq_zero A H⁺, ← conjTranspose_mul_self_mul_eq_zero A H⁻]
  exact ⟨fun h ↦ hA'.mul_eq_zero_of_trace_mul_eq_zero
      (nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H)) (by rw [← htr, h, trace_zero]),
    fun h ↦ hA'.mul_eq_zero_of_trace_mul_eq_zero
      (nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H)) (by rw [htr, h, trace_zero])⟩

/-- If \(A \in S_1(K)\) vanishes on the positive or on the negative spectral subspace of a Hermitian
\(H \in S(K)^\perp\), then \(A H = 0\). -/
lemma mul_eq_zero_of_mul_posPart_or_negPart {ι : Type*} (K : ι → Mat) {H : Mat}
    (hH : H.IsHermitian) (hHorth : ∀ X ∈ confusabilitySpan K, (X * H).trace = 0)
    {A : Mat} (hA : A ∈ wordSpan K 1) (h : A * H⁺ = 0 ∨ A * H⁻ = 0) : A * H = 0 := by
  have hiff := mul_posPart_eq_zero_iff_mul_negPart_eq_zero K hH hHorth hA
  obtain ⟨hp, hq⟩ : A * H⁺ = 0 ∧ A * H⁻ = 0 :=
    h.elim (fun h ↦ ⟨h, hiff.1 h⟩) fun h ↦ ⟨hiff.2 h, h⟩
  rw [← CFC.posPart_sub_negPart H hH, Matrix.mul_sub, hp, hq, sub_zero]

/-- **Inertia of the Hermitian matrices in \(S(K)^\perp\).** If \(E_K\) is positivity-improving
and \(H \in S(K)^\perp\) is a nonzero Hermitian matrix with \(p\) positive and \(q\) negative
eigenvalues, then \(D + p + q - 1 \le D \min(p, q)\). Here \(p\) and \(q\) are the ranks of the
positive and negative parts \(H^\pm\). -/
theorem add_rank_le_mul_rank_posPart_negPart {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {H : Mat} (hH : H.IsHermitian)
    (hHne : H ≠ 0) (hHorth : ∀ X ∈ confusabilitySpan K, (X * H).trace = 0) :
    D + H.rank ≤ D * H⁺.rank + 1 ∧ D + H.rank ≤ D * H⁻.rank + 1 := by
  have key (T : Mat) (hT : ∀ A ∈ wordSpan K 1, A * T = 0 → A * H = 0) :
      D + H.rank ≤ D * T.rank + 1 := by
    have h₁ := add_rank_le_finrank_map_mulRight_wordSpan_one K hPI hHne
    have h₂ := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ H)
    have h₃ := finrank_map_add_inf_ker (wordSpan K 1) (LinearMap.mulRight ℂ T)
    have h₄ : Module.finrank ℂ (wordSpan K 1 ⊓ LinearMap.ker (LinearMap.mulRight ℂ T) :
        Submodule ℂ Mat) ≤ Module.finrank ℂ (wordSpan K 1 ⊓
          LinearMap.ker (LinearMap.mulRight ℂ H) : Submodule ℂ Mat) :=
      Submodule.finrank_mono fun A hA ↦ ⟨hA.1, hT A hA.1 hA.2⟩
    have h₅ := finrank_map_mulRight_le (wordSpan K 1) T
    omega
  exact ⟨key _ fun A hA h ↦ mul_eq_zero_of_mul_posPart_or_negPart K hH hHorth hA (.inl h),
    key _ fun A hA h ↦ mul_eq_zero_of_mul_posPart_or_negPart K hH hHorth hA (.inr h)⟩

/-- **Two positive and two negative eigenvalues.** If \(E_K\) is positivity-improving, every nonzero
Hermitian matrix in \(S(K)^\perp\) has at least two positive and at least two negative
eigenvalues. -/
theorem two_le_rank_posPart_negPart {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {H : Mat} (hH : H.IsHermitian)
    (hHne : H ≠ 0) (hHorth : ∀ X ∈ confusabilitySpan K, (X * H).trace = 0) :
    2 ≤ H⁺.rank ∧ 2 ≤ H⁻.rank := by
  obtain ⟨hp, hq⟩ := add_rank_le_mul_rank_posPart_negPart K hPI hH hHne hHorth
  have hsum := hH.rank_posPart_add_rank_negPart
  have h1 := one_le_rank_of_ne_zero hHne
  have hD := h1.trans H.rank_le_height
  have key (p q : ℕ) (h : p + q = H.rank) (hp : D + H.rank ≤ D * p + 1)
      (hq : D + H.rank ≤ D * q + 1) : 2 ≤ p := by
    by_contra hlt
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · omega
    · obtain rfl : q = 0 := by omega
      omega
  exact ⟨key _ _ hsum hp hq, key _ _ (by omega) hq hp⟩

/-- **Hermitian rank-four obstruction in \(S(K)^\perp\) (without trace preservation).** For any
positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\), every nonzero Hermitian
matrix trace-orthogonal to the confusability span \(S(K)\) has rank at least four. -/
theorem four_le_rank_of_isHermitian_mem_orthogonal_confusabilitySpan_of_isPositivityImproving
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {Z : Mat} (hZ : Z.IsHermitian) (hZne : Z ≠ 0)
    (hZorth : ∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) :
    4 ≤ Z.rank := by
  have h := two_le_rank_posPart_negPart K hPI hZ hZne hZorth
  have := hZ.rank_posPart_add_rank_negPart
  omega

/-! ### Universal bound on the codimension of the confusability span -/

/-- **Sharp universal upper bound on \(\dim_{\mathbb{C}} S(K)^\perp\) (all dimensions).**
For any positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) (without assuming
trace preservation), \(\dim_{\mathbb{C}} S(K)^\perp \le (D - 2)^2\). -/
theorem finrank_orthogonal_confusabilitySpan_le_sub_two_sq
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) ≤
      (D - 2) ^ 2 := by
  rw [sq]
  refine finrank_le_mul_sub_of_forall_rank_gt (m := D) (n := D) (r := 2) _ fun Z hZ hZne ↦ ?_
  have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hZne
    ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
  omega

/-! ### Two-shot witness rank-product bound and codimension 23 -/

/-- **Two-shot reshaped witness rank and rank-product bounds (all dimensions, without trace
preservation).** If \(E_K\) is positivity-improving and nonzero matrices
\(X, Y \in M_D(\mathbb{C})\) satisfy \(\operatorname{tr}(Y^\dagger A X B^T) = 0\) for all
\(A, B \in S(K)\), then \(x = \operatorname{rank}(X)\) and \(y = \operatorname{rank}(Y)\) satisfy
\(x, y \ge 5\), \(xy \le 2(x - 2)(y - 2)\), \(\max(x, y) \ge 7\), \(x + y \ge 14\), and
\(xy \ge 48\). -/
theorem rank_bounds_of_twoShot_ortho {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {X Y : Mat} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
      (Yᴴ * A * X * Bᵀ).trace = 0) :
    5 ≤ X.rank ∧ 5 ≤ Y.rank ∧ X.rank * Y.rank ≤ 2 * ((X.rank - 2) * (Y.rank - 2)) ∧
      7 ≤ max X.rank Y.rank ∧ 14 ≤ X.rank + Y.rank ∧ 48 ≤ X.rank * Y.rank := by
  set S := confusabilitySpan K
  have h₁ : ∀ A ∈ S, Yᴴ * A * X ≠ 0 → 2 < (Yᴴ * A * X).rank := by
    intro A hA hne
    have hTne : (Yᴴ * A * X)ᵀ ≠ 0 := fun h0 ↦
      hne (by rw [← Matrix.transpose_transpose (Yᴴ * A * X), h0]; simp)
    have hTorth : ∀ B ∈ S, (B * (Yᴴ * A * X)ᵀ).trace = 0 := fun B hB ↦ by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      exact horth A hA B hB
    have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hTne hTorth
    rw [Matrix.rank_transpose] at h3; omega
  have h₂ : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal S,
      Z ∈ LinearMap.range (rectTwoSidedMul X Yᴴ) → Z ≠ 0 → 2 < Z.rank := fun Z hZ _ hne ↦ by
    have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
    omega
  have hineq : X.rank * Y.rank ≤ 2 * ((X.rank - 2) * (Y.rank - 2)) := by
    have := rank_mul_rank_le_of_rank_gt S X Y h₁ h₂
    omega
  have hpos : 0 < (X.rank - 2) * (Y.rank - 2) := by
    have h := Nat.mul_pos (one_le_rank_of_ne_zero hXne) (one_le_rank_of_ne_zero hYne)
    omega
  have hX3 : 2 < X.rank := Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_right hpos)
  have hY3 : 2 < Y.rank := Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_left hpos)
  -- Write x = X.rank, y = Y.rank; then (x - 4)(y - 4) ≥ 8 with x, y ≥ 3.
  have hz : (8 : ℤ) ≤ ((X.rank : ℤ) - 4) * ((Y.rank : ℤ) - 4) := by
    zify [hX3.le, hY3.le] at hineq
    linarith
  have hX5 : 5 ≤ X.rank := by
    by_contra hlt; push Not at hlt
    zify at hlt hX3 hY3; nlinarith
  have hY5 : 5 ≤ Y.rank := by
    by_contra hlt; push Not at hlt
    zify at hlt hX3 hY3; nlinarith
  have hsum : 14 ≤ X.rank + Y.rank := by
    zify; nlinarith [sq_nonneg ((X.rank : ℤ) - Y.rank)]
  refine ⟨hX5, hY5, hineq, ?_, hsum, ?_⟩
  · rw [le_max_iff]
    by_contra h; push Not at h
    obtain ⟨hx, hy⟩ := h
    zify at hx hy hX5 hY5; nlinarith
  · zify at hX5 hY5 hsum ⊢; nlinarith

/-- **Two-shot zero-error vanishing through codimension 23 (all dimensions, without trace
preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(D^2 \le \dim_{\mathbb{C}} S(K) + 23\), then \(E_K\) transmits no two-shot zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_of_codim_le_twentyThree {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 23) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho K hbit
  have h48 := (rank_bounds_of_twoShot_ortho K hPI hXne hYne horth).2.2.2.2.2
  set S := confusabilitySpan K
  let W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S
  have hW_fin : Module.finrank ℂ W ≤ 23 := by
    have h1 := LinearMap.BilinForm.finrank_orthogonal
      (Matrix.traceBilinForm_nondegenerate (n := Fin D)) S
    have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
    change Module.finrank ℂ W = Module.finrank ℂ Mat - Module.finrank ℂ S at h1; omega
  let Φ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Yᴴ).comp (LinearMap.mulRight ℂ X)
  let Ψ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ X).comp (LinearMap.mulRight ℂ Yᴴ)
  let W₁ : Submodule ℂ Mat := S.map Φ
  let W₂ : Submodule ℂ Mat := W ⊓ LinearMap.range Ψ
  have hdim_sum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = X.rank * Y.rank :=
    finrank_map_add_finrank_inf_range_eq S X Y
  let transEquiv := Matrix.transposeLinearEquiv (Fin D) (Fin D) ℂ ℂ
  have hW₁_le_WT : W₁ ≤ W.map transEquiv.toLinearMap := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨(Φ A)ᵀ, ?_, Matrix.transpose_transpose (Φ A)⟩
    change (Φ A)ᵀ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal S
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro B hB
    rw [Matrix.traceBilinForm_apply]
    have ht : (B * (Φ A)ᵀ).trace = (Φ A * Bᵀ).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [ht]; change (Yᴴ * (A * X) * Bᵀ).trace = 0
    rw [← Matrix.mul_assoc Yᴴ A X]; exact horth A hA B hB
  have hW₁_le : Module.finrank ℂ W₁ ≤ Module.finrank ℂ W :=
    (Submodule.finrank_mono hW₁_le_WT).trans_eq (LinearEquiv.finrank_map_eq transEquiv W)
  have hW₂_le : Module.finrank ℂ W₂ ≤ Module.finrank ℂ W :=
    Submodule.finrank_mono inf_le_left
  omega

/-! ### Simultaneously unitarily diagonalizable and commuting orthogonal complements -/

/-- **Regularized zero-error vanishing for simultaneously unitarily diagonalizable
\(S(K)^\perp\) (all dimensions).** If \(K\) is a trace-preserving finite Kraus family on
\(M_D(\mathbb{C})\) and a single unitary \(U\) diagonalizes every matrix trace-orthogonal to
\(S(K)\), then \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_unitary_diag_orth_confusabilitySpan
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hTP : IsTP K)
    {U : Matrix.unitaryGroup (Fin D) ℂ}
    (hdiag : ∀ Z : Mat, (∀ X ∈ confusabilitySpan K, (X * Z).trace = 0) →
      ∀ a b : Fin D, a ≠ b → ((U : Mat)ᴴ * Z * (U : Mat)) a b = 0) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  let Um : Mat := U
  have hUhU : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  let KU : ι → Mat := fun i ↦ K i * Um
  have hTPU : IsTP KU := by
    unfold IsTP
    calc ∑ i : ι, (KU i)ᴴ * KU i = Umᴴ * (∑ i : ι, (K i)ᴴ * K i) * Um := by
          simp only [KU, Matrix.conjTranspose_mul, Finset.mul_sum, Finset.sum_mul,
            Matrix.mul_assoc]
      _ = 1 := by rw [hTP, Matrix.mul_one, hUhU]
  have hconj_mem : ∀ X ∈ confusabilitySpan K, Umᴴ * X * Um ∈ confusabilitySpan KU :=
    fun _ ↦ conjTranspose_mul_mul_mem_confusabilitySpan K Um
  have hoffU : ∀ a b : Fin D, a ≠ b → Matrix.single a b (1 : ℂ) ∈ confusabilitySpan KU := by
    intro a b hab
    have hmem : Um * Matrix.single a b (1 : ℂ) * Umᴴ ∈ confusabilitySpan K := by
      rw [← LinearMap.BilinForm.orthogonal_orthogonal Matrix.traceBilinForm_nondegenerate
        traceBilinForm_isRefl (confusabilitySpan K), LinearMap.BilinForm.mem_orthogonal_iff]
      intro Z hZ
      have hZorth : ∀ X ∈ confusabilitySpan K, (X * Z).trace = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff).mp hZ
      rw [Matrix.traceBilinForm_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Umᴴ Z, ← Matrix.mul_assoc (Umᴴ * Z),
        Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
      exact hdiag Z hZorth b a hab.symm
    have hrec : Umᴴ * (Um * Matrix.single a b (1 : ℂ) * Umᴴ) * Um = Matrix.single a b (1 : ℂ) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ Um, hUhU,
        Matrix.one_mul, Matrix.mul_one]
    exact hrec ▸ hconj_mem _ hmem
  rintro ⟨k, _, hbit⟩
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow KU k).mp
      (hasKShotZeroErrorBit_rightMul_unitary K U k hbit)
  obtain ⟨N, hNS, hne⟩ := exists_tensorPow_dotProduct_ne_zero_of_one_mem_of_offDiag_mem
    (one_mem_confusabilitySpan_of_isTP KU hTPU) hoffU hφ hψ
  exact hne (horth N hNS)

/-- Simultaneous unitary diagonalization of any pairwise commuting family of Hermitian matrices
on \(M_D(\mathbb{C})\). -/
lemma exists_unitary_diag_of_commute_hermitian
    (F : Set Mat) (hH : ∀ A ∈ F, A.IsHermitian)
    (hcomm : ∀ A ∈ F, ∀ B ∈ F, A * B = B * A) :
    ∃ U : Matrix.unitaryGroup (Fin D) ℂ,
      ∀ A ∈ F, ∀ a b : Fin D, a ≠ b → ((U : Mat)ᴴ * A * (U : Mat)) a b = 0 := by
  obtain ⟨F₀, hF₀, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset F).1
    (IsNoetherian.noetherian (Submodule.span ℂ F))
  obtain ⟨U, c, hU, hU', hd⟩ := Matrix.exists_unitary_diagonal_of_pairwise_commute
    (fun A : F₀ ↦ A.val) (fun A ↦ hH _ (hF₀ A.property))
    fun A B ↦ hcomm _ (hF₀ A.property) _ (hF₀ B.property)
  refine ⟨⟨U, Matrix.mem_unitaryGroup_iff.2 hU'⟩, fun A hA a b hab ↦ ?_⟩
  let f : Mat →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ a b ∘ₗ LinearMap.mulRight ℂ U ∘ₗ
    LinearMap.mulLeft ℂ Uᴴ
  have hle : Submodule.span ℂ (F₀ : Set Mat) ≤ LinearMap.ker f :=
    Submodule.span_le.2 fun B hB ↦ by
      have hB' : Uᴴ * B * U = Matrix.diagonal fun j ↦ (c ⟨B, hB⟩ j : ℂ) :=
        (congrArg (Uᴴ * · * U) (hd ⟨B, hB⟩)).trans <| by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hU,
            Matrix.mul_one]
      exact (congrFun₂ hB' a b).trans (Matrix.diagonal_apply_ne _ hab)
  exact hle (hspan ▸ Submodule.subset_span hA)

/-- **Regularized zero-error vanishing for commuting \(S(K)^\perp\) (all dimensions).**
If \(K\) is a trace-preserving finite Kraus family on \(M_D(\mathbb{C})\) whose Hermitian
matrices in \(S(K)^\perp\) pairwise commute, then \(S(K)^\perp\) is simultaneously unitarily
diagonalizable and \(C_0(E_K) = 0\). This extends codimension-one vanishing to arbitrary
commuting orthogonal complements (of dimension up to \(D - 1\)). -/
theorem not_hasRegularizedZeroErrorCapacity_of_commute_orth_confusabilitySpan
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hTP : IsTP K)
    (hcomm : ∀ Z₁ Z₂ : Mat, Z₁.IsHermitian → Z₂.IsHermitian →
      (∀ X ∈ confusabilitySpan K, (X * Z₁).trace = 0) →
      (∀ X ∈ confusabilitySpan K, (X * Z₂).trace = 0) →
      Z₁ * Z₂ = Z₂ * Z₁) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  let F : Set Mat :=
    {H : Mat | H.IsHermitian ∧ ∀ X ∈ confusabilitySpan K, (X * H).trace = 0}
  obtain ⟨U, hU⟩ := exists_unitary_diag_of_commute_hermitian F (fun _ h ↦ h.1)
    (fun _ h1 _ h2 ↦ hcomm _ _ h1.1 h2.1 h1.2 h2.2)
  refine not_hasRegularizedZeroErrorCapacity_of_unitary_diag_orth_confusabilitySpan
    K hTP (U := U) fun Z hZ a b hab ↦ ?_
  let f : Mat →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ a b ∘ₗ
    LinearMap.mulRight ℂ (U : Mat) ∘ₗ LinearMap.mulLeft ℂ (U : Mat)ᴴ
  exact Submodule.le_of_forall_isSelfAdjoint_mem (T := LinearMap.ker f)
    (fun _ ↦ conjTranspose_mem_orthogonal_confusabilitySpan K)
    (fun H hH hHh ↦ hU H ⟨hHh, LinearMap.BilinForm.mem_orthogonal_iff.mp hH⟩ a b hab)
    (LinearMap.BilinForm.mem_orthogonal_iff.mpr hZ)

/-- **Codimension-at-most-one regularized zero-error vanishing (all dimensions).**
If a trace-preserving Kraus family \(K\) on \(M_D(\mathbb{C})\) has confusability span of
dimension at least \(D^2 - 1\), then \(E_K\) has zero regularized zero-error classical capacity:
\(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_codim_le_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K)
    (hdim : D ^ 2 - 1 ≤ Module.finrank ℂ (confusabilitySpan K)) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  let W := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  have hW : Module.finrank ℂ W ≤ 1 := by
    have h1 := LinearMap.BilinForm.finrank_orthogonal
      (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
    have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
    dsimp only [W]; omega
  obtain ⟨V, hV⟩ := finrank_le_one_iff.mp hW
  refine not_hasRegularizedZeroErrorCapacity_of_commute_orth_confusabilitySpan K hTP
    fun Z₁ Z₂ _ _ h₁ h₂ ↦ ?_
  obtain ⟨c₁, hc₁⟩ := hV ⟨Z₁, LinearMap.BilinForm.mem_orthogonal_iff.mpr h₁⟩
  obtain ⟨c₂, hc₂⟩ := hV ⟨Z₂, LinearMap.BilinForm.mem_orthogonal_iff.mpr h₂⟩
  have h₁ : c₁ • (V : Mat) = Z₁ := congrArg Subtype.val hc₁
  have h₂ : c₂ • (V : Mat) = Z₂ := congrArg Subtype.val hc₂
  rw [← h₁, ← h₂]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_comm c₁ c₂]

/-! ### Inductive multi-shot reshaping and witness rank bounds -/

private lemma rank_arithmetic_of_succShot_ineq {x y w : ℕ}
    (hxpos : 1 ≤ x) (hypos : 1 ≤ y)
    (hineq : x * y ≤ (x - 1) * (y - 1) + (x - 2) * (y - 2))
    (hcod : x * y ≤ (x - 1) * (y - 1) + w) :
    4 ≤ x ∧ 4 ≤ y ∧ 5 ≤ max x y ∧ 10 ≤ x + y ∧ 25 ≤ x * y ∧ 9 ≤ w := by
  have hx3 : 3 ≤ x := by
    by_contra hlt
    have h0 : (x - 2) * (y - 2) = 0 := by
      have : x - 2 = 0 := by omega
      rw [this, zero_mul]
    rw [h0, add_zero] at hineq
    have hz : (x : ℤ) * y ≤ ((x : ℤ) - 1) * ((y : ℤ) - 1) := by
      zify [hxpos, hypos] at hineq; exact hineq
    linarith
  have hy3 : 3 ≤ y := by
    by_contra hlt
    have h0 : (x - 2) * (y - 2) = 0 := by
      have : y - 2 = 0 := by omega
      rw [this, mul_zero]
    rw [h0, add_zero] at hineq
    have hz : (x : ℤ) * y ≤ ((x : ℤ) - 1) * ((y : ℤ) - 1) := by
      zify [hxpos, hypos] at hineq; exact hineq
    linarith
  set a : ℕ := x - 3
  set b : ℕ := y - 3
  have hquad : 4 ≤ a * b := by
    have hz : (x : ℤ) * y ≤
        ((x : ℤ) - 1) * ((y : ℤ) - 1) + ((x : ℤ) - 2) * ((y : ℤ) - 2) := by
      zify [show 1 ≤ x by omega, show 1 ≤ y by omega,
        show 2 ≤ x by omega, show 2 ≤ y by omega] at hineq
      exact hineq
    have ha' : (a : ℤ) = (x : ℤ) - 3 := by omega
    have hb' : (b : ℤ) = (y : ℤ) - 3 := by omega
    zify; rw [ha', hb']; linarith
  have ha1 : 1 ≤ a := by
    by_contra h0; have : a = 0 := by omega
    rw [this, zero_mul] at hquad; omega
  have hb1 : 1 ≤ b := by
    by_contra h0; have : b = 0 := by omega
    rw [this, mul_zero] at hquad; omega
  have hx4 : 4 ≤ x := by omega
  have hy4 : 4 ≤ y := by omega
  have hmax : 5 ≤ max x y := by
    by_contra hlt
    have hm4 : max x y ≤ 4 := by omega
    have hx4' : x ≤ 4 := (le_max_left _ _).trans hm4
    have hy4' : y ≤ 4 := (le_max_right _ _).trans hm4
    have : a * b ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsum : 10 ≤ x + y := by
    by_contra hlt
    have hsq : (a + b) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have ham : 4 * (a * b) ≤ (a + b) ^ 2 := by
      zify; linarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    omega
  have hprod : 25 ≤ x * y := by
    have hx : x = a + 3 := by omega
    have hy : y = b + 3 := by omega
    have hab : 4 ≤ a + b := by omega
    rw [hx, hy]; linarith
  have hw9 : 9 ≤ w := by
    have hz : (x : ℤ) * y ≤ ((x : ℤ) - 1) * ((y : ℤ) - 1) + (w : ℤ) := by
      zify [hxpos, hypos] at hcod; exact hcod
    have hsumz : (10 : ℤ) ≤ (x : ℤ) + (y : ℤ) := by exact_mod_cast hsum
    have : (9 : ℤ) ≤ (w : ℤ) := by linarith
    exact_mod_cast this
  exact ⟨hx4, hy4, hmax, hsum, hprod, hw9⟩

/-- **Inductive multi-shot witness rank and codimension lower bounds (all dimensions, without trace
preservation).** If \(E_K\) is positivity-improving and admits a \((k + 1)\)-shot zero-error bit
while admitting no \(k\)-shot zero-error bit, then reshaping the \((k + 1)\)-copy orthogonal pure
states along the first tensor factor produces nonzero matrices
\(X, Y \in M_{D \times D^k}(\mathbb{C})\) whose ranks \(x = \operatorname{rank}(X)\) and
\(y = \operatorname{rank}(Y)\) satisfy \(xy \le (x - 1)(y - 1) + (x - 2)(y - 2)\),
\(x, y \ge 4\), \(\max(x, y) \ge 5\), \(x + y \ge 10\), \(xy \ge 25\), and
\(\dim_{\mathbb{C}} S(K)^\perp \ge 9\). -/
theorem exists_reshaped_succShot_rank_bounds {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {k : ℕ}
    (hprev : ¬ HasKShotZeroErrorBit k (mapLM K))
    (hbit : HasKShotZeroErrorBit (k + 1) (mapLM K)) :
    ∃ X Y : Matrix (Fin D) (Fin (D ^ k)) ℂ,
      X ≠ 0 ∧ Y ≠ 0 ∧
      X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + (X.rank - 2) * (Y.rank - 2) ∧
      4 ≤ X.rank ∧ 4 ≤ Y.rank ∧ 5 ≤ max X.rank Y.rank ∧
      10 ≤ X.rank + Y.rank ∧ 25 ≤ X.rank * Y.rank ∧
      9 ≤ Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K (k + 1)).mp hbit
  let e : (Fin k → Fin D) ≃ Fin (D ^ k) := Fintype.equivFinOfCardEq (by simp)
  let Y : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun a t ↦ φ (Fin.cons a (e.symm t))
  let X : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun c s ↦ ψ (Fin.cons c (e.symm s))
  have hne_of : ∀ f : (Fin (k + 1) → Fin D) → ℂ,
      f ≠ 0 → (Matrix.of fun a t ↦ f (Fin.cons a (e.symm t))) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      have h := congrFun (congrFun h0 (x 0)) (e (Fin.tail x))
      simpa [Fin.cons_self_tail] using h
  have hYne : Y ≠ 0 := hne_of φ hφ
  have hXne : X ≠ 0 := hne_of ψ hψ
  set S := confusabilitySpan K
  let W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S
  have hW₁_rank : ∀ A ∈ S, Yᴴ * A * X ≠ 0 → 1 < (Yᴴ * A * X).rank := by
    intro A hA hne
    by_contra hle
    have hrank1 : (Yᴴ * A * X).rank = 1 := by
      have := Matrix.one_le_rank_of_ne_zero hne
      omega
    obtain ⟨u, w, hu, hw, hZeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one _ hrank1
    apply hprev
    rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
    refine ⟨fun b ↦ star (u (e b)), fun d ↦ w (e d), ?_, ?_, fun M hM ↦ ?_⟩
    · intro h0; apply hu; funext t
      have := congrFun h0 (e.symm t)
      simpa using this
    · intro h0; apply hw; funext s
      have := congrFun h0 (e.symm s)
      simpa using this
    · rw [← vecMulVec_trace_transpose_eq e u w M, ← hZeq, succShot_trace_eq e φ ψ A M]
      exact horth (Fin.cons A M) (Fin.cases hA hM)
  have hW₂_rank : ∀ Z ∈ W, Z ∈ LinearMap.range (rectTwoSidedMul X Yᴴ) → Z ≠ 0 →
      2 < Z.rank := fun Z hZ _ hne ↦ by
    have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
    omega
  have hineq := rank_mul_rank_le_of_rank_gt S X Y hW₁_rank hW₂_rank
  have hcod : X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + Module.finrank ℂ W := by
    have hsum : Module.finrank ℂ (S.map (rectTwoSidedMul Yᴴ X)) +
        Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) =
        X.rank * Y.rank := finrank_map_add_finrank_inf_range_rect_eq S X Y
    have hW₁ := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (t := 1)
      (U := S.map (rectTwoSidedMul Yᴴ X)) (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
      (by rintro _ ⟨A, hA, rfl⟩ hne; exact hW₁_rank A hA hne)
    have hW₂ := Submodule.finrank_mono
      (inf_le_left : (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤ W)
    rw [Matrix.rank_conjTranspose, mul_comm] at hW₁
    omega
  obtain ⟨hx4, hy4, hmax, hsum, hprod, hw9⟩ :=
    rank_arithmetic_of_succShot_ineq (Matrix.one_le_rank_of_ne_zero hXne)
      (Matrix.one_le_rank_of_ne_zero hYne) hineq hcod
  exact ⟨X, Y, hXne, hYne, hineq, hx4, hy4, hmax, hsum, hprod, hw9⟩

/-! ### Unconditional all-shot and regularized vanishing through codimension 8 -/

/-- **All-shot zero-error vanishing through codimension 8 (all dimensions, without trace
preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(D^2 \le \dim_{\mathbb{C}} S(K) + 8\), then \(E_K\) transmits no \(k\)-shot zero-error bit for
any \(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_codim_le_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 8) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  induction k with
  | zero => exact not_hasKShotZeroErrorBit_zero (mapLM K)
  | succ k ih =>
      intro hbit
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hw9⟩ :=
        exists_reshaped_succShot_rank_bounds K hPI ih hbit
      have h1 := LinearMap.BilinForm.finrank_orthogonal
        (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
      have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
      omega

/-- **Regularized zero-error vanishing through codimension 8 (all dimensions, without trace
preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(D^2 \le \dim_{\mathbb{C}} S(K) + 8\), then \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_codim_le_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 8) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_codim_le_eight K hPI hcodim k hbit

end Kraus

end
