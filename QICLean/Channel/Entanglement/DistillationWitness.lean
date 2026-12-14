/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Entanglement.CompletelyPPTPreserving
import QICLean.Channel.Entanglement.FiniteCopyDistillability
import QICLean.Channel.Entanglement.TwoQubitDistillability
import QICLean.Channel.Entanglement.PPTIndecomposable

/-!
# Entanglement-witness characterization of `N`-distillability (KLC 2002)

This module formalizes the bipartite witness characterization of `N`-distillability in
Kraus, Lewenstein, and Cirac, *Characterization of Distillable and Activable States using
Entanglement Witnesses*, Phys. Rev. A 65, 042327 (2002) (`arXiv:quant-ph/0110174`),
Sections II–III.A and Appendix C.

All witness statements are expressed directly in QICLean's canonical vocabulary
(`Matrix.HasSchmidtRankLE 1`, `Matrix.IsSeparable`, `Matrix.IsPPT`,
`Matrix.IsDecomposableWitness`, `QuantumInfo.bipartiteCopies`, and `QuantumInfo.IsNDistillable`)
without introducing parallel witness or copy hierarchies.

For any bipartite operator `X` on `Fin dA × Fin dB`, the KLC operator is

  `klcWitness X = |Ω₂⟩⟨Ω₂| ⊠ X^{T_A}`

acting on `Fin (2 * dA) × Fin (2 * dB)`.

## Main definitions

* `QuantumInfo.copiesFinEquiv` — canonical equivalence `(Fin N → Fin d) ≃ Fin (d ^ N)`.
* `QuantumInfo.klcWitness` — the KLC witness operator `W_X = |Ω₂⟩⟨Ω₂| ⊠ X^{T_A}`.
* `QuantumInfo.klcWitnessCopies` — `W_{ρ^{⊗ N}}` obtained by reindexing `bipartiteCopies N ρ`
  along `copiesFinEquiv`.

## Main results

* `QuantumInfo.not_isPPT_twoQubit_iff_exists_localFilter_trace_omegaProjPT_neg` — **KLC Lemma 5**.
* `QuantumInfo.isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg` —
  **KLC Corollary 2** (for arbitrary finite bipartite types `A, B`).
* `QuantumInfo.isPPT_bipartiteCopies_iff` — `ρ^{⊗ N}` is PPT iff `ρ` is PPT (`N > 0`, `ρ ≥ 0`,
  `Re tr ρ > 0`).
* `QuantumInfo.klcWitness_posSemidef_iff_isPPT` — **KLC Property (a)**.
* `QuantumInfo.klcWitness_isDecomposableWitness_iff_posSemidef` — **KLC Property (c)**.
* `QuantumInfo.isNDistillable_iff_exists_hasSchmidtRankLE_one_klcWitnessCopies_neg` and
  `QuantumInfo.isNUndistillable_iff_forall_hasSchmidtRankLE_one_klcWitnessCopies_nonneg` —
  **KLC Theorem 1**.
-/

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace QuantumInfo

/-! ## Section 1: Right partial transpose helpers, KLC Lemma 5, and KLC Corollary 2 -/

section KLCLemma5

/-- Right partial transpose preserves separability. -/
theorem isSeparable_partialTransposeRight_iff {dA dB : ℕ}
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix.IsSeparable (partialTransposeRight X) ↔ Matrix.IsSeparable X := by
  suffices ∀ Y : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      Matrix.IsSeparable Y → Matrix.IsSeparable (partialTransposeRight Y) by
    exact ⟨fun h => by simpa [partialTransposeRight_partialTransposeRight] using this _ h, this X⟩
  rintro Y ⟨ι, hι, A, B, hAB, rfl⟩
  refine ⟨ι, hι, A, fun i => (B i)ᵀ, fun i => ⟨(hAB i).1, (hAB i).2.transpose⟩, ?_⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [partialTransposeRight_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]

/-- Right partial transpose preserves the PSD-and-PPT cone. -/
theorem posSemidef_and_isPPT_partialTransposeRight_iff {dA dB : ℕ}
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    ((partialTransposeRight X).PosSemidef ∧ Matrix.IsPPT (partialTransposeRight X)) ↔
      (X.PosSemidef ∧ Matrix.IsPPT X) := by
  have hpt : partialTransposeLeft (partialTransposeRight X) = Xᵀ := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    rw [Matrix.IsPPT, hpt] at h2
    exact ⟨by simpa using h2.transpose,
      (Matrix.isPPT_iff_partialTransposeRight_posSemidef X).mpr h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(Matrix.isPPT_iff_partialTransposeRight_posSemidef X).mp h2, ?_⟩
    rw [Matrix.IsPPT, hpt]
    exact h1.transpose

/-- Local product-sandwich intertwining for `partialTransposeRight`:
`((A ⊗ B) τ (A ⊗ B)ᴴ)^{T_B} = (A ⊗ conj(B)) τ^{T_B} (A ⊗ conj(B))ᴴ`. -/
theorem partialTransposeRight_product_sandwich {dA dB dA' dB' : ℕ}
    (A : Matrix (Fin dA') (Fin dA) ℂ) (B : Matrix (Fin dB') (Fin dB) ℂ)
    (τ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTransposeRight ((A ⊗ₖ B) * τ * (A ⊗ₖ B)ᴴ) =
      (A ⊗ₖ B.map star) * partialTransposeRight τ * (A ⊗ₖ B.map star)ᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [partialTransposeRight_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.map_apply, star_mul, star_star,
    Fintype.sum_prod_type, Finset.sum_mul]
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, A i c * B l d * τ (c, d) (a, b) * (star (B j b) * star (A k a)))
      = ∑ a, ∑ d, ∑ c, ∑ b,
          A i c * B l d * τ (c, d) (a, b) * (star (B j b) * star (A k a)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ c, ∑ b,
          A i c * star (B j b) * τ (c, d) (a, b) * (B l d * star (A k a)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
          ring
    _ = ∑ a, ∑ d, ∑ c, ∑ b,
          A i c * star (B j b) * τ (c, d) (a, b) * (B l d * star (A k a)) := rfl

/-- On `ℂ² ⊗ ℂ²`, `Ω₂^{T_B} = (1 / 2) • F₂`. -/
theorem partialTransposeRight_omegaProj_two :
    partialTransposeRight (Matrix.omegaProj 2) = (2 : ℂ)⁻¹ • Matrix.swapMatrix 2 := by
  rw [Matrix.partialTransposeRight_eq_transpose_partialTransposeLeft,
    Matrix.partialTransposeLeft_omegaProj, Matrix.transpose_smul]
  congr 1
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.transpose_apply, Matrix.swapMatrix_apply, and_comm, eq_comm]

/-- For every two-qubit matrix `τ`,
`tr(Ω₂^{T_B} τ) = ⟨Ω₂ | τ^{T_B} | Ω₂⟩`. -/
theorem trace_partialTransposeRight_omegaProj_two_mul
    (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (partialTransposeRight (Matrix.omegaProj 2) * τ).trace =
      star (Matrix.omegaVec 2) ⬝ᵥ partialTransposeRight τ *ᵥ Matrix.omegaVec 2 := by
  rw [trace_partialTransposeRight_mul, Matrix.omegaProj, Matrix.trace_vecMulVec_mul]

/-- **KLC Lemma 5 (Kraus–Lewenstein–Cirac 2002, Appendix C):**
A Hermitian two-qubit matrix `τ` is NPPT if and only if there exist local filters `A, B` on `ℂ²`
such that `Re tr(Ω₂^{T_B} · (A ⊗ B) τ (A ⊗ B)ᴴ) < 0`. -/
theorem not_isPPT_twoQubit_iff_exists_localFilter_trace_omegaProjPT_neg
    {τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hτ : τ.IsHermitian) :
    ¬ Matrix.IsPPT τ ↔
      ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ),
        (partialTransposeRight (Matrix.omegaProj 2) *
          ((A ⊗ₖ B) * τ * (A ⊗ₖ B)ᴴ)).trace.re < 0 := by
  rw [Matrix.isPPT_iff_partialTransposeRight_posSemidef,
    not_posSemidef_iff_exists_quadForm_re_neg hτ.partialTransposeRight]
  constructor
  · rintro ⟨ψ, hψ⟩
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun k j => (Real.sqrt 2 : ℂ) * ψ (k, j)
    refine ⟨A, B, ?_⟩
    rw [trace_partialTransposeRight_omegaProj_two_mul, partialTransposeRight_product_sandwich,
      ← quadForm_conjTranspose_mulVec]
    have hpull : (A ⊗ₖ B.map star)ᴴ *ᵥ Matrix.omegaVec 2 = ψ := by
      have hsq : ∀ z : ℂ, (Real.sqrt 2 : ℂ) * z * (Real.sqrt 2 : ℂ)⁻¹ = z := by
        intro z
        have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
        rw [mul_right_comm, mul_inv_cancel₀ hne, one_mul]
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
          Matrix.omegaVec_apply, Matrix.of_apply, hsq]
    rw [hpull]
    exact hψ
  · rintro ⟨A, B, hneg⟩
    rw [trace_partialTransposeRight_omegaProj_two_mul, partialTransposeRight_product_sandwich,
      ← quadForm_conjTranspose_mulVec] at hneg
    exact ⟨(A ⊗ₖ B.map star)ᴴ *ᵥ Matrix.omegaVec 2, hneg⟩

/-- **KLC Corollary 2 (Kraus–Lewenstein–Cirac 2002, Appendix C):**
For any Hermitian bipartite matrix `ρ` on `A × B` and `0 < N`, `ρ` is `N`-distillable if and only
if there exists a product-Kraus `SeparableOperation` `S` mapping `N` copies of `ρ` into two
qubits such that `Re tr(Ω₂^{T_B} · S(ρ^{⊗ N})) < 0`. -/
theorem isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg
    {A B : Type} [Fintype A] [Fintype B] {N : ℕ} (hN : 0 < N)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.IsHermitian) :
    IsNDistillable N ρ ↔
      ∃ S : SeparableOperation (Fin N → A) (Fin N → B) (Fin 2) (Fin 2),
        (partialTransposeRight (Matrix.omegaProj 2) *
          S.map (bipartiteCopies N ρ)).trace.re < 0 := by
  rw [isNDistillable_iff_exists_filter_twoQubit_nppt N hρ]
  have hρN : (bipartiteCopies N ρ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_bipartiteCopies, hρ.eq]
  constructor
  · rintro ⟨_, K_A, K_B, hnppt⟩
    have hτ_herm : ((K_A ⊗ₖ K_B) * bipartiteCopies N ρ * (K_A ⊗ₖ K_B)ᴴ).IsHermitian := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
        congrArg (fun M => (K_A ⊗ₖ K_B) * M * (K_A ⊗ₖ K_B)ᴴ) hρN.eq
    obtain ⟨A₂, B₂, hneg⟩ :=
      (not_isPPT_twoQubit_iff_exists_localFilter_trace_omegaProjPT_neg hτ_herm).mp hnppt
    refine ⟨SeparableOperation.single (A₂ * K_A) (B₂ * K_B), ?_⟩
    rw [SeparableOperation.map_single]
    have hcomp : ((A₂ * K_A) ⊗ₖ (B₂ * K_B)) * bipartiteCopies N ρ *
        ((A₂ * K_A) ⊗ₖ (B₂ * K_B))ᴴ =
        (A₂ ⊗ₖ B₂) * ((K_A ⊗ₖ K_B) * bipartiteCopies N ρ * (K_A ⊗ₖ K_B)ᴴ) * (A₂ ⊗ₖ B₂)ᴴ := by
      rw [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rwa [hcomp]
  · rintro ⟨S, hneg⟩
    rw [SeparableOperation.map_apply, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at hneg
    have hex : ∃ i : S.Index,
        (partialTransposeRight (Matrix.omegaProj 2) *
          ((S.left i ⊗ₖ S.right i) * bipartiteCopies N ρ *
            (S.left i ⊗ₖ S.right i)ᴴ)).trace.re < 0 := by
      by_contra hno
      push Not at hno
      have hge := Finset.sum_nonneg (s := (Finset.univ : Finset S.Index)) fun i _ => hno i
      linarith
    obtain ⟨i, hi⟩ := hex
    refine ⟨hN, S.left i, S.right i, ?_⟩
    have hτ_herm :
        ((S.left i ⊗ₖ S.right i) * bipartiteCopies N ρ *
          (S.left i ⊗ₖ S.right i)ᴴ).IsHermitian := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
        congrArg (fun M => (S.left i ⊗ₖ S.right i) * M * (S.left i ⊗ₖ S.right i)ᴴ) hρN.eq
    exact (not_isPPT_twoQubit_iff_exists_localFilter_trace_omegaProjPT_neg hτ_herm).mpr
      ⟨1, 1, by simpa [Matrix.one_kronecker_one] using hi⟩

/-- A single-copy product-Kraus separable operation preserves `N`-undistillability on
positive semidefinite bipartite matrices. -/
theorem SeparableOperation.isNUndistillable_map
    {A B Aout Bout : Type} [Fintype A] [Fintype B] [Fintype Aout] [Fintype Bout]
    (S : SeparableOperation A B Aout Bout)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef)
    {N : ℕ} (hu : IsNUndistillable N ρ) :
    IsNUndistillable N (S.map ρ) := by
  rw [isNUndistillable_iff_not_isNDistillable] at hu ⊢
  intro hdist
  have hN := hdist.1
  have hSρ : (S.map ρ).PosSemidef := by
    rw [SeparableOperation.map_apply]
    exact Matrix.posSemidef_sum Finset.univ fun i _ =>
      hρ.mul_mul_conjTranspose_same (S.left i ⊗ₖ S.right i)
  obtain ⟨T, hT⟩ :=
    (isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg hN
      hSρ.isHermitian).mp hdist
  apply hu
  apply (isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg hN
    hρ.isHermitian).mpr
  refine ⟨T.comp (S.tensorCopies N), ?_⟩
  rwa [SeparableOperation.map_comp, SeparableOperation.map_tensorCopies_bipartiteCopies]

/-- A single-copy product-Kraus separable operation preserves finite-copy undistillability on
positive semidefinite bipartite matrices. -/
theorem SeparableOperation.isFiniteCopyUndistillable_map
    {A B Aout Bout : Type} [Fintype A] [Fintype B] [Fintype Aout] [Fintype Bout]
    (S : SeparableOperation A B Aout Bout)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef)
    (hu : IsFiniteCopyUndistillable ρ) :
    IsFiniteCopyUndistillable (S.map ρ) :=
  fun N => S.isNUndistillable_map hρ (hu N)

end KLCLemma5

/-! ## Section 2: `bipartiteCopies` PPT equivalence and the KLC witness `W_X` -/

section KLCWitness

/-- For any positive semidefinite bipartite matrix `ρ` with `0 < Re tr ρ` and `0 < N`,
`bipartiteCopies N ρ` has positive partial transpose if and only if `ρ` does. -/
theorem isPPT_bipartiteCopies_iff {A B : Type} [Fintype A] [Fintype B]
    {N : ℕ} (hN : 0 < N)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρtr : 0 < ρ.trace.re) :
    (Matrix.partialTransposeFst (bipartiteCopies N ρ)).PosSemidef ↔
      (Matrix.partialTransposeFst ρ).PosSemidef := by
  classical
  rw [partialTransposeFst_bipartiteCopies]
  constructor
  · intro hNppt
    by_contra hnot
    obtain ⟨ψ, hψ⟩ :=
      (not_posSemidef_iff_exists_quadForm_re_neg (partialTransposeFst_isHermitian hρ.1)).mp hnot
    have hex_diag : ∃ p : A × B, 0 < (ρ p p).re := by
      by_contra hno
      push Not at hno
      have hle : ρ.trace.re ≤ 0 := by
        simpa [Matrix.trace, Matrix.diag] using
          Finset.sum_nonpos fun p (_ : p ∈ Finset.univ) => hno p
      linarith
    obtain ⟨⟨a₀, b₀⟩, hdiag⟩ := hex_diag
    have hdiag_im : (ρ (a₀, b₀) (a₀, b₀)).im = 0 :=
      (Complex.nonneg_iff.mp (hρ.diag_nonneg : 0 ≤ ρ (a₀, b₀) (a₀, b₀))).2.symm
    have hdiag_eq : ρ (a₀, b₀) (a₀, b₀) = ((ρ (a₀, b₀) (a₀, b₀)).re : ℂ) :=
      Complex.ext rfl (by simp [hdiag_im])
    let i₀ : Fin N := ⟨0, hN⟩
    let Φ : (Fin N → A) × (Fin N → B) → ℂ := fun ⟨xA, xB⟩ =>
      ψ (xA i₀, xB i₀) *
        ∏ k ∈ Finset.univ.erase i₀, if xA k = a₀ ∧ xB k = b₀ then 1 else 0
    have hquad :
        star Φ ⬝ᵥ bipartiteCopies N (Matrix.partialTransposeFst ρ) *ᵥ Φ =
          (((ρ (a₀, b₀) (a₀, b₀)).re : ℂ) ^ (N - 1)) *
            (star ψ ⬝ᵥ Matrix.partialTransposeFst ρ *ᵥ ψ) := by
      have hterm : ∀ x y : (Fin N → A) × (Fin N → B),
          star (Φ x) * bipartiteCopies N (Matrix.partialTransposeFst ρ) x y * Φ y =
            ∏ k : Fin N,
              if k = i₀ then
                star (ψ (x.1 k, x.2 k)) *
                  Matrix.partialTransposeFst ρ (x.1 k, x.2 k) (y.1 k, y.2 k) *
                  ψ (y.1 k, y.2 k)
              else
                (if x.1 k = a₀ ∧ x.2 k = b₀ then 1 else 0) *
                  Matrix.partialTransposeFst ρ (x.1 k, x.2 k) (y.1 k, y.2 k) *
                  (if y.1 k = a₀ ∧ y.2 k = b₀ then 1 else 0) := by
        rintro ⟨xA, xB⟩ ⟨yA, yB⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [↓reduceIte, Φ, bipartiteCopies_apply, star_mul', star_prod]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k => Matrix.partialTransposeFst ρ (xA k, xB k) (yA k, yB k))
          (Finset.mem_univ i₀)]
        have hprod :
            (∏ k ∈ Finset.univ.erase i₀,
              star (if xA k = a₀ ∧ xB k = b₀ then (1 : ℂ) else 0)) *
            (∏ k ∈ Finset.univ.erase i₀,
              Matrix.partialTransposeFst ρ (xA k, xB k) (yA k, yB k)) *
            (∏ k ∈ Finset.univ.erase i₀, if yA k = a₀ ∧ yB k = b₀ then 1 else 0) =
            ∏ k ∈ Finset.univ.erase i₀,
              if k = i₀ then
                star (ψ (xA k, xB k)) *
                  Matrix.partialTransposeFst ρ (xA k, xB k) (yA k, yB k) *
                  ψ (yA k, yB k)
              else
                (if xA k = a₀ ∧ xB k = b₀ then 1 else 0) *
                  Matrix.partialTransposeFst ρ (xA k, xB k) (yA k, yB k) *
                  (if yA k = a₀ ∧ yB k = b₀ then 1 else 0) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k hk => ?_
          have hne : k ≠ i₀ := Finset.ne_of_mem_erase hk
          simp only [hne, ↓reduceIte]
          split_ifs <;> simp
        calc
          star (ψ (xA i₀, xB i₀)) *
              (∏ k ∈ Finset.univ.erase i₀,
                star (if xA k = a₀ ∧ xB k = b₀ then (1 : ℂ) else 0)) *
              (Matrix.partialTransposeFst ρ (xA i₀, xB i₀) (yA i₀, yB i₀) *
                ∏ k ∈ Finset.univ.erase i₀,
                  Matrix.partialTransposeFst ρ (xA k, xB k) (yA k, yB k)) *
              (ψ (yA i₀, yB i₀) *
                ∏ k ∈ Finset.univ.erase i₀, if yA k = a₀ ∧ yB k = b₀ then 1 else 0)
            = (star (ψ (xA i₀, xB i₀)) *
                Matrix.partialTransposeFst ρ (xA i₀, xB i₀) (yA i₀, yB i₀) *
                ψ (yA i₀, yB i₀)) *
              ((∏ k ∈ Finset.univ.erase i₀,
                  star (if xA k = a₀ ∧ xB k = b₀ then (1 : ℂ) else 0)) *
                (∏ k ∈ Finset.univ.erase i₀,
                  Matrix.partialTransposeFst ρ (xA k, xB k) (yA k, yB k)) *
                (∏ k ∈ Finset.univ.erase i₀,
                  if yA k = a₀ ∧ yB k = b₀ then 1 else 0)) := by ring
          _ = _ := by rw [hprod]
      let G : (k : Fin N) → ((A × B) × (A × B)) → ℂ := fun k pq =>
        if k = i₀ then
          star (ψ pq.1) * Matrix.partialTransposeFst ρ pq.1 pq.2 * ψ pq.2
        else
          (if pq.1.1 = a₀ ∧ pq.1.2 = b₀ then 1 else 0) *
            Matrix.partialTransposeFst ρ pq.1 pq.2 *
            (if pq.2.1 = a₀ ∧ pq.2.2 = b₀ then 1 else 0)
      let e : (((Fin N → A) × (Fin N → B)) × ((Fin N → A) × (Fin N → B))) ≃
          (Fin N → (A × B) × (A × B)) :=
        { toFun := fun xy k => ((xy.1.1 k, xy.1.2 k), (xy.2.1 k, xy.2.2 k))
          invFun := fun p =>
            ((fun k => (p k).1.1, fun k => (p k).1.2),
             (fun k => (p k).2.1, fun k => (p k).2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun _ => rfl }
      have hlhs :
          star Φ ⬝ᵥ bipartiteCopies N (Matrix.partialTransposeFst ρ) *ᵥ Φ =
            ∑ p : Fin N → (A × B) × (A × B), ∏ k : Fin N, G k (p k) := by
        rw [← Fintype.sum_equiv e (fun xy => ∏ k : Fin N, G k (e xy k))
          (fun p => ∏ k : Fin N, G k (p k)) (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← mul_assoc]
        exact hterm x y
      rw [hlhs, ← Fintype.prod_sum G, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi₀_sum : ∑ pq : (A × B) × (A × B), G i₀ pq =
          star ψ ⬝ᵥ Matrix.partialTransposeFst ρ *ᵥ ψ := by
        rw [Fintype.sum_prod_type]
        simp only [G, ↓reduceIte, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      have hother : ∀ k ∈ Finset.univ.erase i₀,
          (∑ pq : (A × B) × (A × B), G k pq) = ((ρ (a₀, b₀) (a₀, b₀)).re : ℂ) := by
        intro k hk
        have hne : k ≠ i₀ := Finset.ne_of_mem_erase hk
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (a₀, b₀)]
        · rw [Finset.sum_eq_single (a₀, b₀)]
          · dsimp only [G]
            simp only [hne, ↓reduceIte, and_self, one_mul, mul_one,
              Matrix.partialTransposeFst_apply]
            exact hdiag_eq
          · rintro ⟨q1, q2⟩ _ hq
            have : ¬(q1 = a₀ ∧ q2 = b₀) := fun ⟨h1, h2⟩ => hq (by rw [h1, h2])
            dsimp only [G]
            simp only [hne, this, ↓reduceIte, mul_zero]
          · simp
        · rintro ⟨p1, p2⟩ _ hp
          refine Finset.sum_eq_zero fun q _ => ?_
          have : ¬(p1 = a₀ ∧ p2 = b₀) := fun ⟨h1, h2⟩ => hp (by rw [h1, h2])
          dsimp only [G]
          simp only [hne, this, ↓reduceIte, zero_mul]
        · simp
      rw [hi₀_sum, Finset.prod_congr rfl hother, Finset.prod_const, Finset.card_erase_of_mem
        (Finset.mem_univ i₀), Finset.card_fin, mul_comm]
    have hge : 0 ≤ (star Φ ⬝ᵥ bipartiteCopies N (Matrix.partialTransposeFst ρ) *ᵥ Φ).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hNppt).2 Φ)).1
    rw [hquad, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hge
    have hneg_prod : ((ρ (a₀, b₀) (a₀, b₀)).re ^ (N - 1)) *
        (star ψ ⬝ᵥ Matrix.partialTransposeFst ρ *ᵥ ψ).re < 0 :=
      mul_neg_of_pos_of_neg (pow_pos hdiag _) hψ
    linarith
  · intro hppt
    exact bipartiteCopies_posSemidef N hppt

/-- Equivalence identifying `N`-copy local configurations `Fin N → Fin d` with `Fin (d ^ N)`. -/
noncomputable def copiesFinEquiv (N d : ℕ) : (Fin N → Fin d) ≃ Fin (d ^ N) :=
  Fintype.equivFinOfCardEq (by simp)

/-- **The Kraus–Lewenstein–Cirac operator (KLC 2002, Eq. (3)):**
`W_X = |Ω₂⟩⟨Ω₂| ⊠ X^{T_A}` on `Fin (2 * dA) × Fin (2 * dB)`. -/
noncomputable def klcWitness {dA dB : ℕ}
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix (Fin (2 * dA) × Fin (2 * dB)) (Fin (2 * dA) × Fin (2 * dB)) ℂ :=
  bipartiteTensorFin (Matrix.omegaProj 2) (partialTransposeLeft X)

/-- `N`-copy KLC witness `W_{ρ^{⊗ N}}`, obtained by reindexing `bipartiteCopies N ρ` onto
`Fin (dA ^ N) × Fin (dB ^ N)` via `copiesFinEquiv`. -/
noncomputable def klcWitnessCopies {dA dB : ℕ} (N : ℕ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix (Fin (2 * dA ^ N) × Fin (2 * dB ^ N)) (Fin (2 * dA ^ N) × Fin (2 * dB ^ N)) ℂ :=
  klcWitness ((bipartiteCopies N ρ).submatrix
    (Equiv.prodCongr (copiesFinEquiv N dA).symm (copiesFinEquiv N dB).symm)
    (Equiv.prodCongr (copiesFinEquiv N dA).symm (copiesFinEquiv N dB).symm))

theorem klcWitness_isHermitian {dA dB : ℕ}
    {X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hX : X.IsHermitian) :
    (klcWitness X).IsHermitian :=
  bipartiteTensorFin_isHermitian (Matrix.posSemidef_vecMulVec_self_star _).1 hX.partialTransposeLeft

theorem klcWitnessCopies_isHermitian {dA dB : ℕ} (N : ℕ)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.IsHermitian) :
    (klcWitnessCopies N ρ).IsHermitian := by
  have hρN : (bipartiteCopies N ρ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_bipartiteCopies, hρ.eq]
  exact klcWitness_isHermitian (hρN.submatrix _)

theorem trace_klcWitness {dA dB : ℕ}
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (klcWitness X).trace = X.trace := by
  rw [klcWitness, trace_bipartiteTensorFin, Matrix.trace_omegaProj (d := 2) (by decide),
    one_mul, Matrix.trace_partialTransposeLeft]

theorem trace_klcWitnessCopies {dA dB : ℕ} (N : ℕ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (klcWitnessCopies N ρ).trace = ρ.trace ^ N := by
  rw [klcWitnessCopies, trace_klcWitness, Matrix.trace_submatrix_equiv, trace_bipartiteCopies]

/-- Trace duality specialized to the KLC witness:
`tr(Ω₂^{T_B} · Φ(X)) = tr(W_X · E_Φ^{T_B})`. -/
theorem trace_partialTransposeRight_omegaProj_mul_map_eq {dA dB : ℕ}
    (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (partialTransposeRight (Matrix.omegaProj 2) * Φ X).trace =
      (klcWitness X * partialTransposeRight (bipartiteChoiFin Φ)).trace :=
  trace_partialTransposeRight_mul_map_eq Φ (Matrix.omegaProj 2) X

/-- Nonnegativity on all Schmidt-rank-`≤ 1` pure projectors (QICLean's canonical block-positivity
predicate in `EntanglementWitness.lean` and `PPTIndecomposable.lean`) is equivalent to
nonnegativity of the trace pairing against all `Matrix.IsSeparable` operators. -/
theorem forall_hasSchmidtRankLE_one_trace_nonneg_iff_forall_isSeparable_trace_nonneg {dA dB : ℕ}
    (W : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (∀ ψ : Fin dA × Fin dB → ℂ, Matrix.HasSchmidtRankLE 1 ψ →
      0 ≤ (W * Matrix.vecMulVec ψ (star ψ)).trace.re) ↔
    (∀ E : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      Matrix.IsSeparable E → 0 ≤ (W * E).trace.re) := by
  constructor
  · intro hbp E hE
    obtain ⟨ι, _, ψ, hψ, rfl⟩ := Matrix.hasSchmidtNumberLE_one_iff_isSeparable.mpr hE
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => hbp (ψ i) (hψ i)
  · intro hsep ψ hψ
    exact hsep _ (Matrix.isSeparable_vecMulVec_of_hasSchmidtRankLE_one hψ)

end KLCWitness

/-! ## Section 3: KLC Properties (a), (c) and KLC Theorem 1 (`N`-distillability) -/

section WitnessPropertiesAndTheorem1

/-- **KLC Property (a) (Kraus–Lewenstein–Cirac 2002, Sec. III.A.2):**
`W_X = |Ω₂⟩⟨Ω₂| ⊠ X^{T_A}` is positive semidefinite if and only if `X` is PPT. -/
theorem klcWitness_posSemidef_iff_isPPT {dA dB : ℕ}
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (klcWitness X).PosSemidef ↔ Matrix.IsPPT X := by
  constructor
  · intro hW
    rw [Matrix.IsPPT, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hWh : (partialTransposeLeft X).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro ⟨a, b⟩ ⟨c, d⟩
      have h := hW.1.apply (finProdFinEquiv (0, a), finProdFinEquiv (0, b))
        (finProdFinEquiv (0, c), finProdFinEquiv (0, d))
      simp only [klcWitness, bipartiteTensorFin, bipartiteTensor, Matrix.submatrix_apply,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, omegaProj_two_apply,
        ↓reduceIte, and_self, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofNat] at h
      have hmul : (2 : ℂ)⁻¹ * star (partialTransposeLeft X (c, d) (a, b)) =
          (2 : ℂ)⁻¹ * partialTransposeLeft X (a, b) (c, d) := by
        simpa [mul_comm] using h
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ)⁻¹ ≠ 0) hmul
    refine ⟨hWh, fun ψ => ?_⟩
    let φ : Fin (2 * dA) × Fin (2 * dB) → ℂ := fun p =>
      let pA := finProdFinEquiv.symm p.1
      let pB := finProdFinEquiv.symm p.2
      Matrix.omegaVec 2 (pA.1, pB.1) * ψ (pA.2, pB.2)
    have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW).2 φ
    have hquad : star φ ⬝ᵥ klcWitness X *ᵥ φ = star ψ ⬝ᵥ partialTransposeLeft X *ᵥ ψ := by
      let e : (Fin (2 * dA) × Fin (2 * dB)) ≃ ((Fin 2 × Fin 2) × (Fin dA × Fin dB)) :=
        (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
          (bipartiteTensorEquiv (Fin 2) (Fin 2) (Fin dA) (Fin dB))
      conv_lhs => simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl]
      simp_rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl]
      rw [Fintype.sum_prod_type]
      have hfact :
          (∑ u : Fin 2 × Fin 2, ∑ x : Fin dA × Fin dB,
            ∑ q : (Fin 2 × Fin 2) × (Fin dA × Fin dB),
              star (φ (e.symm (u, x))) *
                (klcWitness X (e.symm (u, x)) (e.symm q) * φ (e.symm q))) =
          (star (Matrix.omegaVec 2) ⬝ᵥ Matrix.omegaProj 2 *ᵥ Matrix.omegaVec 2) *
            (star ψ ⬝ᵥ partialTransposeLeft X *ᵥ ψ) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
        calc
          _ = ∑ u : Fin 2 × Fin 2, ∑ x : Fin dA × Fin dB,
                ∑ v : Fin 2 × Fin 2, ∑ y : Fin dA × Fin dB,
                (star (Matrix.omegaVec 2 u) * (Matrix.omegaProj 2 u v * Matrix.omegaVec 2 v)) *
                (star (ψ x) * (partialTransposeLeft X x y * ψ y)) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
              simp only [φ, e, klcWitness, bipartiteTensorFin, bipartiteTensor,
                bipartiteTensorEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
                Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_symm_mk,
                Equiv.symm_apply_apply, Matrix.submatrix_apply, star_mul']
              ring
          _ = ∑ u : Fin 2 × Fin 2, ∑ v : Fin 2 × Fin 2,
                ∑ x : Fin dA × Fin dB, ∑ y : Fin dA × Fin dB,
                (star (Matrix.omegaVec 2 u) * (Matrix.omegaProj 2 u v * Matrix.omegaVec 2 v)) *
                (star (ψ x) * (partialTransposeLeft X x y * ψ y)) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = _ := by
              simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hfact]
      have hω1 : star (Matrix.omegaVec 2) ⬝ᵥ Matrix.omegaProj 2 *ᵥ Matrix.omegaVec 2 = 1 := by
        rw [← Matrix.trace_vecMulVec_mul]
        change (Matrix.omegaProj 2 * Matrix.omegaProj 2).trace = 1
        rw [Matrix.omegaProj_mul_self, Matrix.trace_omegaProj (d := 2) (by decide)]
      rw [hω1, one_mul]
    rwa [hquad] at hge
  · intro hX
    exact bipartiteTensorFin_posSemidef (Matrix.posSemidef_vecMulVec_self_star _) hX

/-- `klcWitnessCopies N ρ` is PSD iff `ρ` is PPT (for `N > 0`, `ρ ≥ 0`, `Re tr ρ > 0`). -/
theorem klcWitnessCopies_posSemidef_iff_isPPT {dA dB : ℕ} {N : ℕ} (hN : 0 < N)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (hρtr : 0 < ρ.trace.re) :
    (klcWitnessCopies N ρ).PosSemidef ↔ Matrix.IsPPT ρ := by
  rw [klcWitnessCopies, klcWitness_posSemidef_iff_isPPT, Matrix.IsPPT]
  have hpt :
      partialTransposeLeft ((bipartiteCopies N ρ).submatrix
        (Equiv.prodCongr (copiesFinEquiv N dA).symm (copiesFinEquiv N dB).symm)
        (Equiv.prodCongr (copiesFinEquiv N dA).symm (copiesFinEquiv N dB).symm)) =
      (Matrix.partialTransposeFst (bipartiteCopies N ρ)).submatrix
        (Equiv.prodCongr (copiesFinEquiv N dA).symm (copiesFinEquiv N dB).symm)
        (Equiv.prodCongr (copiesFinEquiv N dA).symm (copiesFinEquiv N dB).symm) := by
    ext ⟨i, j⟩ ⟨k, l⟩; rfl
  rw [hpt, Matrix.posSemidef_submatrix_equiv, isPPT_bipartiteCopies_iff hN hρ hρtr,
    Matrix.partialTransposeFst_eq_partialTransposeLeft, Matrix.IsPPT]

/-- For a positive semidefinite matrix `Q`, vanishing of `⟨w | Q | w⟩` implies `Q *ᵥ w = 0`. -/
private theorem posSemidef_mulVec_eq_zero_of_quadForm_eq_zero {n : Type*} [Fintype n]
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) {w : n → ℂ}
    (hw : star w ⬝ᵥ Q *ᵥ w = 0) :
    Q *ᵥ w = 0 := by
  obtain ⟨m, u, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hQ
  have hsum : ∑ i : Fin m, ‖star (u i) ⬝ᵥ w‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hw
    simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : star w ⬝ᵥ Matrix.vecMulVec (u i) (star (u i)) *ᵥ w =
        star (star (u i) ⬝ᵥ w) * (star (u i) ⬝ᵥ w) := by
      simp only [Matrix.vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      have hconj : star w ⬝ᵥ u i = star (star (u i) ⬝ᵥ w) := by
        rw [← Matrix.star_dotProduct_star, star_star, dotProduct_comm]
      rw [hconj, mul_comm]
    rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hterm : ∀ i : Fin m, star (u i) ⬝ᵥ w = 0 := fun i =>
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum i
        (Finset.mem_univ i)))
  simp only [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [Matrix.vecMulVec_mulVec, hterm i]

set_option linter.longDeclaration false in
/-- **KLC Property (c) (Kraus–Lewenstein–Cirac 2002, Sec. III.A.2):**
For any bipartite matrix `X`, `klcWitness X` is a decomposable witness (`R + Q^{T_A}` with
`R, Q ≥ 0`) if and only if `klcWitness X` is already positive semidefinite. -/
theorem klcWitness_isDecomposableWitness_iff_posSemidef {dA dB : ℕ}
    (X : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix.IsDecomposableWitness (klcWitness X) ↔ (klcWitness X).PosSemidef := by
  constructor
  · rintro ⟨R, Q, hR, hQ, hW⟩
    have hWpt : partialTransposeLeft (klcWitness X) = partialTransposeLeft R + Q := by
      rw [hW, partialTransposeLeft_add, partialTransposeLeft_partialTransposeLeft]
    have hQ_orth : ∀ (e e' : Fin 2 → ℂ) (g : Fin dA → ℂ) (f : Fin dB → ℂ),
        star e ⬝ᵥ e' = 0 →
        Q *ᵥ Matrix.vecKronecker
          (fun k => e (finProdFinEquiv.symm k).1 * g (finProdFinEquiv.symm k).2)
          (fun l => e' (finProdFinEquiv.symm l).1 * f (finProdFinEquiv.symm l).2) = 0 := by
      intro e e' g f horth
      let u : Fin (2 * dA) → ℂ :=
        fun k => e (finProdFinEquiv.symm k).1 * g (finProdFinEquiv.symm k).2
      let v : Fin (2 * dB) → ℂ :=
        fun l => e' (finProdFinEquiv.symm l).1 * f (finProdFinEquiv.symm l).2
      let w : Fin (2 * dA) × Fin (2 * dB) → ℂ := Matrix.vecKronecker u v
      have hW_zero : star w ⬝ᵥ partialTransposeLeft (klcWitness X) *ᵥ w = 0 := by
        have hpt_eq : partialTransposeLeft (klcWitness X) =
            bipartiteTensorFin ((2 : ℂ)⁻¹ • Matrix.swapMatrix 2) X := by
          rw [klcWitness, partialTransposeLeft_bipartiteTensorFin,
            Matrix.partialTransposeLeft_omegaProj, partialTransposeLeft_partialTransposeLeft]
          rfl
        rw [hpt_eq]
        let eIdx : (Fin (2 * dA) × Fin (2 * dB)) ≃ ((Fin 2 × Fin 2) × (Fin dA × Fin dB)) :=
          (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
            (bipartiteTensorEquiv (Fin 2) (Fin 2) (Fin dA) (Fin dB))
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
        rw [← Fintype.sum_equiv eIdx.symm _ _ fun _ => rfl]
        simp_rw [← Fintype.sum_equiv eIdx.symm _ _ fun _ => rfl]
        rw [Fintype.sum_prod_type]
        have hfact :
            (∑ p : Fin 2 × Fin 2, ∑ x : Fin dA × Fin dB,
              ∑ q : (Fin 2 × Fin 2) × (Fin dA × Fin dB),
                star (w (eIdx.symm (p, x))) *
                  (bipartiteTensorFin ((2 : ℂ)⁻¹ • Matrix.swapMatrix 2) X
                    (eIdx.symm (p, x)) (eIdx.symm q) *
                  w (eIdx.symm q))) =
            ((2 : ℂ)⁻¹ *
              (star (Matrix.vecKronecker e e') ⬝ᵥ Matrix.swapMatrix 2 *ᵥ
                Matrix.vecKronecker e e')) *
            (star (Matrix.vecKronecker g f) ⬝ᵥ X *ᵥ Matrix.vecKronecker g f) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
          calc
            _ = ∑ p : Fin 2 × Fin 2, ∑ x : Fin dA × Fin dB,
                  ∑ q1 : Fin 2 × Fin 2, ∑ y : Fin dA × Fin dB,
                  ((2 : ℂ)⁻¹ * (star (Matrix.vecKronecker e e' p) *
                    (Matrix.swapMatrix 2 p q1 * Matrix.vecKronecker e e' q1))) *
                  (star (Matrix.vecKronecker g f x) * (X x y * Matrix.vecKronecker g f y)) := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun y _ => ?_
                rcases p with ⟨p1, p2⟩
                rcases x with ⟨x1, x2⟩
                rcases q1 with ⟨q11, q12⟩
                rcases y with ⟨y1, y2⟩
                simp only [w, u, v, eIdx, bipartiteTensorFin, bipartiteTensor, bipartiteTensorEquiv,
                  Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.symm_symm,
                  Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_symm_mk,
                  Equiv.symm_apply_apply, Matrix.submatrix_apply, Matrix.vecKronecker_apply,
                  Matrix.smul_apply, smul_eq_mul, star_mul']
                ring
            _ = ∑ p : Fin 2 × Fin 2, ∑ q1 : Fin 2 × Fin 2,
                  ∑ x : Fin dA × Fin dB, ∑ y : Fin dA × Fin dB,
                  ((2 : ℂ)⁻¹ * (star (Matrix.vecKronecker e e' p) *
                    (Matrix.swapMatrix 2 p q1 * Matrix.vecKronecker e e' q1))) *
                  (star (Matrix.vecKronecker g f x) * (X x y * Matrix.vecKronecker g f y)) := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = _ := by
                simp only [← Finset.mul_sum, ← Finset.sum_mul]
        rw [hfact]
        have hswap0 :
            star (Matrix.vecKronecker e e') ⬝ᵥ Matrix.swapMatrix 2 *ᵥ
              Matrix.vecKronecker e e' = 0 := by
          have hcalc :
              star (Matrix.vecKronecker e e') ⬝ᵥ Matrix.swapMatrix 2 *ᵥ
                Matrix.vecKronecker e e' =
              (star e ⬝ᵥ e') * (star e' ⬝ᵥ e) := by
            simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
              Matrix.vecKronecker_apply, Matrix.swapMatrix_apply]
            ring
          rw [hcalc, horth, zero_mul]
        rw [hswap0, mul_zero, zero_mul]
      have hR_nonneg : 0 ≤ star w ⬝ᵥ partialTransposeLeft R *ᵥ w := by
        rw [← Matrix.partialTransposeFst_eq_partialTransposeLeft]
        change 0 ≤ star (Matrix.vecKronecker u v) ⬝ᵥ
          Matrix.partialTransposeFst R *ᵥ Matrix.vecKronecker u v
        rw [quadForm_partialTransposeFst_vecKronecker]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR).2 _
      have hQ_nonneg : 0 ≤ star w ⬝ᵥ Q *ᵥ w :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 w
      have hsum0 : star w ⬝ᵥ partialTransposeLeft R *ᵥ w + star w ⬝ᵥ Q *ᵥ w = 0 := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, ← hWpt, hW_zero]
      have hQ0 : star w ⬝ᵥ Q *ᵥ w = 0 := by
        have hre0 := congrArg Complex.re hsum0
        have hreR := (Complex.nonneg_iff.mp hR_nonneg).1
        have hreQ := (Complex.nonneg_iff.mp hQ_nonneg).1
        have himQ := (Complex.nonneg_iff.mp hQ_nonneg).2
        simp only [Complex.add_re, Complex.zero_re] at hre0
        exact Complex.ext (by simp only [Complex.zero_re]; linarith)
          (by simp only [Complex.zero_im]; exact himQ.symm)
      exact posSemidef_mulVec_eq_zero_of_quadForm_eq_zero hQ hQ0
    have hQ_zero : Q = 0 := by
      have hbasis : ∀ (i j : Fin 2) (a : Fin dA) (b : Fin dB),
          Q *ᵥ Pi.single (finProdFinEquiv (i, a), finProdFinEquiv (j, b)) (1 : ℂ) = 0 := by
        intro i j a b
        let g : Fin dA → ℂ := Pi.single a 1
        let f : Fin dB → ℂ := Pi.single b 1
        let vec : (Fin 2 → ℂ) → (Fin 2 → ℂ) → Fin (2 * dA) × Fin (2 * dB) → ℂ :=
          fun e e' => Matrix.vecKronecker
            (fun k => e (finProdFinEquiv.symm k).1 * g (finProdFinEquiv.symm k).2)
            (fun l => e' (finProdFinEquiv.symm l).1 * f (finProdFinEquiv.symm l).2)
        have hbasis_eq : ∀ (r s : Fin 2),
            Pi.single (finProdFinEquiv (r, a), finProdFinEquiv (s, b)) (1 : ℂ) =
              vec (Pi.single r 1) (Pi.single s 1) := by
          intro r s
          ext ⟨k, l⟩
          rcases hk : finProdFinEquiv.symm k with ⟨r', a'⟩
          rcases hl : finProdFinEquiv.symm l with ⟨s', b'⟩
          have hk' : k = finProdFinEquiv (r', a') := by rw [← hk, Equiv.apply_symm_apply]
          have hl' : l = finProdFinEquiv (s', b') := by rw [← hl, Equiv.apply_symm_apply]
          simp only [vec, g, f, Matrix.vecKronecker_apply, hk', hl',
            Pi.single_apply, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]
          by_cases h1 : r' = r <;> by_cases h2 : a' = a <;>
            by_cases h3 : s' = s <;> by_cases h4 : b' = b <;>
            simp [h1, h2, h3, h4]
        let v0 := vec ![1, 0] ![0, 1]
        let v1 := vec ![0, 1] ![1, 0]
        let v2 := vec ![1, 1] ![1, -1]
        let v3 := vec ![1, Complex.I] ![1, -Complex.I]
        have hv0 : Q *ᵥ v0 = 0 :=
          hQ_orth ![1, 0] ![0, 1] g f (by simp [dotProduct, Fin.sum_univ_two])
        have hv1 : Q *ᵥ v1 = 0 :=
          hQ_orth ![0, 1] ![1, 0] g f (by simp [dotProduct, Fin.sum_univ_two])
        have hv2 : Q *ᵥ v2 = 0 :=
          hQ_orth ![1, 1] ![1, -1] g f (by simp [dotProduct, Fin.sum_univ_two])
        have hv3 : Q *ᵥ v3 = 0 :=
          hQ_orth ![1, Complex.I] ![1, -Complex.I] g f (by
            simp [dotProduct, Fin.sum_univ_two])
        have h2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by intro t; fin_cases t <;> simp
        rw [hbasis_eq i j]
        rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl
        · have hcomb : vec (Pi.single 0 1) (Pi.single 0 1) =
              (2 : ℂ)⁻¹ • (v2 + v3 + (1 + Complex.I) • v0 - (1 + Complex.I) • v1) := by
            ext ⟨k, l⟩
            rcases h2 k.divNat with hk | hk <;> rcases h2 l.divNat with hl | hl
            · simp [vec, v0, v1, v2, v3, Matrix.vecKronecker_apply,
                Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk, hl]; ring
            · simp [vec, v0, v1, v2, v3, Matrix.vecKronecker_apply,
                Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk, hl]; ring
            · simp [vec, v0, v1, v2, v3, Matrix.vecKronecker_apply,
                Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk, hl]; ring
            · simp [vec, v0, v1, v2, v3, Matrix.vecKronecker_apply,
                Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk, hl]
              ring_nf; simp [Complex.I_sq]
          rw [hcomb, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_add,
            Matrix.mulVec_smul, Matrix.mulVec_smul, hv0, hv1, hv2, hv3]
          simp
        · have hcomb : vec (Pi.single 0 1) (Pi.single 1 1) = v0 := by
            ext ⟨k, l⟩
            rcases h2 k.divNat with hk | hk <;> rcases h2 l.divNat with hl | hl <;>
              simp [vec, v0, Matrix.vecKronecker_apply, hk, hl]
          rw [hcomb, hv0]
        · have hcomb : vec (Pi.single 1 1) (Pi.single 0 1) = v1 := by
            ext ⟨k, l⟩
            rcases h2 k.divNat with hk | hk <;> rcases h2 l.divNat with hl | hl <;>
              simp [vec, v1, Matrix.vecKronecker_apply, hk, hl]
          rw [hcomb, hv1]
        · have hcomb : vec (Pi.single 1 1) (Pi.single 1 1) =
              (2 : ℂ)⁻¹ • (v3 - v2 + (-1 + Complex.I) • v0 + (1 - Complex.I) • v1) := by
            ext ⟨k, l⟩
            rcases h2 k.divNat with hk | hk <;> rcases h2 l.divNat with hl | hl
            · simp [vec, v0, v1, v2, v3, Matrix.vecKronecker_apply,
                Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk, hl]
            · simp [vec, v0, v1, v2, v3, Matrix.vecKronecker_apply,
                Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk, hl]; ring
            · simp [vec, v0, v1, v2, v3, Matrix.vecKronecker_apply,
                Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk, hl]; ring
            · simp [vec, v0, v1, v2, v3, Matrix.vecKronecker_apply,
                Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk, hl]
              ring_nf; simp [Complex.I_sq]; ring
          rw [hcomb, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sub,
            Matrix.mulVec_smul, Matrix.mulVec_smul, hv0, hv1, hv2, hv3]
          simp
      ext p ⟨k, l⟩
      rcases hk : finProdFinEquiv.symm k with ⟨i, a⟩
      rcases hl : finProdFinEquiv.symm l with ⟨j, b⟩
      have hk' : k = finProdFinEquiv (i, a) := by rw [← hk, Equiv.apply_symm_apply]
      have hl' : l = finProdFinEquiv (j, b) := by rw [← hl, Equiv.apply_symm_apply]
      have hcol := congrFun (hbasis i j a b) p
      simpa [hk', hl', Matrix.mulVec_single] using hcol
    rw [hW, hQ_zero]
    have hpt0 : partialTransposeLeft (0 : Matrix (Fin (2 * dA) × Fin (2 * dB))
        (Fin (2 * dA) × Fin (2 * dB)) ℂ) = 0 := by
      ext p q; rfl
    rw [hpt0, add_zero]
    exact hR
  · intro hW
    refine ⟨klcWitness X, 0, hW, Matrix.PosSemidef.zero, ?_⟩
    have hpt0 : partialTransposeLeft (0 : Matrix (Fin (2 * dA) × Fin (2 * dB))
        (Fin (2 * dA) × Fin (2 * dB)) ℂ) = 0 := by
      ext p q; rfl
    rw [hpt0, add_zero]

/-- **KLC Theorem 1 (Kraus–Lewenstein–Cirac 2002, Sec. III.A.1):**
For a Hermitian bipartite matrix `ρ` on `Fin dA × Fin dB` and `0 < N`, `ρ` is `N`-distillable
if and only if `klcWitnessCopies N ρ` has negative expectation on some product vector
(equivalently, fails QICLean's canonical Schmidt-rank-`≤ 1` witness condition). -/
theorem isNDistillable_iff_exists_hasSchmidtRankLE_one_klcWitnessCopies_neg {dA dB : ℕ}
    {N : ℕ} (hN : 0 < N)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.IsHermitian) :
    IsNDistillable N ρ ↔
      ∃ ψ : Fin (2 * dA ^ N) × Fin (2 * dB ^ N) → ℂ,
        Matrix.HasSchmidtRankLE 1 ψ ∧
          (klcWitnessCopies N ρ * Matrix.vecMulVec ψ (star ψ)).trace.re < 0 := by
  have hiff :
      (∃ ψ : Fin (2 * dA ^ N) × Fin (2 * dB ^ N) → ℂ,
          Matrix.HasSchmidtRankLE 1 ψ ∧
            (klcWitnessCopies N ρ * Matrix.vecMulVec ψ (star ψ)).trace.re < 0) ↔
      (∃ E : Matrix (Fin (2 * dA ^ N) × Fin (2 * dB ^ N))
          (Fin (2 * dA ^ N) × Fin (2 * dB ^ N)) ℂ,
        Matrix.IsSeparable E ∧ (klcWitnessCopies N ρ * E).trace.re < 0) := by
    have h := not_congr
      (forall_hasSchmidtRankLE_one_trace_nonneg_iff_forall_isSeparable_trace_nonneg
        (klcWitnessCopies N ρ))
    simpa [not_forall, not_le] using h
  rw [hiff, isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg hN hρ]
  let eA := copiesFinEquiv N dA
  let eB := copiesFinEquiv N dB
  let ρN := (bipartiteCopies N ρ).submatrix
    (Equiv.prodCongr eA.symm eB.symm) (Equiv.prodCongr eA.symm eB.symm)
  constructor
  · rintro ⟨S, hneg⟩
    let S' : SeparableOperation (Fin (dA ^ N)) (Fin (dB ^ N)) (Fin 2) (Fin 2) :=
      S.reindex eA.symm eB.symm (Equiv.refl _) (Equiv.refl _)
    have hS'map : S'.map ρN = S.map (bipartiteCopies N ρ) := by
      simpa [S', ρN] using
        SeparableOperation.map_reindex_submatrix S eA.symm eB.symm (Equiv.refl _) (Equiv.refl _)
          (bipartiteCopies N ρ)
    refine ⟨partialTransposeRight (bipartiteChoiFin S'.map), ?_, ?_⟩
    · exact (isSeparable_partialTransposeRight_iff _).mpr
        ((isSeparableMap_iff_isSeparable_bipartiteChoiFin S'.map).mp ⟨S', rfl⟩)
    · change (klcWitness ρN * partialTransposeRight (bipartiteChoiFin S'.map)).trace.re < 0
      rw [← trace_partialTransposeRight_omegaProj_mul_map_eq, hS'map]
      exact hneg
  · rintro ⟨E, hEsep, hneg⟩
    have hE'sep : Matrix.IsSeparable (partialTransposeRight E) :=
      (isSeparable_partialTransposeRight_iff E).mpr hEsep
    let Φ := (bipartiteChoiFinLinearEquiv (dA ^ N) (dB ^ N) 2 2).symm (partialTransposeRight E)
    have hΦchoi : bipartiteChoiFin Φ = partialTransposeRight E :=
      (bipartiteChoiFinLinearEquiv (dA ^ N) (dB ^ N) 2 2).apply_symm_apply _
    obtain ⟨S', hS'⟩ := (isSeparableMap_iff_isSeparable_bipartiteChoiFin Φ).mpr (by rwa [hΦchoi])
    let S : SeparableOperation (Fin N → Fin dA) (Fin N → Fin dB) (Fin 2) (Fin 2) :=
      S'.reindex eA eB (Equiv.refl _) (Equiv.refl _)
    refine ⟨S, ?_⟩
    have hSmap : S.map (bipartiteCopies N ρ) = S'.map ρN := by
      have hsub : bipartiteCopies N ρ =
          ρN.submatrix (Equiv.prodCongr eA eB) (Equiv.prodCongr eA eB) := by
        ext ⟨xA, xB⟩ ⟨yA, yB⟩
        simp [ρN]
      rw [hsub]
      simpa [S] using
        SeparableOperation.map_reindex_submatrix S' eA eB (Equiv.refl _) (Equiv.refl _) ρN
    rw [hSmap, hS', trace_partialTransposeRight_omegaProj_mul_map_eq, hΦchoi,
      partialTransposeRight_partialTransposeRight]
    exact hneg

/-- Contrapositive of KLC Theorem 1: for `0 < N` and Hermitian `ρ`, `IsNUndistillable N ρ`
if and only if `klcWitnessCopies N ρ` has nonnegative expectation on every Schmidt-rank-`≤ 1`
vector. -/
theorem isNUndistillable_iff_forall_hasSchmidtRankLE_one_klcWitnessCopies_nonneg {dA dB : ℕ}
    {N : ℕ} (hN : 0 < N)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.IsHermitian) :
    IsNUndistillable N ρ ↔
      ∀ ψ : Fin (2 * dA ^ N) × Fin (2 * dB ^ N) → ℂ,
        Matrix.HasSchmidtRankLE 1 ψ →
          0 ≤ (klcWitnessCopies N ρ * Matrix.vecMulVec ψ (star ψ)).trace.re := by
  rw [isNUndistillable_iff_not_isNDistillable,
    isNDistillable_iff_exists_hasSchmidtRankLE_one_klcWitnessCopies_neg hN hρ]
  simp [not_exists, not_and, not_lt]

end WitnessPropertiesAndTheorem1

end QuantumInfo
