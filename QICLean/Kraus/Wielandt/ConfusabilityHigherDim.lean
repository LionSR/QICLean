/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Algebra.Matrix.RankOneFactorization
import QICLean.Kraus.Wielandt.ConfusabilityLowDim
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Higher-dimensional confusability-span obstructions and zero-error vanishing

This file extends `QICLean/Kraus/Wielandt/ConfusabilitySpan.lean` and
`QICLean/Kraus/Wielandt/ConfusabilityLowDim.lean` to arbitrary dimension \(D \ge 4\):

1. **Unitary-diagonalizable and commuting orthogonal complements (all \(D\), codimension up to
   \(D - 1\)):** if \(K\) is trace-preserving and \(S(K)^\perp\) is unitarily diagonalizable or
   commutative, then \(C_0(E_K) = 0\) (and likewise for blocked powers \(K^{[n]}\)).
2. **Rank-one and rank-two exclusion in \(S(K)^\perp\):** no nonzero rank-one matrix lies in
   \(S(K)^\perp\) without a one-shot zero-error bit, and no nonzero matrix of rank at most two lies
   in \(S(K)^\perp\) when \(E_K\) is positivity-improving; on \(M_4(\mathbb{C})\) this rules out
   positivity improvement whenever \(S(K)^\perp\) contains two anticommuting involutions.
3. **Bipartition entanglement and codimension-two two-shot vanishing (all \(D\)):** every
   \((m + n)\)-shot witness across a zero-error-free bipartition \((m, n)\) has Schmidt rank at
   least two, ruling out \(2\)-shot zero-error bits for every positivity-improving channel with
   \(\dim_{\mathbb{C}} S(K) \ge D^2 - 2\).

**Scope restriction (general dimension \(D \ge 4\)):** regularized vanishing is proved when
\(S(K)^\perp\) is commutative, and \(2\)-shot vanishing when \(\dim_{\mathbb{C}} S(K) \ge D^2 - 2\)
for positivity-improving channels. Full \(k\)-shot (\(k \ge 3\)) vanishing in the non-commuting
\(D \ge 4\) regime with \(\dim_{\mathbb{C}} S(K^{[n]}) \le D^2 - 2\) remains open; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## References

* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*, arXiv:0906.2527.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's inequality*,
  arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

private lemma rank_ne_zero_of_ne_zero {m n : Type*} [Fintype n] {M : Matrix m n ℂ} (hM : M ≠ 0) :
    M.rank ≠ 0 := by
  classical
  intro h0; apply hM; ext i j
  have hv : M *ᵥ Pi.single j 1 = 0 :=
    (show M.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℂ (m → ℂ)) from
      (Submodule.finrank_eq_zero.mp h0) ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa using congrFun hv i

private lemma dotProduct_star_self_eq_sum_norm_sq {n : Type*} [Fintype n] (v : n → ℂ) :
    dotProduct (star v) v = ((∑ a : n, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma dotProduct_star_self_eq_zero_iff {n : Type*} [Fintype n] (v : n → ℂ) :
    dotProduct (star v) v = 0 ↔ v = 0 := by
  rw [dotProduct_star_self_eq_sum_norm_sq, Complex.ofReal_eq_zero]
  exact ⟨fun h ↦ funext fun a ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h a (Finset.mem_univ a))),
    fun h ↦ by simp [h]⟩

private lemma linearIndependent_star {ι n : Type*} {v : ι → n → ℂ}
    (hv : LinearIndependent ℂ v) : LinearIndependent ℂ (fun k ↦ star (v k)) :=
  linearIndependent_iff'.mpr fun s g hg i hi ↦ star_eq_zero.mp
    ((linearIndependent_iff'.mp hv) s (fun j ↦ star (g j))
      (by simpa [star_sum, star_smul] using congrArg star hg) i hi)

/-! ### Simultaneous unitary diagonalization and commuting orthogonal complements -/

private lemma isDiag_conj_of_diagonal_refine {U₀ U : Mat}
    (hU₀u' : U₀ * U₀ᴴ = 1) (hUu : Uᴴ * U = 1) {a b : Fin D → ℝ} {t : ℝ}
    (ht : ∀ i j : Fin D, a i + t * b i = a j + t * b j → a i = a j ∧ b i = b j)
    (hdiag : (Uᴴ * (U₀ * diagonal (fun i ↦ ((a i + t * b i : ℝ) : ℂ)) * U₀ᴴ) * U).IsDiag) :
    (Uᴴ * (U₀ * diagonal (fun i ↦ (a i : ℂ)) * U₀ᴴ) * U).IsDiag ∧
      (Uᴴ * (U₀ * diagonal (fun i ↦ (b i : ℂ)) * U₀ᴴ) * U).IsDiag := by
  let W : Mat := U₀ᴴ * U
  have hWhW : Wᴴ * W = 1 := by
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U₀ U₀ᴴ, hU₀u', Matrix.one_mul, hUu]
  have hW : ∀ d : Fin D → ℂ, Uᴴ * (U₀ * diagonal d * U₀ᴴ) * U = Wᴴ * diagonal d * W :=
    fun _ ↦ by simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  let d₀ : Fin D → ℂ := fun i ↦ ((a i + t * b i : ℝ) : ℂ)
  have hdiagW : (Wᴴ * diagonal d₀ * W).IsDiag := by simpa only [hW] using hdiag
  let lam := Matrix.diag (Wᴴ * diagonal d₀ * W)
  have hcomm : diagonal d₀ * W = W * diagonal lam := by
    rw [hdiagW.diagonal_diag]; simp only [← Matrix.mul_assoc, mul_eq_one_comm.mp hWhW, one_mul]
  choose idx hidx using fun k : Fin D ↦ (by
    by_contra hall; push Not at hall
    have h1 : (Wᴴ * W) k k = 1 := by rw [hWhW, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ ↦ by simp [hall i]).symm.trans h1) :
    ∃ i₀ : Fin D, W i₀ k ≠ 0)
  have hentry : ∀ i k : Fin D, W i k ≠ 0 → a i = a (idx k) ∧ b i = b (idx k) := fun i k hne ↦ by
    have hEq : ∀ j, W j k ≠ 0 → d₀ j = lam k := fun j hj ↦ mul_right_cancel₀ hj
      ((show d₀ j * W j k = W j k * lam k by
        simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using
          congrFun (congrFun hcomm j) k).trans (mul_comm _ _))
    exact ht i (idx k) (Complex.ofReal_injective ((hEq i hne).trans (hEq (idx k) (hidx k)).symm))
  have hdiag_of : ∀ f : Fin D → ℝ, (∀ i k, W i k ≠ 0 → f i = f (idx k)) →
      (Wᴴ * diagonal (fun i ↦ (f i : ℂ)) * W).IsDiag := fun f hf ↦ by
    have hmul : diagonal (fun i ↦ (f i : ℂ)) * W = W * diagonal (fun k ↦ (f (idx k) : ℂ)) := by
      ext i k; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h0 : W i k = 0 <;> [simp [h0]; rw [hf i k h0, mul_comm]]
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, hWhW, Matrix.one_mul]
    exact Matrix.isDiag_diagonal _
  rw [hW, hW]
  exact ⟨hdiag_of a fun _ _ h ↦ (hentry _ _ h).1, hdiag_of b fun _ _ h ↦ (hentry _ _ h).2⟩

private lemma exists_hermitian_refine_of_pairwise_commute :
    ∀ L : List Mat, (∀ H ∈ L, H.IsHermitian) → (∀ A ∈ L, ∀ B ∈ L, A * B = B * A) →
      ∃ M : Mat, M.IsHermitian ∧
        (∀ C : Mat, (∀ H ∈ L, H * C = C * H) → M * C = C * M) ∧
        (∀ U : Matrix.unitaryGroup (Fin D) ℂ,
          ((U : Mat)ᴴ * M * (U : Mat)).IsDiag → ∀ H ∈ L, ((U : Mat)ᴴ * H * (U : Mat)).IsDiag)
  | [], _, _ => ⟨0, Matrix.isHermitian_zero, fun _ _ ↦ by simp, fun _ _ _ h ↦ by cases h⟩
  | A :: L, hH, hcomm => by
      have hHA : A.IsHermitian := hH A (List.mem_cons_self ..)
      obtain ⟨M, hHM, hMcomm, hMdiag⟩ := exists_hermitian_refine_of_pairwise_commute L
        (fun H h ↦ hH H (List.mem_cons_of_mem A h))
        (fun X hX Y hY ↦ hcomm X (List.mem_cons_of_mem A hX) Y (List.mem_cons_of_mem A hY))
      obtain ⟨U₀, a, b, _, hU₀u', hAeq, hMeq⟩ := Matrix.exists_unitary_diagonal_of_commute hHA hHM
        (hMcomm A fun H h ↦ hcomm H (List.mem_cons_of_mem A h) A (List.mem_cons_self ..)).symm
      obtain ⟨t, -, ht_not⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℝ))
        (Finset.univ.image fun p : Fin D × Fin D ↦ -(a p.1 - a p.2) / (b p.1 - b p.2))
      have ht : ∀ i j, a i + t * b i = a j + t * b j → a i = a j ∧ b i = b j := fun i j h ↦ by
        by_cases hbij : b i = b j
        · rw [hbij] at h; exact ⟨by linarith, hbij⟩
        · exfalso; apply ht_not; refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
          have hsub : b i - b j ≠ 0 := sub_ne_zero.mpr hbij; field_simp [hsub]; linarith
      let M' : Mat := A + (t : ℂ) • M
      have hHM' : M'.IsHermitian := by
        simpa [M', IsHermitian, Complex.conj_ofReal] using
          congrArg₂ (· + ·) hHA (congrArg ((t : ℂ) • ·) hHM)
      have hM'eq : M' = U₀ * diagonal (fun i ↦ ((a i + t * b i : ℝ) : ℂ)) * U₀ᴴ := by
        rw [(show diagonal (fun i ↦ ((a i + t * b i : ℝ) : ℂ)) = diagonal (fun i ↦ (a i : ℂ)) +
          (t : ℂ) • diagonal (fun i ↦ (b i : ℂ)) by ext i j; by_cases h : i = j <;> simp [h]),
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hAeq, ← hMeq]
      refine ⟨M', hHM', fun C hC ↦ by simp only [M', Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, hC A (List.mem_cons_self ..),
        hMcomm C fun H h ↦ hC H (List.mem_cons_of_mem A h)], fun U hdiagU H h ↦ ?_⟩
      have hpair := isDiag_conj_of_diagonal_refine hU₀u' (Matrix.mem_unitaryGroup_iff'.mp U.2)
        ht (hM'eq ▸ hdiagU)
      exact (List.mem_cons.mp h).elim (fun h ↦ h ▸ hAeq ▸ hpair.1)
        (fun hHL ↦ hMdiag U (hMeq ▸ hpair.2) H hHL)

/-- **Unitary-diagonalizable orthogonal-complement vanishing (all dimensions).**
If a trace-preserving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) admits a unitary \(U\)
such that \(U^\dagger Z U\) is diagonal for every \(Z \in S(K)^\perp\), then \(E_K\) has zero
regularized zero-error classical capacity: \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_unitary_diag_orth_confusabilitySpan
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hTP : IsTP K) (U : Matrix.unitaryGroup (Fin D) ℂ)
    (hdiag : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      ((U : Mat)ᴴ * Z * (U : Mat)).IsDiag) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  let Um : Mat := U; have hUhU : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  let KU : ι → Mat := fun i ↦ K i * Um
  have hTPU : IsTP KU := by
    rw [IsTP, show ∑ i, (KU i)ᴴ * KU i = Umᴴ * (∑ i, (K i)ᴴ * K i) * Um by
      simp only [KU, conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc],
      hTP, Matrix.mul_one, hUhU]
  have hconj : ∀ X ∈ confusabilitySpan K, Umᴴ * X * Um ∈ confusabilitySpan KU := fun X hX ↦ by
    induction hX using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨⟨i, j⟩, rfl⟩ := hx
        exact (show Umᴴ * confusabilityKraus K (i, j) * Um = confusabilityKraus KU (i, j) by
          simp [confusabilityKraus, KU, Matrix.mul_assoc]) ▸ Submodule.subset_span ⟨(i, j), rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  have hoffU : ∀ a b : Fin D, a ≠ b → Matrix.single a b (1 : ℂ) ∈ confusabilitySpan KU := by
    intro a b hab
    have hmemW : Um * Matrix.single a b (1 : ℂ) * Umᴴ ∈ confusabilitySpan K := by
      rw [← LinearMap.BilinForm.orthogonal_orthogonal (B := Matrix.traceBilinForm (Fin D))
        Matrix.traceBilinForm_nondegenerate
        (fun _ _ h ↦ by rw [Matrix.traceBilinForm_apply, Matrix.trace_mul_comm]; exact h)
        (confusabilitySpan K), LinearMap.BilinForm.mem_orthogonal_iff]
      intro Z hZ
      rw [Matrix.traceBilinForm_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ Z,
        ← Matrix.mul_assoc (Umᴴ * Z), Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
      exact hdiag Z hZ hab.symm
    exact (show Umᴴ * (Um * Matrix.single a b (1 : ℂ) * Umᴴ) * Um = Matrix.single a b (1 : ℂ) by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ Um, hUhU, Matrix.one_mul,
        Matrix.mul_one]) ▸ hconj _ hmemW
  rintro ⟨k, _, hbit⟩
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ := (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow KU k).mp
    (hasKShotZeroErrorBit_rightMul_unitary K U k hbit)
  obtain ⟨N, hNS, hne⟩ := exists_tensorPow_dotProduct_ne_zero_of_one_mem_of_offDiag_mem
    (one_mem_confusabilitySpan_of_isTP KU hTPU) hoffU hφ hψ
  exact hne (horth N hNS)

/-- If the trace-orthogonal complement of the length-\(n\) blocked confusability span
\(S(K^{[n]})^\perp\) is unitarily diagonalizable, then \(C_0(E_K^n) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_unitary_diag_orth_confusabilitySpan
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hTP : IsTP K) {n : ℕ}
    (U : Matrix.unitaryGroup (Fin D) ℂ)
    (hdiag : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan (block K n)),
      ((U : Mat)ᴴ * Z * (U : Mat)).IsDiag) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n]
  exact not_hasRegularizedZeroErrorCapacity_of_unitary_diag_orth_confusabilitySpan
    (block K n) (hTP.block n) U hdiag

/-- **Commuting orthogonal-complement vanishing (all dimensions, codimension up to \(D - 1\)).**
If \(K\) is a trace-preserving finite Kraus family on \(M_D(\mathbb{C})\) whose trace-orthogonal
complement \(S(K)^\perp\) is commutative, then \(S(K)^\perp\) is simultaneously unitarily
diagonalizable and \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_commuting_orth_confusabilitySpan
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hTP : IsTP K)
    (hcomm : ∀ X ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      ∀ Y ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K), X * Y = Y * X) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  let V := (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)
  have hstarV : ∀ {Z : Mat}, Z ∈ V → Zᴴ ∈ V := fun {Z} hZ ↦ by
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hZ ⊢; intro X hX
    have hXh := hZ Xᴴ (conjTranspose_mem_confusabilitySpan K hX)
    rw [Matrix.traceBilinForm_apply] at hXh ⊢
    rw [show (X * Zᴴ).trace = star ((Xᴴ * Z).trace) by
      rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.trace_mul_comm], hXh, star_zero]
  let m := Module.finrank ℂ V; let b : Module.Basis (Fin m) ℂ V := Module.finBasis ℂ V
  let H₁ : Fin m → Mat := fun j ↦ (b j : Mat) + (b j : Mat)ᴴ
  let H₂ : Fin m → Mat := fun j ↦ Complex.I • ((b j : Mat) - (b j : Mat)ᴴ)
  let L : List Mat := List.ofFn H₁ ++ List.ofFn H₂
  have hLH : ∀ H ∈ L, H ∈ V ∧ H.IsHermitian := fun H hH ↦ by
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h1
      exact ⟨Submodule.add_mem _ (b j).2 (hstarV (b j).2), by simp [H₁, IsHermitian, add_comm]⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h2
      exact ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ (b j).2 (hstarV (b j).2)),
        by simp [H₂, IsHermitian, Complex.conj_I, neg_smul, ← smul_neg]⟩
  obtain ⟨M, hHM, _, hMdiag⟩ := exists_hermitian_refine_of_pairwise_commute L
    (fun H h ↦ (hLH H h).2) (fun X hX Y hY ↦ hcomm X (hLH X hX).1 Y (hLH Y hY).1)
  let U : Matrix.unitaryGroup (Fin D) ℂ := hHM.eigenvectorUnitary
  have hdiagM : ((U : Mat)ᴴ * M * (U : Mat)).IsDiag := by
    have hUhU : (U : Mat)ᴴ * (U : Mat) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hspec : M = (U : Mat) * diagonal (RCLike.ofReal ∘ hHM.eigenvalues) * (U : Mat)ᴴ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hHM.spectral_theorem
    exact (show (U : Mat)ᴴ * M * (U : Mat) = diagonal (RCLike.ofReal ∘ hHM.eigenvalues) by
      simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Mat)ᴴ (U : Mat), hUhU,
        Matrix.one_mul, Matrix.mul_one] using
        congrArg (fun X ↦ (U : Mat)ᴴ * X * (U : Mat)) hspec) ▸ Matrix.isDiag_diagonal _
  have hdiag_b : ∀ j : Fin m, ((U : Mat)ᴴ * (b j : Mat) * (U : Mat)).IsDiag := fun j ↦ by
    have hd1 := hMdiag U hdiagM (H₁ j) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
    have hd2 := hMdiag U hdiagM (H₂ j) (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
    have hrec : (b j : Mat) = (2 : ℂ)⁻¹ • H₁ j - (Complex.I / 2) • H₂ j := by
      ext; simp only [H₁, H₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf; simp [Complex.I_sq]; ring
    have heq : (U : Mat)ᴴ * (b j : Mat) * (U : Mat) = (2 : ℂ)⁻¹ • ((U : Mat)ᴴ * H₁ j * (U : Mat)) -
        (Complex.I / 2) • ((U : Mat)ᴴ * H₂ j * (U : Mat)) := by
      simp only [hrec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    intro r s hrs; rw [heq]; simp [hd1 hrs, hd2 hrs]
  refine not_hasRegularizedZeroErrorCapacity_of_unitary_diag_orth_confusabilitySpan K hTP U ?_
  intro Z hZ r s hrs
  rw [(show Z = ∑ j : Fin m, b.repr ⟨Z, hZ⟩ j • (b j : Mat) by
    simpa only [Submodule.coe_sum, SetLike.val_smul] using
      congrArg Subtype.val (b.sum_repr ⟨Z, hZ⟩).symm), Finset.mul_sum, Finset.sum_mul,
    Matrix.sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, hdiag_b j hrs, smul_zero]

/-- If the trace-orthogonal complement of the length-\(n\) blocked confusability span
\(S(K^{[n]})^\perp\) is commutative, then \(C_0(E_K^n) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_commuting_orth_confusabilitySpan
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hTP : IsTP K) {n : ℕ}
    (hcomm : ∀ X ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan (block K n)),
      ∀ Y ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan (block K n)),
      X * Y = Y * X) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n]
  exact not_hasRegularizedZeroErrorCapacity_of_commuting_orth_confusabilitySpan
    (block K n) (hTP.block n) hcomm

/-! ### Rank-one and rank-two exclusion in \(S(K)^\perp\) -/

private lemma trace_mul_vecMulVec (X : Mat) (u v : Fin D → ℂ) :
    (X * vecMulVec u v).trace = dotProduct v (X *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Rank-one exclusion in \(S(K)^\perp\).** If a finite Kraus map \(E_K\) transmits no one-shot
zero-error bit, then no nonzero rank-one matrix `vecMulVec u v` belongs to the trace-orthogonal
complement of the confusability span \(S(K)\). -/
theorem not_mem_orthogonal_confusabilitySpan_of_rank_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hno : ¬ HasOneShotZeroErrorBit (mapLM K))
    {u v : Fin D → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    vecMulVec u v ∉ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  intro hmem; apply hno
  rw [hasOneShotZeroErrorBit_iff_hasKShotZeroErrorBit_one,
    hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
  refine ⟨fun x ↦ star (v (x 0)), fun x ↦ u (x 0),
    fun h0 ↦ hv <| funext fun a ↦ by simpa using congrArg star (congrFun h0 fun _ ↦ a),
    fun h0 ↦ hu <| funext fun a ↦ congrFun h0 fun _ ↦ a, fun N hN ↦ ?_⟩
  have horth0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hmem (N 0) (hN 0)
  rw [Matrix.traceBilinForm_apply, trace_mul_vecMulVec] at horth0
  let e : (Fin 1 → Fin D) ≃ Fin D := Equiv.funUnique (Fin 1) (Fin D)
  refine (show dotProduct (star fun x : Fin 1 → Fin D ↦ star (v (x 0)))
      (tensorPowMatrix N *ᵥ fun x ↦ u (x 0)) = dotProduct v (N 0 *ᵥ u) by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, tensorPowMatrix_apply,
      Fin.prod_univ_one, star_star]
    rw [← e.sum_comp]; exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; rw [← e.sum_comp]; rfl
    ).trans horth0

private lemma exists_collinear_pair_mem_of_finrank_ge [NeZero D]
    (W : Submodule ℂ ((Fin D → ℂ) × (Fin D → ℂ))) (hW : D ≤ Module.finrank ℂ W) :
    ∃ (u : Fin D → ℂ) (c d : ℂ), u ≠ 0 ∧ (c ≠ 0 ∨ d ≠ 0) ∧ (c • u, d • u) ∈ W := by
  let π₁ := (LinearMap.fst ℂ (Fin D → ℂ) (Fin D → ℂ)).comp W.subtype
  let π₂ := (LinearMap.snd ℂ (Fin D → ℂ) (Fin D → ℂ)).comp W.subtype
  by_cases hker : LinearMap.ker π₁ = ⊥
  · have hinj := LinearMap.ker_eq_bot.mp hker
    have hfeq : Module.finrank ℂ W = Module.finrank ℂ (Fin D → ℂ) :=
      le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) (by simpa using hW)
    let e := LinearEquiv.ofBijective π₁
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfeq).mp hinj⟩
    have : Nontrivial (Fin D → ℂ) := ⟨⟨Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne D)⟩ 1, 0,
      fun h0 ↦ by simpa using congrFun h0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne D)⟩⟩⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (π₂.comp e.symm.toLinearMap)
    obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
    exact ⟨u, 1, μ, hu.2, Or.inl one_ne_zero, (Prod.ext (by rw [one_smul]; exact
      (e.apply_symm_apply u).symm) hu.apply_eq_smul.symm : ((1 : ℂ) • u, μ • u) = (e.symm u).1) ▸
      (e.symm u).2⟩
  · obtain ⟨⟨⟨x, y⟩, hxy⟩, (hx : x = 0), hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    exact ⟨y, 0, 1, fun hy0 ↦ hne (Subtype.ext (Prod.ext hx hy0)), Or.inr one_ne_zero,
      by simpa [hx] using hxy⟩

private lemma exists_rank_two_decomp {M : Mat} (hrank : M.rank = 2) :
    ∃ v w : Fin 2 → Fin D → ℂ, LinearIndependent ℂ v ∧ LinearIndependent ℂ w ∧
      M = vecMulVec (v 0) (star (w 0)) + vecMulVec (v 1) (star (w 1)) := by
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range M.mulVecLin) hrank
  let v : Fin 2 → Fin D → ℂ := fun k ↦ (b k : Fin D → ℂ)
  have hcm : ∀ j, M.col j ∈ LinearMap.range M.mulVecLin := fun j ↦ ⟨Pi.single j 1, by ext; simp⟩
  let c : Fin 2 → Fin D → ℂ := fun k j ↦ b.repr ⟨M.col j, hcm j⟩ k
  have hM : M = vecMulVec (v 0) (c 0) + vecMulVec (v 1) (c 1) := by
    ext i j; have hsr := congrArg Subtype.val (b.sum_repr ⟨M.col j, hcm j⟩)
    rw [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul] at hsr
    simpa [v, c, vecMulVec_apply, mul_comm] using congrFun hsr.symm i
  have hc_li : LinearIndependent ℂ c := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have h01 : g 0 • c 0 + g 1 • c 1 = 0 := by simpa [Fin.sum_univ_two] using hg
    have hle1 : ∀ u₀ y₀ : Fin D → ℂ, M = vecMulVec u₀ y₀ → False := fun u₀ y₀ heq ↦ by
      have h1 := heq ▸ Matrix.rank_vecMulVec_le u₀ y₀; omega
    have hg0 : g 0 = 0 := by
      by_contra hne
      have hc0 : c 0 = (-(g 1 / g 0)) • c 1 := funext fun j ↦ by
        have hj := congrFun h01 j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        have := eq_neg_of_add_eq_zero_left hj; field_simp [hne]; linear_combination this
      exact hle1 ((-(g 1 / g 0)) • v 0 + v 1) (c 1)
        (by rw [hM, hc0]; ext; simp [vecMulVec_apply]; ring)
    have hg1 : g 1 = 0 := by
      by_contra hne; exact hle1 (v 0) (c 0)
        (by rw [hM, (show c 1 = 0 by simpa [hg0, hne] using h01)]; ext; simp [vecMulVec_apply])
    intro k; fin_cases k <;> assumption
  exact ⟨v, fun k ↦ star (c k), b.linearIndependent.map' (LinearMap.range M.mulVecLin).subtype
    (Submodule.ker_subtype _), linearIndependent_star hc_li, by simpa using hM⟩

private def pairBilin (D : ℕ) : LinearMap.BilinForm ℂ ((Fin D → ℂ) × (Fin D → ℂ)) :=
  LinearMap.mk₂ ℂ (fun x y ↦ dotProduct x.1 y.1 + dotProduct x.2 y.2)
    (fun _ _ _ ↦ by simp [add_dotProduct]; ring) (fun _ _ _ ↦ by simp [smul_dotProduct, mul_add])
    (fun _ _ _ ↦ by simp [dotProduct_add]; ring) (fun _ _ _ ↦ by simp [dotProduct_smul, mul_add])

private lemma pairBilin_apply (x y : (Fin D → ℂ) × (Fin D → ℂ)) :
    pairBilin D x y = dotProduct x.1 y.1 + dotProduct x.2 y.2 := rfl

private lemma pairBilin_nondegenerate : (pairBilin D).Nondegenerate := by
  have hleft : ∀ x : (Fin D → ℂ) × (Fin D → ℂ),
      (∀ y : (Fin D → ℂ) × (Fin D → ℂ), dotProduct x.1 y.1 + dotProduct x.2 y.2 = 0) → x = 0 := by
    intro x hx; have h0 := hx (star x.1, star x.2)
    rw [dotProduct_comm x.1, dotProduct_comm x.2, dotProduct_star_self_eq_sum_norm_sq,
      dotProduct_star_self_eq_sum_norm_sq, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at h0
    have hnn : ∀ z : Fin D → ℂ, 0 ≤ ∑ a : Fin D, ‖z a‖ ^ 2 := fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hz : ∀ z : Fin D → ℂ, ∑ a : Fin D, ‖z a‖ ^ 2 = 0 → z = 0 := fun z h ↦
      (dotProduct_star_self_eq_zero_iff z).mp (by rw [dotProduct_star_self_eq_sum_norm_sq, h]; rfl)
    exact Prod.ext (hz _ (by linarith [hnn x.1, hnn x.2])) (hz _ (by linarith [hnn x.1, hnn x.2]))
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by simpa [pairBilin_apply, dotProduct_comm] using hy x⟩

private lemma pair_collinear_not_spread {ι : Type*} (K : ι → Mat)
    (hspread : ∀ x : Fin D → ℂ, x ≠ 0 → vectorSpreadSpan K x 1 = ⊤)
    {v : Fin 2 → Fin D → ℂ} (hv_li : LinearIndependent ℂ v)
    {u : Fin D → ℂ} (hu : u ≠ 0) {c d : ℂ} (hcd : c ≠ 0 ∨ d ≠ 0)
    (h0 : ∀ i : ι, dotProduct (K i *ᵥ v 0) (c • u) + dotProduct (K i *ᵥ v 1) (d • u) = 0) :
    False := by
  have hyne : c • v 0 + d • v 1 ≠ 0 := fun hy0 ↦
    have hli := (Fintype.linearIndependent_iff.mp hv_li) ![c, d]
      (by simpa [Fin.sum_univ_two] using hy0)
    hcd.elim (fun hc ↦ hc (hli 0)) (fun hd ↦ hd (hli 1))
  have horth : ∀ i : ι, dotProduct (star (star u)) (K i *ᵥ (c • v 0 + d • v 1)) = 0 := fun i ↦ by
    rw [star_star, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_comm u, dotProduct_comm u]
    simpa [dotProduct_smul] using h0 i
  have hzero : ∀ x ∈ vectorSpreadSpan K (c • v 0 + d • v 1) 1,
      dotProduct (star (star u)) x = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨f, rfl⟩ := h; simpa [evalWord, List.ofFn_succ] using horth (f 0)
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [dotProduct_smul, h1, smul_zero]
  exact star_ne_zero.mpr hu ((dotProduct_star_self_eq_zero_iff (star u)).mp
    (hzero _ (hspread _ hyne ▸ Submodule.mem_top)))

/-- **Rank-two exclusion in \(S(K)^\perp\) (all dimensions).**
If a finite Kraus map \(E_K\) on \(M_D(\mathbb{C})\) is positivity-improving, then no nonzero
matrix \(M\) of rank at most two belongs to the trace-orthogonal complement \(S(K)^\perp\). -/
theorem not_mem_orthogonal_confusabilitySpan_of_rank_le_two {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    {M : Mat} (hMne : M ≠ 0) (hrank : M.rank ≤ 2) :
    M ∉ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  intro hMmem
  have : NeZero D := ⟨fun hD0 ↦ by subst hD0; exact hMne (Subsingleton.elim _ _)⟩
  have hrank_ne0 := rank_ne_zero_of_ne_zero hMne
  rcases (show M.rank = 1 ∨ M.rank = 2 by omega) with h1 | h2
  · obtain ⟨u, v, hu, hv, rfl⟩ := M.exists_eq_vecMulVec_of_rank_eq_one h1
    exact not_mem_orthogonal_confusabilitySpan_of_rank_one K
      (not_hasOneShotZeroErrorBit_of_posDef_outputs _
        ((isPositivityImproving_iff_densityMatrices _).mp hPI)) hu hv hMmem
  · obtain ⟨v, w, hv_li, hw_li, hMeq⟩ := exists_rank_two_decomp h2
    have hspread : ∀ x : Fin D → ℂ, x ≠ 0 → vectorSpreadSpan K x 1 = ⊤ :=
      (isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan K 1).mp (by simpa only [pow_one])
    have hpair0 : ∀ i j : ι, dotProduct (star (K i *ᵥ w 0)) (K j *ᵥ v 0) +
        dotProduct (star (K i *ᵥ w 1)) (K j *ᵥ v 1) = 0 := fun i j ↦ by
      have h0 := (LinearMap.BilinForm.mem_orthogonal_iff).mp hMmem
        (confusabilityKraus K (i, j)) (Submodule.subset_span ⟨(i, j), rfl⟩)
      rw [Matrix.traceBilinForm_apply, hMeq, confusabilityKraus, Matrix.mul_add, Matrix.trace_add,
        trace_mul_vecMulVec, trace_mul_vecMulVec] at h0
      have ht : ∀ a b : Fin D → ℂ, dotProduct (star a) (((K i)ᴴ * K j) *ᵥ b) =
          dotProduct (star (K i *ᵥ a)) (K j *ᵥ b) := fun _ _ ↦ by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      simpa only [ht] using h0
    let S₁ := Submodule.span ℂ (Set.range fun j : ι ↦ (K j *ᵥ v 0, K j *ᵥ v 1))
    let S₂ := Submodule.span ℂ (Set.range fun i : ι ↦ (star (K i *ᵥ w 0), star (K i *ᵥ w 1)))
    have hS₁_le : S₁ ≤ (pairBilin D).orthogonal S₂ := Submodule.span_le.mpr <| by
      rintro _ ⟨j, rfl⟩; rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]; intro x hx
      induction hx using Submodule.span_induction with
      | mem _ h => obtain ⟨i, rfl⟩ := h; exact hpair0 i j
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
      | smul _ _ _ h1 => rw [LinearMap.map_smul, LinearMap.smul_apply, h1, smul_zero]
    have h1 := LinearMap.BilinForm.finrank_orthogonal (pairBilin_nondegenerate (D := D)) S₁
    have h2 := LinearMap.BilinForm.finrank_orthogonal (pairBilin_nondegenerate (D := D)) S₂
    have hle1 := Submodule.finrank_le S₁; have hle2 := Submodule.finrank_le S₂
    have hle_orth := Submodule.finrank_mono hS₁_le
    rw [show Module.finrank ℂ ((Fin D → ℂ) × (Fin D → ℂ)) = 2 * D by
      rw [Module.finrank_prod]; simp [two_mul]] at h1 h2 hle1 hle2
    rcases (show D ≤ Module.finrank ℂ ((pairBilin D).orthogonal S₁) ∨
        D ≤ Module.finrank ℂ ((pairBilin D).orthogonal S₂) by omega) with hD1 | hD2
    · obtain ⟨u, c, d, hu, hcd, hmem⟩ := exists_collinear_pair_mem_of_finrank_ge _ hD1
      exact pair_collinear_not_spread K hspread hv_li hu hcd fun j ↦ by
        have h0 := hmem _ (Submodule.subset_span ⟨j, rfl⟩); rwa [pairBilin_apply] at h0
    · obtain ⟨u, c, d, hu, hcd, hmem⟩ := exists_collinear_pair_mem_of_finrank_ge _ hD2
      refine pair_collinear_not_spread K hspread hw_li (star_ne_zero.mpr hu)
        (hcd.imp star_ne_zero.mpr star_ne_zero.mpr) fun i ↦ ?_
      have h0 := hmem _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [pairBilin_apply] at h0; dsimp only at h0; have h0' := congrArg star h0
      rwa [star_add, star_zero, dotProduct_smul, dotProduct_smul, star_smul, star_smul,
        ← star_dotProduct, ← star_dotProduct, dotProduct_comm (star u), dotProduct_comm (star u),
        ← dotProduct_smul, ← dotProduct_smul] at h0'

/-- **Four-dimensional anticommuting codimension-two obstruction (all Kraus ranks).**
On \(M_4(\mathbb{C})\), if \(S(K)^\perp\) contains two anticommuting involutions \(Z_1, Z_2\)
(\(Z_1^2 = Z_2^2 = I_4\), \(Z_1 Z_2 + Z_2 Z_1 = 0\), such as
\(Z_1 = \operatorname{diag}(1, 1, -1, -1)\) and \(Z_2 = \sigma_x \otimes I_2\)), then \(E_K\) is
not positivity-improving. -/
theorem not_isPositivityImproving_of_anticommuting_involutions_orth_fin_four
    {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 4) (Fin 4) ℂ)
    {Z₁ Z₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ₁ : Z₁ ∈ (Matrix.traceBilinForm (Fin 4)).orthogonal (confusabilitySpan K))
    (hZ₂ : Z₂ ∈ (Matrix.traceBilinForm (Fin 4)).orthogonal (confusabilitySpan K))
    (hsq₁ : Z₁ * Z₁ = 1) (hsq₂ : Z₂ * Z₂ = 1) (hanti : Z₁ * Z₂ + Z₂ * Z₁ = 0) :
    ¬ IsPositivityImproving (mapLM K) := by
  intro hPI; let M : Matrix (Fin 4) (Fin 4) ℂ := Z₁ + Complex.I • Z₂
  have hMsq : M * M = 0 := by
    rw [show M * M = Z₁ * Z₁ + Complex.I • (Z₁ * Z₂ + Z₂ * Z₁) +
        (Complex.I * Complex.I) • (Z₂ * Z₂) by
      simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul]; abel, hsq₁, hsq₂, hanti, smul_zero, add_zero, Complex.I_mul_I]; simp
  have hMne : M ≠ 0 := fun h0 ↦ by
    have hZ₁eq : Z₁ = (-Complex.I) • Z₂ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
    have h1 : ((-2 : ℂ) * Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
      rw [← hanti, hZ₁eq, Matrix.smul_mul, Matrix.mul_smul, hsq₂, ← add_smul]; congr 1; ring
    have h00 := congrFun (congrFun h1 0) 0; simp [Complex.I_ne_zero] at h00
  have hrank : M.rank ≤ 2 := by
    have h := Matrix.rank_mul_ge M M; rw [hMsq, Matrix.rank_zero, Fintype.card_fin] at h; omega
  exact not_mem_orthogonal_confusabilitySpan_of_rank_le_two K hPI hMne hrank
    (Submodule.add_mem _ hZ₁ (Submodule.smul_mem _ _ hZ₂))

/-! ### Bipartition Schmidt-rank obstruction for minimal-shot zero-error codes -/

private lemma two_le_rank_bipartition_left {ι : Type*} [Fintype ι] (K : ι → Mat) {m n : ℕ}
    (hnom : ¬ HasKShotZeroErrorBit m (mapLM K)) (hnon : ¬ HasKShotZeroErrorBit n (mapLM K))
    {φ ψ : (Fin (m + n) → Fin D) → ℂ} (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (horth : ∀ N : Fin (m + n) → Mat, (∀ j, N j ∈ confusabilitySpan K) →
      dotProduct (star φ) (tensorPowMatrix N *ᵥ ψ) = 0) :
    2 ≤ (Matrix.of fun (x₁ : Fin m → Fin D) (x₂ : Fin n → Fin D) ↦
      φ (Fin.append x₁ x₂)).rank := by
  let e : (Fin m → Fin D) × (Fin n → Fin D) ≃ (Fin (m + n) → Fin D) :=
    ⟨fun p ↦ Fin.append p.1 p.2, fun x ↦ (fun i ↦ x (Fin.castAdd n i), fun j ↦ x (Fin.natAdd m j)),
     fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ Fin.append_left ..) (funext fun _ ↦ Fin.append_right ..),
     fun _ ↦ funext (Fin.addCases (fun _ ↦ Fin.append_left ..) (fun _ ↦ Fin.append_right ..))⟩
  let M : Matrix (Fin m → Fin D) (Fin n → Fin D) ℂ := Matrix.of fun x₁ x₂ ↦ φ (Fin.append x₁ x₂)
  have hMne : M ≠ 0 := fun h0 ↦ hφ <| funext fun x ↦ by
    rw [← e.apply_symm_apply x]; exact congrFun (congrFun h0 (e.symm x).1) (e.symm x).2
  change 2 ≤ M.rank; by_contra hlt; have hne0 := rank_ne_zero_of_ne_zero hMne
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂, hMeq⟩ := M.exists_eq_vecMulVec_of_rank_eq_one (by omega)
  have hsplit : ∀ x₁ x₂, φ (Fin.append x₁ x₂) = φ₁ x₁ * φ₂ x₂ := fun x₁ x₂ ↦
    congrFun (congrFun hMeq x₁) x₂
  let χ : (Fin m → Mat) → (Fin n → Fin D) → ℂ := fun N₁ y₂ ↦
    ∑ x₁ : Fin m → Fin D, ∑ y₁ : Fin m → Fin D,
      star (φ₁ x₁) * (tensorPowMatrix N₁ x₁ y₁ * ψ (Fin.append y₁ y₂))
  have hχ0 : ∀ N₁ : Fin m → Mat, (∀ i, N₁ i ∈ confusabilitySpan K) → χ N₁ = 0 := fun N₁ hN₁ ↦ by
    by_contra hne; apply hnon; rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
    refine ⟨φ₂, χ N₁, hφ₂, hne, fun N₂ hN₂ ↦ ?_⟩
    have hfull := horth (Fin.append N₁ N₂) fun k ↦
      Fin.addCases (fun i ↦ by simpa using hN₁ i) (fun j ↦ by simpa using hN₂ j) k
    refine (show dotProduct (star φ) (tensorPowMatrix (Fin.append N₁ N₂) *ᵥ ψ) =
        dotProduct (star φ₂) (tensorPowMatrix N₂ *ᵥ χ N₁) by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [← e.sum_comp, Fintype.sum_prod_type]
      conv_lhs => arg 2; ext _; arg 2; ext _; rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, hsplit, star_mul, tensorPowMatrix_apply, Fin.prod_univ_add,
        Fin.append_left, Fin.append_right]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [χ, tensorPowMatrix_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring).symm.trans
      hfull
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hψ
  let ψ₁ : (Fin m → Fin D) → ℂ := fun y₁ ↦ ψ (Fin.append y₁ (e.symm y₀).2)
  apply hnom; rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
  refine ⟨φ₁, ψ₁, hφ₁, fun h0 ↦ hy₀ <| by
      rw [← e.apply_symm_apply y₀]; exact congrFun h0 (e.symm y₀).1, fun N₁ hN₁ ↦ ?_⟩
  simpa only [χ, ψ₁, dotProduct, Matrix.mulVec, Pi.star_apply, Pi.zero_apply, Finset.mul_sum]
    using congrFun (hχ0 N₁ hN₁) (e.symm y₀).2

/-- **Bipartition Schmidt-rank obstruction for minimal-shot zero-error codes.**
If a finite Kraus map \(E_K\) transmits neither an \(m\)-shot nor an \(n\)-shot zero-error bit,
then every pair of nonzero vectors \(\varphi, \psi \in (\mathbb{C}^D)^{\otimes (m + n)}\)
witnessing \((m + n)\)-shot zero-error orthogonality has Schmidt rank at least two across the
\((m, n)\) bipartition. -/
theorem two_le_rank_bipartition_of_ortho_tensorPow {ι : Type*} [Fintype ι] (K : ι → Mat)
    {m n : ℕ}
    (hnom : ¬ HasKShotZeroErrorBit m (mapLM K)) (hnon : ¬ HasKShotZeroErrorBit n (mapLM K))
    {φ ψ : (Fin (m + n) → Fin D) → ℂ} (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (horth : ∀ N : Fin (m + n) → Mat, (∀ j, N j ∈ confusabilitySpan K) →
      dotProduct (star φ) (tensorPowMatrix N *ᵥ ψ) = 0) :
    2 ≤ (Matrix.of fun (x₁ : Fin m → Fin D) (x₂ : Fin n → Fin D) ↦
          φ (Fin.append x₁ x₂)).rank ∧
      2 ≤ (Matrix.of fun (y₁ : Fin m → Fin D) (y₂ : Fin n → Fin D) ↦
          ψ (Fin.append y₁ y₂)).rank := by
  refine ⟨two_le_rank_bipartition_left K hnom hnon hφ hψ horth,
    two_le_rank_bipartition_left K hnom hnon hψ hφ fun N hN ↦ ?_⟩
  have h0 := horth (fun j ↦ (N j)ᴴ) fun j ↦ conjTranspose_mem_confusabilitySpan K (hN j)
  rw [(show dotProduct (star ψ) (tensorPowMatrix N *ᵥ φ) =
      star (dotProduct (star φ) (tensorPowMatrix (fun j ↦ (N j)ᴴ) *ᵥ ψ)) by
    rw [← tensorPowMatrix_conjTranspose]; simp only [dotProduct, Matrix.mulVec, Pi.star_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring), h0, star_zero]

/-! ### Two-shot matrix characterization and codimension-two vanishing -/

private lemma dotProduct_tensorPow_two (A B Φ Ψ : Mat) :
    dotProduct (star fun x : Fin 2 → Fin D ↦ Φ (x 0) (x 1))
      (tensorPowMatrix ![A, B] *ᵥ fun y : Fin 2 → Fin D ↦ Ψ (y 0) (y 1)) =
      (A * (Ψ * Bᵀ * Φᴴ)).trace := by
  have hsum2 : ∀ f : (Fin 2 → Fin D) → ℂ, ∑ x : Fin 2 → Fin D, f x = ∑ a, ∑ b, f ![a, b] := fun f ↦
    (Fintype.sum_equiv ⟨fun x ↦ (x 0, x 1), fun p ↦ ![p.1, p.2],
      fun _ ↦ funext fun j ↦ by fin_cases j <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩ f (fun p ↦ f ![p.1, p.2])
      fun _ ↦ congrArg f (funext fun j ↦ by fin_cases j <;> rfl)).trans (Fintype.sum_prod_type _)
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, tensorPowMatrix_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mul_sum]
  rw [hsum2]; conv_lhs => arg 2; ext _; arg 2; ext _; rw [hsum2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_comm]; conv_rhs => arg 2; ext _; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma matrix_ortho_of_tensorPow_two {ι : Type*} (K : ι → Mat)
    {φ ψ : (Fin 2 → Fin D) → ℂ}
    (horth : ∀ N : Fin 2 → Mat, (∀ j, N j ∈ confusabilitySpan K) →
      dotProduct (star φ) (tensorPowMatrix N *ᵥ ψ) = 0) :
    ∀ B ∈ confusabilitySpan K,
      (Matrix.of fun a b ↦ ψ ![a, b]) * Bᵀ * (Matrix.of fun a b ↦ φ ![a, b])ᴴ ∈
        (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := fun B hB ↦ by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro A hA
  rw [Matrix.traceBilinForm_apply, ← dotProduct_tensorPow_two A B]
  have hre : ∀ f : (Fin 2 → Fin D) → ℂ, (fun x : Fin 2 → Fin D ↦ f ![x 0, x 1]) = f :=
    fun f ↦ funext fun x ↦ congrArg f (funext fun j ↦ by fin_cases j <;> rfl)
  simpa only [Matrix.of_apply, hre] using horth ![A, B] fun j ↦ by fin_cases j <;> assumption

/-- **Exact two-shot bipartite matrix characterization.**
A finite Kraus map \(E_K\) on \(M_D(\mathbb{C})\) transmits a \(2\)-shot zero-error bit if and
only if there exist nonzero matrices \(\Phi, \Psi \in M_D(\mathbb{C})\) such that
\(\Psi B^T \Phi^\dagger \in S(K)^\perp\) for every \(B \in S(K)\). -/
theorem hasKShotZeroErrorBit_two_iff_exists_matrix_ortho {ι : Type*} [Fintype ι] (K : ι → Mat) :
    HasKShotZeroErrorBit 2 (mapLM K) ↔
      ∃ Φ Ψ : Mat, Φ ≠ 0 ∧ Ψ ≠ 0 ∧
        ∀ B ∈ confusabilitySpan K,
          Ψ * Bᵀ * Φᴴ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
  constructor
  · rintro ⟨φ, ψ, hφ, hψ, horth⟩
    have hneq : ∀ {f : (Fin 2 → Fin D) → ℂ}, f ≠ 0 → Matrix.of (fun a b ↦ f ![a, b]) ≠ 0 :=
      fun hf h0 ↦ hf <| funext fun x ↦ by
        simpa [show ![x 0, x 1] = x from funext fun j ↦ by fin_cases j <;> rfl] using
          congrFun (congrFun h0 (x 0)) (x 1)
    exact ⟨_, _, hneq hφ, hneq hψ, matrix_ortho_of_tensorPow_two K horth⟩
  · rintro ⟨Φ, Ψ, hΦ, hΨ, horth⟩
    refine ⟨fun x ↦ Φ (x 0) (x 1), fun y ↦ Ψ (y 0) (y 1),
      fun h0 ↦ hΦ <| by ext a b; simpa using congrFun h0 ![a, b],
      fun h0 ↦ hΨ <| by ext a b; simpa using congrFun h0 ![a, b], fun N hN ↦ ?_⟩
    rw [show N = ![N 0, N 1] from funext fun j ↦ by fin_cases j <;> rfl,
      dotProduct_tensorPow_two (N 0) (N 1) Φ Ψ]
    exact (LinearMap.BilinForm.mem_orthogonal_iff).mp (horth (N 1) (hN 1)) (N 0) (hN 0)

private def sandwichLM (Ψ Φ : Mat) : Mat →ₗ[ℂ] Mat where
  toFun B := Ψ * Bᵀ * Φᴴ
  map_add' _ _ := by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.transpose_smul]

private lemma mul_rank_le_finrank_range_sandwich (Ψ Φ : Mat) :
    Ψ.rank * Φ.rank ≤ Module.finrank ℂ (LinearMap.range (sandwichLM Ψ Φ)) := by
  classical
  obtain ⟨κ₁, c, hc_inj, hc_span, hc_li⟩ := exists_linearIndependent' ℂ Ψ.col
  have : Finite κ₁ := Finite.of_injective c hc_inj; let _ : Fintype κ₁ := Fintype.ofFinite κ₁
  have hcard₁ : Fintype.card κ₁ = Ψ.rank :=
    (finrank_span_eq_card hc_li).symm.trans (hc_span ▸ (Matrix.rank_eq_finrank_span_cols Ψ).symm)
  obtain ⟨κ₂, d, hd_inj, hd_span, hd_li⟩ := exists_linearIndependent' ℂ Φ.col
  have : Finite κ₂ := Finite.of_injective d hd_inj; let _ : Fintype κ₂ := Fintype.ofFinite κ₂
  have hcard₂ : Fintype.card κ₂ = Φ.rank :=
    (finrank_span_eq_card hd_li).symm.trans (hd_span ▸ (Matrix.rank_eq_finrank_span_cols Φ).symm)
  let fam : κ₁ × κ₂ → LinearMap.range (sandwichLM Ψ Φ) := fun pq ↦
    ⟨sandwichLM Ψ Φ (Matrix.single (d pq.2) (c pq.1) (1 : ℂ)), LinearMap.mem_range_self _ _⟩
  have hfam_eq : ∀ pq : κ₁ × κ₂,
      (fam pq : Mat) = vecMulVec (Ψ.col (c pq.1)) (star (Φ.col (d pq.2))) := fun ⟨p, q⟩ ↦ by
    ext i j; simp only [fam, sandwichLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.single_apply, vecMulVec_apply,
      Pi.star_apply, Matrix.col_apply]
    rw [Finset.sum_eq_single (d q) (fun _ _ hl ↦ mul_eq_zero_of_left
      (Finset.sum_eq_zero fun _ _ ↦ by simp [hl.symm]) _) (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (c p) (fun _ _ hk ↦ by simp [hk.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  have hfam_li : LinearIndependent ℂ fam := Fintype.linearIndependent_iff.mpr fun g hg ⟨p, q⟩ ↦ by
    have hM0 : ∑ pq : κ₁ × κ₂, g pq • vecMulVec (Ψ.col (c pq.1)) (star (Φ.col (d pq.2))) = 0 := by
      simpa only [← hfam_eq, Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero] using
        congrArg Subtype.val hg
    have hrow : ∀ j : Fin D, ∑ p' : κ₁,
        (∑ q' : κ₂, g (p', q') * star (Φ.col (d q') j)) • Ψ.col (c p') = 0 := fun j ↦ by
      ext i; have hij := congrFun (congrFun hM0 i) j; rw [Fintype.sum_prod_type] at hij
      simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
        Matrix.zero_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Pi.star_apply,
        Finset.sum_mul] at hij ⊢; simpa only [mul_assoc, mul_comm (Ψ.col (c _) i)] using hij
    exact (Fintype.linearIndependent_iff.mp (linearIndependent_star hd_li)) (fun q' ↦ g (p, q'))
      (funext fun j ↦ by
        simpa only [Finset.sum_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Pi.zero_apply,
          Function.comp_apply] using (Fintype.linearIndependent_iff.mp hc_li)
            (fun p' ↦ ∑ q' : κ₂, g (p', q') * star (Φ.col (d q') j)) (hrow j) p) q
  simpa only [Fintype.card_prod, hcard₁, hcard₂] using hfam_li.fintype_card_le_finrank

/-- **Two-shot zero-error vanishing for codimension-at-most-two channels (all dimensions).**
In every dimension \(D\), if a finite Kraus family \(K\) on \(M_D(\mathbb{C})\) is
positivity-improving and has confusability span of dimension at least \(D^2 - 2\), then \(E_K\)
transmits no \(2\)-shot zero-error bit. -/
theorem not_hasKShotZeroErrorBit_two_of_isPositivityImproving_of_codim_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hdim : D ^ 2 - 2 ≤ Module.finrank ℂ (confusabilitySpan K)) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  obtain ⟨φ, ψ, hφ, hψ, horth_v⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
  have : NeZero D := ⟨fun hD0 ↦ by subst hD0; exact hφ (funext fun x ↦ (x 0).elim0)⟩
  have hno1 : ¬ HasKShotZeroErrorBit 1 (mapLM K) :=
    (hasOneShotZeroErrorBit_iff_hasKShotZeroErrorBit_one _).not.mp
      (not_hasOneShotZeroErrorBit_of_posDef_outputs _
        ((isPositivityImproving_iff_densityMatrices _).mp hPI))
  let Φ : Mat := Matrix.of fun a b ↦ φ ![a, b]; let Ψ : Mat := Matrix.of fun a b ↦ ψ ![a, b]
  have hbip := two_le_rank_bipartition_of_ortho_tensorPow K hno1 hno1 hφ hψ horth_v
  let e : (Fin 1 → Fin D) ≃ Fin D := Equiv.funUnique (Fin 1) (Fin D)
  have hsub : ∀ f : (Fin 2 → Fin D) → ℂ, (Matrix.of fun (x₁ x₂ : Fin 1 → Fin D) ↦
      f (Fin.append x₁ x₂)) = (Matrix.of fun a b ↦ f ![a, b]).submatrix e e := fun f ↦
    Matrix.ext fun _ _ ↦ congrArg f (funext fun j ↦ by fin_cases j <;> rfl)
  have hrΦ : 2 ≤ Φ.rank := hbip.1.trans (hsub φ ▸ Matrix.rank_submatrix_le Φ e e)
  have hrΨ : 2 ≤ Ψ.rank := hbip.2.trans (hsub ψ ▸ Matrix.rank_submatrix_le Ψ e e)
  let W := confusabilitySpan K; let Wp := (Matrix.traceBilinForm (Fin D)).orthogonal W
  have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  have horth_eq : Module.finrank ℂ Wp = D ^ 2 - Module.finrank ℂ W := by
    simpa only [Wp, htot] using LinearMap.BilinForm.finrank_orthogonal
      (B := Matrix.traceBilinForm (Fin D)) Matrix.traceBilinForm_nondegenerate W
  change D ^ 2 - 2 ≤ Module.finrank ℂ W at hdim; let T := sandwichLM Ψ Φ
  have hrange_ge : Ψ.rank * Φ.rank ≤ Module.finrank ℂ (LinearMap.range T) :=
    mul_rank_le_finrank_range_sandwich Ψ Φ
  have hmap_le : Submodule.map T W ≤ Wp := fun _ ⟨B, hB, hEq⟩ ↦
    hEq ▸ matrix_ortho_of_tensorPow_two K horth_v B hB
  have hW_le := htot ▸ Submodule.finrank_le W; have hmap_dim_le := Submodule.finrank_mono hmap_le
  have hrn_T := (LinearMap.finrank_range_add_finrank_ker T).trans htot
  have hrn_W := LinearMap.finrank_range_add_finrank_ker (T.domRestrict W)
  rw [show LinearMap.range (T.domRestrict W) = Submodule.map T W by ext; simp] at hrn_W
  have hker_le : Module.finrank ℂ (LinearMap.ker (T.domRestrict W)) ≤
      Module.finrank ℂ (LinearMap.ker T) :=
    LinearMap.finrank_le_finrank_of_injective (f := (W.subtype.comp
      (LinearMap.ker (T.domRestrict W)).subtype).codRestrict (LinearMap.ker T) fun x ↦ x.2)
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker T ↦ (z : Mat)) h))
  have hprod_ge := Nat.mul_le_mul hrΨ hrΦ; have hWp_eq : Module.finrank ℂ Wp = 2 := by omega
  have hmap_eq : Submodule.map T W = Wp := Submodule.eq_of_le_of_finrank_le hmap_le (by omega)
  have hΨ_eq : Ψ.rank = 2 := by
    by_contra hne; have := Nat.mul_le_mul (show 3 ≤ Ψ.rank by omega) hrΦ; omega
  obtain ⟨Z, hZmem, hZne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ by have : Module.finrank ℂ Wp = 0 := hbot ▸ finrank_bot ℂ Mat; omega : Wp ≠ ⊥)
  obtain ⟨X, _, rfl⟩ : Z ∈ Submodule.map T W := hmap_eq.symm ▸ hZmem
  exact not_mem_orthogonal_confusabilitySpan_of_rank_le_two K hPI hZne
    (((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans hΨ_eq.le) hZmem

/-- If the length-\(n\) blocked Kraus family \(K^{[n]}\) is positivity-improving and satisfies
\(\dim_{\mathbb{C}} S(K^{[n]}) \ge D^2 - 2\), then \(E_K^n\) transmits no \(2\)-shot zero-error
bit. -/
theorem not_hasKShotZeroErrorBit_two_pow_of_isPositivityImproving_of_codim_le_two
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hdim : D ^ 2 - 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n))) :
    ¬ HasKShotZeroErrorBit 2 ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasKShotZeroErrorBit_two_of_isPositivityImproving_of_codim_le_two (block K n) hPI hdim

end Kraus

end
