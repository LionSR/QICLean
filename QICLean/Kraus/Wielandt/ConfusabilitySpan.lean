/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import QICLean.Algebra.Matrix.MatrixTracePairing
public import QICLean.Kraus.Wielandt.ZeroErrorCapacity
public import QICLean.Kraus.Blocking
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Confusability span and regularized zero-error capacity vanishing

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\), its
**confusability span** (noncommutative graph) is
\(S(K) := \operatorname{span}_{\mathbb{C}} \{ K_i^\dagger K_j : i, j \in \iota \}
\subseteq M_D(\mathbb{C})\).
Two density matrices on \((\mathbb{C}^D)^{\otimes k}\) have orthogonal outputs under
\(E_K^{\otimes k}\) if and only if there exist nonzero vectors
\(\varphi, \psi \in (\mathbb{C}^D)^{\otimes k}\) such that
\(\langle \varphi \mid (N_0 \otimes \cdots \otimes N_{k-1}) \mid \psi \rangle = 0\) for every
tuple \(N_0, \dots, N_{k-1} \in S(K)\).

Using this characterization, this file proves:
1. Full confusability span \(S(K) = M_D(\mathbb{C})\) forces \(C_0(E_K) = 0\), resolving the
   three-Pauli strict-separation witness at \(n = 1 = q(E) < 2 = i(K)\).
2. Codimension-at-most-one confusability span (\(\dim_{\mathbb{C}} S(K) \ge D^2 - 1\) for a
   trace-preserving family) forces \(C_0(E_K) = 0\) for every dimension \(D\), via unitary
   diagonalization of the orthogonal complement and a combinatorial minimum-agreement argument.

The companion file `QICLean/Kraus/Wielandt/ConfusabilityLowDim.lean` derives the rank-one
spectral obstruction in \(S(K)^\perp\) for positivity-improving channels and the resulting
unconditional \(D \le 3\) regularized dichotomy at \(q(E)\).

**Scope restriction (general dimension \(D \ge 6\)):** the general-dimension vanishing criterion
established here covers \(\dim_{\mathbb{C}} S(K^{[n]}) \ge D^2 - 1\) (alongside \(n \ge i(K)\)),
`QICLean/Kraus/Wielandt/ConfusabilityLowDim.lean` covers all \(D \le 3\) unconditionally,
`QICLean/Kraus/Wielandt/ConfusabilityMultiShotBound.lean` extends all-shot and regularized
vanishing to \(\dim_{\mathbb{C}} S(K^{[n]}) \ge D^2 - 8\) in every dimension, and
`QICLean/Kraus/Wielandt/ConfusabilityKrausRankBound.lean` closes all-shot and regularized
vanishing unconditionally for all \(D \le 5\) and two-shot vanishing unconditionally for all
\(D \le 7\) (with \(\dim_{\mathbb{C}} S(K^{[n]})^\perp \le (D - 2)^2 + 1 -
\lfloor\sqrt{2D - 2}\rfloor\) for \(D \ge 3\)). Regularized vanishing in the intermediate window
\(q(E) \le n < i(K)\) when \(D \ge 6\) and \(\dim_{\mathbb{C}} S(K^{[n]}) \le D^2 - 9\) (with
non-commuting \(S(K^{[n]})^\perp\) of dimension at least \(9\), and \(k = 2\) open only for
\(D \ge 8\) with \(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \ge 24\)) remains open; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main definitions

* `Kraus.confusabilityKraus`, `Kraus.confusabilitySpan`: pairwise Kraus products and \(S(K)\).

## Main results

* `tensorPowMatrix_mul`, `tensorPowMatrix_conjTranspose`, `tensorPowMatrix_conjTranspose_mul`,
  `Kraus.trace_tensorPow_mul_eq_confusability`: Kronecker product identities and the tensor-power
  output overlap identity.
* `Kraus.one_mem_confusabilitySpan_of_isTP`, `Kraus.conjTranspose_mem_confusabilitySpan`,
  `Kraus.exists_hermitian_ne_zero_of_mem_orthogonal_confusabilitySpan`: unitality and adjoint
  closure of \(S(K)\) and \(S(K)^\perp\).
* `Kraus.hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow`: pure-state confusability-span
  characterization of \(k\)-shot zero-error transmission.
* `Kraus.not_hasRegularizedZeroErrorCapacity_of_confusabilitySpan_eq_top`,
  `Kraus.threePauliKraus_not_hasRegularizedZeroErrorCapacity`: full confusability-span vanishing
  and resolution of the three-Pauli witness at \(n = 1 = q(E) < 2 = i(K)\).
* `Kraus.not_hasRegularizedZeroErrorCapacity_of_codim_le_one`: codimension-at-most-one
  regularized vanishing in every dimension.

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

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

/-! ### Tensor-power algebraic identities -/

section TensorPowerAlgebra

variable {D k : ℕ}

/-- The product of two \(k\)-fold Kronecker tensor products is the tensor product of the
sitewise products. -/
theorem tensorPowMatrix_mul (P Q : Fin k → Matrix (Fin D) (Fin D) ℂ) :
    tensorPowMatrix P * tensorPowMatrix Q = tensorPowMatrix fun j ↦ P j * Q j := by
  ext x y; simp only [Matrix.mul_apply, tensorPowMatrix_apply, ← Finset.prod_mul_distrib,
    Fintype.prod_sum]

/-- The conjugate transpose of a \(k\)-fold Kronecker tensor product is the tensor product of
the sitewise conjugate transposes. -/
theorem tensorPowMatrix_conjTranspose (P : Fin k → Matrix (Fin D) (Fin D) ℂ) :
    (tensorPowMatrix P)ᴴ = tensorPowMatrix fun j ↦ (P j)ᴴ := by
  ext x y; simp only [Matrix.conjTranspose_apply, tensorPowMatrix_apply, star_prod]

/-- The product \((P_0 \otimes \cdots \otimes P_{k-1})^\dagger (Q_0 \otimes \cdots \otimes
Q_{k-1})\) factors sitewise as \((P_0^\dagger Q_0) \otimes \cdots \otimes (P_{k-1}^\dagger
Q_{k-1})\). -/
theorem tensorPowMatrix_conjTranspose_mul (P Q : Fin k → Matrix (Fin D) (Fin D) ℂ) :
    (tensorPowMatrix P)ᴴ * tensorPowMatrix Q = tensorPowMatrix fun j ↦ (P j)ᴴ * Q j := by
  rw [tensorPowMatrix_conjTranspose, tensorPowMatrix_mul]

/-- The tensor power of identity matrices is the identity. -/
theorem tensorPowMatrix_one :
    tensorPowMatrix (fun _ : Fin k ↦ (1 : Matrix (Fin D) (Fin D) ℂ)) = 1 := by
  ext x y; simp only [tensorPowMatrix_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

end TensorPowerAlgebra

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Confusability family and span -/

/-- The pairwise Kraus-product family \((i, j) \mapsto K_i^\dagger K_j\) associated with a Kraus
family \(K\). Source: R. Duan, arXiv:0906.2527, Section II. -/
def confusabilityKraus {ι : Type*} (K : ι → Mat) : ι × ι → Mat :=
  fun p ↦ (K p.1)ᴴ * K p.2

/-- The confusability span (noncommutative graph)
\(S(K) := \operatorname{span}_{\mathbb{C}} \{ K_i^\dagger K_j : i, j \in \iota \}\) of a Kraus
family \(K\). Source: R. Duan, arXiv:0906.2527, Lemma 1; Cubitt--Chen--Harrow, arXiv:0906.2547. -/
def confusabilitySpan {ι : Type*} (K : ι → Mat) : Submodule ℂ Mat :=
  Submodule.span ℂ (Set.range (confusabilityKraus K))

/-- For a trace-preserving Kraus family, the identity matrix belongs to the confusability span. -/
theorem one_mem_confusabilitySpan_of_isTP {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K) :
    (1 : Mat) ∈ confusabilitySpan K := by
  rw [← hTP]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨(i, i), rfl⟩

/-- The confusability span is closed under conjugate transpose. -/
theorem conjTranspose_mem_confusabilitySpan {ι : Type*} (K : ι → Mat)
    {X : Mat} (hX : X ∈ confusabilitySpan K) :
    Xᴴ ∈ confusabilitySpan K := by
  induction hX using Submodule.span_induction with
  | mem _ hx =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hx
      have h : (confusabilityKraus K (i, j))ᴴ = confusabilityKraus K (j, i) := by
        simp [confusabilityKraus]
      exact h ▸ Submodule.subset_span ⟨(j, i), rfl⟩
  | zero => simp
  | add _ _ _ _ hx hy => rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ hx

/-- The trace bilinear form on \(M_D(\mathbb{C})\) is reflexive. -/
lemma traceBilinForm_isRefl : (Matrix.traceBilinForm (Fin D)).IsRefl := fun x y h ↦ by
  rw [Matrix.traceBilinForm_apply, Matrix.trace_mul_comm]; exact h

/-- The trace-orthogonal complement \(S(K)^\perp\) is closed under conjugate transpose. -/
lemma conjTranspose_mem_orthogonal_confusabilitySpan {ι : Type*} (K : ι → Mat)
    {Z : Mat} (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) :
    Zᴴ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hZ ⊢
  intro X hX
  have hXh := hZ Xᴴ (conjTranspose_mem_confusabilitySpan K hX)
  rw [Matrix.traceBilinForm_apply] at hXh ⊢
  have hstar : (X * Zᴴ).trace = star ((Xᴴ * Z).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rw [hstar, hXh, star_zero]

/-- Every nonzero matrix in the trace-orthogonal complement of `confusabilitySpan K` yields a
nonzero Hermitian matrix in the same trace-orthogonal complement. -/
theorem exists_hermitian_ne_zero_of_mem_orthogonal_confusabilitySpan {ι : Type*} (K : ι → Mat)
    {Z : Mat} (hZ : Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K))
    (hZne : Z ≠ 0) :
    ∃ H : Mat, H ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ∧
      H.IsHermitian ∧ H ≠ 0 := by
  have hZh := conjTranspose_mem_orthogonal_confusabilitySpan K hZ
  let H₁ : Mat := Z + Zᴴ; let H₂ : Mat := Complex.I • (Z - Zᴴ)
  have h1H : H₁.IsHermitian := by simp [Matrix.IsHermitian, H₁, add_comm]
  have h2H : H₂.IsHermitian := by
    simp [Matrix.IsHermitian, H₂, Complex.conj_I, neg_smul, ← smul_neg]
  by_cases h10 : H₁ = 0
  · refine ⟨H₂, Submodule.smul_mem _ _ (Submodule.sub_mem _ hZ hZh), h2H, ?_⟩
    intro h20; apply hZne
    have hsub : Z - Zᴴ = 0 := (smul_eq_zero.mp h20).resolve_left Complex.I_ne_zero
    have hsum : (2 : ℂ) • Z = 0 := by
      have : (2 : ℂ) • Z = H₁ + (Z - Zᴴ) := by simp only [H₁, two_smul]; abel
      rw [this, h10, hsub, add_zero]
    exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)
  · exact ⟨H₁, Submodule.add_mem _ hZ hZh, h1H, h10⟩

/-! ### Tensor-power overlap identity and pure-state characterization -/

/-- The output overlap \(\operatorname{tr}(E_K^{\otimes k}(\rho_0) E_K^{\otimes k}(\rho_1))\)
equals \(\operatorname{tr}(\rho_0 \, E_{M^{\otimes k}}(\rho_1))\), where
\(M(i, j) = K_i^\dagger K_j\) is the confusability Kraus family. -/
theorem trace_tensorPow_mul_eq_confusability {ι : Type*} [Fintype ι]
    (K : ι → Mat) (k : ℕ)
    (ρ₀ ρ₁ : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ) :
    (tensorPowLinearMap (mapLM K) k ρ₀ * tensorPowLinearMap (mapLM K) k ρ₁).trace =
      (ρ₀ * mapLM (tensorPowKraus (confusabilityKraus K) k) ρ₁).trace := by
  rw [tensorPowLinearMap_mapLM, mapLM_apply, map_apply, mapLM_apply, map_apply]
  rw [Finset.sum_mul, trace_sum]
  simp_rw [Finset.mul_sum, trace_sum]
  rw [mapLM_apply, map_apply, Finset.mul_sum, trace_sum]
  let e : (Fin k → ι) × (Fin k → ι) ≃ (Fin k → ι × ι) :=
    ⟨fun fg j ↦ (fg.1 j, fg.2 j), fun p ↦ (fun j ↦ (p j).1, fun j ↦ (p j).2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  conv_rhs => rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  have hprod : (tensorPowKraus K k f)ᴴ * tensorPowKraus K k g =
      tensorPowKraus (confusabilityKraus K) k (e (f, g)) :=
    tensorPowMatrix_conjTranspose_mul (fun j ↦ K (f j)) (fun j ↦ K (g j))
  calc (tensorPowKraus K k f * ρ₀ * (tensorPowKraus K k f)ᴴ *
        (tensorPowKraus K k g * ρ₁ * (tensorPowKraus K k g)ᴴ)).trace
      = (tensorPowKraus K k f * (ρ₀ * ((tensorPowKraus K k f)ᴴ *
          tensorPowKraus K k g) * ρ₁ * (tensorPowKraus K k g)ᴴ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (ρ₀ * ((tensorPowKraus K k f)ᴴ * tensorPowKraus K k g) * ρ₁ *
          (tensorPowKraus K k g)ᴴ * tensorPowKraus K k f).trace := Matrix.trace_mul_comm _ _
    _ = (ρ₀ * (tensorPowKraus (confusabilityKraus K) k (e (f, g)) * ρ₁ *
          (tensorPowKraus (confusabilityKraus K) k (e (f, g)))ᴴ)).trace := by
        rw [← hprod]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma trace_vecMulVec_mul_vecMulVec {n : Type*} [Fintype n] (x y : n → ℂ) :
    (vecMulVec x (star x) * vecMulVec y (star y)).trace =
      ((‖dotProduct (star x) y‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_vecMulVec_mul, Matrix.vecMulVec_mulVec, dotProduct_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  have hconj : dotProduct (star y) x = star (dotProduct (star x) y) := by
    rw [star_dotProduct]
  rw [hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma trace_vecMulVec_mul_mapLM_vecMulVec {ι n : Type*}
    [Fintype ι] [Fintype n] (A : ι → Matrix n n ℂ) (φ ψ : n → ℂ) :
    (vecMulVec φ (star φ) * mapLM A (vecMulVec ψ (star ψ))).trace =
      ∑ i : ι, ((‖dotProduct (star φ) (A i *ᵥ ψ)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [mapLM_apply, map_apply, Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrank : A i * vecMulVec ψ (star ψ) * (A i)ᴴ =
      vecMulVec (A i *ᵥ ψ) (star (A i *ᵥ ψ)) := by
    rw [Matrix.mul_assoc, vecMulVec_mul, ← star_mulVec (A i) ψ, mul_vecMulVec]
  rw [hrank, trace_vecMulVec_mul_vecMulVec]

/-- The Hermitian self-pairing \(\langle v, v \rangle\) equals \(\sum_a \|v_a\|^2\). -/
lemma dotProduct_star_self_eq_sum_norm_sq {n : Type*} [Fintype n] (v : n → ℂ) :
    dotProduct (star v) v = ((∑ a : n, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma exists_ne_zero_of_sum_vecMulVec_trace_one {n : Type*} [Fintype n] {m : ℕ}
    {u : Fin m → n → ℂ} (ht : (∑ a : Fin m, vecMulVec (u a) (star (u a))).trace = 1) :
    ∃ a : Fin m, u a ≠ 0 := by
  by_contra hall; push Not at hall
  have hz : (∑ a : Fin m, vecMulVec (u a) (star (u a))).trace = 0 := by
    rw [Finset.sum_eq_zero fun a _ ↦ by simp [hall a], trace_zero]
  exact zero_ne_one (hz.symm.trans ht)

private lemma normalized_vecMulVec_trace {n : Type*} [Fintype n] {x : n → ℂ} (hx : x ≠ 0) :
    let s : ℝ := Real.sqrt (∑ a, ‖x a‖ ^ 2)
    (vecMulVec (((s : ℂ)⁻¹) • x) (star (((s : ℂ)⁻¹) • x))).trace = 1 := by
  intro s
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hx
  have hpos : 0 < ∑ a, ‖x a‖ ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨a₀, Finset.mem_univ a₀, sq_pos_of_pos (norm_pos_iff.mpr ha₀)⟩
  have hsp : 0 < s := Real.sqrt_pos.mpr hpos
  rw [Matrix.trace_vecMulVec, dotProduct_comm, dotProduct_star_self_eq_sum_norm_sq]
  have hsum : ∑ a, ‖(((s : ℂ)⁻¹) • x) a‖ ^ 2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hsp.le, mul_pow, ← Finset.mul_sum]
    have hsq : s ^ 2 = ∑ a, ‖x a‖ ^ 2 := Real.sq_sqrt hpos.le
    rw [← hsq]; field_simp [hsp.ne']
  exact_mod_cast hsum

/-- **Pure-state confusability-span characterization of \(k\)-shot zero-error transmission.**
A Kraus map \(E_K\) transmits one bit with zero error across \(k\) tensor copies if and only if
there exist nonzero vectors \(\varphi, \psi \in (\mathbb{C}^D)^{\otimes k}\) such that
\(\langle \varphi \mid (N_0 \otimes \cdots \otimes N_{k-1}) \mid \psi \rangle = 0\) for every
\(N : \operatorname{Fin} k \to S(K)\).
Source: R. Duan, arXiv:0906.2527, Lemma 1; Cubitt--Chen--Harrow, arXiv:0906.2547. -/
theorem hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow {ι : Type*} [Fintype ι]
    (K : ι → Mat) (k : ℕ) :
    HasKShotZeroErrorBit k (mapLM K) ↔
      ∃ φ ψ : (Fin k → Fin D) → ℂ, φ ≠ 0 ∧ ψ ≠ 0 ∧
        ∀ N : Fin k → Mat, (∀ j, N j ∈ confusabilitySpan K) →
          dotProduct (star φ) (tensorPowMatrix N *ᵥ ψ) = 0 := by
  constructor
  · rintro ⟨ρ₀, ρ₁, h0p, h0t, h1p, h1t, horth⟩
    rw [trace_tensorPow_mul_eq_confusability] at horth
    obtain ⟨m₀, u, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h0p
    obtain ⟨m₁, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h1p
    obtain ⟨a₀, ha₀⟩ := exists_ne_zero_of_sum_vecMulVec_trace_one h0t
    obtain ⟨b₀, hb₀⟩ := exists_ne_zero_of_sum_vecMulVec_trace_one h1t
    rw [map_sum, Finset.sum_mul, trace_sum] at horth
    simp_rw [Finset.mul_sum, trace_sum, trace_vecMulVec_mul_mapLM_vecMulVec] at horth
    have hre : ∑ a : Fin m₀, ∑ b : Fin m₁, ∑ p : Fin k → ι × ι,
        ‖dotProduct (star (u a))
          (tensorPowKraus (confusabilityKraus K) k p *ᵥ v b)‖ ^ 2 = 0 := by
      simpa [← Complex.ofReal_pow] using congrArg Complex.re horth
    have hall_zero : ∀ p : Fin k → ι × ι,
        dotProduct (star (u a₀)) (tensorPowKraus (confusabilityKraus K) k p *ᵥ v b₀) = 0 := by
      have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hre a₀
        (Finset.mem_univ a₀)
      have hb := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp ha b₀ (Finset.mem_univ b₀)
      intro p
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hb p (Finset.mem_univ p)))
    refine ⟨u a₀, v b₀, ha₀, hb₀, fun N hN ↦ ?_⟩
    have hfun : ∀ M ∈ Submodule.span ℂ (Set.range (tensorPowKraus (confusabilityKraus K) k)),
        dotProduct (star (u a₀)) (M *ᵥ v b₀) = 0 := fun M hM ↦ by
      induction hM using Submodule.span_induction with
      | mem _ hx => obtain ⟨p, rfl⟩ := hx; exact hall_zero p
      | zero => simp
      | add _ _ _ _ hx hy => rw [Matrix.add_mulVec, dotProduct_add, hx, hy, add_zero]
      | smul c _ _ hx => rw [Matrix.smul_mulVec, dotProduct_smul, hx, smul_zero]
    exact hfun _ (tensorPowMatrix_mem_span (confusabilityKraus K) k N hN)
  · rintro ⟨φ, ψ, hφ, hψ, horth⟩
    let c₀ : ℂ := ((Real.sqrt (∑ a, ‖φ a‖ ^ 2) : ℝ) : ℂ)⁻¹
    let c₁ : ℂ := ((Real.sqrt (∑ a, ‖ψ a‖ ^ 2) : ℝ) : ℂ)⁻¹
    refine ⟨vecMulVec (c₀ • φ) (star (c₀ • φ)),
      vecMulVec (c₁ • ψ) (star (c₁ • ψ)),
      posSemidef_vecMulVec_self_star _, normalized_vecMulVec_trace hφ,
      posSemidef_vecMulVec_self_star _, normalized_vecMulVec_trace hψ, ?_⟩
    rw [trace_tensorPow_mul_eq_confusability, trace_vecMulVec_mul_mapLM_vecMulVec]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp : dotProduct (star φ) (tensorPowKraus (confusabilityKraus K) k p *ᵥ ψ) = 0 :=
      horth (fun j ↦ confusabilityKraus K (p j)) fun j ↦ Submodule.subset_span ⟨p j, rfl⟩
    simp [star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, hp]

/-! ### Combinatorial minimum-agreement lemma and full-span vanishing -/

/-- **Combinatorial minimum-agreement criterion.** If a subspace \(S \subseteq M_D(\mathbb{C})\)
contains the identity matrix and every off-diagonal matrix unit \(e_{a, b}\) (\(a \neq b\)), then
for every \(k \in \mathbb{N}\) and every pair of nonzero vectors
\(\varphi, \psi \in (\mathbb{C}^D)^{\otimes k}\), some tensor product of matrices in \(S\) has
nonzero matrix element \(\langle \varphi \mid (N_0 \otimes \cdots \otimes N_{k-1}) \mid \psi
\rangle \neq 0\). -/
theorem exists_tensorPow_dotProduct_ne_zero_of_one_mem_of_offDiag_mem
    {S : Submodule ℂ Mat} (h1 : (1 : Mat) ∈ S)
    (hoff : ∀ a b : Fin D, a ≠ b → Matrix.single a b (1 : ℂ) ∈ S)
    {k : ℕ} {φ ψ : (Fin k → Fin D) → ℂ} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    ∃ N : Fin k → Mat, (∀ j, N j ∈ S) ∧
      dotProduct (star φ) (tensorPowMatrix N *ᵥ ψ) ≠ 0 := by
  classical
  let P : Finset ((Fin k → Fin D) × (Fin k → Fin D)) :=
    Finset.univ.filter fun p ↦ φ p.1 ≠ 0 ∧ ψ p.2 ≠ 0
  have hPne : P.Nonempty := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hφ; obtain ⟨y, hy⟩ := Function.ne_iff.mp hψ
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy⟩⟩
  let agree (p : (Fin k → Fin D) × (Fin k → Fin D)) : ℕ :=
    (Finset.univ.filter fun j : Fin k ↦ p.1 j = p.2 j).card
  obtain ⟨⟨x₀, y₀⟩, hp₀, hmin⟩ := Finset.exists_min_image P agree hPne
  obtain ⟨hx₀, hy₀⟩ := (Finset.mem_filter.mp hp₀).2
  let N : Fin k → Mat := fun j ↦
    if x₀ j = y₀ j then 1 else Matrix.single (x₀ j) (y₀ j) (1 : ℂ)
  refine ⟨N, fun j ↦ by by_cases h : x₀ j = y₀ j <;> simp [N, h, h1, hoff], ?_⟩
  have hsum : dotProduct (star φ) (tensorPowMatrix N *ᵥ ψ) =
      ∑ p : (Fin k → Fin D) × (Fin k → Fin D),
        star (φ p.1) * (tensorPowMatrix N p.1 p.2 * ψ p.2) := by
    rw [Fintype.sum_prod_type]; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hsum, Finset.sum_eq_single (x₀, y₀)]
  · have hdiag : tensorPowMatrix N x₀ y₀ = 1 := by
      rw [tensorPowMatrix_apply]
      exact Finset.prod_eq_one fun j _ ↦ by by_cases h : x₀ j = y₀ j <;> simp [N, h]
    rw [hdiag, one_mul]; exact mul_ne_zero (star_ne_zero.mpr hx₀) hy₀
  · rintro ⟨x, y⟩ _ hne; by_contra hterm; dsimp only at hterm
    have hψy : ψ y ≠ 0 := fun h ↦ hterm (by simp [h])
    have hNxy : tensorPowMatrix N x y ≠ 0 := fun h ↦ hterm (by rw [h, zero_mul, mul_zero])
    have hsite : ∀ j : Fin k, N j (x j) (y j) ≠ 0 := fun j hj ↦
      hNxy (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    have hcases : ∀ j : Fin k,
        (x₀ j = y₀ j → x j = y j) ∧
          (x₀ j ≠ y₀ j → x j = x₀ j ∧ y j = y₀ j) := fun j ↦
      ⟨fun h ↦ by by_contra hxy; exact hsite j (by simp [N, h, Matrix.one_apply_ne hxy]),
       fun h ↦ by
        have hs := hsite j; simp only [N, h, ↓reduceIte, Matrix.single_apply] at hs
        by_contra hnot
        have h' : ¬ (x₀ j = x j ∧ y₀ j = y j) :=
          fun ⟨hxj, hyj⟩ ↦ hnot ⟨hxj.symm, hyj.symm⟩
        simp [h'] at hs⟩
    let E₀ := Finset.univ.filter fun j : Fin k ↦ x₀ j = y₀ j
    let E₁ := Finset.univ.filter fun j : Fin k ↦ x₀ j = y j
    have hsub : E₁ ⊆ E₀ := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
      by_contra hne'; exact hne' ((Finset.mem_filter.mp hj).2.trans ((hcases j).2 hne').2)⟩
    have hEq : E₁ = E₀ := Finset.eq_of_subset_of_card_le hsub
      (hmin (x₀, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀, hψy⟩))
    have hE : ∀ j : Fin k, x₀ j = y₀ j → x₀ j = y j := fun j h ↦
      (Finset.mem_filter.mp
        (show j ∈ E₁ from hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)).2
    refine hne (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
    · by_cases h : x₀ j = y₀ j
      · exact ((hcases j).1 h).trans (hE j h).symm
      · exact ((hcases j).2 h).1
    · by_cases h : x₀ j = y₀ j
      · exact (hE j h).symm.trans h
      · exact ((hcases j).2 h).2
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- Full confusability span \(S(K) = M_D(\mathbb{C})\) forces the regularized zero-error
classical capacity of \(E_K\) to vanish: \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_confusabilitySpan_eq_top {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hspan : confusabilitySpan K = ⊤) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K k).mp hbit
  obtain ⟨N, hNS, hne⟩ := exists_tensorPow_dotProduct_ne_zero_of_one_mem_of_offDiag_mem
    (S := confusabilitySpan K) (hspan ▸ Submodule.mem_top)
    (fun _ _ _ ↦ hspan ▸ Submodule.mem_top) hφ hψ
  exact hne (horth N hNS)

/-- If the length-\(n\) blocked Kraus family has full confusability span, then \(E_K^n\) has
zero regularized zero-error capacity. -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_confusabilitySpan_eq_top
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hspan : confusabilitySpan (block K n) = ⊤) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n]
  exact not_hasRegularizedZeroErrorCapacity_of_confusabilitySpan_eq_top (block K n) hspan

/-! ### Three-Pauli regularized zero-error resolution -/

private lemma threePauliKraus_conjTranspose (i : Fin 3) :
    (threePauliKraus i)ᴴ = threePauliKraus i := by
  fin_cases i <;>
    (ext a b; fin_cases a <;> fin_cases b <;> simp [threePauliKraus, Complex.conj_ofReal])

/-- The three-Pauli Kraus family has full confusability span \(S(K) = M_2(\mathbb{C})\), even
though its one-step Kraus span is strict (\(q(E) = 1 < 2 = i(K)\)). -/
theorem threePauliKraus_confusabilitySpan_eq_top :
    confusabilitySpan threePauliKraus = ⊤ := by
  rw [← threePauliKraus_wordSpan_two_eq_top]
  refine le_antisymm (threePauliKraus_wordSpan_two_eq_top.symm ▸ le_top) ?_
  rw [wordSpan, Submodule.span_le]
  rintro _ ⟨w, rfl⟩; dsimp only
  have hprod : evalWord threePauliKraus (List.ofFn w) =
      confusabilityKraus threePauliKraus (w 0, w 1) := by
    simp [evalWord, List.ofFn_succ, confusabilityKraus, threePauliKraus_conjTranspose]
  rw [hprod]; exact Submodule.subset_span ⟨(w 0, w 1), rfl⟩

/-- The three-Pauli qubit channel has zero regularized zero-error classical capacity at
\(n = 1 = q(E) < 2 = i(K)\), resolving the canonical strict-separation witness. -/
theorem threePauliKraus_not_hasRegularizedZeroErrorCapacity :
    ¬ HasRegularizedZeroErrorCapacity (mapLM threePauliKraus) :=
  not_hasRegularizedZeroErrorCapacity_of_confusabilitySpan_eq_top
    threePauliKraus threePauliKraus_confusabilitySpan_eq_top

/-! ### Unitary invariance and codimension-one vanishing -/

/-- Right-multiplying a Kraus family by a unitary matrix preserves \(k\)-shot zero-error
transmission. -/
theorem hasKShotZeroErrorBit_rightMul_unitary {ι : Type*} [Fintype ι]
    (K : ι → Mat) (U : Matrix.unitaryGroup (Fin D) ℂ) (k : ℕ) :
    HasKShotZeroErrorBit k (mapLM K) →
      HasKShotZeroErrorBit k (mapLM fun i ↦ K i * (U : Mat)) := by
  rintro ⟨ρ₀, ρ₁, h0p, h0t, h1p, h1t, horth⟩
  let Uk : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ := tensorPowMatrix fun _ ↦ (U : Mat)
  have hUU : (U : Mat) * (U : Mat)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hUkUk : Uk * Ukᴴ = 1 := by
    simp only [Uk, tensorPowMatrix_conjTranspose, tensorPowMatrix_mul, hUU, tensorPowMatrix_one]
  have hmap : ∀ X : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ,
      tensorPowLinearMap (mapLM fun i ↦ K i * (U : Mat)) k (Ukᴴ * X * Uk) =
        tensorPowLinearMap (mapLM K) k X := fun X ↦ by
    rw [tensorPowLinearMap_mapLM, tensorPowLinearMap_mapLM]; simp only [mapLM_apply, map_apply]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hf : tensorPowKraus (fun i ↦ K i * (U : Mat)) k f = tensorPowKraus K k f * Uk := by
      simpa only [tensorPowKraus, Uk] using
        (tensorPowMatrix_mul (fun j ↦ K (f j)) (fun _ ↦ (U : Mat))).symm
    rw [hf, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uk Ukᴴ, hUkUk, Matrix.one_mul]
  have htr : ∀ X : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ,
      (Ukᴴ * X * Uk).trace = X.trace := fun X ↦ by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUkUk, Matrix.mul_one]
  refine ⟨Ukᴴ * ρ₀ * Uk, Ukᴴ * ρ₁ * Uk, h0p.conjTranspose_mul_mul_same Uk,
    htr ρ₀ ▸ h0t, h1p.conjTranspose_mul_mul_same Uk, htr ρ₁ ▸ h1t, ?_⟩
  rw [hmap ρ₀, hmap ρ₁]; exact horth

/-- **Codimension-at-most-one regularized zero-error vanishing (all dimensions).**
If a trace-preserving Kraus family \(K\) on \(M_D(\mathbb{C})\) has confusability span of
dimension at least \(D^2 - 1\), then \(E_K\) has zero regularized zero-error classical capacity:
\(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_codim_le_one {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K)
    (hdim : D ^ 2 - 1 ≤ Module.finrank ℂ (confusabilitySpan K)) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  let B := Matrix.traceBilinForm (Fin D)
  let W := confusabilitySpan K
  have hNondeg : B.Nondegenerate := Matrix.traceBilinForm_nondegenerate
  have hRefl : B.IsRefl := traceBilinForm_isRefl
  have hfinOrth : Module.finrank ℂ (B.orthogonal W) ≤ 1 := by
    have h1 := LinearMap.BilinForm.finrank_orthogonal hNondeg W
    have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
    dsimp only [W] at h1 ⊢; omega
  have hgen : ∃ H : Mat, H.IsHermitian ∧ B.orthogonal W ≤ ℂ ∙ H := by
    by_cases hbot : B.orthogonal W = ⊥
    · exact ⟨0, Matrix.isHermitian_zero, hbot ▸ bot_le⟩
    · obtain ⟨Z, hZmem, hZne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨H, hHmem, hHH, hHne⟩ :=
        exists_hermitian_ne_zero_of_mem_orthogonal_confusabilitySpan K hZmem hZne
      have hle : ℂ ∙ H ≤ B.orthogonal W :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hHmem)
      have hfinH : Module.finrank ℂ (ℂ ∙ H) = 1 := finrank_span_singleton (K := ℂ) hHne
      exact ⟨H, hHH, (Submodule.eq_of_le_of_finrank_le hle (hfinH.symm ▸ hfinOrth)).symm.le⟩
  obtain ⟨H, hH, hleH⟩ := hgen
  let U : Matrix.unitaryGroup (Fin D) ℂ := hH.eigenvectorUnitary
  let Um : Mat := U
  have hUhU : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  let KU : ι → Mat := fun i ↦ K i * Um
  have hTPU : IsTP KU := by
    unfold IsTP
    calc ∑ i : ι, (KU i)ᴴ * KU i = Umᴴ * (∑ i : ι, (K i)ᴴ * K i) * Um := by
          simp only [KU, Matrix.conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hTP, Matrix.mul_one, hUhU]
  have hconj_mem : ∀ X ∈ W, Umᴴ * X * Um ∈ confusabilitySpan KU := fun X hX ↦ by
    induction hX using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨⟨i, j⟩, rfl⟩ := hx
        have heq : Umᴴ * confusabilityKraus K (i, j) * Um = confusabilityKraus KU (i, j) := by
          simp [confusabilityKraus, KU, Matrix.mul_assoc]
        exact heq ▸ Submodule.subset_span ⟨(i, j), rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy =>
        simp only [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    | smul c _ _ hx =>
        simp only [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  have hdiagH : Umᴴ * H * Um = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have h1 := congrArg (fun M ↦ Umᴴ * M * Um) (show H =
      Um * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Umᴴ by
        simpa only [Um, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hH.spectral_theorem)
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ Um, hUhU,
      Matrix.one_mul, Matrix.mul_one] using h1
  have hoffU : ∀ a b : Fin D, a ≠ b →
      Matrix.single a b (1 : ℂ) ∈ confusabilitySpan KU := by
    intro a b hab
    have hmemW : Um * Matrix.single a b (1 : ℂ) * Umᴴ ∈ W := by
      rw [← LinearMap.BilinForm.orthogonal_orthogonal hNondeg hRefl W,
        LinearMap.BilinForm.mem_orthogonal_iff]
      intro Z hZ
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hleH hZ)
      rw [Matrix.traceBilinForm_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have htr0 : (H * (Um * Matrix.single a b (1 : ℂ) * Umᴴ)).trace = 0 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Umᴴ H, ← Matrix.mul_assoc (Umᴴ * H), hdiagH,
          Matrix.trace_mul_single, MulOpposite.op_one, one_smul,
          Matrix.diagonal_apply_ne _ hab.symm]
      rw [htr0, mul_zero]
    have hrec : Umᴴ * (Um * Matrix.single a b (1 : ℂ) * Umᴴ) * Um =
        Matrix.single a b (1 : ℂ) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ Um, hUhU,
        Matrix.one_mul, Matrix.mul_one]
    exact hrec ▸ hconj_mem _ hmemW
  rintro ⟨k, _, hbit⟩
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow KU k).mp
      (hasKShotZeroErrorBit_rightMul_unitary K U k hbit)
  obtain ⟨N, hNS, hne⟩ := exists_tensorPow_dotProduct_ne_zero_of_one_mem_of_offDiag_mem
    (one_mem_confusabilitySpan_of_isTP KU hTPU) hoffU hφ hψ
  exact hne (horth N hNS)

/-! ### Shared rank, trace-orthogonality, and multi-shot reshaping helpers -/

/-- Every nonzero complex matrix has rank at least \(1\). -/
lemma one_le_rank_of_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
  exact hM <| Matrix.ext fun a j ↦ by
    have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
    simpa [mulVec_single_one] using congrFun hz a

/-- For \(A, B \in S_1(K)\), the product \(A^\dagger B\) lies in the confusability span \(S(K)\). -/
lemma conjTranspose_mul_mem_confusabilitySpan {ι : Type*} (K : ι → Mat)
    {A B : Mat} (hA : A ∈ wordSpan K 1) (hB : B ∈ wordSpan K 1) :
    Aᴴ * B ∈ confusabilitySpan K := by
  rw [wordSpan_one] at hA hB
  induction hA using Submodule.span_induction with
  | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hB using Submodule.span_induction with
      | mem _ hy => obtain ⟨j, rfl⟩ := hy; exact Submodule.subset_span ⟨(i, j), rfl⟩
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [Matrix.mul_add]; exact Submodule.add_mem _ h1 h2
      | smul _ _ _ h1 => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ h1
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [conjTranspose_add, Matrix.add_mul]; exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h1 => rw [conjTranspose_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ h1

/-- Dimension complementarity \(\dim_{\mathbb{C}} S(K)^\perp + \dim_{\mathbb{C}} S(K) = D^2\). -/
lemma finrank_orthogonal_confusabilitySpan_add_finrank {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D * D := by
  have h1 := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have h2 : Module.finrank ℂ Mat = D * D := by rw [Module.finrank_matrix]; simp
  have h3 := Submodule.finrank_le (confusabilitySpan K)
  omega

/-- Squared form of `finrank_orthogonal_confusabilitySpan_add_finrank`:
\(\dim_{\mathbb{C}} S(K)^\perp + \dim_{\mathbb{C}} S(K) = D^2\). -/
lemma finrank_orthogonal_confusabilitySpan_add_finrank_sq {ι : Type*} (K : ι → Mat) :
    Module.finrank ℂ ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) +
      Module.finrank ℂ (confusabilitySpan K) = D ^ 2 := by
  simpa [sq] using finrank_orthogonal_confusabilitySpan_add_finrank K

/-- Trace pairing of \(A^\dagger B\) against a rank-one outer product \(|u\rangle\langle v|\). -/
lemma trace_conjTranspose_mul_mul_vecMulVec (A B : Mat) (u v : Fin D → ℂ) :
    (Aᴴ * B * vecMulVec u (star v)).trace = dotProduct (star (A *ᵥ v)) (B *ᵥ u) := by
  rw [Matrix.trace_mul_comm, Matrix.trace_vecMulVec_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

/-- No linear map can transmit a zero-error bit in zero channel uses. -/
lemma not_hasKShotZeroErrorBit_zero (E : Mat →ₗ[ℂ] Mat) :
    ¬ HasKShotZeroErrorBit 0 E := by
  rintro ⟨ρ₀, ρ₁, _, h0t, _, h1t, horth⟩
  have hmap : ∀ X : Matrix (Fin 0 → Fin D) (Fin 0 → Fin D) ℂ,
      tensorPowLinearMap E 0 X = X := fun X ↦ by
    ext x y
    have hx : x = default := Subsingleton.elim _ _
    have hy : y = default := Subsingleton.elim _ _
    subst hx hy
    change (∑ a : Fin 0 → Fin D, ∑ b : Fin 0 → Fin D, X a b * 1) = X default default
    simp
  rw [hmap, hmap] at horth
  have hmul : (ρ₀ * ρ₁).trace = ρ₀.trace * ρ₁.trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hmul, h0t, h1t, mul_one] at horth
  exact one_ne_zero horth

/-- Reshaping two-copy bipartite vectors into \(D \times D\) matrices turns
\(\langle \varphi \mid (A \otimes B) \mid \psi \rangle\) into
\(\operatorname{tr}(Y^\dagger A X B^T)\). -/
lemma twoShot_trace_eq (φ ψ : (Fin 2 → Fin D) → ℂ) (A B : Mat) :
    ((Matrix.of fun a b ↦ φ ![a, b])ᴴ * A * (Matrix.of fun c d ↦ ψ ![c, d]) * Bᵀ).trace =
      dotProduct (star φ) (tensorPowMatrix ![A, B] *ᵥ ψ) := by
  let e2 : Fin D × Fin D ≃ (Fin 2 → Fin D) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ by ext j; fin_cases j <;> rfl }
  rw [dotProduct, ← e2.sum_comp, Fintype.sum_prod_type]
  simp_rw [Matrix.mulVec, dotProduct, ← e2.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Matrix.of_apply, e2, Equiv.coe_fn_mk, tensorPowMatrix_apply,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext b; rw [Finset.sum_comm]
    arg 2; ext c; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- A two-shot zero-error bit yields nonzero \(D \times D\) witness matrices \(X, Y\) satisfying
\(\operatorname{tr}(Y^\dagger A X B^T) = 0\) for all \(A, B \in S(K)\). -/
lemma exists_reshaped_twoShot_ortho {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∃ X Y : Mat, X ≠ 0 ∧ Y ≠ 0 ∧
      ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
        (Yᴴ * A * X * Bᵀ).trace = 0 := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
  let Y : Mat := Matrix.of fun a b ↦ φ ![a, b]
  let X : Mat := Matrix.of fun c d ↦ ψ ![c, d]
  have hne_of : ∀ f : (Fin 2 → Fin D) → ℂ,
      f ≠ 0 → (Matrix.of fun a b ↦ f ![a, b]) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]
      exact congrFun (congrFun h0 (x 0)) (x 1)
  refine ⟨X, Y, hne_of ψ hψ, hne_of φ hφ, fun A hA B hB ↦ ?_⟩
  exact (twoShot_trace_eq φ ψ A B).trans (horth ![A, B] (fun j ↦ by fin_cases j <;> simpa))

/-- Reshaping \((k+1)\)-copy vectors across the first copy and the remaining \(k\) copies
turns \(\langle \varphi \mid (A \otimes M_0 \otimes \cdots \otimes M_{k-1}) \mid \psi \rangle\)
into \(\operatorname{tr}(Y^\dagger A X B^T)\). -/
lemma succShot_trace_eq {k : ℕ} (e : (Fin k → Fin D) ≃ Fin (D ^ k))
    (φ ψ : (Fin (k + 1) → Fin D) → ℂ) (A : Mat) (M : Fin k → Mat) :
    let Y : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun a t ↦ φ (Fin.cons a (e.symm t))
    let X : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun c s ↦ ψ (Fin.cons c (e.symm s))
    let B : Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ :=
      Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s)
    (Yᴴ * A * X * Bᵀ).trace =
      dotProduct (star φ) (tensorPowMatrix (Fin.cons A M) *ᵥ ψ) := by
  intro Y X B
  let eProd : Fin D × Fin (D ^ k) ≃ (Fin (k + 1) → Fin D) :=
    { toFun := fun p ↦ Fin.cons p.1 (e.symm p.2)
      invFun := fun x ↦ (x 0, e (Fin.tail x))
      left_inv := fun ⟨a, t⟩ ↦ by simp [Fin.tail_cons]
      right_inv := fun x ↦ by simp [Fin.cons_self_tail] }
  rw [dotProduct, ← eProd.sum_comp, Fintype.sum_prod_type]
  simp_rw [Matrix.mulVec, dotProduct, ← eProd.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Matrix.of_apply, eProd, Equiv.coe_fn_mk, tensorPowMatrix_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum, Y, X, B]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext t; rw [Finset.sum_comm]
    arg 2; ext c; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Pairing a rank-one outer product with the transpose of a \(k\)-copy tensor-power matrix. -/
lemma vecMulVec_trace_transpose_eq {k : ℕ} (e : (Fin k → Fin D) ≃ Fin (D ^ k))
    (u w : Fin (D ^ k) → ℂ) (M : Fin k → Mat) :
    let B : Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ :=
      Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s)
    (vecMulVec u w * Bᵀ).trace =
      dotProduct (star fun b ↦ star (u (e b))) (tensorPowMatrix M *ᵥ fun d ↦ w (e d)) := by
  intro B
  rw [dotProduct, ← e.symm.sum_comp]
  simp_rw [Matrix.mulVec, dotProduct, ← e.symm.sum_comp]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, vecMulVec_apply, Pi.star_apply, star_star, Equiv.apply_symm_apply,
    Finset.mul_sum, B]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-! ### Rank, projection, and dimension lemmas -/

/-- The identity matrix on \(\mathbb{C}^D\) has rank \(D\). -/
lemma rank_one_mat : (1 : Mat).rank = D := by
  simpa only [Fintype.card_fin] using (Matrix.rank_one (n := Fin D) (R := ℂ))

/-- A nonzero complex matrix acts nontrivially on some vector. -/
lemma exists_mulVec_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ} (hM : M ≠ 0) :
    ∃ x : Fin n → ℂ, M *ᵥ x ≠ 0 := by
  by_contra hall; push Not at hall; apply hM; ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (hall (Pi.single j 1)) i

/-- If \(A B = 0\), then \(\operatorname{rank}(A) + \operatorname{rank}(B) \le D\). -/
lemma rank_add_le_of_mul_eq_zero {A B : Mat} (h : A * B = 0) :
    A.rank + B.rank ≤ D := by
  have hle : LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hB : B.rank ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    simpa only [Matrix.finrank_range_mulVecLin] using Submodule.finrank_mono hle
  rw [← Matrix.finrank_range_mulVecLin A]
  omega

/-- The complementary idempotent \(1 - P\) has rank \(D - \operatorname{rank}(P)\). -/
lemma rank_one_sub_idem {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    (hPidem : P * P = P) : (1 - P).rank = D - P.rank := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v; exact ⟨by rintro ⟨w, rfl⟩; simp [mulVec_sub, mulVec_mulVec, hPidem],
      fun hv ↦ ⟨v, by simp [show P *ᵥ v = 0 from hv]⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  rw [← Matrix.finrank_range_mulVecLin (1 - P), ← Matrix.finrank_range_mulVecLin P, hrange]
  omega

/-- Rank-nullity for a linear map restricted to a finite-dimensional complex submodule. -/
lemma finrank_map_add_inf_ker {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] [Module.Finite ℂ E] (S : Submodule ℂ E) (f : E →ₗ[ℂ] F) :
    Module.finrank ℂ (S.map f) + Module.finrank ℂ (S ⊓ LinearMap.ker f : Submodule ℂ E) =
      Module.finrank ℂ S := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rwa [show LinearMap.range (f.domRestrict S) = S.map f by ext M; simp,
    ← Submodule.finrank_map_subtype_eq S (LinearMap.ker (f.domRestrict S)),
    show (LinearMap.ker (f.domRestrict S)).map S.subtype =
      (S ⊓ LinearMap.ker f : Submodule ℂ E) by ext M; simp [and_comm]] at hrn

/-- If an idempotent \(P\) contains every column of \(Z\) in its range, then \(P Z = Z\). -/
lemma proj_mul_eq_self_of_col_mem_range {D : ℕ} {P Z : Matrix (Fin D) (Fin D) ℂ}
    (hPidem : P * P = P) (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) : P * Z = Z := by
  ext i j; obtain ⟨v, hv⟩ := hcol j
  exact congrFun (show P *ᵥ Z.col j = Z.col j by
    rw [← hv, mulVecLin_apply, mulVec_mulVec, hPidem]) i

/-- Two complex matrix subspaces exchanged by conjugate transpose have equal complex dimension. -/
lemma finrank_eq_of_conjTranspose_iff {D : ℕ} {U V : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hUV : ∀ M, M ∈ U → Mᴴ ∈ V) (hVU : ∀ M, M ∈ V → Mᴴ ∈ U) :
    Module.finrank ℂ V = Module.finrank ℂ U := by
  let e : U ≃ₗ[ℝ] V :=
    { toFun := fun x ↦ ⟨x.valᴴ, hUV x.val x.property⟩
      invFun := fun y ↦ ⟨y.valᴴ, hVU y.val y.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (conjTranspose_add _ _)
      map_smul' := fun r x ↦ Subtype.ext (by
        change ((r : ℂ) • x.val)ᴴ = (r : ℂ) • x.valᴴ; simp [conjTranspose_smul])
      left_inv := fun _ ↦ Subtype.ext (conjTranspose_conjTranspose _)
      right_inv := fun _ ↦ Subtype.ext (conjTranspose_conjTranspose _) }
  have h1 := Module.finrank_mul_finrank ℝ ℂ U; have h2 := Module.finrank_mul_finrank ℝ ℂ V
  have h3 := e.finrank_eq; rw [Complex.finrank_real_complex] at h1 h2; omega

/-- If \(A P = 0\) and \(\operatorname{rank}(A) = \operatorname{rank}(1 - P)\), then \(A\) is
injective on \(\operatorname{ran}(1 - P)\). -/
lemma inj_on_range_of_mul_proj_zero_rank {D : ℕ}
    {P A : Matrix (Fin D) (Fin D) ℂ} (hAP : A * P = 0) (hArank : A.rank = (1 - P).rank) :
    ∀ v ∈ LinearMap.range (1 - P).mulVecLin, A *ᵥ v = 0 → v = 0 := by
  set Q : Matrix (Fin D) (Fin D) ℂ := 1 - P
  have hAQ : A * Q = A := by simp [Q, Matrix.mul_sub, hAP]
  let g := A.mulVecLin.domRestrict (LinearMap.range Q.mulVecLin)
  have hgran : LinearMap.range g = LinearMap.range A.mulVecLin := by
    ext y; exact ⟨by rintro ⟨⟨v, _⟩, rfl⟩; exact ⟨v, rfl⟩,
      by rintro ⟨v, rfl⟩; exact ⟨⟨Q *ᵥ v, ⟨v, rfl⟩⟩, by simp [g, mulVec_mulVec, hAQ]⟩⟩
  have hgrn := LinearMap.finrank_range_add_finrank_ker g; rw [hgran] at hgrn
  have hker_bot : LinearMap.ker g = ⊥ := Submodule.finrank_eq_zero.mp (by
    rw [Matrix.finrank_range_mulVecLin A, Matrix.finrank_range_mulVecLin Q] at hgrn
    omega)
  intro v hv hAv
  have hm : (⟨v, hv⟩ : LinearMap.range Q.mulVecLin) ∈ LinearMap.ker g := hAv
  rw [hker_bot, Submodule.mem_bot] at hm; exact congrArg Subtype.val hm

end Kraus

end
