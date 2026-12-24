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
public import QICLean.Algebra.Hermitian.HermitianPartSum
public import QICLean.Algebra.Matrix.MatrixRankBaseChange
public import QICLean.Algebra.Hermitian.ProjectionMatrixRange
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

Using this characterization, this file proves that full confusability span
\(S(K) = M_D(\mathbb{C})\) forces \(C_0(E_K) = 0\), resolving the three-Pauli strict-separation
witness at \(n = 1 = q(E) < 2 = i(K)\).

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main definitions

* `Kraus.confusabilityKraus`, `Kraus.confusabilitySpan`: pairwise Kraus products and \(S(K)\).
* `Kraus.gramSpan`: the span of the products \(A^\dagger B\) with \(A, B\) in a matrix space.

## Main results

* `tensorPowMatrix_mul`, `tensorPowMatrix_conjTranspose`, `tensorPowMatrix_conjTranspose_mul`,
  `Kraus.trace_tensorPow_mul_eq_confusability`: Kronecker product identities and the tensor-power
  output overlap identity.
* `Kraus.one_mem_confusabilitySpan_of_isTP`, `Kraus.conjTranspose_mem_confusabilitySpan`,
  `Kraus.exists_hermitian_ne_zero_of_mem_orthogonal_confusabilitySpan`: unitality and adjoint
  closure of \(S(K)\) and \(S(K)^\perp\).
* `Kraus.mem_orthogonal_confusabilitySpan_iff`: \(Z \in S(K)^\perp\) if and only if
  \(\operatorname{tr}(A^\dagger B Z) = 0\) for all \(A, B \in S_1(K)\).
* `Kraus.gramSpan_map`: transport of Gram spans under a linear map.
* `Kraus.hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow`: pure-state confusability-span
  characterization of \(k\)-shot zero-error transmission.
* `Kraus.not_hasRegularizedZeroErrorCapacity_of_confusabilitySpan_eq_top`,
  `Kraus.threePauliKraus_not_hasRegularizedZeroErrorCapacity`: full confusability-span vanishing
  and resolution of the three-Pauli witness at \(n = 1 = q(E) < 2 = i(K)\).
* `Kraus.finrank_map_add_inf_ker`, `Kraus.finrank_map_of_inj`,
  `Kraus.finrank_map_of_forall_eq_zero`: dimension counts for the image of a subspace.
* `Kraus.exists_orthProj_onto_submodule` and the lemmas after it: orthogonal projections with a
  prescribed range or kernel, and the matrices that they fix or annihilate.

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
    {X : Mat} (hX : X ∈ confusabilitySpan K) : Xᴴ ∈ confusabilitySpan K :=
  Matrix.conjTranspose_mem_of_mem_span (by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Submodule.subset_span ⟨(j, i), by simp [confusabilityKraus]⟩) hX

/-- Multiplying every Kraus operator by \(R\) on the right maps \(X \in S(K)\) to
\(R^\dagger X R\). -/
theorem conjTranspose_mul_mul_mem_confusabilitySpan {ι : Type*} (K : ι → Mat) (R : Mat)
    {X : Mat} (hX : X ∈ confusabilitySpan K) :
    Rᴴ * X * R ∈ confusabilitySpan fun i ↦ K i * R := by
  have h : (confusabilitySpan K).map (LinearMap.mulRight ℂ R ∘ₗ LinearMap.mulLeft ℂ Rᴴ) ≤
      confusabilitySpan fun i ↦ K i * R := by
    rw [confusabilitySpan, Submodule.map_span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Submodule.subset_span ⟨(i, j), by
      simp [confusabilityKraus, Matrix.mul_assoc]⟩
  exact h ⟨X, hX, rfl⟩

/-- The span of the products \(A^\dagger B\) of two elements of a subspace of matrices. -/
abbrev gramSpan {m n : Type*} [Fintype m] (V : Submodule ℂ (Matrix m n ℂ)) :
    Submodule ℂ (Matrix n n ℂ) :=
  Submodule.span ℂ {X | ∃ A ∈ V, ∃ B ∈ V, X = Aᴴ * B}

/-- The Gram span is closed under conjugate transpose. -/
theorem conjTranspose_mem_gramSpan {m n : Type*} [Fintype m] {V : Submodule ℂ (Matrix m n ℂ)}
    {X : Matrix n n ℂ} (hX : X ∈ gramSpan V) : Xᴴ ∈ gramSpan V :=
  Matrix.conjTranspose_mem_of_mem_span (by
    rintro _ ⟨A, hA, B, hB, rfl⟩
    exact Submodule.subset_span ⟨B, hB, A, hA, by simp⟩) hX

/-- If \(\varphi(A)^\dagger \varphi(B) = \psi(A^\dagger B)\) for all \(A, B\), then the Gram span of
\(\varphi(V)\) is the image under \(\psi\) of the Gram span of \(V\). -/
theorem gramSpan_map {m n m' n' : Type*} [Fintype m] [Fintype m']
    (φ : Matrix m n ℂ →ₗ[ℂ] Matrix m' n' ℂ) (ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n' n' ℂ)
    (h : ∀ A B, (φ A)ᴴ * φ B = ψ (Aᴴ * B)) (V : Submodule ℂ (Matrix m n ℂ)) :
    gramSpan (V.map φ) = (gramSpan V).map ψ := by
  rw [gramSpan, gramSpan, Submodule.map_span]
  congr 1
  ext X
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
    exact ⟨Aᴴ * B, ⟨A, hA, B, hB, rfl⟩, (h A B).symm⟩
  · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩
    exact ⟨φ A, ⟨A, hA, rfl⟩, φ B, ⟨B, hB, rfl⟩, (h A B).symm⟩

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
      H.IsHermitian ∧ H ≠ 0 :=
  exists_isHermitian_mem_ne_zero
    (fun _ ↦ conjTranspose_mem_orthogonal_confusabilitySpan K) hZ hZne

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

/-! ### Shared rank, trace-orthogonality, and multi-shot reshaping helpers -/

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

/-- A matrix \(Z\) lies in \(S(K)^\perp\) if and only if \(\operatorname{tr}(A^\dagger B Z) = 0\)
for all \(A, B \in S_1(K)\). -/
lemma mem_orthogonal_confusabilitySpan_iff {ι : Type*} (K : ι → Mat) {Z : Mat} :
    Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K) ↔
      ∀ A ∈ wordSpan K 1, ∀ B ∈ wordSpan K 1, (Aᴴ * B * Z).trace = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h A hA B hB ↦ h _ (conjTranspose_mul_mem_confusabilitySpan K hA hB), fun h ↦ ?_⟩
  have hle : confusabilitySpan K ≤ LinearMap.ker ((Matrix.traceBilinForm (Fin D)).flip Z) := by
    rw [confusabilitySpan, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have hK (l : ι) : K l ∈ wordSpan K 1 := by
      rw [wordSpan_one]; exact Submodule.subset_span ⟨l, rfl⟩
    exact h _ (hK i) _ (hK j)
  exact fun X hX ↦ hle hX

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

/-- The complementary idempotent \(1 - P\) has rank \(D - \operatorname{rank}(P)\). -/
lemma rank_one_sub_idem {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    (hPidem : P * P = P) : (1 - P).rank = D - P.rank := by
  have h := Matrix.rank_add_rank_one_sub hPidem
  rw [Fintype.card_fin] at h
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

/-- An injective linear map preserves the dimension of every submodule. -/
lemma finrank_map_of_inj {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] (f : E →ₗ[ℂ] F) (hf : Function.Injective f) (S : Submodule ℂ E) :
    Module.finrank ℂ (S.map f) = Module.finrank ℂ S :=
  (Submodule.equivMapOfInjective f hf S).finrank_eq.symm

/-- A linear map that is injective on a submodule preserves its dimension. -/
lemma finrank_map_of_forall_eq_zero {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] [Module.Finite ℂ E] (f : E →ₗ[ℂ] F) (S : Submodule ℂ E)
    (h : ∀ x ∈ S, f x = 0 → x = 0) : Module.finrank ℂ (S.map f) = Module.finrank ℂ S := by
  rw [← finrank_map_add_inf_ker S f,
    (Submodule.eq_bot_iff _).2 fun x (hx : x ∈ S ⊓ LinearMap.ker f) ↦ h x hx.1 hx.2,
    finrank_bot, add_zero]

/-- Rank-nullity for a matrix \(B\) restricted to the range of \(X\). -/
lemma rank_mul_add_finrank_range_inf_ker {m n p : ℕ} (B : Matrix (Fin m) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin p) ℂ) :
    (B * X).rank + Module.finrank ℂ (LinearMap.range X.mulVecLin ⊓ LinearMap.ker B.mulVecLin :
      Submodule ℂ (Fin n → ℂ)) = X.rank := by
  have h := finrank_map_add_inf_ker (LinearMap.range X.mulVecLin) B.mulVecLin
  rwa [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, Matrix.finrank_range_mulVecLin,
    Matrix.finrank_range_mulVecLin] at h

/-- If \(P Z = Z\) and \(A Z = 0\), then
\(\operatorname{rank}(A P) + \operatorname{rank}(Z) \le \operatorname{rank}(P)\). -/
lemma rank_mul_add_rank_le_of_mul_eq_zero {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {P : Matrix (Fin n) (Fin n) ℂ} {Z : Matrix (Fin n) (Fin p) ℂ} (hPZ : P * Z = Z)
    (hAZ : A * Z = 0) : (A * P).rank + Z.rank ≤ P.rank := by
  rw [← rank_mul_add_finrank_range_inf_ker A P, ← finrank_range_mulVecLin Z]
  refine Nat.add_le_add_left (Submodule.finrank_mono (le_inf ?_ ?_)) _
  · rw [← hPZ, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, hAZ, mulVecLin_zero]

/-- If \(A P = 0\), then \(\operatorname{rank}(A) \le \operatorname{rank}(1 - P)\). -/
lemma rank_le_rank_one_sub_of_mul_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {P : Matrix (Fin n) (Fin n) ℂ} (h : A * P = 0) : A.rank ≤ (1 - P).rank :=
  calc A.rank = (A * (1 - P)).rank := by rw [Matrix.mul_sub, h, Matrix.mul_one, sub_zero]
    _ ≤ (1 - P).rank := rank_mul_le_right A (1 - P)

/-- If an idempotent \(P\) contains every column of \(Z\) in its range, then \(P Z = Z\). -/
lemma proj_mul_eq_self_of_col_mem_range {D N : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    {Z : Matrix (Fin D) (Fin N) ℂ} (hPidem : P * P = P)
    (hcol : ∀ j, Z.col j ∈ LinearMap.range P.mulVecLin) : P * Z = Z := by
  ext i j; obtain ⟨v, hv⟩ := hcol j
  exact congrFun (show P *ᵥ Z.col j = Z.col j by
    rw [← hv, mulVecLin_apply, mulVec_mulVec, hPidem]) i

/-- If the range of an idempotent \(P_0\) contains \(\operatorname{ran} P \cap \ker B\), then
\(P Z = Z\) and \(B Z = 0\) imply \(P_0 Z = Z\). -/
lemma proj_mul_eq_self_of_range_inf_ker_le {D N m : ℕ} {P₀ P : Matrix (Fin D) (Fin D) ℂ}
    {B : Matrix (Fin m) (Fin D) ℂ} (hP₀ : P₀ * P₀ = P₀)
    (hr : LinearMap.range P.mulVecLin ⊓ LinearMap.ker B.mulVecLin ≤ LinearMap.range P₀.mulVecLin)
    {Z : Matrix (Fin D) (Fin N) ℂ} (hPZ : P * Z = Z) (hBZ : B * Z = 0) : P₀ * Z = Z :=
  proj_mul_eq_self_of_col_mem_range hP₀ fun j ↦ hr
    ⟨⟨Z.col j, by rw [mulVecLin_apply, ← col_mul_eq_mulVec_col, hPZ]⟩,
      by change B *ᵥ Z.col j = 0; rw [← col_mul_eq_mulVec_col, hBZ]; rfl⟩

/-- **Orthogonal projection onto a complex vector subspace.** Every subspace
\(S \subseteq \mathbb{C}^D\) is the column space of a Hermitian idempotent matrix
\(P \in M_D(\mathbb{C})\) with \(P^\dagger = P\), \(P^2 = P\), and
\(\operatorname{rank}(P) = \dim_{\mathbb{C}} S\). -/
theorem exists_orthProj_onto_submodule (S : Submodule ℂ (Fin D → ℂ)) :
    ∃ P : Mat, Pᴴ = P ∧ P * P = P ∧ P.rank = Module.finrank ℂ S ∧
      LinearMap.range P.mulVecLin = S := by
  obtain ⟨P, hP, hPidem, hPrange⟩ := Matrix.exists_isHermitian_idempotent_range_eq S
  exact ⟨P, hP, hPidem, by rw [← finrank_range_mulVecLin, hPrange], hPrange⟩

/-- Whether \(Z X = 0\) depends only on the range of \(X\). -/
lemma mul_eq_zero_iff_of_range_eq {D : ℕ} {X Y : Matrix (Fin D) (Fin D) ℂ}
    (h : LinearMap.range X.mulVecLin = LinearMap.range Y.mulVecLin)
    (Z : Matrix (Fin D) (Fin D) ℂ) : Z * X = 0 ↔ Z * Y = 0 := by
  have key (X : Matrix (Fin D) (Fin D) ℂ) :
      Z * X = 0 ↔ LinearMap.range X.mulVecLin ≤ LinearMap.ker Z.mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, ← mulVecLin_zero, mulVecLin_injective.eq_iff]
  rw [key, key, h]

/-- Whether \(Z X = X\) depends only on the range of \(X\). -/
lemma mul_eq_self_iff_of_range_eq {D : ℕ} {X Y : Matrix (Fin D) (Fin D) ℂ}
    (h : LinearMap.range X.mulVecLin = LinearMap.range Y.mulVecLin)
    (Z : Matrix (Fin D) (Fin D) ℂ) : Z * X = X ↔ Z * Y = Y := by
  simpa only [sub_mul, one_mul, sub_eq_zero] using mul_eq_zero_iff_of_range_eq h (Z - 1)

section RangeAndKernelProjections

variable {D : ℕ} {B P : Matrix (Fin D) (Fin D) ℂ}

/-- If the range of \(P\) is the kernel of \(B\), then \(B P = 0\). -/
lemma mul_eq_zero_of_range_eq_ker
    (h : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) : B * P = 0 :=
  mulVecLin_injective <| by rw [mulVecLin_mul, mulVecLin_zero, ← LinearMap.range_le_ker_iff, h]

/-- An idempotent \(P\) onto the range of \(B\) satisfies \(P B = B\). -/
lemma proj_mul_eq_self_of_range_eq (hP : P * P = P)
    (h : LinearMap.range P.mulVecLin = LinearMap.range B.mulVecLin) : P * B = B :=
  proj_mul_eq_self_of_col_mem_range hP fun j ↦ h ▸ ⟨Pi.single j 1, by ext a; simp⟩

/-- An idempotent \(P\) onto the kernel of \(B\) fixes every \(Z\) with \(B Z = 0\). -/
lemma proj_mul_eq_self_of_range_eq_ker (hP : P * P = P)
    (h : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    {Z : Matrix (Fin D) (Fin D) ℂ} (hZ : B * Z = 0) : P * Z = Z :=
  proj_mul_eq_self_of_col_mem_range hP fun j ↦ by
    rw [h]; change B *ᵥ Z.col j = 0; rw [← col_mul_eq_mulVec_col, hZ]; rfl

/-- If the range of the orthogonal projection \(P\) is the kernel of \(B\), then \(Z P = Z\)
whenever \(Z B^\dagger = 0\). -/
lemma mul_proj_eq_self_of_range_eq_ker (hPh : Pᴴ = P) (hP : P * P = P)
    (h : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    {Z : Matrix (Fin D) (Fin D) ℂ} (hZ : Z * Bᴴ = 0) : Z * P = Z := by
  simpa [conjTranspose_mul, hPh] using congrArg conjTranspose
    (proj_mul_eq_self_of_range_eq_ker hP h (Z := Zᴴ)
      (by simpa [conjTranspose_mul] using congrArg conjTranspose hZ))

/-- If \(P Z = Z\) and \(Z\) has at least the rank of \(P\), then \(Z\) and \(P\) have the same
range. -/
lemma range_eq_of_mul_eq_self_of_rank_le {Z : Matrix (Fin D) (Fin D) ℂ} (h : P * Z = Z)
    (hr : P.rank ≤ Z.rank) : LinearMap.range Z.mulVecLin = LinearMap.range P.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (by simpa only [finrank_range_mulVecLin] using hr)
  rw [← h, mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- If \(B P = 0\) and the ranks of \(B\) and \(P\) add up to at least \(D\), then the range of
\(P\) is the kernel of \(B\). -/
lemma range_eq_ker_of_mul_eq_zero (h : B * P = 0) (hr : D ≤ B.rank + P.rank) :
    LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, h, mulVecLin_zero]
  · have := rank_add_finrank_ker B
    rw [finrank_range_mulVecLin]
    omega

/-- If the range of \(P\) is the kernel of \(B\), \(B Z = 0\) and \(Z\) has at least the rank of
\(P\), then \(Z\) and \(P\) have the same range. -/
lemma range_eq_of_range_eq_ker_of_rank_le
    (h : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin)
    {Z : Matrix (Fin D) (Fin D) ℂ} (hZ : B * Z = 0) (hr : P.rank ≤ Z.rank) :
    LinearMap.range Z.mulVecLin = LinearMap.range P.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (by simpa only [finrank_range_mulVecLin] using hr)
  rw [h, LinearMap.range_le_ker_iff, ← mulVecLin_mul, hZ, mulVecLin_zero]

/-- The kernel of \(Z \mapsto Z B\) depends only on the range of \(B\). -/
lemma ker_mulRight_eq_of_range_eq (h : LinearMap.range P.mulVecLin = LinearMap.range B.mulVecLin) :
    LinearMap.ker (LinearMap.mulRight ℂ P) = LinearMap.ker (LinearMap.mulRight ℂ B) :=
  Submodule.ext fun Z ↦ mul_eq_zero_iff_of_range_eq h Z

/-- Matrices with equal ranges have equal rank. -/
lemma rank_eq_of_range_eq (h : LinearMap.range P.mulVecLin = LinearMap.range B.mulVecLin) :
    P.rank = B.rank := by
  rw [← finrank_range_mulVecLin, h, finrank_range_mulVecLin]

/-- If the range of \(P\) is the kernel of \(B\), their ranks add up to the dimension. -/
lemma rank_add_rank_of_range_eq_ker
    (h : LinearMap.range P.mulVecLin = LinearMap.ker B.mulVecLin) : B.rank + P.rank = D := by
  rw [← finrank_range_mulVecLin P, h, Matrix.rank_add_finrank_ker]

/-- If the Hermitian matrix \(P\) and \(B\) have the same range, then \(B^\dagger A = 0\) if and
only if \(P A = 0\). -/
lemma ker_mulLeft_conjTranspose_eq_of_range_eq (hP : Pᴴ = P)
    (h : LinearMap.range P.mulVecLin = LinearMap.range B.mulVecLin) :
    LinearMap.ker (LinearMap.mulLeft ℂ Bᴴ) = LinearMap.ker (LinearMap.mulLeft ℂ P) := by
  ext A
  simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply]
  rw [← conjTranspose_eq_zero (M := Bᴴ * A), ← conjTranspose_eq_zero (M := P * A),
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hP,
    mul_eq_zero_iff_of_range_eq h]

end RangeAndKernelProjections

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

/-- In a space \(W\) closed under adjoints, the matrices with \(Z B^\dagger = 0\) and those with
\(B Z = 0\) form spaces of equal dimension. -/
lemma finrank_inf_ker_mulRight_conjTranspose {D : ℕ} {W : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hW : ∀ Z ∈ W, Zᴴ ∈ W) (B : Matrix (Fin D) (Fin D) ℂ) :
    Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulRight ℂ Bᴴ) :
        Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) =
      Module.finrank ℂ (W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ B) :
        Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) :=
  finrank_eq_of_conjTranspose_iff
    (fun Z hZ ↦ ⟨hW Z hZ.1, by
      change Zᴴ * Bᴴ = 0
      rw [← conjTranspose_mul, show B * Z = 0 from hZ.2, conjTranspose_zero]⟩)
    fun Z hZ ↦ ⟨hW Z hZ.1, by
      change B * Zᴴ = 0
      simpa [conjTranspose_mul] using congrArg conjTranspose (show Z * Bᴴ = 0 from hZ.2)⟩

/-- If \(A P = 0\) and \(\operatorname{rank}(A) = \operatorname{rank}(1 - P)\), then \(A\) is
injective on \(\operatorname{ran}(1 - P)\). -/
lemma inj_on_range_of_mul_proj_zero_rank {D : ℕ}
    {P A : Matrix (Fin D) (Fin D) ℂ} (hAP : A * P = 0) (hArank : A.rank = (1 - P).rank) :
    ∀ v ∈ LinearMap.range (1 - P).mulVecLin, A *ᵥ v = 0 → v = 0 := by
  intro v hv hAv
  have h := rank_mul_add_finrank_range_inf_ker A (1 - P)
  rw [Matrix.mul_sub, hAP, Matrix.mul_one, sub_zero, hArank, Nat.add_eq_left,
    Submodule.finrank_eq_zero] at h
  exact (Submodule.mem_bot ℂ).1 (h ▸ ⟨hv, hAv⟩)

end Kraus

end
