/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixRankBaseChange
public import QICLean.Algebra.Module.PencilKernel
public import QICLean.Analysis.FunctionalCalculus.SimultaneousCongruence
public import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Block coordinates for an orthogonal pair in a matrix space of constant rank

Let \(K \subseteq M_{2n \times n}(\mathbb{C})\) be a subspace whose nonzero elements all have
rank \(n\), and let \(A_0, A_1 \in K\) be nonzero with \(A_0^\dagger A_1 = 0\). After a unitary
change of the rows and an invertible change \(M\) of the columns, the pair becomes \([I_n; 0]\)
and \([0; P]\) with \(P\) a positive diagonal matrix. The change of coordinates preserves ranks
and carries the Gram span \(T = \operatorname{span}\{A^\dagger B\}\) to \(M^\dagger T M\).

In these coordinates, an element \([U; V] \in K\) for which \(U\) and \(P^{-1} V\) have a common
eigenvector is a combination of \([I_n; 0]\) and \([0; P]\).

The use of these results for zero-error capacities is described in
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.eq_smul_of_common_eigenvector`: the common-eigenvector obstruction.
* `Kraus.rank_hypotheses_transport`: transport of ranks and Gram spans along the maps
  \(A \mapsto W A R\) with an isometry \(W\) and an invertible \(R\).
* `Kraus.exists_orthogonal_pair_of_gramSpan_le_finrank`: existence of orthogonal pairs.
* `Kraus.exists_simulDiag_of_orthogonal_fullRank_pair`: simultaneous diagonalization of the Gram
  matrices of an orthogonal pair.
* `Kraus.exists_block_coordinates_of_orthogonal_pair`: the block coordinates.

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Matrix

variable {m₁ m₂ k R : Type*}

/-! ### Linear operations on matrices divided into two blocks of rows -/

lemma fromRows_add [Add R] (A₁ B₁ : Matrix m₁ k R) (A₂ B₂ : Matrix m₂ k R) :
    fromRows A₁ A₂ + fromRows B₁ B₂ = fromRows (A₁ + B₁) (A₂ + B₂) := by
  ext (i | i) j <;> rfl

lemma fromRows_sub [Sub R] (A₁ B₁ : Matrix m₁ k R) (A₂ B₂ : Matrix m₂ k R) :
    fromRows A₁ A₂ - fromRows B₁ B₂ = fromRows (A₁ - B₁) (A₂ - B₂) := by
  ext (i | i) j <;> rfl

lemma smul_fromRows {S : Type*} [SMul S R] (c : S) (A₁ : Matrix m₁ k R) (A₂ : Matrix m₂ k R) :
    c • fromRows A₁ A₂ = fromRows (c • A₁) (c • A₂) := by
  ext (i | i) j <;> rfl

lemma fromRows_eq_zero_iff [Semiring R] {A₁ : Matrix m₁ k R} {A₂ : Matrix m₂ k R} :
    fromRows A₁ A₂ = 0 ↔ A₁ = 0 ∧ A₂ = 0 := by
  rw [← fromRows_zero, fromRows_ext_iff]

lemma fromRows_mulVec_eq_zero_iff [Fintype k] [Semiring R]
    {A₁ : Matrix m₁ k R} {A₂ : Matrix m₂ k R} {v : k → R} :
    fromRows A₁ A₂ *ᵥ v = 0 ↔ A₁ *ᵥ v = 0 ∧ A₂ *ᵥ v = 0 := by
  rw [fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]

/-- The Gram product of two matrices divided into blocks of rows. -/
lemma conjTranspose_fromRows_mul_fromRows [Fintype m₁] [Fintype m₂] [Semiring R]
    [StarRing R] {l : Type*} (A₁ : Matrix m₁ k R) (A₂ : Matrix m₂ k R) (B₁ : Matrix m₁ l R)
    (B₂ : Matrix m₂ l R) :
    (fromRows A₁ A₂)ᴴ * fromRows B₁ B₂ = A₁ᴴ * B₁ + A₂ᴴ * B₂ := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

end Matrix

namespace Kraus

variable {n : ℕ} {m m' : Type*}

/-- The Gram product of two elements of \(K\) in block form lies in the Gram span of \(K\). -/
lemma fromRows_gram_mem {m₁ m₂ k : Type*} [Fintype m₁] [Fintype m₂]
    {K : Submodule ℂ (Matrix (m₁ ⊕ m₂) k ℂ)} {U₁ U₂ : Matrix m₁ k ℂ} {V₁ V₂ : Matrix m₂ k ℂ}
    (h₁ : fromRows U₁ V₁ ∈ K) (h₂ : fromRows U₂ V₂ ∈ K) :
    U₁ᴴ * U₂ + V₁ᴴ * V₂ ∈ gramSpan K :=
  Submodule.subset_span ⟨_, h₁, _, h₂, (conjTranspose_fromRows_mul_fromRows U₁ V₁ U₂ V₂).symm⟩

/-- A matrix with \(n\) columns and rank \(n\) acts injectively. -/
lemma mulVecLin_injective_of_rank_eq {A : Matrix m (Fin n) ℂ} (hA : A.rank = n) :
    Function.Injective A.mulVecLin := by
  have h := Matrix.rank_add_finrank_ker A
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

/-- **Common-eigenvector obstruction.** Let the nonzero elements of
\(K \subseteq M_{2n \times n}(\mathbb{C})\) have rank \(n\), and let \([I_n; 0], [0; D] \in K\). If
\([U; V] \in K\) and \(Uv = \mu v\), \(Vv = \nu D v\) for some \(v \ne 0\), then \(U = \mu I_n\) and
\(V = \nu D\). -/
theorem eq_smul_of_common_eigenvector {K : Submodule ℂ (Matrix (Fin n ⊕ Fin n) (Fin n) ℂ)}
    (hrank : ∀ A ∈ K, A ≠ 0 → A.rank = n) {D U V : Matrix (Fin n) (Fin n) ℂ}
    (h₀ : fromRows 1 0 ∈ K) (h₁ : fromRows 0 D ∈ K) (hUV : fromRows U V ∈ K)
    {v : Fin n → ℂ} (hv : v ≠ 0) {μ ν : ℂ} (hU : U *ᵥ v = μ • v) (hV : V *ᵥ v = ν • D *ᵥ v) :
    U = μ • 1 ∧ V = ν • D := by
  have hmem : fromRows (U - μ • 1) (V - ν • D) ∈ K := by
    have h := K.sub_mem (K.sub_mem hUV (K.smul_mem μ h₀)) (K.smul_mem ν h₁)
    simpa [smul_fromRows, fromRows_sub] using h
  by_contra hne
  have hinj := mulVecLin_injective_of_rank_eq <| hrank _ hmem fun h ↦
    hne ((fromRows_eq_zero_iff.mp h).imp sub_eq_zero.mp sub_eq_zero.mp)
  refine hv (hinj ?_)
  rw [mulVecLin_apply, map_zero, fromRows_mulVec_eq_zero_iff]
  simp [sub_mulVec, smul_mulVec, hU, hV]

/-! ### Transport by an isometry on the left and an invertible matrix on the right -/

section Transport

variable [Fintype m] [DecidableEq m] [Fintype m'] {W : Matrix m' m ℂ}
  {R S : Matrix (Fin n) (Fin n) ℂ}

/-- For an isometry \(W\), the map \(A \mapsto W A R\) changes Gram products by the congruence
with \(R\). -/
lemma conjTranspose_rectTwoSidedMul_mul (hW : Wᴴ * W = 1) (A B : Matrix m (Fin n) ℂ) :
    (rectTwoSidedMul W R A)ᴴ * rectTwoSidedMul W R B = Rᴴ * (Aᴴ * B) * R := by
  change (W * A * R)ᴴ * (W * B * R) = _
  calc (W * A * R)ᴴ * (W * B * R) = Rᴴ * Aᴴ * (Wᴴ * W) * B * R := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- For an isometry \(W\) and an invertible \(R\), the map \(A \mapsto W A R\) preserves
ranks. -/
lemma rank_rectTwoSidedMul (hW : Wᴴ * W = 1) (hRS : R * S = 1) (A : Matrix m (Fin n) ℂ) :
    (rectTwoSidedMul W R A).rank = A.rank :=
  rank_mul_mul_eq_of_mul_eq_one hW hRS A

lemma rectTwoSidedMul_injective (hW : Wᴴ * W = 1) (hRS : R * S = 1) :
    Function.Injective (rectTwoSidedMul W R) := by
  refine (injective_iff_map_eq_zero _).mpr fun A hA ↦ ?_
  by_contra hne
  have := one_le_rank_of_ne_zero hne
  rw [← rank_rectTwoSidedMul hW hRS, hA, rank_zero] at this
  omega

/-- For an isometry \(W\) and an invertible \(R\), the map \(A \mapsto W A R\) preserves the
dimension of a subspace, a constant rank, a bound for the dimension of the Gram span, and a lower
bound for the ranks in the Gram span. -/
theorem rank_hypotheses_transport (hW : Wᴴ * W = 1) (hRS : R * S = 1)
    {K : Submodule ℂ (Matrix m (Fin n) ℂ)} (hrank : ∀ A ∈ K, A ≠ 0 → A.rank = n) {s : ℕ}
    (hs : ∀ X ∈ gramSpan K, X ≠ 0 → s ≤ X.rank) :
    Module.finrank ℂ (K.map (rectTwoSidedMul W R)) = Module.finrank ℂ K ∧
      (∀ A ∈ K.map (rectTwoSidedMul W R), A ≠ 0 → A.rank = n) ∧
      Module.finrank ℂ (gramSpan (K.map (rectTwoSidedMul W R))) ≤
        Module.finrank ℂ (gramSpan K) ∧
      ∀ X ∈ gramSpan (K.map (rectTwoSidedMul W R)), X ≠ 0 → s ≤ X.rank := by
  have hgram := gramSpan_map (rectTwoSidedMul W R) (rectTwoSidedMul Rᴴ R)
    (conjTranspose_rectTwoSidedMul_mul hW) K
  have hSR : Sᴴ * Rᴴ = 1 := by rw [← conjTranspose_mul, hRS, conjTranspose_one]
  refine ⟨finrank_map_of_inj _ (rectTwoSidedMul_injective hW hRS) K, ?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ hne
    rw [rank_rectTwoSidedMul hW hRS]
    exact hrank A hA fun h ↦ hne (by rw [h, map_zero])
  · rw [hgram]
    exact Submodule.finrank_map_le _ _
  · rw [hgram]
    rintro _ ⟨X, hX, rfl⟩ hne
    change s ≤ (Rᴴ * X * R).rank
    rw [rank_mul_mul_eq_of_mul_eq_one hSR hRS]
    exact hs X hX fun h ↦ hne (by rw [h, map_zero])

end Transport

/-! ### Real diagonal matrices -/

/-- A real diagonal matrix in \(M_D(\mathbb{C})\) is self-adjoint. -/
lemma diagonal_conjTranspose_ofReal {D : ℕ} (f : Fin D → ℝ) :
    (diagonal fun j ↦ (f j : ℂ))ᴴ = diagonal fun j ↦ (f j : ℂ) := by
  simp

/-- Left inverse of a real diagonal matrix in \(M_D(\mathbb{C})\) with nonzero entries. -/
lemma diagonal_inv_mul_ofReal {D : ℕ} {f : Fin D → ℝ} (hf : ∀ j, f j ≠ 0) :
    (diagonal fun j ↦ (((f j)⁻¹ : ℝ) : ℂ)) * (diagonal fun j ↦ (f j : ℂ)) =
      (1 : Matrix (Fin D) (Fin D) ℂ) := by
  simp [hf]

/-! ### Orthogonal pairs -/

/-- A matrix space \(K\) of dimension at least \(2\) whose Gram span is not larger than \(K\)
contains nonzero \(A_0, A_1\) with \(A_0^\dagger A_1 = 0\). -/
theorem exists_orthogonal_pair_of_gramSpan_le_finrank {m n : Type*} [Fintype m] [Finite n]
    {K : Submodule ℂ (Matrix m n ℂ)} (hdim : 2 ≤ Module.finrank ℂ K)
    (hgram : Module.finrank ℂ (gramSpan K) ≤ Module.finrank ℂ K) :
    ∃ A₀ ∈ K, ∃ A₁ ∈ K, A₀ ≠ 0 ∧ A₁ ≠ 0 ∧ A₀ᴴ * A₁ = 0 := by
  have : Nontrivial K := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
  obtain ⟨X, hX⟩ := exists_ne (0 : K)
  obtain ⟨Y, hXY⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℂ) (by omega) hX
  let φ : K → K →ₗ[ℂ] gramSpan K := fun X ↦
    { toFun := fun Z ↦ ⟨X.valᴴ * Z.val, Submodule.subset_span ⟨X, X.property, Z, Z.property, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mul_smul _ _ _) }
  obtain ⟨α, β, hαβ, Z, hZ, hZ0⟩ := LinearMap.exists_pencil_kernel hgram (φ X) (φ Y)
  refine ⟨star α • X + star β • Y, (star α • X + star β • Y).property, Z, Z.property, fun h0 ↦ ?_,
    fun h0 ↦ hZ (Subtype.ext h0), ?_⟩
  · have h := LinearIndependent.pair_iff.mp hXY (star α) (star β) (Subtype.ext h0)
    simp only [star_eq_zero] at h
    exact hαβ.elim (· h.1) (· h.2)
  · have h : α • (X.valᴴ * Z.val) + β • (Y.valᴴ * Z.val) = 0 := congrArg Subtype.val hZ0
    simpa [conjTranspose_add, conjTranspose_smul, Matrix.add_mul] using h

/-! ### Block coordinates of an orthogonal pair -/

variable [Fintype m] [DecidableEq m]

/-- **Simultaneous Gram diagonalization of an orthogonal full-rank pair in
\(M_{2n \times n}(\mathbb{C})\).** For injective \(A_0, A_1 \in M_{2n \times n}(\mathbb{C})\) with
\(A_0^\dagger A_1 = 0\) there are an invertible \(M \in M_n(\mathbb{C})\) and a positive
vector \(p\) such that \(C_0 = A_0 M\) and \(C_1 = A_1 M \operatorname{diag}(p)^{-1}\) satisfy
\(C_0^\dagger C_0 = C_1^\dagger C_1 = I_n\), \(C_0^\dagger C_1 = 0\) and
\(C_0 C_0^\dagger + C_1 C_1^\dagger = I_{2n}\). -/
theorem exists_simulDiag_of_orthogonal_fullRank_pair (hm : Fintype.card m = n + n)
    {A₀ A₁ : Matrix m (Fin n) ℂ} (h₀ : Function.Injective A₀.mulVecLin)
    (h₁ : Function.Injective A₁.mulVecLin) (h₀₁ : A₀ᴴ * A₁ = 0) :
    ∃ (M Minv : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) (C₀ C₁ : Matrix m (Fin n) ℂ),
      Minv * M = 1 ∧ M * Minv = 1 ∧ (∀ j, 0 < p j) ∧
      A₀ * M = C₀ ∧ A₁ * M = C₁ * diagonal (fun j ↦ (p j : ℂ)) ∧
      C₀ᴴ * C₀ = 1 ∧ C₀ᴴ * C₁ = 0 ∧ C₁ᴴ * C₀ = 0 ∧ C₁ᴴ * C₁ = 1 ∧
      C₀ * C₀ᴴ + C₁ * C₁ᴴ = 1 := by
  obtain ⟨M, Minv, q, hM, hM', hq, hG₀, hG₁⟩ :=
    (PosDef.conjTranspose_mul_self A₀ h₀).exists_simulDiag (PosDef.conjTranspose_mul_self A₁ h₁)
  set p : Fin n → ℝ := fun j ↦ √(q j)
  have hp : ∀ j, 0 < p j := fun j ↦ Real.sqrt_pos.mpr (hq j)
  set P : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ (p j : ℂ)
  set Q : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ (p j : ℂ)⁻¹
  have hQP : Q * P = 1 := by simp [Q, P, diagonal_mul_diagonal, (hp _).ne']
  have hQ : Qᴴ = Q := by simp [Q, diagonal_conjTranspose, Pi.star_def]
  have hPP : (diagonal fun j ↦ (q j : ℂ)) = P * P := by
    simp only [P, diagonal_mul_diagonal, p, ← Complex.ofReal_mul, Real.mul_self_sqrt (hq _).le]
  set C₀ := A₀ * M
  set C₁ := A₁ * M * Q
  have h00 : C₀ᴴ * C₀ = 1 := by
    rw [← hG₀]; simp only [C₀, conjTranspose_mul, Matrix.mul_assoc]
  have h01 : C₀ᴴ * C₁ = 0 := by
    calc C₀ᴴ * C₁ = Mᴴ * (A₀ᴴ * A₁) * M * Q := by
          simp only [C₀, C₁, conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by simp [h₀₁]
  have h10 : C₁ᴴ * C₀ = 0 := by simpa using congrArg conjTranspose h01
  have h11 : C₁ᴴ * C₁ = 1 := by
    calc C₁ᴴ * C₁ = Q * (Mᴴ * (A₁ᴴ * A₁) * M) * Q := by
          simp only [C₁, conjTranspose_mul, Matrix.mul_assoc, hQ]
      _ = (Q * P) * (P * Q) := by rw [hG₁, hPP]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQP, mul_eq_one_comm.mp hQP, Matrix.mul_one]
  refine ⟨M, Minv, p, C₀, C₁, hM, hM', hp, rfl, ?_, h00, h01, h10, h11, ?_⟩
  · rw [Matrix.mul_assoc, hQP, Matrix.mul_one]
  · rw [← fromCols_mul_fromRows, fromCols_mul_fromRows_eq_one_comm
      (Fintype.equivOfCardEq (by simp [hm])), fromRows_mul_fromCols, h00, h01, h10, h11,
      fromBlocks_one]

omit [DecidableEq m] in
/-- **Block coordinates of an orthogonal pair.** Let the nonzero elements of
\(K \subseteq M_{2n \times n}(\mathbb{C})\) have rank \(n\), and let \(A_0, A_1 \in K\) be nonzero
with \(A_0^\dagger A_1 = 0\). Then \(K\) is carried to a space \(K'\) of the same dimension that
contains \([I_n; 0]\) and \([0; \operatorname{diag}(p)]\) with \(p > 0\). Its nonzero elements have
rank \(n\), the dimension of its Gram span is at most that for \(K\), and a lower bound for the
ranks in the Gram span is preserved. -/
theorem exists_block_coordinates_of_orthogonal_pair (hm : Fintype.card m = n + n)
    {K : Submodule ℂ (Matrix m (Fin n) ℂ)} (hrank : ∀ A ∈ K, A ≠ 0 → A.rank = n)
    {A₀ A₁ : Matrix m (Fin n) ℂ} (hA₀ : A₀ ∈ K) (hA₁ : A₁ ∈ K) (hA₀ne : A₀ ≠ 0)
    (hA₁ne : A₁ ≠ 0) (h₀₁ : A₀ᴴ * A₁ = 0) {s : ℕ}
    (hs : ∀ X ∈ gramSpan K, X ≠ 0 → s ≤ X.rank) :
    ∃ (K' : Submodule ℂ (Matrix (Fin n ⊕ Fin n) (Fin n) ℂ)) (p : Fin n → ℝ),
      Module.finrank ℂ K' = Module.finrank ℂ K ∧ (∀ A ∈ K', A ≠ 0 → A.rank = n) ∧
      Module.finrank ℂ (gramSpan K') ≤ Module.finrank ℂ (gramSpan K) ∧
      (∀ X ∈ gramSpan K', X ≠ 0 → s ≤ X.rank) ∧ (∀ j, 0 < p j) ∧
      fromRows 1 0 ∈ K' ∧ fromRows 0 (diagonal fun j ↦ (p j : ℂ)) ∈ K' := by
  classical
  obtain ⟨M, Minv, p, C₀, C₁, -, hM, hp, h0, h1, h00, h01, h10, h11, hsum⟩ :=
    exists_simulDiag_of_orthogonal_fullRank_pair hm
      (mulVecLin_injective_of_rank_eq (hrank A₀ hA₀ hA₀ne))
      (mulVecLin_injective_of_rank_eq (hrank A₁ hA₁ hA₁ne)) h₀₁
  have hW : (fromRows C₀ᴴ C₁ᴴ)ᴴ * fromRows C₀ᴴ C₁ᴴ = 1 := by
    rw [conjTranspose_fromRows_mul_fromRows, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, hsum]
  have hφ : ∀ A, rectTwoSidedMul (fromRows C₀ᴴ C₁ᴴ) M A =
      fromRows (C₀ᴴ * (A * M)) (C₁ᴴ * (A * M)) := fun A ↦ by
    change fromRows C₀ᴴ C₁ᴴ * A * M = _
    rw [Matrix.mul_assoc, fromRows_mul]
  obtain ⟨hdim, hrank', hT, hs'⟩ := rank_hypotheses_transport hW hM hrank hs
  refine ⟨_, p, hdim, hrank', hT, hs', hp, ⟨A₀, hA₀, ?_⟩, ⟨A₁, hA₁, ?_⟩⟩
  · rw [hφ, h0, h00, h10]
  · rw [hφ, h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h01, h11, Matrix.zero_mul, Matrix.one_mul]

end Kraus

end
