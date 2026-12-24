/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.RankOneFactorization
public import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Bilinear span bounds and rank-one matrices in spaces of small codimension

Consequences of the determinantal dimension bound for spaces of matrices all of whose nonzero
elements have large rank.

## Main results

* `Kraus.finrank_bilinear_mulVec_span_ge`: the span of the vectors \(A v\), \(A \in U\),
  \(v \in F\), has dimension at least \(\dim U + \dim F - 1\) when every nonzero element of
  \(U\) is injective on \(F\).
* `Kraus.finrank_bilinear_matrix_span_ge_of_flag`, `Kraus.finrank_mulSpan_ge_of_two_drops`: lower
  bounds for the span of the products \(A M\) from a flag of vectors.
* `Kraus.exists_vecMulVec_mem_of_finrank_ge`: a space of matrices \(R C Q\) of small codimension
  contains \(a b^\dagger\) for one \(b \ne 0\) and all \(a\) in a large space.
* `Kraus.finrank_add_finrank_add_finrank_le_of_star_dotProduct_eq_zero`: the dimension bound that
  such a space of rank-one matrices gives for two spaces of matrices.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Orthogonal subspaces and rank-one matrices -/

/-- If \(S\) and \(T\) lie in a space \(E\) and every vector of \(S\) is orthogonal to every
vector of \(T\), then \(\dim_{\mathbb{C}} S + \dim_{\mathbb{C}} \operatorname{span}_{\mathbb{C}} T
\le \dim_{\mathbb{C}} E\). -/
lemma finrank_add_finrank_span_le_of_star_dotProduct_eq_zero {n : ℕ}
    {S E : Submodule ℂ (Fin n → ℂ)} {T : Set (Fin n → ℂ)} (hS : S ≤ E) (hT : T ⊆ E)
    (h : ∀ s ∈ S, ∀ t ∈ T, star s ⬝ᵥ t = 0) :
    Module.finrank ℂ S + Module.finrank ℂ (Submodule.span ℂ T) ≤ Module.finrank ℂ E := by
  have hinf : S ⊓ Submodule.span ℂ T = ⊥ := (Submodule.eq_bot_iff _).2 fun v ⟨hvS, hvT⟩ ↦ by
    refine dotProduct_star_self_eq_zero.1 ?_
    have hv : ∀ t ∈ Submodule.span ℂ T, star v ⬝ᵥ t = 0 := fun t ht ↦ by
      induction ht using Submodule.span_induction with
      | mem t ht => exact h v hvS t ht
      | zero => exact dotProduct_zero _
      | add _ _ _ _ h₁ h₂ => rw [dotProduct_add, h₁, h₂, add_zero]
      | smul _ _ _ h₁ => rw [dotProduct_smul, h₁, smul_zero]
    exact hv v hvT
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℂ T)
  rw [hinf, finrank_bot, add_zero] at hsum
  exact hsum.symm.trans_le (Submodule.finrank_mono (sup_le hS (Submodule.span_le.2 hT)))

/-- A rank-one matrix \(Z\) with \(R Z = Z = Z Q\), \(Q\) Hermitian, has the form
\(a b^\dagger\) with \(R a = a\) and \(Q b = b\). -/
lemma exists_eq_vecMulVec_star_of_rank_eq_one {R Q Z : Mat} (hQh : Qᴴ = Q) (hRZ : R * Z = Z)
    (hZQ : Z * Q = Z) (hZ : Z.rank = 1) :
    ∃ a b : Fin D → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ R *ᵥ a = a ∧ Q *ᵥ b = b ∧ Z = vecMulVec a (star b) := by
  obtain ⟨a, w, ha, hw, rfl⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one Z hZ
  rw [mul_vecMulVec, ← sub_eq_zero, ← sub_vecMulVec, vecMulVec_eq_zero] at hRZ
  rw [vecMulVec_mul, ← sub_eq_zero, ← vecMulVec_sub, vecMulVec_eq_zero] at hZQ
  refine ⟨a, star w, ha, star_ne_zero.2 hw, sub_eq_zero.1 (hRZ.resolve_right hw), ?_,
    by rw [star_star]⟩
  rw [← hQh, ← star_vecMul, sub_eq_zero.1 (hZQ.resolve_left ha)]

/-! ### Bilinear vector-span and matrix-product bounds -/

/-- **General Hopf/determinantal bilinear vector-span bound over \(\mathbb{C}\) (Theorem D1).**
If \(U \subseteq M_{m \times n}(\mathbb{C})\) and \(F \subseteq \mathbb{C}^n\) are nonzero
subspaces such that every nonzero \(A \in U\) is injective on \(F\), then
\(\dim_{\mathbb{C}} \operatorname{span}_{\mathbb{C}}\{A v : A \in U, v \in F\}
\ge \dim_{\mathbb{C}} U + \dim_{\mathbb{C}} F - 1\). -/
theorem finrank_bilinear_mulVec_span_ge {m n : ℕ}
    {U : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)} {F : Submodule ℂ (Fin n → ℂ)}
    (hUpos : 1 ≤ Module.finrank ℂ U) (hFpos : 1 ≤ Module.finrank ℂ F)
    (hinj : ∀ A ∈ U, A ≠ 0 → ∀ v ∈ F, A *ᵥ v = 0 → v = 0) :
    Module.finrank ℂ U + Module.finrank ℂ F - 1 ≤
      Module.finrank ℂ
        (Submodule.span ℂ {w : Fin m → ℂ | ∃ A ∈ U, ∃ v ∈ F, w = A *ᵥ v}) := by
  obtain ⟨PF, _, _, hPFrank, hPFrange⟩ := exists_orthProj_onto_submodule F
  obtain ⟨PS, _, hPSidem, hPSrank, hPSrange⟩ := exists_orthProj_onto_submodule
    (Submodule.span ℂ {w : Fin m → ℂ | ∃ A ∈ U, ∃ v ∈ F, w = A *ᵥ v})
  rw [← hPSrank]
  have hrank : ∀ A ∈ U, A ≠ 0 → (A * PF).rank = Module.finrank ℂ F := fun A hA hAne ↦ by
    have h := rank_mul_add_finrank_range_inf_ker A PF
    rwa [show LinearMap.range PF.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥ from
      (Submodule.eq_bot_iff _).2 fun v hv ↦ hinj A hA hAne v (hPFrange ▸ hv.1) hv.2,
      finrank_bot, add_zero, hPFrank] at h
  have hPS : ∀ A ∈ U, PS * (A * PF) = A * PF := fun A hA ↦
    proj_mul_eq_self_of_col_mem_range hPSidem fun j ↦ by
      rw [hPSrange, col_mul_eq_mulVec_col]
      exact Submodule.subset_span ⟨A, hA, PF.col j, hPFrange ▸ ⟨Pi.single j 1, by ext; simp⟩, rfl⟩
  have hsum := finrank_map_add_inf_ker U (mulRightLinearMap (Fin m) ℂ PF)
  rw [show U ⊓ LinearMap.ker (mulRightLinearMap (Fin m) ℂ PF) = ⊥ from
    (Submodule.eq_bot_iff _).2 fun A hA ↦ by
      by_contra hAne
      have h := hrank A hA.1 hAne
      rw [show A * PF = 0 from hA.2, Matrix.rank_zero] at h
      omega, finrank_bot, add_zero] at hsum
  obtain ⟨A₀, hA₀U, hA₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show U ≠ ⊥ from fun h0 ↦ by rw [h0, finrank_bot] at hUpos; omega)
  have hle : Module.finrank ℂ F ≤ PS.rank := by
    rw [← hrank A₀ hA₀U hA₀ne, ← hPS A₀ hA₀U]
    exact rank_mul_le_left PS _
  have hdet := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := PS)
    (B := (1 : Matrix (Fin n) (Fin n) ℂ) * PF) (t := Module.finrank ℂ F - 1)
    (U := U.map (mulRightLinearMap (Fin m) ℂ PF))
    (by rintro _ ⟨A, hA, rfl⟩; exact ⟨A, by
          change PS * A * (1 * PF) = A * PF
          rw [Matrix.one_mul, Matrix.mul_assoc, hPS A hA]⟩)
    (by rintro _ ⟨A, hA, rfl⟩ hne
        have h := hrank A hA fun h0 ↦ hne (by rw [h0, map_zero])
        change _ < (A * PF).rank
        omega)
  rw [hsum, Matrix.one_mul, hPFrank,
    show Module.finrank ℂ F - (Module.finrank ℂ F - 1) = 1 by omega, mul_one] at hdet
  omega

/-- **Bilinear matrix-product flag lower bound (Theorem D2).** For subspaces
\(U \subseteq M_{m \times n}(\mathbb{C})\) (\(\dim_{\mathbb{C}} U \ge 1\)),
\(L \subseteq M_{n \times p}(\mathbb{C})\), and \(R \subseteq \mathbb{C}^n\) such that every
\(M \in L\) maps into \(R\) and every nonzero \(A \in U\) is injective on \(R\), any
\(t\)-drop flag \((x_0, \dots, x_{t-1})\) in \(\mathbb{C}^p\) forces
\(\dim_{\mathbb{C}} \operatorname{span}_{\mathbb{C}}\{A M : A \in U, M \in L\}
\ge t(\dim_{\mathbb{C}} U - 1) + \dim_{\mathbb{C}} L\). -/
theorem finrank_bilinear_matrix_span_ge_of_flag {m n p t : ℕ}
    {U : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)}
    {L : Submodule ℂ (Matrix (Fin n) (Fin p) ℂ)}
    {R : Submodule ℂ (Fin n → ℂ)}
    (hUpos : 1 ≤ Module.finrank ℂ U)
    (hLR : ∀ M ∈ L, ∀ v : Fin p → ℂ, M *ᵥ v ∈ R)
    (hinj : ∀ A ∈ U, A ≠ 0 → ∀ v ∈ R, A *ᵥ v = 0 → v = 0)
    {x : Fin t → (Fin p → ℂ)}
    (hflag : ∀ i : Fin t, ∃ M ∈ L, (∀ j : Fin t, j < i → M *ᵥ x j = 0) ∧ M *ᵥ x i ≠ 0) :
    t * (Module.finrank ℂ U - 1) + Module.finrank ℂ L ≤
      Module.finrank ℂ
        (Submodule.span ℂ {X : Matrix (Fin m) (Fin p) ℂ | ∃ A ∈ U, ∃ M ∈ L, X = A * M}) := by
  induction t generalizing L with
  | zero =>
      obtain ⟨A₀, hA₀U, hA₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show U ≠ ⊥ from fun h0 ↦ by rw [h0, finrank_bot] at hUpos; omega)
      have h := finrank_map_add_inf_ker L (mulLeftLinearMap (Fin p) ℂ A₀)
      rw [show L ⊓ LinearMap.ker (mulLeftLinearMap (Fin p) ℂ A₀) = ⊥ from
        (Submodule.eq_bot_iff _).2 fun M hM ↦ by
          by_contra hMne
          obtain ⟨v, hv⟩ := exists_mulVec_ne_zero hMne
          exact hv (hinj A₀ hA₀U hA₀ne _ (hLR M hM.1 v)
            (by rw [Matrix.mulVec_mulVec, show A₀ * M = 0 from hM.2, Matrix.zero_mulVec])),
        finrank_bot, add_zero] at h
      rw [zero_mul, zero_add, ← h]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨M, hM, rfl⟩
      exact Submodule.subset_span ⟨A₀, hA₀U, M, hM, rfl⟩
  | succ t ih =>
      let ev (k : ℕ) : Matrix (Fin k) (Fin p) ℂ →ₗ[ℂ] (Fin k → ℂ) :=
        (Matrix.mulVecBilin ℂ ℂ).flip (x 0)
      have hrnL := finrank_map_add_inf_ker L (ev n)
      have hrnP := finrank_map_add_inf_ker (Submodule.span ℂ
        {X : Matrix (Fin m) (Fin p) ℂ | ∃ A ∈ U, ∃ M ∈ L, X = A * M}) (ev m)
      have hpos : 1 ≤ Module.finrank ℂ (L.map (ev n)) := by
        obtain ⟨M₀, hM₀L, _, hM₀x⟩ := hflag 0
        by_contra hlt
        have hbot := Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp (not_le.mp hlt))
        exact hM₀x ((Submodule.mem_bot ℂ).mp (hbot ▸ ⟨M₀, hM₀L, rfl⟩))
      have hran := (finrank_bilinear_mulVec_span_ge hUpos hpos (by
          rintro A hA hAne _ ⟨M, hM, rfl⟩
          exact hinj A hA hAne _ (hLR M hM _))).trans
        (Submodule.finrank_mono (t := (Submodule.span ℂ
          {X : Matrix (Fin m) (Fin p) ℂ | ∃ A ∈ U, ∃ M ∈ L, X = A * M}).map (ev m)) <|
          Submodule.span_le.mpr (by
            rintro _ ⟨A, hA, _, ⟨M, hM, rfl⟩, rfl⟩
            exact ⟨A * M, Submodule.subset_span ⟨A, hA, M, hM, rfl⟩,
              (Matrix.mulVec_mulVec (x 0) A M).symm⟩))
      have hker := (ih (L := L ⊓ LinearMap.ker (ev n)) (fun M hM ↦ hLR M hM.1)
        (x := fun i ↦ x i.succ) fun i ↦ by
          obtain ⟨M, hML, hprev, hne⟩ := hflag i.succ
          exact ⟨M, ⟨hML, hprev 0 (Fin.succ_pos i)⟩,
            fun j hj ↦ hprev j.succ (Fin.succ_lt_succ_iff.mpr hj), hne⟩).trans
        (Submodule.finrank_mono (t := Submodule.span ℂ
          {X : Matrix (Fin m) (Fin p) ℂ | ∃ A ∈ U, ∃ M ∈ L, X = A * M} ⊓ LinearMap.ker (ev m)) <|
          Submodule.span_le.mpr (by
            rintro _ ⟨A, hA, M, hM, rfl⟩
            refine ⟨Submodule.subset_span ⟨A, hA, M, hM.1, rfl⟩, ?_⟩
            change (A * M) *ᵥ x 0 = 0
            rw [← Matrix.mulVec_mulVec, show M *ᵥ x 0 = 0 from hM.2, Matrix.mulVec_zero]))
      rw [Nat.succ_mul]
      omega

/-- If the orthogonal projection \(P\) has a nonzero vector \(x\) in its range, then some matrix
\(P'\) of smaller rank satisfies \(M P' = M\) for all \(M\) with \(M P = M\) and
\(M x = 0\). -/
private lemma exists_rank_lt_mul_eq_self {P : Mat} (hPh : Pᴴ = P)
    {x : Fin D → ℂ} (hPx : P *ᵥ x = x) (hxne : x ≠ 0) :
    ∃ P' : Mat, P'.rank < P.rank ∧ ∀ M : Mat, M * P = M → M *ᵥ x = 0 → M * P' = M := by
  obtain ⟨P', hP'h, hP'idem, hP'rank, hP'range⟩ := exists_orthProj_onto_submodule
    (LinearMap.range P.mulVecLin ⊓ LinearMap.ker (vecMulVec x (star x)).mulVecLin)
  refine ⟨P', ?_, fun M hMP hMx ↦ ?_⟩
  · have h := rank_mul_add_finrank_range_inf_ker (vecMulVec x (star x)) P
    have hpos : 1 ≤ (vecMulVec x (star x) * P).rank := one_le_rank_of_ne_zero fun h0 ↦ by
      have h1 := congrArg (· *ᵥ x) h0
      simp only [← Matrix.mulVec_mulVec, hPx, Matrix.vecMulVec_mulVec, Matrix.zero_mulVec,
        op_smul_eq_smul, smul_eq_zero, dotProduct_star_self_eq_zero, or_self] at h1
      exact hxne h1
    omega
  · have h := proj_mul_eq_self_of_range_inf_ker_le (Z := Mᴴ) hP'idem hP'range.ge
      (by simpa [conjTranspose_mul, hPh] using congrArg conjTranspose hMP)
      (by simp [Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose, hMx])
    simpa [conjTranspose_mul, hP'h] using congrArg conjTranspose h

/-- **Bilinear matrix-product lower bound from two drops.** Let \(P\) be an orthogonal projection
and \(U \subseteq \{Q C P\}\) a space whose nonzero elements have rank at least two, with
\(\operatorname{rank} Q + 1 < \dim_{\mathbb{C}} U + \operatorname{rank} P\) and
\((\operatorname{rank} Q - 1)(\operatorname{rank} P - 2) < \dim_{\mathbb{C}} U\). If the nonzero
elements of a nonzero space \(K_P\) are injective on \(\operatorname{ran} Q\), then
\(\dim_{\mathbb{C}}\operatorname{span}_{\mathbb{C}}\{A M : A \in K_P, M \in U\}
\ge 2(\dim_{\mathbb{C}} K_P - 1) + \dim_{\mathbb{C}} U\). -/
theorem finrank_mulSpan_ge_of_two_drops {P Q : Mat} (hPh : Pᴴ = P) (hPidem : P * P = P)
    (hQidem : Q * Q = Q) {KP U : Submodule ℂ Mat}
    (hKP_pos : 1 ≤ Module.finrank ℂ KP)
    (hKP_inj : ∀ A ∈ KP, A ≠ 0 → ∀ v ∈ LinearMap.range Q.mulVecLin, A *ᵥ v = 0 → v = 0)
    (hU_le : U ≤ LinearMap.range (rectTwoSidedMul Q P))
    (hU_rank : ∀ M ∈ U, M ≠ 0 → 2 ≤ M.rank)
    (hU₁ : Q.rank + 1 < Module.finrank ℂ U + P.rank)
    (hU₂ : (Q.rank - 1) * (P.rank - 2) < Module.finrank ℂ U) :
    2 * (Module.finrank ℂ KP - 1) + Module.finrank ℂ U ≤
      Module.finrank ℂ (Submodule.span ℂ {X : Mat | ∃ A ∈ KP, ∃ M ∈ U, X = A * M}) := by
  have hU_QM : ∀ M ∈ U, Q * M = M := fun M hM ↦ by
    obtain ⟨C, rfl⟩ := hU_le hM
    change Q * (Q * C * P) = Q * C * P; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQidem]
  have hU_MP : ∀ M ∈ U, M * P = M := fun M hM ↦ by
    obtain ⟨C, rfl⟩ := hU_le hM
    change Q * C * P * P = Q * C * P; rw [Matrix.mul_assoc (Q * C), hPidem]
  have hU_ran : ∀ M ∈ U, ∀ v, M *ᵥ v ∈ LinearMap.range Q.mulVecLin := fun M hM v ↦
    ⟨M *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hU_QM M hM]⟩
  have hUP : 1 ≤ Module.finrank ℂ U ∧ 1 ≤ P.rank := by
    obtain ⟨M, hM, hMne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show U ≠ ⊥ from fun h0 ↦ by rw [h0, finrank_bot] at hU₂; omega)
    have h1 := hU_MP M hM ▸ rank_mul_le_right M P
    have h2 := hU_rank M hM hMne
    exact ⟨by omega, by omega⟩
  obtain ⟨M₀, hM₀U, hM₀ne, x, hx, hxne, hM₀x⟩ :
      ∃ M₀ ∈ U, M₀ ≠ 0 ∧ ∃ x ∈ LinearMap.range P.mulVecLin, x ≠ 0 ∧ M₀ *ᵥ x = 0 := by
    by_contra hall
    push Not at hall
    have h := (finrank_bilinear_mulVec_span_ge hUP.1
      (hUP.2.trans_eq (Matrix.finrank_range_mulVecLin P).symm) fun M hM hMne v hv hMv ↦ by
        by_contra hv0
        exact hall M hM hMne v hv hv0 hMv).trans
      (Submodule.finrank_mono (Submodule.span_le.mpr (by
        rintro _ ⟨M, hM, v, _, rfl⟩; exact hU_ran M hM v)))
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin] at h
    omega
  obtain ⟨M₁, hM₁U, hM₁x⟩ : ∃ M₁ ∈ U, M₁ *ᵥ x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hPx : P *ᵥ x = x := by
      obtain ⟨w, rfl⟩ := hx
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPidem]
    obtain ⟨P', hP'lt, hP'⟩ := exists_rank_lt_mul_eq_self hPh hPx hxne
    have hle := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Q) (B := P') (t := 1)
      (fun M hM ↦ ⟨M, by
        change Q * M * P' = M; rw [hU_QM M hM, hP' M (hU_MP M hM) (hall M hM)]⟩) hU_rank
    exact absurd (hU₂.trans_le hle) (not_lt.2 (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨y, hy⟩ := exists_mulVec_ne_zero hM₀ne
  refine finrank_bilinear_matrix_span_ge_of_flag hKP_pos hU_ran hKP_inj (x := ![x, y])
    fun i ↦ ?_
  fin_cases i
  · exact ⟨M₁, hM₁U, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hM₁x⟩
  · refine ⟨M₀, hM₀U, fun j hj ↦ ?_, hy⟩
    fin_cases j
    · exact hM₀x
    · exact absurd hj (lt_irrefl _)

/-! ### Rank-one matrices in spaces of small codimension -/

private lemma map_rectTwoSidedMul_eq_self {A B : Mat} (hA : A * A = A) (hB : B * B = B)
    {V : Submodule ℂ Mat} (hV : V ≤ LinearMap.range (rectTwoSidedMul A B)) :
    V.map (rectTwoSidedMul A B) = V := by
  have hfix : ∀ M ∈ V, A * M * B = M := fun M hM ↦ by
    obtain ⟨C, rfl⟩ := hV hM
    change A * (A * C * B) * B = A * C * B
    rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hA, Matrix.mul_assoc (A * C), hB]
  exact le_antisymm (by rintro _ ⟨M, hM, rfl⟩; exact (congrArg (· ∈ V) (hfix M hM)).mpr hM)
    fun M hM ↦ ⟨M, hM, hfix M hM⟩

/-- **Rank-one matrices in spaces of small codimension.** Let \(R, Q\) be orthogonal projections
and let \(U \subseteq \{R C Q\}\) have codimension at most \(c\). If
\((\operatorname{rank} R - s)(c - s) < \operatorname{rank} Q\), then there are a nonzero
\(b \in \operatorname{ran} Q\) and a subspace \(F \subseteq \operatorname{ran} R\) of codimension at
most \(s\) with \(a b^\dagger \in U\) for all \(a \in F\). -/
theorem exists_vecMulVec_mem_of_finrank_ge {R Q : Mat} (hRh : Rᴴ = R) (hR : R * R = R)
    (hQh : Qᴴ = Q) (hQ : Q * Q = Q) {U : Submodule ℂ Mat}
    (hU : U ≤ LinearMap.range (rectTwoSidedMul R Q)) {c s : ℕ}
    (hc : R.rank * Q.rank ≤ Module.finrank ℂ U + c) (hs : (R.rank - s) * (c - s) < Q.rank) :
    ∃ b : Fin D → ℂ, b ≠ 0 ∧ Q *ᵥ b = b ∧ ∃ F ≤ LinearMap.range R.mulVecLin,
      R.rank ≤ Module.finrank ℂ F + s ∧ ∀ a ∈ F, vecMulVec a (star b) ∈ U := by
  set N : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal U ⊓
    LinearMap.range (rectTwoSidedMul Q R) with hN
  have h₁ := finrank_map_add_finrank_inf_range_rect_eq U Q R
  have h₂ := finrank_map_add_finrank_inf_range_rect_eq N R Q
  dsimp only at h₁ h₂
  rw [hRh, map_rectTwoSidedMul_eq_self hR hQ hU, ← hN] at h₁
  rw [hQh, map_rectTwoSidedMul_eq_self hQ hR inf_le_right, ← hN] at h₂
  have hUeq : U = (Matrix.traceBilinForm (Fin D)).orthogonal N ⊓
      LinearMap.range (rectTwoSidedMul R Q) := by
    refine Submodule.eq_of_le_of_finrank_le (fun M hM ↦
      ⟨LinearMap.BilinForm.mem_orthogonal_iff.2 fun H hH ↦ ?_, hU hM⟩)
      (by rw [Nat.mul_comm] at h₂; omega)
    have h := LinearMap.BilinForm.mem_orthogonal_iff.1 hH.1 M hM
    rwa [Matrix.traceBilinForm_apply, trace_mul_comm, ← Matrix.traceBilinForm_apply] at h
  let bN := Module.finBasis ℂ N
  let Θ : (Fin D → ℂ) →ₗ[ℂ] Matrix (Fin D) (Fin (Module.finrank ℂ N)) ℂ :=
    { toFun := fun b ↦ Matrix.of fun i j ↦ ((bN j).valᴴ *ᵥ b) i
      map_add' := fun _ _ ↦ by ext; simp [mulVec_add]
      map_smul' := fun _ _ ↦ by ext; simp [mulVec_smul] }
  have hΘR : ∀ b, R * Θ b = Θ b := fun b ↦ by
    ext i j
    obtain ⟨C, hC⟩ := (bN j).property.2
    have hRH : R * (bN j).valᴴ = (bN j).valᴴ := by
      rw [← hC]
      change R * (Q * C * R)ᴴ = (Q * C * R)ᴴ
      rw [conjTranspose_mul, hRh, ← Matrix.mul_assoc, hR]
    change (R *ᵥ ((bN j).valᴴ *ᵥ b)) i = ((bN j).valᴴ *ᵥ b) i
    rw [mulVec_mulVec, hRH]
  obtain ⟨b, hbQ, hbne, hbs⟩ : ∃ b ∈ LinearMap.range Q.mulVecLin, b ≠ 0 ∧ (Θ b).rank ≤ s := by
    by_contra hall
    push Not at hall
    have hsum := finrank_map_add_inf_ker (LinearMap.range Q.mulVecLin) Θ
    rw [show LinearMap.range Q.mulVecLin ⊓ LinearMap.ker Θ = ⊥ from
      (Submodule.eq_bot_iff _).2 fun b hb ↦ by
        by_contra hbne
        have h := hall b hb.1 hbne
        rw [show Θ b = 0 from hb.2, rank_zero] at h
        omega, finrank_bot, add_zero, finrank_range_mulVecLin] at hsum
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := R)
      (B := (1 : Matrix (Fin (Module.finrank ℂ N)) (Fin (Module.finrank ℂ N)) ℂ)) (t := s)
      (U := (LinearMap.range Q.mulVecLin).map Θ)
      (by rintro _ ⟨b, _, rfl⟩
          exact ⟨Θ b, (Matrix.mul_one (R * Θ b)).trans (hΘR b)⟩)
      (by rintro _ ⟨b, hb, rfl⟩ hne; exact hall b hb fun h0 ↦ hne (by rw [h0, map_zero]))
    rw [hsum, rank_one_mat] at h
    exact absurd (h.trans (Nat.mul_le_mul_left _ (by rw [Nat.mul_comm] at h₁; omega))) (not_le.2 hs)
  have hQb : Q *ᵥ b = b := by
    obtain ⟨w, rfl⟩ := hbQ
    rw [mulVecLin_apply, mulVec_mulVec, hQ]
  refine ⟨b, hbne, hQb, LinearMap.range R.mulVecLin ⊓ LinearMap.ker (Θ b)ᴴ.mulVecLin,
    inf_le_left, ?_, fun a ha ↦ ?_⟩
  · have h := rank_mul_add_finrank_range_inf_ker (Θ b)ᴴ R
    have hle := (rank_mul_le_left (Θ b)ᴴ R).trans_eq (rank_conjTranspose _)
    omega
  · have hRa : R *ᵥ a = a := by
      obtain ⟨w, rfl⟩ := ha.1
      rw [mulVecLin_apply, mulVec_mulVec, hR]
    rw [hUeq]
    refine ⟨LinearMap.BilinForm.mem_orthogonal_iff.2 fun H hH ↦ ?_, vecMulVec a (star b), ?_⟩
    · have hz : ((Matrix.traceBilinForm (Fin D)).flip (vecMulVec a (star b))).comp N.subtype = 0 :=
        bN.ext fun j ↦ by
          have hj : star ((bN j).valᴴ *ᵥ b) ⬝ᵥ a = 0 := congrFun ha.2 j
          change (Matrix.traceBilinForm (Fin D)) (bN j).val (vecMulVec a (star b)) = 0
          rwa [Matrix.traceBilinForm_apply, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
            dotProduct_mulVec, ← conjTranspose_conjTranspose (bN j).val, ← star_mulVec]
      exact LinearMap.congr_fun hz ⟨H, hH⟩
    · change R * vecMulVec a (star b) * Q = vecMulVec a (star b)
      rw [mul_vecMulVec, hRa, vecMulVec_mul, ← hQh, ← star_mulVec, hQb]

/-- Let every nonzero \(A \in \mathcal A\) satisfy \(A b \ne 0\) and every nonzero
\(B \in \mathcal B\) be injective on \(F\), with \(\mathcal B\) and \(F\) nonzero. If the vectors
\(A b\) are orthogonal to the vectors \(B a\), \(a \in F\), and all of them lie in \(E\), then
\(\dim \mathcal A + \dim \mathcal B + \dim F \le \dim E + 1\). -/
theorem finrank_add_finrank_add_finrank_le_of_star_dotProduct_eq_zero
    {𝒜 ℬ : Submodule ℂ Mat} {E F : Submodule ℂ (Fin D → ℂ)} {b : Fin D → ℂ}
    (h𝒜 : ∀ A ∈ 𝒜, A *ᵥ b = 0 → A = 0) (hℬpos : 1 ≤ Module.finrank ℂ ℬ)
    (hFpos : 1 ≤ Module.finrank ℂ F)
    (hℬ : ∀ B ∈ ℬ, B ≠ 0 → ∀ v ∈ F, B *ᵥ v = 0 → v = 0)
    (hE𝒜 : ∀ A ∈ 𝒜, A *ᵥ b ∈ E) (hEℬ : ∀ B ∈ ℬ, ∀ a ∈ F, B *ᵥ a ∈ E)
    (h : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ∀ a ∈ F, star (A *ᵥ b) ⬝ᵥ (B *ᵥ a) = 0) :
    Module.finrank ℂ 𝒜 + Module.finrank ℂ ℬ + Module.finrank ℂ F ≤ Module.finrank ℂ E + 1 := by
  have h₁ := finrank_map_add_inf_ker 𝒜 ((Matrix.mulVecBilin ℂ ℂ).flip b)
  rw [show 𝒜 ⊓ LinearMap.ker ((Matrix.mulVecBilin ℂ ℂ).flip b) = ⊥ from
    (Submodule.eq_bot_iff _).2 fun A hA ↦ h𝒜 A hA.1 hA.2, finrank_bot, add_zero] at h₁
  have h₂ := finrank_bilinear_mulVec_span_ge hℬpos hFpos hℬ
  have h₃ := finrank_add_finrank_span_le_of_star_dotProduct_eq_zero (E := E)
    (S := 𝒜.map ((Matrix.mulVecBilin ℂ ℂ).flip b))
    (T := {w | ∃ B ∈ ℬ, ∃ v ∈ F, w = B *ᵥ v})
    (by rintro _ ⟨A, hA, rfl⟩; exact hE𝒜 A hA)
    (by rintro _ ⟨B, hB, a, ha, rfl⟩; exact hEℬ B hB a ha)
    (by rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, a, ha, rfl⟩; exact h A hA B hB a ha)
  omega

end Kraus

end
