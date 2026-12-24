/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fintype.Card
public import QICLean.Channel.Choi.Rectangular
public import QICLean.Channel.KrausMap.KrausAction
public import QICLean.Algebra.Unitary.MatrixIsometryEntries
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Kraus-cardinality and Choi-rank correspondence

This file states the channel-side formalization relating Kraus families to the
rank of the Choi matrix.

The results are stated for rectangular Kraus operators
`Kⱼ : Matrix (Fin d') (Fin d) ℂ`, i.e. for maps `T : M_d(ℂ) → M_{d'}(ℂ)`
between matrix algebras of possibly different dimensions, using the
rectangular Choi matrix `ChoiRectangular.choiMatrix`; the square development
is the specialization `d = d'`.

## Main definitions

* `Channel.HasKrausCard T r` — `T` has an exact `r`-operator Kraus representation.
* `Channel.HasKrausRankLE T r` — `T` has some Kraus representation with at most
  `r` operators.
* `Channel.choiRank T` — the rank of the Choi matrix of `T`.

## Main results

* `Channel.hasKrausCard_mono` — zero-padding enlarges a Kraus family.
* `Channel.choiMatrix_eq_sum_vecMulVec_of_kraus` — the Choi matrix of a Kraus
  map is a sum of rank-one outer products.
* `Channel.choiMatrix_mapLM_eq_sum_vecMulVec` — the square specialization for
  the concrete finite Kraus linear map.
* `Channel.choiRank_le_of_hasKrausCard` — any `r`-operator Kraus family gives
  the upper bound `choiRank T ≤ r`.
* `Channel.choiRank_le_of_hasKrausRankLE` — the same upper bound for bounded
  Kraus-rank witnesses.
* `Channel.choiRank_mapLM_eq_finrank_span` — the Choi rank of a finite Kraus map is the
  dimension of the span of its Kraus operators.
* `ChoiRectangular.exists_kraus_orthogonal_of_isCPMap` — a completely positive map has a
  Hilbert–Schmidt orthogonal Kraus family with exactly `choiRank T` nonzero operators.
* `Channel.hasKrausCard_choiRank_of_cp` — a completely positive map has a Kraus
  family with exactly `choiRank T` operators.
* `Channel.hasKrausRankLE_choiRank_of_cp` /
  `Channel.hasKrausRankLE_choiRank_of_cptp` — the bounded converse witnesses.

## Design note

The converse direction is proved by diagonalizing the positive semidefinite Choi
matrix, discarding the zero-eigenvalue summands, and reconstructing Kraus
operators from the remaining rank-one terms.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix Finset BigOperators

namespace Channel

variable {d d' : ℕ}

/-- A linear map `T : M_d(ℂ) → M_{d'}(ℂ)` has an exact `r`-operator Kraus
representation `T(X) = ∑ⱼ Kⱼ X Kⱼ†` with
`Kⱼ : Matrix (Fin d') (Fin d) ℂ` (Wolf, Theorem 2.1, Equation (2.8)). -/
def HasKrausCard
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) (r : ℕ) :
    Prop :=
  ∃ K : Fin r → Matrix (Fin d') (Fin d) ℂ,
    ∀ X, T X = ∑ i : Fin r, K i * X * (K i)ᴴ

/-- A linear map `T : M_d(ℂ) → M_{d'}(ℂ)` admits a Kraus representation with
at most `r` operators. -/
def HasKrausRankLE
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) (r : ℕ) :
    Prop :=
  ∃ s : ℕ, s ≤ r ∧ HasKrausCard T s

/-- The **Kraus rank** (Choi rank) of a linear map between matrix algebras is
the rank of its Choi matrix (Wolf, Theorem 2.1, footnote: `r = rank(τ)`, to
be distinguished from the rank of `T` as a linear map). -/
noncomputable def choiRank
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ) : ℕ :=
  (ChoiRectangular.choiMatrix T).rank

/-- If `T` has `r` Kraus operators and `r ≤ s`, then it also has `s` Kraus
operators obtained by zero-padding (Wolf, Theorem 2.1 item 4: "the smaller
set is padded with zeros"). -/
theorem hasKrausCard_mono
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ} {r s : ℕ}
    (hT : HasKrausCard T r) (hCard : r ≤ s) :
    HasKrausCard T s := by
  classical
  rcases hT with ⟨K, hK⟩
  refine ⟨fun α => if hlt : α.val < r then K ⟨α.val, hlt⟩ else 0, ?_⟩
  intro X
  rw [hK X, Fin.sum_castLE_extend_zero (f := fun j => K j * X * (K j)ᴴ) hCard]
  refine Finset.sum_congr rfl ?_
  intro α _
  simp only
  split_ifs with hlt
  · rfl
  · simp

/-- Any exact Kraus-cardinality witness yields a bounded one. -/
theorem hasKrausRankLE_of_hasKrausCard
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ} {r : ℕ}
    (hT : HasKrausCard T r) : HasKrausRankLE T r :=
  ⟨r, le_rfl, hT⟩

section RankBounds

variable {n : Type*} [Fintype n]

omit [Fintype n] in
variable [Finite n] in
/-- A sum of `r` rank-one outer products has rank at most `r`. -/
theorem rank_le_card_of_eq_sum_vecMulVec {r : ℕ}
    (M : Matrix n n ℂ) (v : Fin r → n → ℂ)
    (hM : M = ∑ i, Matrix.vecMulVec (v i) (star (v i))) :
    M.rank ≤ r := by
  have h : M = Matrix.of (fun x i ↦ v i x) * (Matrix.of fun x i ↦ v i x)ᴴ := by
    rw [hM]
    ext x y
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin r))

end RankBounds

/-- The square Choi matrix of `Kraus.mapLM K` is the normalized sum of the outer
products of the vectorized Kraus operators. This specializes
`choiMatrix_eq_sum_vecMulVec_of_kraus` without changing its output-input orientation. -/
theorem choiMatrix_mapLM_eq_sum_vecMulVec {r D : ℕ}
    (K : Fin r → Matrix (Fin D) (Fin D) ℂ) :
    ChoiRectangular.choiMatrix (Kraus.mapLM K) =
      ∑ j : Fin r,
        Matrix.vecMulVec
          (fun p : Fin D × Fin D => ((1 : ℂ) / ((D : ℝ).sqrt : ℂ)) * K j p.1 p.2)
          (star fun p : Fin D × Fin D =>
            ((1 : ℂ) / ((D : ℝ).sqrt : ℂ)) * K j p.1 p.2) :=
  choiMatrix_eq_sum_vecMulVec_of_kraus K (Kraus.mapLM K) fun X => by
    rw [Kraus.mapLM_apply, Kraus.map_apply]

/-- Any `r`-operator Kraus representation bounds the Kraus rank by `r`
(Wolf, Theorem 2.1, proof: `r ≥ rank(τ)`). -/
theorem choiRank_le_of_hasKrausCard
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ} {r : ℕ}
    (hT : HasKrausCard T r) :
    choiRank T ≤ r := by
  rcases hT with ⟨K, hK⟩
  exact rank_le_card_of_eq_sum_vecMulVec _ _
    (choiMatrix_eq_sum_vecMulVec_of_kraus K T hK)

/-- A bounded Kraus-rank witness also bounds the Choi rank. -/
theorem choiRank_le_of_hasKrausRankLE
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ} {r : ℕ}
    (hT : HasKrausRankLE T r) :
    choiRank T ≤ r := by
  rcases hT with ⟨s, hs, hT⟩
  exact (choiRank_le_of_hasKrausCard hT).trans hs

end Channel

namespace ChoiRectangular

variable {d d' : ℕ}

/-- **Orthogonal minimal Kraus family** (Wolf, Theorem 2.1 item 3): every
completely positive map admits a representation with `r = rank(τ)`
Hilbert–Schmidt orthogonal Kraus operators, `tr[Kᵢ†Kⱼ] ∝ δᵢⱼ`; the
off-diagonal traces vanish and the diagonal traces are nonzero. -/
theorem exists_kraus_orthogonal_of_isCPMap
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hT : IsCPMap T) :
    ∃ K : Fin (Channel.choiRank T) → Matrix (Fin d') (Fin d) ℂ,
      (∀ X, T X = ∑ i : Fin (Channel.choiRank T), K i * X * (K i)ᴴ) ∧
      (∀ i j : Fin (Channel.choiRank T), i ≠ j → ((K i)ᴴ * K j).trace = 0) ∧
      (∀ i : Fin (Channel.choiRank T), ((K i)ᴴ * K i).trace ≠ 0) := by
  classical
  have hτ : (choiMatrix T).PosSemidef := (isCPMap_iff_choiMatrix_posSemidef T).1 hT
  let v (i : {j // hτ.1.eigenvalues j ≠ 0}) (p : Fin d' × Fin d) : ℂ :=
    (Real.sqrt (hτ.1.eigenvalues i.val) : ℂ) * hτ.1.eigenvectorUnitary p i.val
  have hgram (m n : {j // hτ.1.eigenvalues j ≠ 0}) :
      ((krausOfChoiDecomp v m)ᴴ * krausOfChoiDecomp v n).trace =
        d * (if m = n then (hτ.1.eigenvalues m.val : ℂ) else 0) := by
    have hU : (hτ.1.eigenvectorUnitary : Matrix (Fin d' × Fin d) (Fin d' × Fin d) ℂ)ᴴ *
        (hτ.1.eigenvectorUnitary : Matrix (Fin d' × Fin d) (Fin d' × Fin d) ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using UnitaryGroup.star_mul_self hτ.1.eigenvectorUnitary
    have hv : star (v m) ⬝ᵥ v n = Real.sqrt (hτ.1.eigenvalues m.val) *
        Real.sqrt (hτ.1.eigenvalues n.val) * if m = n then 1 else 0 := by
      rw [← show (if m.val = n.val then (1 : ℂ) else 0) = if m = n then 1 else 0 by
        simp only [Subtype.ext_iff],
        ← Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one _ hU, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [v, Pi.star_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
      ring
    rw [trace_conjTranspose_krausOfChoiDecomp_mul, hv]
    split_ifs with h
    · rw [h, ← Complex.ofReal_mul, Real.mul_self_sqrt (hτ.eigenvalues_nonneg _), mul_one]
    · rw [mul_zero]
  let e : Fin (Channel.choiRank T) ≃ {j // hτ.1.eigenvalues j ≠ 0} :=
    (finCongr hτ.1.rank_eq_card_non_zero_eigs).trans (Fintype.equivFin _).symm
  refine ⟨fun α ↦ krausOfChoiDecomp v (e α), fun X ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [krausOfChoiDecomp_spec v hτ.eq_sum_vecMulVec_nonzero_eigs X]
    exact (e.sum_comp fun m ↦ krausOfChoiDecomp v m * X * (krausOfChoiDecomp v m)ᴴ).symm
  · rw [hgram, ite_eq_right (e.injective.ne hij), mul_zero]
  · rw [hgram, ite_eq_left rfl]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Fin.pos (e i).val.2).ne')
      (Complex.ofReal_ne_zero.2 (e i).property)

end ChoiRectangular

namespace Channel

variable {d d' : ℕ}

/-- A completely positive map admits a Kraus representation whose cardinality is
exactly the rank of its Choi matrix (Wolf, Theorem 2.1, proof: "equality can be
achieved", using the spectral decomposition of `τ ≥ 0`). -/
theorem hasKrausCard_choiRank_of_cp
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hT : IsCPMap T) :
    HasKrausCard T (choiRank T) :=
  let ⟨K, hK, _⟩ := ChoiRectangular.exists_kraus_orthogonal_of_isCPMap hT
  ⟨K, hK⟩

/-- In particular, a completely positive map has Kraus rank at most its Choi
rank. -/
theorem hasKrausRankLE_choiRank_of_cp
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hT : IsCPMap T) :
    HasKrausRankLE T (choiRank T) :=
  hasKrausRankLE_of_hasKrausCard (hasKrausCard_choiRank_of_cp hT)

/-- A CPTP map has Kraus rank at most its Choi rank. -/
theorem hasKrausRankLE_choiRank_of_cptp {D : ℕ}
    {E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hE : IsChannel E) :
    HasKrausRankLE E (choiRank E) :=
  hasKrausRankLE_choiRank_of_cp hE.cp

section ChoiRankSpan

open scoped Pointwise

private theorem rank_sum_vecMulVec_eq_finrank_span
    {n ι : Type*} [Finite n] [Fintype ι] (v : ι → n → ℂ) :
    (∑ i : ι, Matrix.vecMulVec (v i) (star (v i))).rank =
      Module.finrank ℂ (Submodule.span ℂ (Set.range v)) := by
  classical
  let : Fintype n := Fintype.ofFinite n
  let C : Matrix n ι ℂ := fun p i ↦ v i p
  have hsum :
      ∑ i : ι, Matrix.vecMulVec (v i) (star (v i)) = C * Cᴴ := by
    ext p q
    rw [Matrix.sum_apply, Matrix.mul_apply]
    rfl
  rw [hsum, Matrix.rank_self_mul_conjTranspose, ← Matrix.finrank_span_range_col]
  rfl

/-- The Choi rank of a finite Kraus map equals the dimension of the span of
its Kraus operators. The normalization of the Choi matrix has no effect on
rank, including when the matrix algebra has dimension zero. -/
theorem choiRank_mapLM_eq_finrank_span {ι : Type*} [Fintype ι] {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    choiRank (Kraus.mapLM K) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range K)) := by
  classical
  let e := Fintype.equivFin ι
  let K' : Fin (Fintype.card ι) → Matrix (Fin D) (Fin D) ℂ := K ∘ e.symm
  have hmap : Kraus.mapLM K = Kraus.mapLM K' := by
    apply LinearMap.ext
    intro X
    simp only [Kraus.mapLM_apply, K']
    exact (Equiv.sum_comp e.symm (fun i ↦ K i * X * (K i)ᴴ)).symm
  have hrangeK : Set.range K' = Set.range K := e.symm.surjective.range_comp K
  rw [hmap, ← hrangeK]
  by_cases hD : D = 0
  · subst D
    have hchoi : ChoiRectangular.choiMatrix (Kraus.mapLM K') = 0 :=
      Subsingleton.elim _ _
    have hspan : Submodule.span ℂ (Set.range K') = ⊥ := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        rw [Subsingleton.elim (K' j) 0]
        exact Submodule.zero_mem _
      · exact bot_le
    change (ChoiRectangular.choiMatrix (Kraus.mapLM K')).rank = _
    rw [hchoi, Matrix.rank_zero, hspan]
    simp
  · let c : ℂ := 1 / ((D : ℝ).sqrt : ℂ)
    let v : Fin (Fintype.card ι) → (Fin D × Fin D → ℂ) :=
      fun j p ↦ c * K' j p.fst p.snd
    have hc : c ≠ 0 := by
      dsimp [c]
      have hDpos : 0 < D := Nat.pos_of_ne_zero hD
      have hsqrt : Real.sqrt (D : ℝ) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by exact_mod_cast hDpos)
      simp [hsqrt]
    change (ChoiRectangular.choiMatrix (Kraus.mapLM K')).rank = _
    rw [choiMatrix_mapLM_eq_sum_vecMulVec]
    change (∑ j : Fin (Fintype.card ι), Matrix.vecMulVec (v j) (star (v j))).rank = _
    rw [rank_sum_vecMulVec_eq_finrank_span]
    let eLin : Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] (Fin D × Fin D → ℂ) :=
      (LinearEquiv.curry ℂ ℂ (Fin D) (Fin D)).symm
    have hv : v = fun j ↦ c • eLin (K' j) := by
      funext j p
      rfl
    rw [hv]
    have hrange : Set.range (fun j ↦ c • eLin (K' j)) =
        c • Set.range (fun j ↦ eLin (K' j)) := by
      ext x
      simp only [Set.mem_range, Set.mem_smul_set]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨eLin (K' j), ⟨j, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
    rw [hrange, Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr hc)]
    have hmapSpan : (Submodule.span ℂ (Set.range K')).map (eLin : _ →ₗ[ℂ] _) =
        Submodule.span ℂ (Set.range (fun j ↦ eLin (K' j))) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp
    rw [← hmapSpan, eLin.finrank_map_eq]

end ChoiRankSpan

end Channel
