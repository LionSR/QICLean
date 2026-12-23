/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Support.PSDConeFace
public import QICLean.Channel.Schwarz.Closure
public import QICLean.Channel.Schwarz.PositiveMapProperties
public import QICLean.Channel.KrausMap.KrausRank
public import QICLean.Channel.KrausMap.LocalizedKrausCPTP
public import QICLean.Channel.FixedPoint.DirectSum.DirectSumBlockRetraction
public import QICLean.Channel.Semigroup.Basic
public import QICLean.Channel.Semigroup.CPClosure
public import QICLean.Channel.Semigroup.LindbladForm.GKSLTheorem

/-!
# Rank under injective positive maps and projected channel semigroups

An injective positive linear map cannot decrease the rank of a positive
semidefinite matrix. The proof compares the dimensions of the positive faces
supported by the input and output, using Wolf's face-dimension formula.
Simultaneous reindexing transports positive-map rank comparisons between finite
index types, and amplification yields Choi-rank monotonicity under injective
postcomposition and along projected Markovian channel semigroups `exp(tL) P`.

Moved and adapted from TNLean:
* `TNLean/Algebra/InjectivePositiveMapRank.lean` at commit `49b78ed821` (Apache-2.0)
* `TNLean/Algebra/MatrixRankReindex.lean` at commit `169bdf72b9` (Apache-2.0)
* `TNLean/MPS/Periodic/Symmetry/RefinementFromProjectedSemigroup.lean` at commit
  `2b86a9d32f` (Apache-2.0; tensor-level wrapper omitted and existing `QICLean`
  semigroup lemmas reused).
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

set_option linter.unusedFintypeInType false in
/-- A rank comparison on positive semidefinite inputs is invariant under
simultaneous reindexing of rows and columns. -/
theorem rank_le_rank_map_of_reindexEndomorphism
    {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (T : Module.End ℂ (Matrix α α ℂ))
    (hRank : ∀ Y : Matrix β β ℂ, Y.PosSemidef →
      Y.rank ≤ (reindexEndomorphism e T Y).rank)
    {X : Matrix α α ℂ} (hX : X.PosSemidef) : X.rank ≤ (T X).rank := by
  let E := Matrix.reindexLinearEquiv ℂ ℂ e e
  have h := hRank (E X) (hX.submatrix e.symm)
  have hApply : reindexEndomorphism e T (E X) = E (T X) := by
    simp [E, reindexEndomorphism_apply, Matrix.reindex_apply]
  rw [hApply] at h
  change (Matrix.reindex e e X).rank ≤ (Matrix.reindex e e (T X)).rank at h
  simpa only [Matrix.rank_reindex] using h

/-- An injective positive map on a finite matrix algebra cannot decrease the
rank of a positive semidefinite matrix. The argument uses the dimension of the
span of each support face (Wolf, Proposition 3.6, after equation (3.42)). -/
theorem rank_le_rank_map_of_injective_positive {D : ℕ}
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hT : IsPositiveMap T) (hInjective : Function.Injective T)
    {P : Matrix (Fin D) (Fin D) ℂ} (hP : P.PosSemidef) :
    P.rank ≤ (T P).rank := by
  classical
  let e : Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    LinearEquiv.ofBijective T
      ⟨hInjective, LinearMap.injective_iff_surjective.mp hInjective⟩
  have hTP : (T P).PosSemidef := hT P hP
  have hface : T '' psdConeFace P ⊆ psdConeFace (T P) := by
    rintro X ⟨Y, ⟨c, hc, hzero, hle⟩, rfl⟩
    refine ⟨c, hc, ?_, ?_⟩
    · simpa only [LinearMap.map_smul_of_tower, map_zero] using hT.map_le_map hzero
    · simpa only [LinearMap.map_smul_of_tower] using hT.map_le_map hle
  have hspan :
      (Submodule.span ℂ (psdConeFace P)).map T ≤
        Submodule.span ℂ (psdConeFace (T P)) := by
    rw [Submodule.map_span]
    exact Submodule.span_mono hface
  have hdim := Submodule.finrank_mono hspan
  have heq := e.finrank_map_eq (Submodule.span ℂ (psdConeFace P))
  have he : e.toLinearMap = T := by
    apply LinearMap.ext
    intro X
    exact LinearEquiv.ofBijective_apply T X
  have hrank_sq : P.rank ^ 2 ≤ (T P).rank ^ 2 := by
    rw [finrank_span_psdConeFace_eq_rank_sq (T P) hTP] at hdim
    have heq' :
        Module.finrank ℂ ((Submodule.span ℂ (psdConeFace P)).map T) = P.rank ^ 2 := by
      rw [he, finrank_span_psdConeFace_eq_rank_sq P hP] at heq
      exact heq
    exact heq' ▸ hdim
  nlinarith only [hrank_sq]

set_option linter.unusedFintypeInType false in
/-- The rank inequality is independent of the choice of finite matrix index set. -/
theorem rank_le_rank_map_of_injective_positive_fintype
    {α : Type*} [Fintype α]
    {T : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ}
    (hT : IsPositiveMap T) (hInjective : Function.Injective T)
    {P : Matrix α α ℂ} (hP : P.PosSemidef) :
    P.rank ≤ (T P).rank := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  apply rank_le_rank_map_of_reindexEndomorphism e T ?_ hP
  intro Y hY
  let E := Matrix.reindexLinearEquiv ℂ ℂ e e
  have hSinj : Function.Injective (reindexEndomorphism e T) := by
    change Function.Injective (E ∘ T ∘ E.symm)
    exact E.injective.comp (hInjective.comp E.symm.injective)
  exact rank_le_rank_map_of_injective_positive
    (Matrix.IsPositiveMap.reindexEndomorphism hT e) hSinj hY

end Matrix

namespace Channel

private theorem tensorMapIdLM_injective {D : ℕ}
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hInjective : Function.Injective T) :
    Function.Injective (Matrix.tensorMapIdLM (δ := Fin D) T) := by
  intro X Y hXY
  ext ⟨a, u⟩ ⟨b, v⟩
  have hslice : T (Matrix.bipartiteSlice X u v) =
      T (Matrix.bipartiteSlice Y u v) := by
    ext i j
    exact congrArg (fun M : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ ↦
      M (i, u) (j, v)) hXY
  exact congrArg (fun M : Matrix (Fin D) (Fin D) ℂ ↦ M a b)
    (hInjective hslice)

/-- Postcomposition by an injective completely positive map cannot lower the
Choi rank of a completely positive map. -/
theorem choiRank_le_comp_of_injective {D : ℕ}
    {F G : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hF : IsCPMap F) (hG : IsCPMap G)
    (hInjective : Function.Injective F) :
    choiRank G ≤ choiRank (F ∘ₗ G) := by
  by_cases hD : D = 0
  · subst D
    have hleft : ChoiRectangular.choiMatrix G = 0 := Subsingleton.elim _ _
    have hright : ChoiRectangular.choiMatrix (F ∘ₗ G) = 0 := Subsingleton.elim _ _
    simp [choiRank, hleft, hright]
  let _ : NeZero D := ⟨hD⟩
  have hGchoi : (ChoiRectangular.choiMatrix G).PosSemidef :=
    (ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef (T := G)).mp hG
  have hLift : IsPositiveMap (Matrix.tensorMapIdLM (δ := Fin D) F) :=
    (Matrix.tensorMapIdLM_isCPMap hF).isPositiveMap
  have hRank := Matrix.rank_le_rank_map_of_injective_positive_fintype
    hLift (tensorMapIdLM_injective hInjective) hGchoi
  have hChoi :
      ChoiRectangular.choiMatrix (F ∘ₗ G) =
        Matrix.tensorMapIdLM (δ := Fin D) F (ChoiRectangular.choiMatrix G) := by
    rfl
  change (ChoiRectangular.choiMatrix G).rank ≤
    (ChoiRectangular.choiMatrix (F ∘ₗ G)).rank
  rw [hChoi]
  exact hRank

/-- An injective completely positive map has Choi rank no greater than any
positive power of itself. -/
theorem choiRank_le_pow_of_injective {D : ℕ}
    {F : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ}
    (hF : IsCPMap F) (hInjective : Function.Injective F)
    {p : ℕ} (hp : 0 < p) :
    choiRank F ≤ choiRank (F ^ p) := by
  have hstep (n : ℕ) : choiRank (F ^ n) ≤ choiRank (F ^ (n + 1)) := by
    simpa only [pow_succ', Module.End.mul_eq_comp] using
      choiRank_le_comp_of_injective hF (hF.pow n) hInjective
  have hbound (n : ℕ) : choiRank F ≤ choiRank (F ^ (n + 1)) := by
    induction n with
    | zero => simp
    | succ n ih => exact ih.trans (hstep (n + 1))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hn]
  exact hbound n

/-- Choi rank cannot decrease along a channel semigroup after any fixed
completely positive map. The fixed map may be singular and nonunital.
This supports the bounded-root step in arXiv:1708.00029, Theorem 4.1. -/
theorem choiRank_comp_expSemigroup_mono {D : ℕ}
    {L P : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hL : IsGKSLGenerator L) (hP : IsCPMap P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    choiRank (expSemigroup L s * P) ≤ choiRank (expSemigroup L t * P) := by
  have hComp : expSemigroup L (t - s) ∘ₗ (expSemigroup L s * P) =
      expSemigroup L t * P := by
    change expSemigroup L (t - s) * (expSemigroup L s * P) = _
    rw [← mul_assoc]
    change (expSemigroup L (t - s)).comp (expSemigroup L s) * P = _
    rw [← expSemigroup_comp, sub_add_cancel]
  have hRank := choiRank_le_comp_of_injective
    (F := expSemigroup L (t - s)) (G := expSemigroup L s * P)
    (hL (t - s) (sub_nonneg.mpr hst)).cp
    ((hL s hs).cp.comp hP) (expSemigroup_injective L (t - s))
  rwa [hComp] at hRank

/-- A commuting channel projection followed by Markovian evolution has a
channel root with Choi rank at most that of the target, for every positive
integer exponent. The projection-semigroup representation is an explicit
restriction relative to arXiv:1708.00029, Theorem 4.1, converse; no unitality,
irreducibility, or invertibility of the target is assumed. -/
theorem exists_root_choiRank_le_of_projected_semigroup {D : ℕ}
    {L P : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hL : IsGKSLGenerator L) (hP : IsChannel P) (hIdem : P * P = P)
    (hComm : Commute P L) {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : 0 < p) :
    ∃ F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsChannel F ∧ F ^ p = expSemigroup L t * P ∧
        choiRank F ≤ choiRank (expSemigroup L t * P) := by
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hOne : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.succ_le_iff.mpr hp)
  have hs : 0 ≤ t / p := div_nonneg ht hpReal.le
  have hst : t / p ≤ t := by
    apply (div_le_iff₀ hpReal).mpr
    nlinarith only [ht, hOne]
  let F := expSemigroup L (t / p) * P
  have hF : IsChannel F :=
    ⟨(hL (t / p) hs).cp.comp hP.cp, (hL (t / p) hs).tp.comp hP.tp⟩
  have hPowPall (n : ℕ) : P ^ (n + 1) = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, hIdem]
  have hPowP : P ^ p = P := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact hPowPall n
  have hPow : F ^ p = expSemigroup L t * P := by
    change (expSemigroup L (t / p) * P) ^ p = _
    rw [(hComm.expSemigroup_right (t / p)).symm.mul_pow,
      expSemigroup_pow, hPowP]
    have hTime : (p : ℝ) * (t / p) = t := by field_simp [ne_of_gt hpReal]
    rw [hTime]
  exact ⟨F, hF, hPow, choiRank_comp_expSemigroup_mono hL hP.cp hs hst⟩

end Channel
