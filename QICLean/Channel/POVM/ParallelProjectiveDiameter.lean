/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.MatrixProjectiveTensor
public import QICLean.Channel.POVM.ProjectiveDiameter

/-!
# Projective diameter of parallel measurements

The projective diameter of a parallel POVM readout is the sum of the
two individual diameters, with infinity allowed. The joint input can
be any positive semidefinite matrix, not necessarily a product input.
-/

@[expose] public section

open Matrix SemidefiniteProgram
open scoped Matrix MatrixOrder ComplexOrder Kronecker ENNReal BigOperators

noncomputable section

namespace Matrix

variable {m n o : Type*}

private theorem kronecker_ne_zero_of_ne_zero
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A ≠ 0) (hB : B ≠ 0) : A ⊗ₖ B ≠ 0 := by
  intro h
  have ha : ∃ i j, A i j ≠ 0 := by
    by_contra! hz
    exact hA (by ext i j; exact hz i j)
  have hb : ∃ k l, B k l ≠ 0 := by
    by_contra! hz
    exact hB (by ext i j; exact hz i j)
  obtain ⟨i, j, hij⟩ := ha
  obtain ⟨k, l, hkl⟩ := hb
  exact mul_ne_zero hij hkl (congrArg (fun M : Matrix (m × n) (m × n) ℂ ↦ M (i,k) (j,l)) h)

private theorem reindex_eq_zero_iff (e : m ≃ o) (A : Matrix m m ℂ) :
    reindex e e A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    simpa [reindex_apply] using congrArg (fun M : Matrix o o ℂ ↦ M (e i) (e j)) h
  · rintro rfl
    rfl

private theorem posDef_kronecker_iff [Finite m] [Finite n] [Nonempty m] [Nonempty n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  rw [(hA.kronecker hB).posDef_iff_isUnit,
    hA.posDef_iff_isUnit, hB.posDef_iff_isUnit]
  simp [isUnit_iff_isUnit_det, det_kronecker, Fintype.card_ne_zero]

end Matrix

namespace POVM

variable {a b k l : ℕ}

local notation "Mat" d => Matrix (Fin d) (Fin d) ℂ

/-- Two POVMs measured in parallel, with joint input and outcome coordinates
enumerated in product order. -/
def parallelReadoutPOVM (E : POVM a k) (F : POVM b l) : POVM (a * b) (k * l) where
  ops t := reindex finProdFinEquiv finProdFinEquiv
    (E.ops (finProdFinEquiv.symm t).1 ⊗ₖ F.ops (finProdFinEquiv.symm t).2)
  posSemidef t := ((E.posSemidef _).kronecker (F.posSemidef _)).submatrix finProdFinEquiv.symm
  sum_eq_one := by
    let H : Fin (k * l) → Mat (a * b) := fun t ↦ reindex finProdFinEquiv finProdFinEquiv
      (E.ops (finProdFinEquiv.symm t).1 ⊗ₖ F.ops (finProdFinEquiv.symm t).2)
    change ∑ t, H t = _
    rw [← finProdFinEquiv.sum_comp H]
    simp only [H, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    ext x y
    let u : Fin a × Fin b := finProdFinEquiv.symm x
    let v : Fin a × Fin b := finProdFinEquiv.symm y
    change (∑ i, ∑ j, reindex finProdFinEquiv finProdFinEquiv (E.ops i ⊗ₖ F.ops j)) x y = _
    simp only [Matrix.sum_apply, reindex_apply, submatrix_apply, kroneckerMap_apply]
    rw [← Finset.sum_mul_sum, ← Matrix.sum_apply, ← Matrix.sum_apply, E.sum_eq_one, F.sum_eq_one]
    change (1 : Mat a) u.1 v.1 * (1 : Mat b) u.2 v.2 = _
    have hone : (1 : Mat (a * b)) x y = (1 : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) u v := by
      have h : u = v ↔ x = y := finProdFinEquiv.symm.injective.eq_iff
      by_cases hxy : x = y
      · simp only [Matrix.one_apply, ite_eq_left hxy, ite_eq_left (h.mpr hxy)]
      · simp only [Matrix.one_apply, ite_eq_right hxy, ite_eq_right (hxy ∘ h.mp)]
    rw [hone, ← one_kronecker_one]
    rfl

@[simp]
theorem parallelReadoutPOVM_ops_pair (E : POVM a k) (F : POVM b l)
    (i : Fin k) (j : Fin l) :
    (E.parallelReadoutPOVM F).ops (finProdFinEquiv (i, j)) =
      reindex finProdFinEquiv finProdFinEquiv (E.ops i ⊗ₖ F.ops j) := by
  simp only [parallelReadoutPOVM, Equiv.symm_apply_apply]

private theorem parallelReadoutPOVM_ops_ne_zero_iff (E : POVM a k) (F : POVM b l)
    (i : Fin k) (j : Fin l) :
    (E.parallelReadoutPOVM F).ops (finProdFinEquiv (i, j)) ≠ 0 ↔ E.ops i ≠ 0 ∧ F.ops j ≠ 0 := by
  rw [parallelReadoutPOVM_ops_pair]
  have hzero := reindex_eq_zero_iff finProdFinEquiv (E.ops i ⊗ₖ F.ops j)
  constructor
  · intro h
    exact ⟨fun hE ↦ h (hzero.mpr (by simp [hE])), fun hF ↦ h (hzero.mpr (by simp [hF]))⟩
  · intro h hz
    exact kronecker_ne_zero_of_ne_zero h.1 h.2 (hzero.mp hz)

private theorem parallelReadoutPOVM_ops_posDef_iff [Nonempty (Fin a)] [Nonempty (Fin b)]
    (E : POVM a k) (F : POVM b l) (i : Fin k) (j : Fin l) :
    ((E.parallelReadoutPOVM F).ops (finProdFinEquiv (i, j))).PosDef ↔
      (E.ops i).PosDef ∧ (F.ops j).PosDef := by
  rw [parallelReadoutPOVM_ops_pair, ← posDef_kronecker_iff (E.posSemidef i) (F.posSemidef j)]
  exact ⟨fun h ↦ by simpa [reindex_apply, submatrix_submatrix] using h.reindex finProdFinEquiv.symm,
    fun h ↦ h.reindex finProdFinEquiv⟩

/-- The extended Hilbert projective diameter of a POVM's classical readout. -/
def readoutProjectiveDiameter (E : POVM a k) : ℝ≥0∞ :=
  positiveMapProjectiveDiameter (effectReadoutMap E.ops)
    (effectReadoutMap_positive E.ops E.posSemidef)

private theorem readoutProjectiveDiameter_ne_top_iff (E : POVM a k) :
    E.readoutProjectiveDiameter ≠ ⊤ ↔ ∀ i, E.ops i ≠ 0 → (E.ops i).PosDef :=
  positiveMapProjectiveDiameter_effectReadoutMap_ne_top_iff_of_sum_eq_one
    E.ops E.posSemidef E.sum_eq_one

private theorem exists_effect_ne_zero [Nonempty (Fin a)] (E : POVM a k) :
    ∃ i, E.ops i ≠ 0 := by
  by_contra! h
  exact (one_ne_zero : (1 : Mat a) ≠ 0) (by
    simpa only [h, Finset.sum_const_zero] using E.sum_eq_one.symm)

private def effectDistance (E : POVM a k) (i j : Fin k) : ℝ≥0∞ :=
  (HermitianMatrix.psdCone (Fin a)).projectiveEDist
    (HermitianMatrix.ofMatrix _ (E.ops i) (E.posSemidef i).isHermitian)
    (HermitianMatrix.ofMatrix _ (E.ops j) (E.posSemidef j).isHermitian)

private theorem effectDistance_le_readoutProjectiveDiameter (E : POVM a k)
    {i j : Fin k} (hi : E.ops i ≠ 0) (hj : E.ops j ≠ 0) :
    E.effectDistance i j ≤ E.readoutProjectiveDiameter := by
  unfold readoutProjectiveDiameter
  rw [positiveMapProjectiveDiameter_effectReadoutMap E.ops E.posSemidef]
  exact le_iSup₂ (f := fun i j : {i : Fin k // E.ops i ≠ 0} ↦ E.effectDistance i j)
    ⟨i, hi⟩ ⟨j, hj⟩

private theorem parallel_effectDistance [Nonempty (Fin a)] [Nonempty (Fin b)]
    (E : POVM a k) (F : POVM b l) (i i' : Fin k) (j j' : Fin l)
    (hEi : (E.ops i).PosDef) (hEi' : (E.ops i').PosDef)
    (hFj : (F.ops j).PosDef) (hFj' : (F.ops j').PosDef) :
    (E.parallelReadoutPOVM F).effectDistance (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) =
      E.effectDistance i i' + F.effectDistance j j' := by
  simpa only [effectDistance, parallelReadoutPOVM_ops_pair] using
    HermitianMatrix.projectiveEDist_reindex_kronecker_of_posDef finProdFinEquiv hEi hFj hEi' hFj'

/-- The extended projective diameter of the parallel POVM is the sum of
the individual readout diameters, including when either is infinite. -/
theorem readoutProjectiveDiameter_parallelReadoutPOVM
    [Nonempty (Fin a)] [Nonempty (Fin b)] (E : POVM a k) (F : POVM b l) :
    (E.parallelReadoutPOVM F).readoutProjectiveDiameter =
      E.readoutProjectiveDiameter + F.readoutProjectiveDiameter := by
  let G := E.parallelReadoutPOVM F
  have hfinite (hG : G.readoutProjectiveDiameter ≠ ⊤) :
      E.readoutProjectiveDiameter ≠ ⊤ ∧ F.readoutProjectiveDiameter ≠ ⊤ := by
    have hg := G.readoutProjectiveDiameter_ne_top_iff.mp hG
    obtain ⟨i, hi⟩ := E.exists_effect_ne_zero
    obtain ⟨j, hj⟩ := F.exists_effect_ne_zero
    refine ⟨E.readoutProjectiveDiameter_ne_top_iff.mpr (fun x hx ↦ ?_),
      F.readoutProjectiveDiameter_ne_top_iff.mpr (fun y hy ↦ ?_)⟩
    · exact ((E.parallelReadoutPOVM_ops_posDef_iff F x j).mp
        (hg _ ((E.parallelReadoutPOVM_ops_ne_zero_iff F x j).mpr ⟨hx, hj⟩))).1
    · exact ((E.parallelReadoutPOVM_ops_posDef_iff F i y).mp
        (hg _ ((E.parallelReadoutPOVM_ops_ne_zero_iff F i y).mpr ⟨hi, hy⟩))).2
  by_cases hE : E.readoutProjectiveDiameter = ⊤
  · have hG : G.readoutProjectiveDiameter = ⊤ := by
      by_contra h
      exact (hfinite h).1 hE
    rw [show (E.parallelReadoutPOVM F) = G from rfl, hG, hE]
    simp
  by_cases hF : F.readoutProjectiveDiameter = ⊤
  · have hG : G.readoutProjectiveDiameter = ⊤ := by
      by_contra h
      exact (hfinite h).2 hF
    rw [show (E.parallelReadoutPOVM F) = G from rfl, hG, hF]
    simp
  have ePD := E.readoutProjectiveDiameter_ne_top_iff.mp hE
  have fPD := F.readoutProjectiveDiameter_ne_top_iff.mp hF
  change G.readoutProjectiveDiameter = _
  apply le_antisymm
  · unfold readoutProjectiveDiameter at ⊢
    rw [positiveMapProjectiveDiameter_effectReadoutMap G.ops G.posSemidef,
      nonzeroEffectProjectiveDiameter]
    refine iSup_le fun x ↦ iSup_le fun y ↦ ?_
    let p : Fin k × Fin l := finProdFinEquiv.symm x.val
    let q : Fin k × Fin l := finProdFinEquiv.symm y.val
    have hx : finProdFinEquiv p = x.val := finProdFinEquiv.apply_symm_apply _
    have hy : finProdFinEquiv q = y.val := finProdFinEquiv.apply_symm_apply _
    have hx0 : G.ops (finProdFinEquiv p) ≠ 0 := hx ▸ x.property
    have hy0 : G.ops (finProdFinEquiv q) ≠ 0 := hy ▸ y.property
    obtain ⟨hi, hj⟩ := (E.parallelReadoutPOVM_ops_ne_zero_iff F p.1 p.2).mp hx0
    obtain ⟨hi', hj'⟩ := (E.parallelReadoutPOVM_ops_ne_zero_iff F q.1 q.2).mp hy0
    change G.effectDistance x.val y.val ≤ _
    rw [← hx, ← hy, E.parallel_effectDistance F _ _ _ _
      (ePD _ hi) (ePD _ hi') (fPD _ hj) (fPD _ hj')]
    exact add_le_add (E.effectDistance_le_readoutProjectiveDiameter hi hi')
      (F.effectDistance_le_readoutProjectiveDiameter hj hj')
  · obtain ⟨i, i', hi, hi', he⟩ :=
      exists_effect_pair_projectiveEDist_eq_diameter E.ops E.posSemidef E.exists_effect_ne_zero
    obtain ⟨j, j', hj, hj', hf⟩ :=
      exists_effect_pair_projectiveEDist_eq_diameter F.ops F.posSemidef F.exists_effect_ne_zero
    change E.effectDistance i i' = E.readoutProjectiveDiameter at he
    change F.effectDistance j j' = F.readoutProjectiveDiameter at hf
    rw [← he, ← hf, ← E.parallel_effectDistance F _ _ _ _
      (ePD _ hi) (ePD _ hi') (fPD _ hj) (fPD _ hj')]
    exact G.effectDistance_le_readoutProjectiveDiameter
      ((E.parallelReadoutPOVM_ops_ne_zero_iff F i j).mpr ⟨hi,hj⟩)
      ((E.parallelReadoutPOVM_ops_ne_zero_iff F i' j').mpr ⟨hi',hj'⟩)

end POVM
