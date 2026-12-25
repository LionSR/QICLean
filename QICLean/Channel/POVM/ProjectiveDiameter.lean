/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.ProjectiveTraceContraction
public import QICLean.Channel.POVM.Basic
import QICLean.Channel.KrausMap.ProjectiveResolution
import QICLean.Channel.KrausMap.SupportCompletion
import QICLean.Analysis.Optimization.MatrixProjectiveDistance
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Optimization.ProjectiveTraceGeometry
import QICLean.Analysis.Real.BirkhoffAdjointDiameter

/-!
# Projective diameter of a finite measurement readout

The extended projective diameter of the map taking the traces against a finite
positive effect family into a diagonal matrix is the supremum of the pairwise
Hilbert distances between its nonzero effects. Coordinate output probes give
the lower bound. For the upper bound, nonnegative combinations of those probes
preserve the same cross inequality. This applies the trace cross characterization
underlying the adjoint-duality argument of Reeb, Kastoryano, and Wolf
(arXiv:1102.5170, Lemma 17) to a measurement readout.
-/

@[expose] public section

open Matrix SemidefiniteProgram
open scoped Matrix ComplexOrder MatrixOrder ENNReal

noncomputable section

namespace Matrix

variable {d n : ℕ}

local notation "Mat " m:max => Matrix (Fin m) (Fin m) ℂ
local notation "Cone " m:max => HermitianMatrix.psdCone (Fin m)

/-- The classical readout of an effect family, stored as a diagonal matrix. -/
def effectReadoutMap (E : Fin n → Mat d) : Mat d →ₗ[ℂ] Mat n where
  toFun X := diagonal fun i ↦ (E i * X).trace
  map_add' X Y := by
    ext i j
    by_cases h : i = j <;> simp [h, mul_add, trace_add]
  map_smul' c X := by
    ext i j
    by_cases h : i = j <;> simp [h, trace_smul]

@[simp] theorem effectReadoutMap_apply (E : Fin n → Mat d) (X : Mat d) :
    effectReadoutMap E X = diagonal (fun i ↦ (E i * X).trace) := rfl

/-- Positive effects give a positive diagonal readout map. -/
theorem effectReadoutMap_positive (E : Fin n → Mat d)
    (hE : ∀ i, (E i).PosSemidef) :
    IsPositiveMap (effectReadoutMap E) :=
  fun _ hX ↦ PosSemidef.diagonal fun i ↦ (hE i).trace_mul_nonneg hX

/-- Effects resolving the identity give trace-preserving readout. -/
theorem trace_effectReadoutMap_of_sum_eq_one (E : Fin n → Mat d)
    (hE : ∑ i, E i = 1) (X : Mat d) :
    (effectReadoutMap E X).trace = X.trace := by
  rw [effectReadoutMap_apply, trace_diagonal, ← trace_sum, ← Matrix.sum_mul, hE, one_mul]

private theorem re_trace_mul_effectReadoutMap (E : Fin n → Mat d) (A : Mat n)
    (X : Mat d) (hX : X.PosSemidef) (hE : ∀ i, (E i).PosSemidef) :
    (A * effectReadoutMap E X).trace.re = ∑ i, (A i i).re * (E i * X).trace.re := by
  change (∑ i, (A * diagonal (fun j ↦ (E j * X).trace)) i i).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := (Complex.nonneg_iff.mp ((hE i).trace_mul_nonneg hX)).2.symm
  rw [mul_diagonal, Complex.mul_re, hi, mul_zero, sub_zero]

private theorem trace_probe_coordinate (E : Fin n → Mat d) (i : Fin n)
    (X : Mat d) (hX : X.PosSemidef) (hE : ∀ i, (E i).PosSemidef) :
    (diagonal (Pi.single i (1 : ℂ)) * effectReadoutMap E X).trace.re = (E i * X).trace.re := by
  rw [re_trace_mul_effectReadoutMap E _ X hX hE]
  have hh (j : Fin n) : ((Pi.single i (1 : ℂ) : Fin n → ℂ) j).re = if j = i then 1 else 0 := by
    by_cases h : j = i <;> simp [h]
  simp_rw [diagonal_apply_eq, hh, ite_mul, one_mul, zero_mul]
  simp


private theorem coordinate_probe_posSemidef (i : Fin n) :
    (diagonal (Pi.single i (1 : ℂ))).PosSemidef :=
  PosSemidef.diagonal fun j ↦ by
    by_cases h : i = j <;> simp [h, eq_comm]

private theorem effectReadout_cross_iff (E : Fin n → Mat d)
    (hE : ∀ i, (E i).PosSemidef) {R : ℝ} :
    (∀ X Y : Mat d, X.PosSemidef → Y.PosSemidef →
      ∀ A B : Mat n, A.PosSemidef → B.PosSemidef →
        (A * effectReadoutMap E X).trace.re * (B * effectReadoutMap E Y).trace.re ≤
          R * ((A * effectReadoutMap E Y).trace.re * (B * effectReadoutMap E X).trace.re)) ↔
    (∀ i j : Fin n, ∀ X Y : Mat d, X.PosSemidef → Y.PosSemidef →
      (E i * X).trace.re * (E j * Y).trace.re ≤
        R * ((E i * Y).trace.re * (E j * X).trace.re)) := by
  constructor
  · intro h i j X Y hX hY
    simpa only [trace_probe_coordinate E _ _ hX hE, trace_probe_coordinate E _ _ hY hE] using
      h X Y hX hY _ _ (coordinate_probe_posSemidef i) (coordinate_probe_posSemidef j)
  · intro h X Y hX hY A B hA hB
    rw [re_trace_mul_effectReadoutMap E A X hX hE, re_trace_mul_effectReadoutMap E B Y hY hE,
      re_trace_mul_effectReadoutMap E A Y hY hE, re_trace_mul_effectReadoutMap E B X hX hE,
      Fintype.sum_mul_sum, Fintype.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hi := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1
    have hj := (Complex.nonneg_iff.mp (hB.diag_nonneg (i := j))).1
    convert mul_le_mul_of_nonneg_left (h i j X Y hX hY) (mul_nonneg hi hj) using 1 <;> ring

private theorem projectiveEDist_of_posSemidef_le_log_iff_trace_cross
    {U V : Mat d} (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hUn : U ≠ 0) (hVn : V ≠ 0) {R : ℝ} (hR : 1 ≤ R) :
    (Cone d).projectiveEDist (HermitianMatrix.ofMatrix _ U hU.isHermitian)
      (HermitianMatrix.ofMatrix _ V hV.isHermitian) ≤ ENNReal.ofReal (Real.log R) ↔
    ∀ X Y : Mat d, X.PosSemidef → Y.PosSemidef →
      (U * X).trace.re * (V * Y).trace.re ≤ R * ((U * Y).trace.re * (V * X).trace.re) := by
  let u := HermitianMatrix.ofMatrix (Fin d) U hU.isHermitian
  let v := HermitianMatrix.ofMatrix (Fin d) V hV.isHermitian
  have hu : u ∈ Cone d := hU
  have hv : v ∈ Cone d := hV
  have hun : u ≠ 0 := by
    intro h
    exact hUn (by simpa [u] using (congrArg (HermitianMatrix.toMatrix (Fin d)) h))
  have hvn : v ≠ 0 := by
    intro h
    exact hVn (by simpa [v] using (congrArg (HermitianMatrix.toMatrix (Fin d)) h))
  change (Cone d).projectiveEDist u v ≤ _ ↔ _
  rw [ProperCone.projectiveEDist_le_log_iff_inner_cross
    (HermitianMatrix.psdCone_salient (n := Fin d)) (HermitianMatrix.innerDual_psdCone _)
    hu hun hv hvn hR]
  have hpair (x : HermitianMatrix (Fin d)) :
      inner ℝ x u = (U * HermitianMatrix.toMatrix _ x).trace.re ∧
        inner ℝ x v = (V * HermitianMatrix.toMatrix _ x).trace.re := by
    constructor <;> rw [HermitianMatrix.inner_eq_re_trace_mul, trace_mul_comm] <;> rfl
  constructor
  · intro h X Y hX hY
    have hh := h (HermitianMatrix.ofMatrix _ X hX.isHermitian) hX
      (HermitianMatrix.ofMatrix _ Y hY.isHermitian) hY
    simpa only [(hpair _).1, (hpair _).2, HermitianMatrix.toMatrix_ofMatrix,
      mul_comm (V * X).trace.re] using hh
  · intro h x hx y hy
    simpa only [(hpair _).1, (hpair _).2,
      mul_comm (V * HermitianMatrix.toMatrix _ x).trace.re] using
      h (HermitianMatrix.toMatrix _ x) (HermitianMatrix.toMatrix _ y) hx hy

/-- The projective diameter of the nonzero effects, with the empty supremum equal to zero. -/
def nonzeroEffectProjectiveDiameter (E : Fin n → Mat d)
    (hE : ∀ i, (E i).PosSemidef) : ℝ≥0∞ :=
  ⨆ (i : {i : Fin n // E i ≠ 0}) (j : {j : Fin n // E j ≠ 0}),
    (Cone d).projectiveEDist (HermitianMatrix.ofMatrix _ (E i) (hE i).isHermitian)
      (HermitianMatrix.ofMatrix _ (E j) (hE j).isHermitian)

private theorem effectReadout_le_log_iff_effects (E : Fin n → Mat d)
    (hE : ∀ i, (E i).PosSemidef) {R : ℝ} (hR : 1 ≤ R) :
    positiveMapProjectiveDiameter (effectReadoutMap E) (effectReadoutMap_positive E hE) ≤
        ENNReal.ofReal (Real.log R) ↔
      nonzeroEffectProjectiveDiameter E hE ≤ ENNReal.ofReal (Real.log R) := by
  rw [positiveMapProjectiveDiameter_le_log_iff_trace_cross _ _ hR, effectReadout_cross_iff E hE]
  constructor
  · intro h
    refine iSup_le fun i ↦ iSup_le fun j ↦ ?_
    exact (projectiveEDist_of_posSemidef_le_log_iff_trace_cross
      (hE i) (hE j) i.property j.property hR).2 (h i j)
  · intro h i j X Y hX hY
    by_cases hi : E i = 0
    · simp [hi]
    by_cases hj : E j = 0
    · simp [hj]
    let ii : {i : Fin n // E i ≠ 0} := ⟨i, hi⟩
    let jj : {j : Fin n // E j ≠ 0} := ⟨j, hj⟩
    have hcut := (le_iSup₂ ii jj).trans h
    exact (projectiveEDist_of_posSemidef_le_log_iff_trace_cross
      (hE i) (hE j) hi hj hR).1 hcut X Y hX hY

private theorem eq_of_ennreal_le_log_iff {p q : ℝ≥0∞}
    (h : ∀ R : ℝ, 1 ≤ R →
      (p ≤ ENNReal.ofReal (Real.log R) ↔ q ≤ ENNReal.ofReal (Real.log R))) : p = q := by
  have aux {a b : ℝ≥0∞} (hab : ∀ R : ℝ, 1 ≤ R →
      b ≤ ENNReal.ofReal (Real.log R) → a ≤ ENNReal.ofReal (Real.log R)) : a ≤ b := by
    by_cases hb : b = ⊤
    · simp [hb]
    have h1 : 1 ≤ Real.exp b.toReal := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr ENNReal.toReal_nonneg
    have htr : ENNReal.ofReal (Real.log (Real.exp b.toReal)) = b := by
      rw [Real.log_exp, ENNReal.ofReal_toReal hb]
    have hh := hab _ h1 htr.ge
    rwa [htr] at hh
  exact le_antisymm (aux fun R hR ↦ (h R hR).2) (aux fun R hR ↦ (h R hR).1)

/-- The readout diameter equals the supremum of the distances between nonzero effects,
including infinite diameter and the all-zero family. -/
theorem positiveMapProjectiveDiameter_effectReadoutMap (E : Fin n → Mat d)
    (hE : ∀ i, (E i).PosSemidef) :
    positiveMapProjectiveDiameter (effectReadoutMap E) (effectReadoutMap_positive E hE) =
      nonzeroEffectProjectiveDiameter E hE :=
  eq_of_ennreal_le_log_iff fun _ hR ↦ effectReadout_le_log_iff_effects E hE hR

/-- If there is a nonzero effect, the diameter is actually attained by an effect pair.
The pair may have infinite projective distance. -/
theorem exists_effect_pair_projectiveEDist_eq_diameter (E : Fin n → Mat d)
    (hE : ∀ i, (E i).PosSemidef) (hnz : ∃ i, E i ≠ 0) :
    ∃ (i j : Fin n), E i ≠ 0 ∧ E j ≠ 0 ∧
      (Cone d).projectiveEDist (HermitianMatrix.ofMatrix _ (E i) (hE i).isHermitian)
        (HermitianMatrix.ofMatrix _ (E j) (hE j).isHermitian) =
      positiveMapProjectiveDiameter (effectReadoutMap E) (effectReadoutMap_positive E hE) := by
  let I := {i : Fin n // E i ≠ 0}
  let f (i j : I) := (Cone d).projectiveEDist
    (HermitianMatrix.ofMatrix _ (E i) (hE i).isHermitian)
    (HermitianMatrix.ofMatrix _ (E j) (hE j).isHermitian)
  obtain ⟨k, hk⟩ := hnz
  let : Nonempty I := ⟨⟨k, hk⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : I ↦ ⨆ j : I, f i j)
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := f i)
  refine ⟨i, j, i.property, j.property, ?_⟩
  rw [positiveMapProjectiveDiameter_effectReadoutMap E hE]
  exact hj.trans hi

private theorem projectiveEDist_of_posSemidef_ne_top_iff_kernel_eq
    {U V : Mat d} (hU : U.PosSemidef) (hV : V.PosSemidef) (hUn : U ≠ 0) (hVn : V ≠ 0) :
    (Cone d).projectiveEDist (HermitianMatrix.ofMatrix _ U hU.isHermitian)
      (HermitianMatrix.ofMatrix _ V hV.isHermitian) ≠ ⊤ ↔
      ∀ z, U *ᵥ z = 0 ↔ V *ᵥ z = 0 := by
  let u := HermitianMatrix.ofMatrix (Fin d) U hU.isHermitian
  let v := HermitianMatrix.ofMatrix (Fin d) V hV.isHermitian
  have hu : HermitianMatrix.toMatrix _ u = U := rfl
  have hv : HermitianMatrix.toMatrix _ v = V := rfl
  have huP : (HermitianMatrix.toMatrix _ u).PosSemidef := hU
  have hvP : (HermitianMatrix.toMatrix _ v).PosSemidef := hV
  change (Cone d).projectiveEDist u v ≠ ⊤ ↔ _
  rw [HermitianMatrix.projectiveEDist_eq_log_norm_supportInvSqrt_or_top huP hvP
    (by simpa only [hu] using hUn) (by simpa only [hv] using hVn)]
  simp only [hu, hv]
  split_ifs with h
  · exact iff_of_true ENNReal.ofReal_ne_top h
  · exact iff_of_false (not_not_intro rfl) h

/-- There is finite projective diameter exactly when all nonzero effects have the
same kernel. No normalization is required, so common proper supports are allowed. -/
theorem positiveMapProjectiveDiameter_effectReadoutMap_ne_top_iff (E : Fin n → Mat d)
    (hE : ∀ i, (E i).PosSemidef) :
    positiveMapProjectiveDiameter (effectReadoutMap E) (effectReadoutMap_positive E hE) ≠ ⊤ ↔
      ∀ i j, E i ≠ 0 → E j ≠ 0 → ∀ z, E i *ᵥ z = 0 ↔ E j *ᵥ z = 0 := by
  rw [positiveMapProjectiveDiameter_effectReadoutMap E hE, nonzeroEffectProjectiveDiameter]
  constructor
  · intro h i j hi hj
    let ii : {i : Fin n // E i ≠ 0} := ⟨i, hi⟩
    let jj : {j : Fin n // E j ≠ 0} := ⟨j, hj⟩
    exact (projectiveEDist_of_posSemidef_ne_top_iff_kernel_eq (hE i) (hE j) hi hj).1
      (ne_top_of_le_ne_top h (le_iSup₂ (f := fun i j : {i : Fin n // E i ≠ 0} ↦
        (Cone d).projectiveEDist (HermitianMatrix.ofMatrix _ (E i) (hE i).isHermitian)
          (HermitianMatrix.ofMatrix _ (E j) (hE j).isHermitian)) ii jj))
  · intro h
    exact iSup_ne_top fun i ↦ iSup_ne_top fun j ↦
      (projectiveEDist_of_posSemidef_ne_top_iff_kernel_eq (hE i) (hE j) i.property j.property).2
        (h i j i.property j.property)

/-- With the identity resolution of a POVM, a common kernel is necessarily trivial.
The readout has finite projective diameter exactly when every nonzero effect is
positive definite; zero effects never affect this criterion. -/
theorem positiveMapProjectiveDiameter_effectReadoutMap_ne_top_iff_of_sum_eq_one
    (E : Fin n → Mat d) (hE : ∀ i, (E i).PosSemidef) (hs : ∑ i, E i = 1) :
    positiveMapProjectiveDiameter (effectReadoutMap E) (effectReadoutMap_positive E hE) ≠ ⊤ ↔
      ∀ i, E i ≠ 0 → (E i).PosDef := by
  rw [positiveMapProjectiveDiameter_effectReadoutMap_ne_top_iff E hE]
  constructor
  · intro h i hi
    apply (hE i).posDef_iff_mulVec_injective.2
    have hz (x : Fin d → ℂ) (hx : E i *ᵥ x = 0) : x = 0 := by
      have hh (j : Fin n) : E j *ᵥ x = 0 := by
        by_cases hj : E j = 0
        · simp [hj]
        · exact (h i j hi hj x).1 hx
      calc
        x = (1 : Mat d) *ᵥ x := (one_mulVec x).symm
        _ = ∑ j, E j *ᵥ x := by rw [← hs, Matrix.sum_mulVec]
        _ = 0 := by simp [hh]
    intro x y heq
    have hxy : E i *ᵥ (x - y) = 0 := by rw [mulVec_sub, heq, sub_self]
    exact sub_eq_zero.mp (hz _ hxy)
  · intro h i j hi hj x
    have hz {k : Fin n} (hk : E k ≠ 0) : E k *ᵥ x = 0 ↔ x = 0 := by
      simpa only [Matrix.mulVec_zero] using
        ((h k hk).mulVec_injective.eq_iff (a := x) (b := 0))
    exact (hz hi).trans (hz hj).symm

/-- The diagonal readout associated to a normalized POVM is a rectangular quantum channel. -/
theorem effectReadoutMap_isChannel_of_POVM (E : POVM d n) :
    IsChannel (effectReadoutMap E.ops) := by
  let P (i : Fin n) := diagonal (Pi.single i (1 : ℂ))
  let S (i : Fin n) : Mat d →ₗ[ℂ] Mat n := tracePrepareMap (P i)
  have heq : effectReadoutMap E.ops =
      ∑ i, S i ∘ₗ singleKrausMap (E.naimarkKraus i) := by
    ext X j k : 2
    simp only [effectReadoutMap_apply, LinearMap.sum_apply, LinearMap.comp_apply, S,
      tracePrepareMap_apply, singleKrausMap_apply, trace_mul_cycle, ← E.naimarkKraus_spec,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, P]
    by_cases hjk : j = k
    · subst k
      simp [Pi.single_apply]
    · simp [diagonal_apply_ne _ hjk]
  constructor
  · rw [heq]
    exact isCPMap_sum_comp_singleKrausMap E.naimarkKraus S fun i ↦
      tracePrepareMap_isCPMap (P i) (coordinate_probe_posSemidef i)
  · exact trace_effectReadoutMap_of_sum_eq_one E.ops E.sum_eq_one

end Matrix
