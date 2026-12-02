/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Real.BirkhoffBoundaryDiameter
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Hilbert projective diameter of a positive rectangular matrix

For a strictly positive real matrix the projective diameter is the logarithm
of the largest cross ratio of four entries. Standard basis inputs witness
the diameter, even though its definition uses strictly positive inputs.
-/

open scoped BigOperators ENNReal Matrix

namespace ProperCone

variable {ι : Type*}

local notation "Orth[" i "]" => ProperCone.positive ℝ (i → ℝ)

private theorem orthant_salient :
    ((Orth[ι] : ProperCone ℝ (ι → ℝ)) : ConvexCone ℝ (ι → ℝ)).Salient := by
  intro x hx hn hneg
  exact hn (le_antisymm (neg_nonneg.mp hneg) hx)

/-- The interior of the finite nonnegative orthant consists of vectors
whose coordinates are strictly positive. -/
theorem mem_interior_positive_pi_iff [Finite ι] (x : ι → ℝ) :
    x ∈ interior (Orth[ι] : Set (ι → ℝ)) ↔ ∀ i, 0 < x i := by
  have heq : (Orth[ι] : Set (ι → ℝ)) = Set.pi Set.univ (fun _ => Set.Ici (0 : ℝ)) := by
    ext y
    simp [Pi.le_def]
  rw [heq, interior_pi_set Set.finite_univ]
  simp

private theorem positive_ne_zero [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    x ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h
  exact (hx i).ne' (congrFun h i)

/-- A least coordinate ratio gives the exact lower order scale in the
nonnegative orthant. -/
theorem lowerRatio_positive_pi_eq_at_min [Fintype ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {j : ι}
    (hj : ∀ i, x j / y j ≤ x i / y i) :
    Orth[ι].lowerRatio x y = x j / y j := by
  have hn : y ≠ 0 := fun h => (hy j).ne' (congrFun h j)
  have hc : x ∈ Orth[ι] := fun i => (hx i).le
  have hd : y ∈ Orth[ι] := fun i => (hy i).le
  have hh := lowerRatio_mem_of_salient (orthant_salient (ι := ι)) hc hd hn
  apply le_antisymm
  · exact (le_div_iff₀ (hy j)).2 (sub_nonneg.mp (hh.2 j))
  · apply le_csSup (lowerRatio_bddAbove_of_salient (orthant_salient (ι := ι)) hd hn)
    refine ⟨(div_pos (hx j) (hy j)).le, fun i => ?_⟩
    exact sub_nonneg.mpr ((le_div_iff₀ (hy i)).1 (hj i))

/-- The projective distance of strictly positive vectors is at most
`log R` exactly when every coordinate cross ratio is at most `R`. -/
theorem projectiveEDist_positive_pi_le_log_iff [Fintype ι] [Nonempty ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {R : ℝ} (hR : 1 ≤ R) :
    Orth[ι].projectiveEDist x y ≤ ENNReal.ofReal (Real.log R) ↔
      ∀ i j, x i * y j ≤ R * (y i * x j) := by
  classical
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ (fun i => x i / y i)
    Finset.univ_nonempty
  obtain ⟨q, _, hq⟩ := Finset.exists_min_image Finset.univ (fun i => y i / x i)
    Finset.univ_nonempty
  have hpx (i : ι) := hp i (Finset.mem_univ _)
  have hqy (i : ι) := hq i (Finset.mem_univ _)
  rw [projectiveEDist_le_ofReal_iff_one_le_mul_lowerRatios (orthant_salient (ι := ι))
    (fun i => (hx i).le) (positive_ne_zero hx) (fun i => (hy i).le) (positive_ne_zero hy)
    (Real.log_nonneg hR),
    Real.exp_log (zero_lt_one.trans_le hR),
    lowerRatio_positive_pi_eq_at_min hx hy hpx, lowerRatio_positive_pi_eq_at_min hy hx hqy]
  have hprod (i j : ι) :
      1 ≤ R * (x j / y j * (y i / x i)) ↔ x i * y j ≤ R * (y i * x j) := by
    rw [div_mul_div_comm, ← mul_div_assoc, le_div_iff₀ (mul_pos (hy j) (hx i)), one_mul]
    rw [mul_comm (y j), mul_comm (x j)]
  constructor
  · intro h i j
    apply (hprod i j).mp
    calc
      1 ≤ R * (x p / y p * (y q / x q)) := h
      _ ≤ R * (x j / y j * (y i / x i)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hpx j) (hqy i) (div_pos (hy q) (hx q)).le
            (div_pos (hx j) (hy j)).le) (zero_le_one.trans hR)
  · intro h
    exact (hprod q p).mpr (h q p)

section Matrix

variable {κ : Type*} [Fintype κ]

private theorem mulVec_mulVec_eq_sum (A : Matrix ι κ ℝ) (x y : κ → ℝ) (i j : ι) :
    (A *ᵥ x) i * (A *ᵥ y) j =
      ∑ k, ∑ l, (A i k * A j l) * (x k * y l) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A uniform bound on the cross products of a matrix is
inherited by pairs of its outputs on nonnegative vectors. -/
theorem mulVec_crossRatio_bound {A : Matrix ι κ ℝ} {x y : κ → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) {R : ℝ}
    (hA : ∀ i j k l, A i k * A j l ≤ R * (A j k * A i l)) :
    ∀ i j, (A *ᵥ x) i * (A *ᵥ y) j ≤ R * ((A *ᵥ y) i * (A *ᵥ x) j) := by
  intro i j
  rw [mulVec_mulVec_eq_sum A x y, mul_comm ((A *ᵥ y) i), mulVec_mulVec_eq_sum A x y,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (hA i j k l) (mul_nonneg (hx k) (hy l))

/-- The projective distance between two columns is bounded by the
interior diameter of their strictly positive matrix. -/
theorem projectiveEDist_cols_le_diameter [Fintype ι] [Nonempty ι]
    (A : Matrix ι κ ℝ) (hA : ∀ i k, 0 < A i k) (k l : κ) :
    Orth[ι].projectiveEDist (fun i => A i k) (fun i => A i l) ≤
      Orth[κ].projectiveDiameter Orth[ι] A.mulVecLin := by
  classical
  have hmap : ∀ x ∈ Orth[κ], A.mulVecLin x ∈ Orth[ι] := by
    intro x hx i
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k).le (hx k)
  let T := A.mulVecLin.toContinuousLinearMap
  let e (k : κ) : κ → ℝ := Pi.single k (1 : ℝ)
  have hcol (k : κ) : T (e k) = fun i => A i k := by
    change A *ᵥ Pi.single k 1 = _
    exact Matrix.mulVec_single_one A k
  have he (k : κ) : e k ∈ Orth[κ] := by
    intro q
    by_cases h : q = k <;> simp [e, h]
  have hn (k : κ) : T (e k) ≠ 0 :=
    positive_ne_zero (fun i => by rw [hcol]; exact hA i k)
  have hu : (fun _ : κ => (1 : ℝ)) ∈ interior (Orth[κ] : Set (κ → ℝ)) :=
    (mem_interior_positive_pi_iff _).2 fun _ => zero_lt_one
  have hh := projectiveEDist_map_le_diameter_of_cone (orthant_salient (ι := ι))
    (T := T) hmap hu (he k) (he l) (hn k) (hn l)
  rw [hcol k, hcol l] at hh
  exact hh

/-- The projective diameter of a strictly positive rectangular matrix is
bounded by `log R` exactly when every entry cross ratio is at most `R`.
The diameter-to-entry implication tests two standard basis vectors via the boundary
diameter theorem, not by treating them as interior points. -/
theorem projectiveDiameter_mulVecLin_le_log_iff [Fintype ι] [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) (hA : ∀ i k, 0 < A i k) {R : ℝ} (hR : 1 ≤ R) :
    Orth[κ].projectiveDiameter Orth[ι] A.mulVecLin ≤ ENNReal.ofReal (Real.log R) ↔
      ∀ i j k l, A i k * A j l ≤ R * (A j k * A i l) := by
  constructor
  · intro hd i j k l
    have hb := (projectiveEDist_cols_le_diameter A hA k l).trans hd
    simpa only [mul_comm (A i l)] using
      (projectiveEDist_positive_pi_le_log_iff (fun i => hA i k)
        (fun i => hA i l) hR).1 hb i j
  · intro h
    unfold projectiveDiameter
    refine iSup_le fun ⟨x, hx⟩ => iSup_le fun ⟨y, hy⟩ => ?_
    have hxp := (mem_interior_positive_pi_iff x).1 hx
    have hyp := (mem_interior_positive_pi_iff y).1 hy
    have hp (v : κ → ℝ) (hv : ∀ k, 0 < v k) (i : ι) : 0 < (A *ᵥ v) i :=
      Finset.sum_pos (fun k _ => mul_pos (hA i k) (hv k)) Finset.univ_nonempty
    exact (projectiveEDist_positive_pi_le_log_iff (hp x hxp) (hp y hyp) hR).2
      (mulVec_crossRatio_bound (fun k => (hxp k).le) (fun k => (hyp k).le) h)

variable [Fintype ι] [Nonempty ι] [Nonempty κ]

/-- The largest ratio of opposite products in a rectangular array. -/
noncomputable def matrixCrossRatioMax (A : Matrix ι κ ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α := ι × ι × κ × κ)) fun p =>
    (A p.1 p.2.2.1 * A p.2.1 p.2.2.2) / (A p.2.1 p.2.2.1 * A p.1 p.2.2.2)

private theorem matrixCrossRatioMax_le_iff (A : Matrix ι κ ℝ) (hA : ∀ i k, 0 < A i k) (R : ℝ) :
    matrixCrossRatioMax A ≤ R ↔ ∀ i j k l, A i k * A j l ≤ R * (A j k * A i l) := by
  classical
  unfold matrixCrossRatioMax
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i j k l
    exact (div_le_iff₀ (mul_pos (hA j k) (hA i l))).1 (h (i, j, k, l) (Finset.mem_univ _))
  · rintro h ⟨i, j, k, l⟩ _
    exact (div_le_iff₀ (mul_pos (hA j k) (hA i l))).2 (h i j k l)

/-- Birkhoff's positive-matrix formula: the projective diameter of a
strictly positive rectangular matrix is the logarithm of its largest
entry cross ratio. Both index types are finite and nonempty. -/
theorem projectiveDiameter_mulVecLin_eq_log_crossRatioMax (A : Matrix ι κ ℝ)
    (hA : ∀ i k, 0 < A i k) :
    Orth[κ].projectiveDiameter Orth[ι] A.mulVecLin =
      ENNReal.ofReal (Real.log (matrixCrossRatioMax A)) := by
  let δ := Orth[κ].projectiveDiameter Orth[ι] A.mulVecLin
  let R := matrixCrossRatioMax A
  have hR : 1 ≤ R := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨k⟩ := ‹Nonempty κ›
    have h := (matrixCrossRatioMax_le_iff A hA R).1 le_rfl i i k k
    exact (le_mul_iff_one_le_left (mul_pos (hA i k) (hA i k))).mp h
  have hub : δ ≤ ENNReal.ofReal (Real.log R) :=
    (projectiveDiameter_mulVecLin_le_log_iff A hA hR).2
      ((matrixCrossRatioMax_le_iff A hA R).1 le_rfl)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hub
  have hex : 1 ≤ Real.exp δ.toReal := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr ENNReal.toReal_nonneg
  have hle : R ≤ Real.exp δ.toReal := by
    apply (matrixCrossRatioMax_le_iff A hA _).2
    apply (projectiveDiameter_mulVecLin_le_log_iff A hA hex).1
    rw [Real.log_exp, ENNReal.ofReal_toReal hfin]
  refine le_antisymm hub ?_
  change ENNReal.ofReal (Real.log R) ≤ δ
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.log_exp] using Real.log_le_log (zero_lt_one.trans_le hR) hle

/-- Some pair of standard basis inputs attains the full projective
diameter, as witnessed by the two corresponding columns. -/
theorem exists_cols_projectiveEDist_eq_diameter (A : Matrix ι κ ℝ)
    (hA : ∀ i k, 0 < A i k) :
    ∃ k l, Orth[ι].projectiveEDist (fun i => A i k) (fun i => A i l) =
      Orth[κ].projectiveDiameter Orth[ι] A.mulVecLin := by
  classical
  obtain ⟨⟨i, j, k, l⟩, _, he⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty (α := ι × ι × κ × κ)) (fun p =>
      (A p.1 p.2.2.1 * A p.2.1 p.2.2.2) / (A p.2.1 p.2.2.1 * A p.1 p.2.2.2))
  change matrixCrossRatioMax A = (A i k * A j l) / (A j k * A i l) at he
  refine ⟨k, l, le_antisymm (projectiveEDist_cols_le_diameter A hA k l) ?_⟩
  let d := Orth[ι].projectiveEDist (fun i => A i k) (fun i => A i l)
  rw [projectiveDiameter_mulVecLin_eq_log_crossRatioMax A hA]
  change ENNReal.ofReal (Real.log (matrixCrossRatioMax A)) ≤ d
  by_cases hd : d = ⊤
  · rw [hd]; exact le_top
  have hex : 1 ≤ Real.exp d.toReal := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr ENNReal.toReal_nonneg
  have hb : d ≤ ENNReal.ofReal (Real.log (Real.exp d.toReal)) := by
    rw [Real.log_exp, ENNReal.ofReal_toReal hd]
  have hr := (projectiveEDist_positive_pi_le_log_iff (fun i => hA i k)
    (fun i => hA i l) hex).1 hb i j
  have hle : matrixCrossRatioMax A ≤ Real.exp d.toReal := by
    rw [he]
    exact (div_le_iff₀ (mul_pos (hA j k) (hA i l))).2 (by simpa only [mul_comm (A j k)] using hr)
  have hpos : 0 < matrixCrossRatioMax A := by
    rw [he]
    exact div_pos (mul_pos (hA i k) (hA j l)) (mul_pos (hA j k) (hA i l))
  rw [← ENNReal.ofReal_toReal hd]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.log_exp] using Real.log_le_log hpos hle

end Matrix

end ProperCone
