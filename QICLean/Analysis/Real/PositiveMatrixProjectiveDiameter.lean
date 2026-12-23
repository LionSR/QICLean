/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import QICLean.Analysis.Real.BirkhoffProjectiveDistance
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import QICLean.Analysis.Real.BirkhoffBoundaryDiameter

/-!
# Hilbert projective diameter of a nonnegative rectangular matrix

For a strictly positive real matrix the projective diameter is the logarithm
of the largest cross ratio of four entries. Standard basis inputs witness
the diameter, even though its definition uses strictly positive inputs.
For general nonnegative matrices the diameter is the supremum of distances
between nonzero columns, and is finite exactly when those columns have the
same support.
-/

@[expose] public section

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
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_mul_sum, mul_mul_mul_comm]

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

end Matrix

section NonnegativeMatrix

variable {κ : Type*} [Fintype κ]

/-- Restricting two vectors to a set containing their supports preserves both
order ratios. Zero coordinates outside this set impose no order constraints. -/
theorem lowerRatio_positive_pi_restrict [Fintype ι] {S : Set ι} [Fintype S] {x y : ι → ℝ}
    (hx : ∀ i ∉ S, x i = 0) (hy : ∀ i ∉ S, y i = 0) :
    Orth[S].lowerRatio (fun i => x i) (fun i => y i) = Orth[ι].lowerRatio x y := by
  classical
  unfold lowerRatio
  congr 1
  ext t
  change (0 ≤ t ∧ ∀ i : S, 0 ≤ x i - t * y i) ↔
    (0 ≤ t ∧ ∀ i : ι, 0 ≤ x i - t * y i)
  constructor
  · intro ⟨ht, h⟩
    refine ⟨ht, fun i => ?_⟩
    by_cases hi : i ∈ S
    · exact h ⟨i, hi⟩
    · simp [hx i hi, hy i hi]
  · exact fun ⟨ht, h⟩ => ⟨ht, fun i => h i⟩

private theorem restrict_ne_zero {S : Set ι} {x : ι → ℝ}
    (hx : ∀ i ∉ S, x i = 0) (hn : x ≠ 0) :
    (fun i : S => x i) ≠ 0 := by
  classical
  intro h
  apply hn
  funext i
  by_cases hi : i ∈ S
  · exact congrFun h ⟨i, hi⟩
  · exact hx i hi

/-- Inclusion of a coordinate face preserves extended projective distance. -/
theorem projectiveEDist_positive_pi_restrict [Fintype ι] {S : Set ι} [Fintype S] {x y : ι → ℝ}
    (hx : ∀ i ∉ S, x i = 0) (hy : ∀ i ∉ S, y i = 0)
    (hxn : x ≠ 0) (hyn : y ≠ 0) :
    Orth[S].projectiveEDist (fun i => x i) (fun i => y i) = Orth[ι].projectiveEDist x y := by
  simp [projectiveEDist, finiteProjectiveDistance, restrict_ne_zero hx hxn,
    restrict_ne_zero hy hyn, hxn, hyn, lowerRatio_positive_pi_restrict hx hy,
    lowerRatio_positive_pi_restrict hy hx]

private theorem pos_coordinate {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hn : x ≠ 0) :
    ∃ i, 0 < x i := by
  by_contra! h
  exact hn (funext fun i => le_antisymm (h i) (hx i))

private theorem support_eq_of_lowerRatios_pos [Fintype ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxn : x ≠ 0) (hyn : y ≠ 0)
    (hxy : 0 < Orth[ι].lowerRatio x y) (hyx : 0 < Orth[ι].lowerRatio y x) (i : ι) :
    0 < x i ↔ 0 < y i := by
  have ha := (lowerRatio_mem_of_salient (orthant_salient (ι := ι)) hx hy hyn).2 i
  have hb := (lowerRatio_mem_of_salient (orthant_salient (ι := ι)) hy hx hxn).2 i
  exact ⟨fun hi => (mul_pos hyx hi).trans_le (sub_nonneg.mp hb),
    fun hi => (mul_pos hxy hi).trans_le (sub_nonneg.mp ha)⟩

/-- The cross-product test for nonzero nonnegative vectors. The test
includes pairs with different supports, for which both sides are false. -/
theorem projectiveEDist_nonnegative_pi_le_log_iff [Fintype ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxn : x ≠ 0) (hyn : y ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) :
    Orth[ι].projectiveEDist x y ≤ ENNReal.ofReal (Real.log R) ↔
      ∀ i j, x i * y j ≤ R * (y i * x j) := by
  classical
  have hface (hs : ∀ i, 0 < x i ↔ 0 < y i) :
      Orth[ι].projectiveEDist x y ≤ ENNReal.ofReal (Real.log R) ↔
        ∀ i j, x i * y j ≤ R * (y i * x j) := by
    let S : Set ι := {i | 0 < x i}
    let _ : Nonempty S := by
      obtain ⟨i, hi⟩ := pos_coordinate hx hxn
      exact ⟨⟨i, hi⟩⟩
    have hx0 (i : ι) (hi : i ∉ S) : x i = 0 := le_antisymm (le_of_not_gt hi) (hx i)
    have hy0 (i : ι) (hi : i ∉ S) : y i = 0 :=
      le_antisymm (le_of_not_gt fun h => hi ((hs i).2 h)) (hy i)
    rw [← projectiveEDist_positive_pi_restrict hx0 hy0 hxn hyn,
      projectiveEDist_positive_pi_le_log_iff (fun i : S => i.property)
        (fun i : S => (hs i).1 i.property) hR]
    constructor
    · intro h i j
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · exact h ⟨i, hi⟩ ⟨j, hj⟩
        · simp [hx0 j hj, hy0 j hj]
      · simp [hx0 i hi, hy0 i hi]
    · exact fun h i j => h i j
  constructor
  · intro hd
    obtain ⟨ha, hb⟩ := (projectiveEDist_ne_top_iff hxn hyn).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd)
    exact (hface (support_eq_of_lowerRatios_pos hx hy hxn hyn ha hb)).1 hd
  · intro h
    obtain ⟨k, hk⟩ := pos_coordinate hx hxn
    obtain ⟨l, hl⟩ := pos_coordinate hy hyn
    apply (hface fun i => ⟨fun hi => ?_, fun hi => ?_⟩).2 h
    · by_contra! hno
      have hyi := le_antisymm hno (hy i)
      simpa [hyi, (mul_pos hi hl).not_ge] using h i l
    · by_contra! hno
      have hxi := le_antisymm hno (hx i)
      simpa [hxi, (mul_pos hk hi).not_ge] using h k i

private theorem nonnegative_mulVec_mem (A : Matrix ι κ ℝ)
    (hA : ∀ i k, 0 ≤ A i k) (x : κ → ℝ) (hx : x ∈ Orth[κ]) :
    A.mulVecLin x ∈ Orth[ι] := fun i =>
  Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hx k)

/-- The interior diameter bounds the distance between any two nonzero
columns, including columns on the boundary of the orthant. -/
theorem projectiveEDist_nonzero_cols_le_diameter [Fintype ι]
    (A : Matrix ι κ ℝ) (hA : ∀ i k, 0 ≤ A i k) {k l : κ}
    (hk : (fun i => A i k) ≠ 0) (hl : (fun i => A i l) ≠ 0) :
    Orth[ι].projectiveEDist (fun i => A i k) (fun i => A i l) ≤
      Orth[κ].projectiveDiameter Orth[ι] A.mulVecLin := by
  classical
  let T := A.mulVecLin.toContinuousLinearMap
  let e (k : κ) : κ → ℝ := Pi.single k (1 : ℝ)
  have hcol (k : κ) : T (e k) = fun i => A i k := Matrix.mulVec_single_one A k
  have he (k : κ) : e k ∈ Orth[κ] := by
    intro q
    by_cases h : q = k <;> simp [e, h]
  have hu : (fun _ : κ => (1 : ℝ)) ∈ interior (Orth[κ] : Set (κ → ℝ)) :=
    (mem_interior_positive_pi_iff _).2 fun _ => zero_lt_one
  have hh := projectiveEDist_map_le_diameter_of_cone (orthant_salient (ι := ι))
    (T := T) (nonnegative_mulVec_mem A hA) hu (he k) (he l)
    (by simpa only [hcol] using hk) (by simpa only [hcol] using hl)
  rwa [hcol k, hcol l] at hh

/-- A nonzero nonnegative matrix maps every interior input to a nonzero vector. -/
theorem mulVecLin_ne_zero_of_pos (A : Matrix ι κ ℝ) (hA : ∀ i k, 0 ≤ A i k)
    (hAn : A ≠ 0) {x : κ → ℝ} (hx : ∀ k, 0 < x k) : A.mulVecLin x ≠ 0 := by
  classical
  have hex : ∃ i k, 0 < A i k := by
    by_contra! h
    exact hAn (Matrix.ext fun i k => le_antisymm (h i k) (hA i k))
  obtain ⟨i, k, hk⟩ := hex
  intro hn
  have h := Finset.single_le_sum (f := fun l => A i l * x l)
    (fun l _ => mul_nonneg (hA i l) (hx l).le) (Finset.mem_univ k)
  exact (mul_pos hk (hx k)).not_ge (h.trans_eq (congrFun hn i))

/-- The cross-product criterion for projective diameter applies also to
nonnegative matrices with zero entries, including the zero matrix. -/
theorem projectiveDiameter_nonnegative_mulVecLin_le_log_iff [Fintype ι]
    (A : Matrix ι κ ℝ) (hA : ∀ i k, 0 ≤ A i k) {R : ℝ} (hR : 1 ≤ R) :
    Orth[κ].projectiveDiameter Orth[ι] A.mulVecLin ≤ ENNReal.ofReal (Real.log R) ↔
      ∀ i j k l, A i k * A j l ≤ R * (A j k * A i l) := by
  classical
  constructor
  · intro hd i j k l
    by_cases hk : (fun q => A q k) = 0
    · simp [congrFun hk i, congrFun hk j]
    by_cases hl : (fun q => A q l) = 0
    · simp [congrFun hl i, congrFun hl j]
    have hb := (projectiveEDist_nonzero_cols_le_diameter A hA hk hl).trans hd
    simpa only [mul_comm (A i l)] using
      (projectiveEDist_nonnegative_pi_le_log_iff (fun q => hA q k)
        (fun q => hA q l) hk hl hR).1 hb i j
  · intro h
    by_cases hAn : A = 0
    · subst A
      simp [projectiveDiameter]
    unfold projectiveDiameter
    refine iSup_le fun ⟨x, hx⟩ => iSup_le fun ⟨y, hy⟩ => ?_
    have hxp := (mem_interior_positive_pi_iff x).1 hx
    have hyp := (mem_interior_positive_pi_iff y).1 hy
    have hx0 : x ∈ Orth[κ] := fun k => (hxp k).le
    have hy0 : y ∈ Orth[κ] := fun k => (hyp k).le
    exact (projectiveEDist_nonnegative_pi_le_log_iff (nonnegative_mulVec_mem A hA x hx0)
      (nonnegative_mulVec_mem A hA y hy0) (mulVecLin_ne_zero_of_pos A hA hAn hxp)
      (mulVecLin_ne_zero_of_pos A hA hAn hyp) hR).2 (mulVec_crossRatio_bound hx0 hy0 h)

/-- The finite interior projective diameter criterion for a nonnegative
matrix: all nonzero columns have the same support. Zero columns are ignored
because this diameter only tests interior inputs. -/
theorem projectiveDiameter_nonnegative_mulVecLin_ne_top_iff [Fintype ι]
    (A : Matrix ι κ ℝ) (hA : ∀ i k, 0 ≤ A i k) :
    Orth[κ].projectiveDiameter Orth[ι] A.mulVecLin ≠ ⊤ ↔
      ∀ k l, (fun i => A i k) ≠ 0 → (fun i => A i l) ≠ 0 →
        ∀ i, 0 < A i k ↔ 0 < A i l := by
  classical
  constructor
  · intro hd k l hk hl
    have hf := ne_top_of_le_ne_top hd (projectiveEDist_nonzero_cols_le_diameter A hA hk hl)
    obtain ⟨ha, hb⟩ := (projectiveEDist_ne_top_iff hk hl).1 hf
    exact support_eq_of_lowerRatios_pos (fun i => hA i k) (fun i => hA i l) hk hl ha hb
  · intro hs
    let ratios : ι × ι × κ × κ → ℝ := fun ⟨i, j, k, l⟩ =>
      (A i k * A j l) / (A j k * A i l)
    let R := 1 + ∑ p, ratios p
    have hq (p : ι × ι × κ × κ) : 0 ≤ ratios p :=
      div_nonneg (mul_nonneg (hA _ _) (hA _ _)) (mul_nonneg (hA _ _) (hA _ _))
    have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hq p)
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    apply (projectiveDiameter_nonnegative_mulVecLin_le_log_iff A hA hR).2
    intro i j k l
    by_cases hpos : 0 < A i k * A j l
    · have hki : 0 < A i k := pos_of_mul_pos_left hpos (hA j l)
      have hlj : 0 < A j l := pos_of_mul_pos_right hpos (hA i k)
      have hk : (fun q => A q k) ≠ 0 := fun h => hki.ne' (congrFun h i)
      have hl : (fun q => A q l) ≠ 0 := fun h => hlj.ne' (congrFun h j)
      apply (div_le_iff₀ (mul_pos ((hs k l hk hl j).2 hlj) ((hs k l hk hl i).1 hki))).1
      have hle := Finset.single_le_sum (f := ratios) (fun p _ => hq p)
        (Finset.mem_univ (i, j, k, l))
      exact hle.trans (le_add_of_nonneg_left zero_le_one)
    · exact (le_of_not_gt hpos).trans
        (mul_nonneg (zero_le_one.trans hR) (mul_nonneg (hA j k) (hA i l)))

/-- For a nonnegative matrix the interior projective diameter is the
supremum of distances between its nonzero columns. The empty supremum
for the zero matrix is zero. -/
theorem projectiveDiameter_nonnegative_mulVecLin_eq_iSup_nonzero_cols [Fintype ι]
    (A : Matrix ι κ ℝ) (hA : ∀ i k, 0 ≤ A i k) :
    Orth[κ].projectiveDiameter Orth[ι] A.mulVecLin =
      ⨆ k : {k // (fun i => A i k) ≠ 0}, ⨆ l : {l // (fun i => A i l) ≠ 0},
        Orth[ι].projectiveEDist (fun i => A i k.val) (fun i => A i l.val) := by
  classical
  let d : ℝ≥0∞ := ⨆ k : {k // (fun i => A i k) ≠ 0},
    ⨆ l : {l // (fun i => A i l) ≠ 0},
      Orth[ι].projectiveEDist (fun i => A i k.val) (fun i => A i l.val)
  change _ = d
  apply le_antisymm ?_ (iSup_le fun k => iSup_le fun l =>
    projectiveEDist_nonzero_cols_le_diameter A hA k.property l.property)
  change _ ≤ d
  by_cases hd : d = ⊤
  · rw [hd]; exact le_top
  have hex : 1 ≤ Real.exp d.toReal :=
    Real.one_le_exp ENNReal.toReal_nonneg
  have hlog : ENNReal.ofReal (Real.log (Real.exp d.toReal)) = d := by
    rw [Real.log_exp, ENNReal.ofReal_toReal hd]
  rw [← hlog]
  apply (projectiveDiameter_nonnegative_mulVecLin_le_log_iff A hA hex).2
  intro i j k l
  by_cases hk : (fun q => A q k) = 0
  · simp [congrFun hk i, congrFun hk j]
  by_cases hl : (fun q => A q l) = 0
  · simp [congrFun hl i, congrFun hl j]
  have hb : Orth[ι].projectiveEDist (fun q => A q k) (fun q => A q l) ≤ d :=
    le_iSup_of_le ⟨k, hk⟩ (le_iSup_of_le ⟨l, hl⟩ le_rfl)
  rw [← hlog] at hb
  simpa only [mul_comm (A i l)] using
    (projectiveEDist_nonnegative_pi_le_log_iff (fun q => hA q k)
      (fun q => hA q l) hk hl hex).1 hb i j

end NonnegativeMatrix

section PositiveMatrix

variable {κ : Type*} [Fintype κ]

/-- The projective distance between two columns is bounded by the
interior diameter of their strictly positive matrix. -/
theorem projectiveEDist_cols_le_diameter [Fintype ι] [Nonempty ι]
    (A : Matrix ι κ ℝ) (hA : ∀ i k, 0 < A i k) (k l : κ) :
    Orth[ι].projectiveEDist (fun i => A i k) (fun i => A i l) ≤
      Orth[κ].projectiveDiameter Orth[ι] A.mulVecLin :=
  projectiveEDist_nonzero_cols_le_diameter A (fun i q => (hA i q).le)
    (positive_ne_zero fun i => hA i k) (positive_ne_zero fun i => hA i l)

/-- The projective diameter of a strictly positive rectangular matrix is
bounded by `log R` exactly when every entry cross ratio is at most `R`.
The diameter-to-entry implication tests two standard basis vectors via the boundary
diameter theorem, not by treating them as interior points. -/
theorem projectiveDiameter_mulVecLin_le_log_iff [Fintype ι] [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) (hA : ∀ i k, 0 < A i k) {R : ℝ} (hR : 1 ≤ R) :
    Orth[κ].projectiveDiameter Orth[ι] A.mulVecLin ≤ ENNReal.ofReal (Real.log R) ↔
      ∀ i j k l, A i k * A j l ≤ R * (A j k * A i l) :=
  projectiveDiameter_nonnegative_mulVecLin_le_log_iff A (fun i k => (hA i k).le) hR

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
entry cross ratio. Both index types are finite and nonempty.
See Lemmens and Nussbaum, arXiv:1304.7921, section 2.1, after Theorem 2.9. -/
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
  have hex : 1 ≤ Real.exp δ.toReal :=
    Real.one_le_exp ENNReal.toReal_nonneg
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
  have hex : 1 ≤ Real.exp d.toReal :=
    Real.one_le_exp ENNReal.toReal_nonneg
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

end PositiveMatrix

end ProperCone
