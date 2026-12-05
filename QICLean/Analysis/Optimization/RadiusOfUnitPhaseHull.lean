/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closest points and enclosing disks for unit phases

For finitely many unit phases, the nearest point of their convex hull to
zero is also the center of the smallest enclosing disk. Outside the
perfect-discrimination case, the radius is half the longest chord.
-/

open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Complex

variable {ι : Type*} [Fintype ι]

private noncomputable def phaseAverageLM (v : ι → ℂ) : (ι → ℝ) →ₗ[ℝ] ℂ where
  toFun p := ∑ i, p i • v i
  map_add' p q := by simp [Finset.sum_add_distrib, add_smul]
  map_smul' c p := by simp [Finset.smul_sum, mul_assoc]

/-- Every point of the convex hull of a finite complex family is a finite
probability average of that family, and conversely. -/
theorem mem_convexHull_range_iff_exists_probabilityAverage {v : ι → ℂ} {z : ℂ} :
    z ∈ convexHull ℝ (Set.range v) ↔
      ∃ p : ι → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) ∧ ∑ i, p i • v i = z := by
  let f := phaseAverageLM v
  let P : Set (ι → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  have hP : Convex ℝ P := by
    intro p hp q hq a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
    change ∑ i, (a * p i + b * q i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2,
      mul_one, mul_one, hab]
  have he : convexHull ℝ (Set.range v) = f '' P := by
    refine Set.Subset.antisymm (convexHull_min ?_ (hP.linear_image f)) ?_
    · rintro _ ⟨i, rfl⟩
      classical
      refine ⟨fun j => if j = i then 1 else 0,
        ⟨fun j => by by_cases hj : j = i <;> simp [hj], by simp⟩, ?_⟩
      change ∑ j, (if j = i then (1 : ℝ) else 0) • v j = v i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    · rintro _ ⟨p, hp, rfl⟩
      exact (convex_convexHull ℝ (Set.range v)).sum_mem (fun i _ => hp.1 i) hp.2
        (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  rw [he]
  rfl

/-- A nearest point of a real convex set to zero gives a supporting real
trace pairing. -/
theorem norm_sq_le_re_conj_mul_of_isMinOn_norm
    {K : Set ℂ} (hK : Convex ℝ K) {z w : ℂ} (hz : z ∈ K) (hw : w ∈ K)
    (hmin : IsMinOn (fun a : ℂ => ‖a‖) K z) :
    ‖z‖ ^ 2 ≤ (conj z * w).re := by
  let : Nonempty K := ⟨⟨z, hz⟩⟩
  have hi : ‖(0 : ℂ) - z‖ = ⨅ a : K, ‖(0 : ℂ) - a‖ := by
    apply le_antisymm
    · apply le_ciInf
      intro a
      simpa using hmin a.property
    · have hb : BddBelow (Set.range fun a : K => ‖(0 : ℂ) - (a : ℂ)‖) :=
        ⟨0, by rintro _ ⟨a, rfl⟩; exact norm_nonneg _⟩
      exact ciInf_le hb ⟨z, hz⟩
  have hs := (norm_eq_iInf_iff_real_inner_le_zero hK hz).mp hi w hw
  rw [Complex.inner, mul_comm (w - z), zero_sub, map_neg, neg_mul, mul_sub, Complex.neg_re,
    Complex.sub_re, conj_mul'] at hs
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hs
  linarith

private theorem re_conj_mul_self_eq_norm_sq (z : ℂ) :
    (conj z * z).re = ‖z‖ ^ 2 := by
  rw [conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem norm_sub_sq_of_unit_left {a c : ℂ} (ha : ‖a‖ = 1) :
    ‖a - c‖ ^ 2 = 1 - 2 * (conj c * a).re + ‖c‖ ^ 2 := by
  have ha' := Complex.normSq_eq_norm_sq a
  rw [ha] at ha'
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im] at *
  nlinarith

private theorem sum_mul_re_conj_mul_eq (v : ι → ℂ) {p : ι → ℝ} {z c : ℂ}
    (hp : ∑ i, p i • v i = z) :
    ∑ i, p i * (conj c * v i).re = (conj c * z).re := by
  rw [← hp, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.real_smul, ← mul_left_comm, Complex.mul_re]
  simp

private theorem weighted_squared_distances_unit
    (v : ι → ℂ) (hv : ∀ i, ‖v i‖ = 1) {p : ι → ℝ} {z c : ℂ}
    (hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) (hz : ∑ i, p i • v i = z) :
    ∑ i, p i * ‖v i - c‖ ^ 2 = 1 - ‖z‖ ^ 2 + ‖c - z‖ ^ 2 := by
  have hsum : ∑ i, p i = 1 := hp.2
  calc
    _ = ∑ i, (p i * 1 - 2 * (p i * (conj c * v i).re) + p i * ‖c‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sub_sq_of_unit_left (hv i)]
      ring
    _ = 1 - 2 * (conj c * z).re + ‖c‖ ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.sum_mul, hsum, sum_mul_re_conj_mul_eq v hz]
      ring
    _ = _ := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring

omit [Fintype ι] in
/-- The nearest hull point is a center of an enclosing disk with squared
radius one minus its squared modulus. -/
theorem norm_sub_sq_le_one_sub_norm_sq_of_unit_convexHull_minimum {v : ι → ℂ}
    (hv : ∀ i, ‖v i‖ = 1) {z : ℂ} (hz : z ∈ convexHull ℝ (Set.range v))
    (hmin : IsMinOn (fun a : ℂ => ‖a‖) (convexHull ℝ (Set.range v)) z) (i : ι) :
    ‖v i - z‖ ^ 2 ≤ 1 - ‖z‖ ^ 2 := by
  have h := norm_sq_le_re_conj_mul_of_isMinOn_norm (convex_convexHull ℝ (Set.range v)) hz
    (subset_convexHull ℝ _ (Set.mem_range_self i)) hmin
  rw [norm_sub_sq_of_unit_left (hv i)]
  linarith

omit [Fintype ι] in
/-- Any enclosing disk must obey a quantitative lower bound in terms of its
displacement from a given hull point. -/
theorem one_sub_norm_sq_add_displacement_le_of_unit_enclosing_disk [Finite ι] {v : ι → ℂ}
    (hv : ∀ i, ‖v i‖ = 1) {z c : ℂ} (hz : z ∈ convexHull ℝ (Set.range v))
    {R : ℝ} (hc : ∀ i, ‖v i - c‖ ≤ R) :
    1 - ‖z‖ ^ 2 + ‖c - z‖ ^ 2 ≤ R ^ 2 := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨p, hp, hsum⟩ := mem_convexHull_range_iff_exists_probabilityAverage.mp hz
  rw [← weighted_squared_distances_unit v hv hp hsum, ← one_mul (R ^ 2),
    ← hp.2, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc i) _) (hp.1 i)

omit [Fintype ι] in
/-- The closest point to zero in the convex hull of unit phases is the
unique smallest-enclosing-disk center, with radius `sqrt (1 - ‖z‖²)`. -/
theorem exists_unit_phase_smallest_enclosing_disk [Finite ι] [Nonempty ι] {v : ι → ℂ}
    (hv : ∀ i, ‖v i‖ = 1) :
    ∃ z ∈ convexHull ℝ (Set.range v),
      IsMinOn (fun a : ℂ => ‖a‖) (convexHull ℝ (Set.range v)) z ∧
      (∀ i, ‖v i - z‖ ≤ Real.sqrt (1 - ‖z‖ ^ 2)) ∧
      IsLeast {R : ℝ | 0 ≤ R ∧ ∃ c : ℂ, ∀ i, ‖v i - c‖ ≤ R}
        (Real.sqrt (1 - ‖z‖ ^ 2)) ∧
      ∀ c : ℂ, (∀ i, ‖v i - c‖ ≤ Real.sqrt (1 - ‖z‖ ^ 2)) → c = z := by
  let i₀ : ι := Classical.choice inferInstance
  have hne : (convexHull ℝ (Set.range v)).Nonempty :=
    ⟨v i₀, subset_convexHull ℝ _ (Set.mem_range_self i₀)⟩
  obtain ⟨z, hz, hm⟩ := ((Set.finite_range v).isCompact_convexHull ℝ).exists_isMinOn hne
    continuous_norm.continuousOn
  have hnonneg : 0 ≤ 1 - ‖z‖ ^ 2 :=
    (sq_nonneg ‖v i₀ - z‖).trans
      (norm_sub_sq_le_one_sub_norm_sq_of_unit_convexHull_minimum hv hz hm i₀)
  have hball (i : ι) : ‖v i - z‖ ≤ Real.sqrt (1 - ‖z‖ ^ 2) := by
    rw [Real.le_sqrt (norm_nonneg _) hnonneg]
    exact norm_sub_sq_le_one_sub_norm_sq_of_unit_convexHull_minimum hv hz hm i
  refine ⟨z, hz, hm, hball, ⟨⟨Real.sqrt_nonneg _, z, hball⟩, ?_⟩, fun c hc => ?_⟩
  · intro R hR
    obtain ⟨hR₀, c, hc⟩ := hR
    rw [Real.sqrt_le_left hR₀]
    exact (le_add_of_nonneg_right (sq_nonneg ‖c - z‖)).trans
      (one_sub_norm_sq_add_displacement_le_of_unit_enclosing_disk hv hz hc)
  · have hh := one_sub_norm_sq_add_displacement_le_of_unit_enclosing_disk hv hz hc
    rw [Real.sq_sqrt hnonneg] at hh
    have hh' : ‖c - z‖ = 0 := by nlinarith [sq_nonneg ‖c - z‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hh')

private theorem sum_mul_im_conj_mul_eq (v : ι → ℂ) {p : ι → ℝ} {z c : ℂ}
    (hp : ∑ i, p i • v i = z) :
    ∑ i, p i * (conj c * v i).im = (conj c * z).im := by
  rw [← hp, Finset.mul_sum, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.real_smul, ← mul_left_comm, Complex.mul_im]
  simp

private theorem eq_supporting_line_of_positive_weight {v : ι → ℂ}
    {z : ℂ} (hz : z ∈ convexHull ℝ (Set.range v))
    (hmin : IsMinOn (fun a : ℂ => ‖a‖) (convexHull ℝ (Set.range v)) z)
    {p : ι → ℝ} (hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) (havg : ∑ i, p i • v i = z)
    {i : ι} (hi : 0 < p i) :
    (conj z * v i).re = ‖z‖ ^ 2 := by
  have hline (j : ι) : ‖z‖ ^ 2 ≤ (conj z * v j).re :=
    norm_sq_le_re_conj_mul_of_isMinOn_norm (convex_convexHull ℝ (Set.range v)) hz
      (subset_convexHull ℝ _ (Set.mem_range_self j)) hmin
  have hsum : ∑ j, p j * ((conj z * v j).re - ‖z‖ ^ 2) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2,
      sum_mul_re_conj_mul_eq v havg, re_conj_mul_self_eq_norm_sq, one_mul, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hp.1 j) (sub_nonneg.mpr (hline j))).mp hsum i (Finset.mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hi.ne')

private theorem exists_pos_weight_nonpos_of_sum_zero {p f : ι → ℝ}
    (hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) (h : ∑ i, p i * f i = 0) :
    ∃ i, 0 < p i ∧ f i ≤ 0 := by
  by_contra! hnone
  have hpos : ∃ i, 0 < p i := by
    by_contra! hz
    have hzero (i : ι) : p i = 0 := le_antisymm (hz i) (hp.1 i)
    have hsum := hp.2
    simp [hzero] at hsum
  obtain ⟨i, hi⟩ := hpos
  have hnon (j : ι) : 0 ≤ p j * f j := by
    by_cases hj : 0 < p j
    · exact (mul_pos hj (hnone j hj)).le
    · rw [le_antisymm (le_of_not_gt hj) (hp.1 j), zero_mul]
  have hstrict : 0 < ∑ j, p j * f j :=
    Finset.sum_pos' (fun j _ => hnon j) ⟨i, Finset.mem_univ _, mul_pos hi (hnone i hi)⟩
  rw [h] at hstrict
  exact (lt_irrefl _ hstrict)

omit [Fintype ι] in
/-- If zero is not in the hull, a nearest hull point is the midpoint of
two phases, which may coincide. -/
theorem exists_pair_midpoint_of_unit_convexHull_minimum [Finite ι] {v : ι → ℂ}
    (hv : ∀ i, ‖v i‖ = 1) {z : ℂ} (hz : z ∈ convexHull ℝ (Set.range v))
    (hz₀ : z ≠ 0) (hmin : IsMinOn (fun a : ℂ => ‖a‖) (convexHull ℝ (Set.range v)) z) :
    ∃ i j, (1 / 2 : ℝ) • (v i + v j) = z := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨p, hp, havg⟩ := mem_convexHull_range_iff_exists_probabilityAverage.mp hz
  let f (i : ι) := (conj z * v i).im
  have hsum : ∑ i, p i * f i = 0 := by
    change ∑ i, p i * (conj z * v i).im = 0
    rw [sum_mul_im_conj_mul_eq v havg, conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  obtain ⟨i, hi, hfi⟩ := exists_pos_weight_nonpos_of_sum_zero hp hsum
  obtain ⟨j, hj, hfj⟩ := exists_pos_weight_nonpos_of_sum_zero (f := fun i => -f i) hp
    (by simp only [mul_neg, Finset.sum_neg_distrib, hsum, neg_zero])
  have hreI := eq_supporting_line_of_positive_weight hz hmin hp havg hi
  have hreJ := eq_supporting_line_of_positive_weight hz hmin hp havg hj
  have hmod (k : ι) : ‖conj z * v k‖ ^ 2 = ‖z‖ ^ 2 := by
    simp [hv k]
  have hiSq := Complex.normSq_eq_norm_sq (conj z * v i)
  have hjSq := Complex.normSq_eq_norm_sq (conj z * v j)
  rw [hmod i, Complex.normSq_apply, hreI] at hiSq
  rw [hmod j, Complex.normSq_apply, hreJ] at hjSq
  have hcomp : f i ^ 2 = f j ^ 2 := by
    change (conj z * v i).im ^ 2 = (conj z * v j).im ^ 2
    linear_combination hiSq - hjSq
  have him : f i + f j = 0 := by
    have hfprod : (f i - f j) * (f i + f j) = 0 := by
      linear_combination hcomp
    rcases mul_eq_zero.mp hfprod with hsub | hsum'
    · change -f j ≤ 0 at hfj
      linarith
    · exact hsum'
  refine ⟨i, j, mul_left_cancel₀ (by simpa using hz₀ : conj z ≠ 0) ?_⟩
  rw [Complex.real_smul, mul_left_comm, mul_add]
  apply Complex.ext
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, hreI, hreJ, re_conj_mul_self_eq_norm_sq]
    ring
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im]
    change (1 / 2 : ℝ) * (f i + f j) = _
    rw [him, mul_zero, conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]

private theorem half_chord_sq_eq_of_unit {a b : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (‖a - b‖ / 2) ^ 2 = 1 - ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℂ a b
  rw [ha, hb] at h
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith

omit [Fintype ι] in
/-- When zero is outside the hull, the enclosing radius is half the
longest chord. The maximizing chord can be chosen with midpoint at
the closest hull point. -/
theorem exists_longest_chord_of_unit_convexHull_minimum [Finite ι] {v : ι → ℂ}
    (hv : ∀ i, ‖v i‖ = 1) {z : ℂ} (hz : z ∈ convexHull ℝ (Set.range v))
    (hz₀ : z ≠ 0) (hmin : IsMinOn (fun a : ℂ => ‖a‖) (convexHull ℝ (Set.range v)) z) :
    ∃ i j, (1 / 2 : ℝ) • (v i + v j) = z ∧
      ‖v i - v j‖ / 2 = Real.sqrt (1 - ‖z‖ ^ 2) ∧
      ∀ k l, ‖v k - v l‖ ≤ ‖v i - v j‖ := by
  obtain ⟨i, j, hij⟩ := exists_pair_midpoint_of_unit_convexHull_minimum hv hz hz₀ hmin
  have hij_sq := half_chord_sq_eq_of_unit (hv i) (hv j)
  rw [hij] at hij_sq
  refine ⟨i, j, hij, ?_, ?_⟩
  · rw [← hij_sq, Real.sqrt_sq (by positivity)]
  · intro k l
    have hk : v k ∈ convexHull ℝ (Set.range v) :=
      subset_convexHull ℝ _ (Set.mem_range_self k)
    have hl : v l ∈ convexHull ℝ (Set.range v) :=
      subset_convexHull ℝ _ (Set.mem_range_self l)
    have hm : (1 / 2 : ℝ) • (v k + v l) ∈ convexHull ℝ (Set.range v) := by
      rw [smul_add]
      exact convex_convexHull ℝ (Set.range v) hk hl (by norm_num) (by norm_num) (by norm_num)
    have hnorm := hmin hm
    have hnormSq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hkl := half_chord_sq_eq_of_unit (hv k) (hv l)
    nlinarith [norm_nonneg (v k - v l), norm_nonneg (v i - v j)]

omit [Fintype ι] in
/-- The smallest enclosing radius of finitely many unit phases equals one
exactly when the convex hull contains zero. -/
theorem unit_phase_smallest_enclosing_radius_eq_one_iff [Finite ι] [Nonempty ι]
    {v : ι → ℂ} (hv : ∀ i, ‖v i‖ = 1) {R : ℝ}
    (hR : IsLeast {s : ℝ | 0 ≤ s ∧ ∃ c : ℂ, ∀ i, ‖v i - c‖ ≤ s} R) :
    R = 1 ↔ (0 : ℂ) ∈ convexHull ℝ (Set.range v) := by
  obtain ⟨z, hz, hm, -, hleast, -⟩ := exists_unit_phase_smallest_enclosing_disk hv
  rw [hR.unique hleast, Real.sqrt_eq_one]
  constructor
  · intro h
    have hn : ‖z‖ = 0 := by nlinarith
    rwa [norm_eq_zero.mp hn] at hz
  · intro h
    have hnorm := hm h
    change ‖z‖ ≤ ‖(0 : ℂ)‖ at hnorm
    rw [norm_zero] at hnorm
    rw [le_antisymm hnorm (norm_nonneg _)]
    norm_num

end Complex
