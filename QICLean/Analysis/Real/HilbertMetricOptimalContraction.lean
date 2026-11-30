/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.Real.HilbertMetricUniqueness
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Optimality of the Hilbert contraction coefficient

Subadditivity forces a strictly increasing scalar representation to
retain sufficiently much length at some arbitrarily small scales.
Exact segment subdivisions then transfer a uniform bound in the
competing metric to a uniform bound in Hilbert distance.
-/

open Filter
open scoped NNReal ENNReal Topology

namespace NNReal

private theorem subadditive_nat_mul_le {f : ℝ≥0 → ℝ≥0} (hf₀ : f 0 = 0)
    (hsub : ∀ x y, f (x + y) ≤ f x + f y) (n : ℕ) (x : ℝ≥0) :
    f ((n : ℝ≥0) * x) ≤ (n : ℝ≥0) * f x := by
  induction n with
  | zero => simp [hf₀]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact (hsub _ _).trans (add_le_add ih le_rfl)

/-- A strictly increasing subadditive function vanishing at zero
cannot decrease by a factor at most q at every sufficiently small
rescaling by k when q is strictly smaller than k. -/
theorem exists_small_lt_rescale_of_subadditive {f : ℝ≥0 → ℝ≥0}
    (hf₀ : f 0 = 0) (hmono : StrictMono f) (hsub : ∀ x y, f (x + y) ≤ f x + f y)
    {q k δ : ℝ≥0} (hqk : q < k) (hk : k < 1) (hδ : 0 < δ) :
    ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧ q * f t < f (k * t) := by
  by_contra hbad
  have hstep (t : ℝ≥0) (ht : 0 < t) (htδ : t < δ) : f (k * t) ≤ q * f t :=
    le_of_not_gt fun hlt => hbad ⟨t, ht, htδ, hlt⟩
  let a := δ / 2
  have ha : 0 < a := div_pos hδ (by norm_num)
  have haδ : a < δ := by
    change (δ : ℝ) / 2 < (δ : ℝ)
    have h : 0 < (δ : ℝ) := hδ
    linarith only [h]
  have hk₀ : 0 < k := zero_le.trans_lt hqk
  have htpos (n : ℕ) : 0 < k ^ n * a := mul_pos (pow_pos hk₀ _) ha
  have htδ (n : ℕ) : k ^ n * a < δ :=
    (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hk.le)).trans_lt haδ
  have hiter (n : ℕ) : f (k ^ n * a) ≤ q ^ n * f a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact (hstep _ (htpos n) (htδ n)).trans (mul_le_mul_of_nonneg_left ih zero_le)
  have hfa : 0 < f a := by rw [← hf₀]; exact hmono ha
  have hbnd (n : ℕ) : (1 : ℝ) ≤ ((q : ℝ) / (k : ℝ)) ^ n + (q : ℝ) ^ n := by
    let N := ⌈((k : ℝ) ^ n)⁻¹⌉₊
    have hkn : 0 < (k : ℝ) ^ n := pow_pos (show (0 : ℝ) < k from hk₀) _
    have hNlo : ((k : ℝ) ^ n)⁻¹ ≤ (N : ℝ) := Nat.le_ceil _
    have hNhi : (N : ℝ) ≤ ((k : ℝ) ^ n)⁻¹ + 1 :=
      (Nat.ceil_lt_add_one (inv_nonneg.mpr hkn.le)).le
    have hcover : a ≤ (N : ℝ≥0) * (k ^ n * a) := by
      change (a : ℝ) ≤ ((N : ℝ≥0) * (k ^ n * a) : ℝ≥0)
      push_cast
      calc
        (a : ℝ) = (((k : ℝ) ^ n)⁻¹ * (k : ℝ) ^ n) * a := by rw [inv_mul_cancel₀ hkn.ne', one_mul]
        _ ≤ (N : ℝ) * ((k : ℝ) ^ n * a) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hNlo (by positivity)
    have h := (hmono.monotone hcover).trans ((subadditive_nat_mul_le hf₀ hsub N _).trans
      (mul_le_mul_of_nonneg_left (hiter n) zero_le))
    have hh : (f a : ℝ) ≤ ((N : ℝ) * (q : ℝ) ^ n) * f a := by
      exact_mod_cast (by simpa only [mul_assoc] using h :
        f a ≤ ((N : ℝ≥0) * q ^ n) * f a)
    have hN : (1 : ℝ) ≤ (N : ℝ) * (q : ℝ) ^ n := by
      apply (mul_le_mul_iff_of_pos_right (show (0 : ℝ) < f a from hfa)).1
      simpa only [one_mul] using hh
    refine hN.trans ?_
    calc
      (N : ℝ) * (q : ℝ) ^ n ≤ (((k : ℝ) ^ n)⁻¹ + 1) * (q : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hNhi (by positivity)
      _ = ((q : ℝ) / (k : ℝ)) ^ n + (q : ℝ) ^ n := by
        rw [add_mul, one_mul, div_pow, div_eq_mul_inv, mul_comm (((k : ℝ) ^ n)⁻¹)]
  have hratio : (q : ℝ) / (k : ℝ) < 1 :=
    (div_lt_one (show (0 : ℝ) < k from hk₀)).2 hqk
  have hlim₁ := _root_.tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity :
    0 ≤ (q : ℝ) / (k : ℝ)) hratio
  have hq₁ : (q : ℝ) < 1 := hqk.trans hk
  have hlim₂ := _root_.tendsto_pow_atTop_nhds_zero_of_lt_one q.coe_nonneg hq₁
  have hlim : Tendsto (fun n : ℕ => ((q : ℝ) / (k : ℝ)) ^ n + (q : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [zero_add] using hlim₁.add hlim₂
  obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  exact (not_lt_of_ge (hbnd n)) hn

end NNReal

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E}

private theorem InteriorRayPoint.hilbert_triangle
    (hC : (C : ConvexCone ℝ E).Salient) (x y z : C.InteriorRayPoint) :
    x.hilbert z ≤ x.hilbert y + y.hilbert z := by
  have heq (a b : C.InteriorRayPoint) :
      C.projectiveEDist (a : E) b = ENNReal.ofReal (a.hilbert b) :=
    projectiveEDist_eq_ofReal a.2.2 b.2.2
      (lowerRatio_pos_of_mem_interior hC a.2.1 (interior_subset b.2.1) b.2.2)
      (lowerRatio_pos_of_mem_interior hC b.2.1 (interior_subset a.2.1) a.2.2)
  have h := projectiveEDist_triangle hC (interior_subset x.2.1)
    (interior_subset y.2.1) (interior_subset z.2.1)
  rw [heq, heq, heq, ← ENNReal.ofReal_add (x.hilbert_nonneg hC y) (y.hilbert_nonneg hC z)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (x.hilbert_nonneg hC y)
    (y.hilbert_nonneg hC z))).1 h

private theorem InteriorRayMetric.hilbert_contracts_of_factor_lt_one [FiniteDimensional ℝ E]
    (hC : (C : ConvexCone ℝ E).Salient) (d : C.InteriorRayMetric) (hd : d.HasStrictContractions)
    {q : ℝ≥0} (hq : q < 1) (T : C.InteriorRayPoint → C.InteriorRayPoint)
    (hT : ∀ x y, d.dist (T x) (T y) ≤ (q : ℝ) * d.dist x y) (x y : C.InteriorRayPoint) :
    (T x).hilbert (T y) ≤ (q : ℝ) * x.hilbert y := by
  obtain ⟨f, _, hmono, hf₀, hsub, hrepr⟩ :=
    d.exists_continuous_strictMono_representation hC hd
  have hzero {a b : C.InteriorRayPoint} (he : a.hilbert b = 0) :
      (T a).hilbert (T b) = 0 := by
    have hz := (d.eq_zero_iff _ _).2 ((a.hilbert_eq_zero_iff hC b).1 he)
    have ht := hT a b
    rw [hz, mul_zero] at ht
    exact ((T a).hilbert_eq_zero_iff hC (T b)).2 ((d.eq_zero_iff _ _).1
      (le_antisymm ht (d.nonneg _ _)))
  by_cases hz : x.hilbert y = 0
  · rw [hz, hzero hz, mul_zero]
  have hxy : 0 < x.hilbert y := (x.hilbert_nonneg hC y).lt_of_ne' hz
  by_contra! hnot
  let d₀ : ℝ≥0 := ⟨x.hilbert y, hxy.le⟩
  let d₁ : ℝ≥0 := ⟨(T x).hilbert (T y), (T x).hilbert_nonneg hC (T y)⟩
  have hqk : q < min 1 (d₁ / d₀) := lt_min hq <|
    (lt_div_iff₀ (show 0 < d₀ from hxy)).2 (show q * d₀ < d₁ from hnot)
  obtain ⟨k, hqk', hk⟩ := exists_between hqk
  have hk₀ : 0 < k := zero_le.trans_lt hqk'
  have hk₁ : k < 1 := hk.trans_le (min_le_left _ _)
  have hkd : k * d₀ < d₁ := (lt_div_iff₀ (show 0 < d₀ from hxy)).1
    (hk.trans_le (min_le_right _ _))
  let δ := d₁ / k - d₀
  have hδ' : d₀ < d₁ / k := (lt_div_iff₀ hk₀).2 (by simpa only [mul_comm] using hkd)
  have hδ : 0 < δ := tsub_pos_of_lt hδ'
  obtain ⟨t, ht, htδ, htf⟩ :=
    NNReal.exists_small_lt_rescale_of_subadditive hf₀ hmono hsub hqk' hk₁ hδ
  have hlocal (a b : C.InteriorRayPoint) (hab : a.hilbert b ≤ (t : ℝ)) :
      (T a).hilbert (T b) ≤ (k : ℝ) * (t : ℝ) := by
    let r : ℝ≥0 := ⟨a.hilbert b, a.hilbert_nonneg hC b⟩
    let s : ℝ≥0 := ⟨(T a).hilbert (T b), (T a).hilbert_nonneg hC (T b)⟩
    have hdc : f s ≤ q * f r := by
      change (f s : ℝ) ≤ (q : ℝ) * (f r : ℝ)
      rw [hrepr, hrepr]
      exact hT a b
    have hfs : f s < f (k*t) :=
      (hdc.trans (mul_le_mul_of_nonneg_left
        (hmono.monotone (show r ≤ t from hab)) zero_le)).trans_lt htf
    exact (hmono.lt_iff_lt.mp hfs).le
  have hmarch (n : ℕ) (a b : C.InteriorRayPoint) (hab : a.hilbert b ≤ (n : ℝ) * t) :
      (T a).hilbert (T b) ≤ (n : ℝ) * ((k : ℝ) * t) := by
    induction n generalizing a b with
    | zero =>
      simp only [Nat.cast_zero, zero_mul] at hab ⊢
      exact (hzero (le_antisymm hab (a.hilbert_nonneg hC b))).le
    | succ n ih =>
      by_cases hsmall : a.hilbert b ≤ t
      · have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        exact (hlocal a b hsmall).trans (le_mul_of_one_le_left (by positivity) hn)
      obtain ⟨r, _, hz, hzb, haz⟩ := exists_mem_interior_projectiveSegment_at_distance hC
        a.2.1 b.2.1 a.2.2 b.2.2 (show (0 : ℝ) < t from ht) (lt_of_not_ge hsmall)
      let z : C.InteriorRayPoint := ⟨(a : E) + r • (b : E), hz,
        interior_ne_zero_of_rayPoint hC a hz⟩
      have hza : a.hilbert z ≤ (n : ℝ) * t := by
        change a.hilbert z = a.hilbert b - (t : ℝ) at haz
        rw [Nat.cast_succ, add_mul, one_mul] at hab
        linarith only [haz, hab]
      have h := (InteriorRayPoint.hilbert_triangle hC (T a) (T z) (T b)).trans
        (add_le_add (ih a z hza) (hlocal z b hzb.le))
      simpa only [Nat.cast_succ, add_mul, one_mul] using h
  let N := ⌈(d₀ : ℝ) / t⌉₊
  have htR : 0 < (t : ℝ) := ht
  have hNhi : (N : ℝ) < (d₀ : ℝ) / t + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hNlo : x.hilbert y ≤ (N : ℝ) * t :=
    (div_le_iff₀ htR).1 (Nat.le_ceil _)
  have hlt : (↑d₀ : ℝ) + t < d₁ / k := by
    have h : (t : ℝ) < ((d₁ / k - d₀ : ℝ≥0) : ℝ) := htδ
    rw [NNReal.coe_sub hδ'.le, NNReal.coe_div] at h
    linarith only [h]
  have hpos : 0 < (k : ℝ) * (t : ℝ) := mul_pos hk₀ htR
  have last := hmarch N x y hNlo
  have hcalc : ((d₀ : ℝ) / t + 1) * ((k : ℝ) * (t : ℝ)) =
      (k : ℝ) * ((d₀ : ℝ) + t) := by
    field_simp
  have hlt' : (k : ℝ) * ((d₀ : ℝ) + t) < d₁ := by
    simpa only [mul_comm] using (lt_div_iff₀ (show (0 : ℝ) < k from hk₀)).1 hlt
  exact (not_lt_of_ge last) ((mul_lt_mul_of_pos_right hNhi hpos).trans (hcalc ▸ hlt'))

/-- A uniform contraction bound in any competing contractive projective
metric is also a bound for Hilbert distance (Wolf Eq. 8.90). The
statement includes same-ray pairs without a zero-denominator quotient. -/
theorem InteriorRayMetric.hilbert_contracts_of_uniform_factor [FiniteDimensional ℝ E]
    (hC : (C : ConvexCone ℝ E).Salient) (d : C.InteriorRayMetric) (hd : d.HasStrictContractions)
    (T : E →L[ℝ] E) (hT : C.IsStrictlyPositiveRayMap T) {q : ℝ≥0}
    (hq : ∀ x y, d.dist (interiorRayMap T hT x) (interiorRayMap T hT y) ≤ (q : ℝ) * d.dist x y)
    (x y : C.InteriorRayPoint) :
    (interiorRayMap T hT x).hilbert (interiorRayMap T hT y) ≤ (q : ℝ) * x.hilbert y := by
  by_cases hq₁ : q < 1
  · exact d.hilbert_contracts_of_factor_lt_one hC hd hq₁ _ hq x y
  obtain ⟨r, hr₀, hr₁, hr⟩ := hd T hT
  have h := d.hilbert_contracts_of_factor_lt_one hC hd
    (show (⟨r, hr₀⟩ : ℝ≥0) < 1 from hr₁) _ hr x y
  exact h.trans (mul_le_mul_of_nonneg_right
    (hr₁.le.trans (show (1 : ℝ) ≤ q from le_of_not_gt hq₁)) (x.hilbert_nonneg hC y))

/-- Supremum of all output/input ratios for a nonnegative distance.
Zero denominators contribute zero and do not increase the supremum. -/
noncomputable def rayContractionCoefficient {α : Type*} (dist : α → α → ℝ≥0)
    (T : α → α) : ℝ≥0 :=
  sSup (Set.range fun p : α × α => dist (T p.1) (T p.2) / dist p.1 p.2)

/-- Hilbert distance minimizes the contraction coefficient among the
competing finite metrics that contract every strictly positive map. -/
theorem InteriorRayMetric.hilbert_coefficient_le [FiniteDimensional ℝ E]
    (hC : (C : ConvexCone ℝ E).Salient) (d : C.InteriorRayMetric) (hd : d.HasStrictContractions)
    (T : E →L[ℝ] E) (hT : C.IsStrictlyPositiveRayMap T) :
    rayContractionCoefficient (fun x y => ⟨x.hilbert y, x.hilbert_nonneg hC y⟩)
        (interiorRayMap T hT) ≤
      rayContractionCoefficient (fun x y => ⟨d.dist x y, d.nonneg x y⟩) (interiorRayMap T hT) := by
  let A := interiorRayMap T hT
  let f (x y : C.InteriorRayPoint) : ℝ≥0 := ⟨x.hilbert y, x.hilbert_nonneg hC y⟩
  let g (x y : C.InteriorRayPoint) : ℝ≥0 := ⟨d.dist x y, d.nonneg x y⟩
  let S := Set.range fun p : C.InteriorRayPoint × C.InteriorRayPoint =>
    g (A p.1) (A p.2) / g p.1 p.2
  obtain ⟨r, hr₀, _, hr⟩ := hd T hT
  let R : ℝ≥0 := ⟨r, hr₀⟩
  have hr' (x y : C.InteriorRayPoint) : g (A x) (A y) ≤ R * g x y := hr x y
  have hS : BddAbove S := by
    refine ⟨R, ?_⟩
    rintro _ ⟨⟨x, y⟩, rfl⟩
    by_cases h : g x y = 0
    · simp only [h, div_zero, zero_le]
    exact (div_le_iff₀ ((zero_le (a := g x y)).lt_of_ne' h)).2 (hr' x y)
  have hbound (x y : C.InteriorRayPoint) :
      d.dist (A x) (A y) ≤ (sSup S : ℝ≥0) * d.dist x y := by
    change g (A x) (A y) ≤ sSup S * g x y
    by_cases h : g x y = 0
    · rw [h, mul_zero]
      simpa only [h, mul_zero] using hr' x y
    have hle := le_csSup hS (Set.mem_range_self (x, y))
    exact (div_le_iff₀ ((zero_le (a := g x y)).lt_of_ne' h)).1 hle
  change rayContractionCoefficient f A ≤ sSup S
  apply csSup_le'
  rintro _ ⟨⟨x, y⟩, rfl⟩
  by_cases h : f x y = 0
  · simp only [h, div_zero, zero_le]
  apply (div_le_iff₀ ((zero_le (a := f x y)).lt_of_ne' h)).2
  exact d.hilbert_contracts_of_uniform_factor hC hd T hT hbound x y

end ProperCone
