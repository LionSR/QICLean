/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.OperatorConvexJensen
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import QICLean.Channel.Convexity.LoewnerKreinMilman
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Separation.CompletelyRegular
import QICLean.Channel.Convexity.OperatorMonotoneDual
import QICLean.Channel.Convexity.OperatorMonotoneJensen

/-!
# Loewner integral representation on `(0, ∞)` via shift-and-limit

This file derives Wolf's integral representation for operator-monotone functions on `(0, ∞)`
(Wolf, *Quantum Channels & Operations*, Theorem 5.9, Eq. (5.19), `(1) ⇒ (3)`) from the
Krein--Milman representation on `[0, ∞)` (`Matrix.exists_loewnerElem_integral_of_mem_loewnerSlice`):

1. **Rigidity of `f 1 = f 2` (`Matrix.IsOperatorMonotoneOn.eq_const_of_eq_one_two`):** an
   operator-monotone function on `(0, ∞)` taking the same value at `1` and `2` is constant on
   `(0, ∞)`.
2. **Shift-and-limit (`Matrix.IsOperatorMonotoneOn.exists_loewner_integral_representation`):**
   shifting a non-constant `f` by `a_k = (k + 3)⁻¹ ↓ 0`, re-normalizing at `x = 1, 2`, extracting a
   weak-* cluster point `ρ` on compact `ProbabilityMeasure (Set.Icc 0 1)`, splitting off the atom
   at `0`, and pulling back `(0, 1/2]` along `y = 2 - v⁻¹` to `(-∞, 0]` yields
   `f x = a + b * x + ∫ y in Set.Iic 0, (1 + x * y) / (y - x) ∂μ` with `b ≥ 0` and finite Borel
   measure `μ` supported on `(-∞, 0]`.

## Main results

* `Matrix.mapClusterPt_eq_of_tendsto`: a continuous function evaluated at a cluster point equals
  the limit of its values along the sequence.
* `Matrix.IsOperatorMonotoneOn.eq_const_of_eq_one_two`: constancy on `(0, ∞)` when `f 1 = f 2`.
* `Matrix.IsOperatorMonotoneOn.exists_loewner_integral_representation`: Wolf Eq. (5.19) for every
  operator-monotone function on `(0, ∞)`.

## References

* F. Hansen, *The fast track to Löwner's theorem*, Linear Algebra Appl. 438 (2013), 4557–4571.
* M. M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5, Theorem 5.9, Eq. (5.19).
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped Matrix ComplexOrder MatrixOrder ENNReal NNReal

namespace Matrix

/-- If `a` is a cluster point of `u : ℕ → α`, `g : α → β` is continuous into a Hausdorff space,
and `g (u k) → c`, then `g a = c`. -/
theorem mapClusterPt_eq_of_tendsto {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T2Space β] {u : ℕ → α} {a : α} {g : α → β} {c : β}
    (hcl : MapClusterPt a atTop u) (hg : Continuous g)
    (htend : Tendsto (fun k ↦ g (u k)) atTop (𝓝 c)) : g a = c := by
  have : (𝓝 (g a) ⊓ Filter.map (g ∘ u) atTop).NeBot :=
    (hcl.continuousAt_comp hg.continuousAt).clusterPt.neBot
  have h1 : Tendsto id (𝓝 (g a) ⊓ Filter.map (g ∘ u) atTop) (𝓝 (g a)) :=
    tendsto_id.mono_left inf_le_left
  have h2 : Tendsto id (𝓝 (g a) ⊓ Filter.map (g ∘ u) atTop) (𝓝 c) :=
    (show Tendsto id (Filter.map (g ∘ u) atTop) (𝓝 c) from htend).mono_left inf_le_right
  exact tendsto_nhds_unique h1 h2

/-- An operator-monotone function on `(0, ∞)` with `f 1 = f 2` is constant on `(0, ∞)`. -/
theorem IsOperatorMonotoneOn.eq_const_of_eq_one_two {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) f) (heq : f 1 = f 2) :
    ∀ x > 0, f x = f 1 := by
  intro x hx
  let a : ℝ := min x 1 / 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_lt_x : a < x := by
    have : min x 1 ≤ x := min_le_left x 1
    dsimp [a]; linarith
  have ha_lt_one : a < 1 := by
    have : min x 1 ≤ 1 := min_le_right x 1
    dsimp [a]; linarith
  have hshift : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ f (t + a) - f a) := by
    have h1 := hf.comp_add_const (I := Set.Ici (0 : ℝ)) (c := a) fun t ht ↦ by
      have : 0 ≤ t := ht; change 0 < t + a; linarith
    exact (h1.add_const (-f a)).congr fun _ _ ↦ by ring
  have hge0 : 0 ≤ f (1 + a) - f a := by
    have := hshift.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
    simpa using this
  rcases eq_or_lt_of_le hge0 with hzero | hpos
  · have hz := eq_zero_of_opMon_zero_one hshift (by simp) hzero.symm
    have hx_eq := hz (x - a) (by linarith)
    have h1_eq := hz (1 - a) (by linarith)
    have hx' : x - a + a = x := by ring
    have h1' : 1 - a + a = 1 := by ring
    rw [hx'] at hx_eq; rw [h1'] at h1_eq
    linarith
  · let c : ℝ := f (1 + a) - f a
    let h : ℝ → ℝ := fun t ↦ if t < 0 then 0 else (f (t + a) - f a) / c
    have hh_mem : h ∈ loewnerSlice := by
      refine ⟨?_, by simp [h], ?_, fun t ht ↦ by simp [h, ht]⟩
      · exact (hshift.const_mul (inv_nonneg.mpr hpos.le)).congr fun t ht ↦ by
          simp only [h, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr
            (show (0 : ℝ) ≤ t from ht))), c, div_eq_inv_mul]
      · simp [h, c, div_self hpos.ne']
    obtain ⟨ν, hν⟩ := exists_loewnerElem_integral_of_mem_loewnerSlice hh_mem
    let μν : Measure (Set.Icc (0 : ℝ) 1) := (ν : Measure (Set.Icc (0 : ℝ) 1))
    have hdiff_zero : ∫ u : Set.Icc (0 : ℝ) 1,
        (loewnerElem u.val (2 - a) - loewnerElem u.val (1 - a)) ∂μν = 0 := by
      have hi1 : Integrable (fun u : Set.Icc (0 : ℝ) 1 ↦ loewnerElem u.val (2 - a)) μν :=
        (continuous_loewnerElem_param _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : Set.Icc (0 : ℝ) 1 ↦ loewnerElem u.val (1 - a)) μν :=
        (continuous_loewnerElem_param _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_sub hi1 hi2, ← hν (2 - a), ← hν (1 - a)]
      have h2a : ¬(2 - a < 0) := by linarith
      have h1a : ¬(1 - a < 0) := by linarith
      simp only [h, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt h2a),
        ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt h1a)]
      have h2' : 2 - a + a = 2 := by ring
      have h1' : 1 - a + a = 1 := by ring
      rw [h2', h1', heq, sub_self]
    have hdiff_nonneg : ∀ u : Set.Icc (0 : ℝ) 1,
        0 ≤ loewnerElem u.val (2 - a) - loewnerElem u.val (1 - a) := fun u ↦ by
      have h2pos : 0 < 2 - a := by linarith
      have h1pos : 0 < 1 - a := by linarith
      simp only [loewnerElem, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h2pos)),
        ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h1pos))]
      have hd1 := loewnerElem_denom_pos u.property h2pos
      have hd2 := loewnerElem_denom_pos u.property h1pos
      rw [sub_nonneg, div_le_div_iff₀ hd2 hd1]
      linarith [u.property.1, u.property.2]
    have hint_diff : Integrable (fun u : Set.Icc (0 : ℝ) 1 ↦
        loewnerElem u.val (2 - a) - loewnerElem u.val (1 - a)) μν :=
      ((continuous_loewnerElem_param _).sub
        (continuous_loewnerElem_param _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hae := (integral_eq_zero_iff_of_nonneg hdiff_nonneg hint_diff).mp hdiff_zero
    have hae_one : ∀ᵐ u ∂μν, u.val = 1 := by
      filter_upwards [hae] with u hu
      have h2pos : 0 < 2 - a := by linarith
      have h1pos : 0 < 1 - a := by linarith
      simp only [Pi.zero_apply, loewnerElem,
        ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h2pos)),
        ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h1pos))] at hu
      have hd1 := loewnerElem_denom_pos u.property h2pos
      have hd2 := loewnerElem_denom_pos u.property h1pos
      have hsub : (2 - a) / (1 - u.val + u.val * (2 - a)) - (1 - a) / (1 - u.val +
        u.val * (1 - a)) =
          (1 - u.val) / ((1 - u.val + u.val * (2 - a)) * (1 - u.val + u.val * (1 - a))) := by
        rw [div_sub_div _ _ hd1.ne' hd2.ne']
        congr 1; ring
      rw [hsub, div_eq_zero_iff] at hu
      have h1u : 1 - u.val = 0 := hu.resolve_right (mul_pos hd1 hd2).ne'
      linarith
    have hconst_pos : ∀ t > 0, h t = 1 := fun t ht ↦ by
      rw [hν t]
      have hae_t : (fun u : Set.Icc (0 : ℝ) 1 ↦ loewnerElem u.val t) =ᵐ[μν]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [hae_one] with u hu
        rw [hu]; simp [loewnerElem, not_le.mpr ht, ht.ne']
      rw [integral_congr_ae hae_t, integral_const, probReal_univ, one_smul]
    have hx_val := hconst_pos (x - a) (by linarith)
    have h1_val := hconst_pos (1 - a) (by linarith)
    have hxa : ¬(x - a < 0) := by linarith
    have h1a : ¬(1 - a < 0) := by linarith
    simp only [h, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt hxa),
      ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt h1a)] at hx_val h1_val
    have hx' : x - a + a = x := by ring
    have h1' : 1 - a + a = 1 := by ring
    rw [hx'] at hx_val; rw [h1'] at h1_val
    have hfx := (div_eq_iff hpos.ne').mp hx_val
    have hf1 := (div_eq_iff hpos.ne').mp h1_val
    linarith

private theorem loewner_cutoff_denom_pos {x : ℝ} (hx : 0 < x) (v : Set.Icc (0 : ℝ) 1) :
    let r := (2 - min (x / 2) (1 / 2))⁻¹
    0 < (1 - 2 * min v.val r) + min v.val r * x := by
  intro r
  have hm_pos : 0 < min (x / 2) (1 / 2) := lt_min (half_pos hx) (by norm_num)
  have hm_le_half : min (x / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hm_le_x : min (x / 2) (1 / 2) ≤ x / 2 := min_le_left _ _
  have hden_pos : 0 < 2 - min (x / 2) (1 / 2) := by linarith
  have hr_pos : 0 < r := inv_pos.mpr hden_pos
  have hv_nonneg : 0 ≤ min v.val r := le_min v.property.1 hr_pos.le
  have hv_le_r : min v.val r ≤ r := min_le_right _ _
  by_cases hx2 : 2 ≤ x
  · nlinarith only [hv_nonneg, hx2]
  · have h2x : 0 < 2 - x := by linarith
    have hr_le : r ≤ (2 - x / 2)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have hmul : min v.val r * (2 - x) ≤ (2 - x) / (2 - x / 2) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (hv_le_r.trans hr_le) h2x.le
    have hlt1 : (2 - x) / (2 - x / 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith

private theorem wolf_kernel_pullback_identity {x v : ℝ} (hx : 0 < x) (hv0 : 0 < v)
    (hv1 : v ≤ 1 / 2) :
    let y := 2 - v⁻¹
    let w := (1 - v) / (5 * v ^ 2 - 4 * v + 1)
    w * ((1 + x * y) / (y - x) - (1 + 1 * y) / (y - 1)) =
      (x - 1) / ((1 - 2 * v) + v * x) := by
  intro y w
  have hq : 0 < 5 * v ^ 2 - 4 * v + 1 := by linarith [sq_nonneg (5 * v - 2)]
  have hden : 0 < (1 - 2 * v) + v * x := by nlinarith
  have h1v : 0 < 1 - v := by linarith
  have h1 : (1 + x * y) / (y - x) = (v + 2 * x * v - x) / (-((1 - 2 * v) + v * x)) := by
    have hyx : y - x = (-((1 - 2 * v) + v * x)) / v := by dsimp [y]; field_simp [hv0.ne']; ring
    have hnum : 1 + x * y = (v + 2 * x * v - x) / v := by dsimp [y]; field_simp [hv0.ne']; ring
    rw [hnum, hyx, div_div_div_cancel_right₀ hv0.ne']
  have h2 : (1 + 1 * y) / (y - 1) = (3 * v - 1) / (-(1 - v)) := by
    have hy1 : y - 1 = (-(1 - v)) / v := by dsimp [y]; field_simp [hv0.ne']; ring
    have hnum : 1 + 1 * y = (3 * v - 1) / v := by dsimp [y]; field_simp [hv0.ne']; ring
    rw [hnum, hy1, div_div_div_cancel_right₀ hv0.ne']
  rw [h1, h2]
  dsimp [w]
  rw [div_sub_div _ _ (neg_ne_zero.mpr hden.ne') (neg_ne_zero.mpr h1v.ne'), div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hq.ne' (mul_ne_zero (neg_ne_zero.mpr hden.ne')
      (neg_ne_zero.mpr h1v.ne'))) hden.ne']
  ring

private theorem normalized_shift_loewner_representation {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) f) (hlt : f 1 < f 2)
    (aSeq : ℕ → ℝ) (ha_pos : ∀ k, 0 < aSeq k) (ha_le : ∀ k, aSeq k ≤ 1 / 3) :
    let cSeq : ℕ → ℝ := fun k ↦ f (1 + aSeq k) - f (aSeq k)
    (∀ k, 0 < cSeq k) ∧ ∀ k, ∃ ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      ∀ t ≥ 0, (f (t + aSeq k) - f (aSeq k)) / cSeq k =
        ∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂(ν : Measure _) := by
  intro cSeq
  have hc_pos : ∀ k, 0 < cSeq k := fun k ↦ by
    have hshift : IsOperatorMonotoneOn (Set.Ici (0 : ℝ))
        (fun t ↦ f (t + aSeq k) - f (aSeq k)) := by
      have h1 := hf.comp_add_const (I := Set.Ici (0 : ℝ)) (c := aSeq k) fun t ht ↦ by
        have : 0 ≤ t := ht; change 0 < t + aSeq k; linarith [ha_pos k]
      exact (h1.add_const (-f (aSeq k))).congr fun _ _ ↦ by ring
    have hge : 0 ≤ cSeq k := by
      have := hshift.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one)
        zero_le_one
      simpa [cSeq] using this
    rcases eq_or_lt_of_le hge with h0 | hp
    · exfalso
      have hz := eq_zero_of_opMon_zero_one hshift (by simp) h0.symm
      have h1 := hz (1 - aSeq k) (by linarith [ha_le k])
      have h2 := hz (2 - aSeq k) (by linarith [ha_le k])
      have e1 : 1 - aSeq k + aSeq k = 1 := by ring
      have e2 : 2 - aSeq k + aSeq k = 2 := by ring
      rw [e1] at h1; rw [e2] at h2
      linarith
    · exact hp
  have hrep_k : ∀ k, ∃ ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      ∀ t ≥ 0, (f (t + aSeq k) - f (aSeq k)) / cSeq k =
        ∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂(ν : Measure _) := fun k ↦ by
    let hk : ℝ → ℝ := fun t ↦ if t < 0 then 0 else (f (t + aSeq k) - f (aSeq k)) / cSeq k
    have hmem : hk ∈ loewnerSlice := by
      have hshift : IsOperatorMonotoneOn (Set.Ici (0 : ℝ))
          (fun t ↦ f (t + aSeq k) - f (aSeq k)) := by
        have h1 := hf.comp_add_const (I := Set.Ici (0 : ℝ)) (c := aSeq k) fun t ht ↦ by
          have : 0 ≤ t := ht; change 0 < t + aSeq k; linarith [ha_pos k]
        exact (h1.add_const (-f (aSeq k))).congr fun _ _ ↦ by ring
      refine ⟨(hshift.const_mul (inv_nonneg.mpr (hc_pos k).le)).congr fun t ht ↦ by
        simp only [hk, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr
          (show (0 : ℝ) ≤ t from ht))), cSeq, div_eq_inv_mul],
        by simp [hk], by simp [hk, cSeq, div_self (hc_pos k).ne'],
        fun t ht ↦ by simp [hk, ht]⟩
    obtain ⟨ν, hν⟩ := exists_loewnerElem_integral_of_mem_loewnerSlice hmem
    exact ⟨ν, fun t ht ↦ by simpa [hk, not_lt.mpr ht] using hν t⟩
  exact ⟨hc_pos, hrep_k⟩

private theorem loewner_weak_limit_support
    (ρSeq : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (ρ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (hρ_cl : MapClusterPt ρ atTop ρSeq)
    (hev : ∀ c > (1 / 2 : ℝ), ∀ᶠ k in atTop,
      ∫ v : Set.Icc (0 : ℝ) 1, max 0 (v.val - c) ∂(ρSeq k : Measure _) = 0) :
    (ρ : Measure _) {v : Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) < v.val} = 0 := by
  have hgt : ∀ c : ℝ, 1 / 2 < c → (ρ : Measure _) {v : Set.Icc (0 : ℝ) 1 | c < v.val} = 0 := by
    intro c hc
    let φ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun v ↦ max 0 (v.val - c),
        continuous_const.max (continuous_subtypeVal.sub continuous_const)⟩
    have hev0 : ∀ᶠ k in atTop, ∫ v, φ v ∂(ρSeq k : Measure _) = 0 := hev c hc
    have hint0 : ∫ v, φ v ∂(ρ : Measure _) = 0 :=
      mapClusterPt_eq_of_tendsto (g := fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
          ∫ v, φ v ∂(μ : Measure _))
        hρ_cl (ProbabilityMeasure.continuous_integral_of_compactSpace φ)
        (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
    have hint_φ : Integrable φ (ρ : Measure _) :=
      φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae := (integral_eq_zero_iff_of_nonneg (fun v ↦ le_max_left 0 _) hint_φ).mp hint0
    rw [Filter.EventuallyEq, ae_iff] at hae
    refine measure_mono_null (fun v hv ↦ ?_) hae
    change ¬(max 0 (v.val - c) = 0)
    have hpos : 0 < v.val - c := sub_pos.mpr hv
    rw [max_eq_right hpos.le]
    exact hpos.ne'
  have hunion : {v : Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) < v.val} =
      ⋃ n : ℕ, {v : Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) + ((n : ℝ) + 1)⁻¹ < v.val} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hv
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hv)
      refine ⟨n, ?_⟩
      rw [one_div] at hn
      linarith
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  rw [hunion]
  exact measure_iUnion_null fun n ↦ hgt _ (lt_add_of_pos_right _ (by positivity))

private theorem loewner_integral_from_compact_representation {f : ℝ → ℝ} (Δ : ℝ) (hΔ_pos : 0 < Δ)
    (ρ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (hρ_eval : ∀ x > 0, f x - f 1 =
      Δ * ∫ v in {v : Set.Icc (0 : ℝ) 1 | v.val ≤ 1 / 2},
        (x - 1) / ((1 - 2 * v.val) + v.val * x) ∂(ρ : Measure _)) :
    ∃ (a b : ℝ) (μ : Measure ℝ),
      0 ≤ b ∧ IsFiniteMeasure μ ∧ μ (Set.Iic (0 : ℝ))ᶜ = 0 ∧
      ∀ x > 0, f x = a + b * x + ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ := by
  let v₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let S : Set (Set.Icc (0 : ℝ) 1) := {v : Set.Icc (0 : ℝ) 1 | 0 < v.val ∧ v.val ≤ 1 / 2}
  have hS_meas : MeasurableSet S := by
    have hval : Measurable (fun v : Set.Icc (0 : ℝ) 1 ↦ (v : ℝ)) :=
      measurable_subtypeVal
    exact (measurableSet_lt (f := fun _ ↦ (0 : ℝ)) measurable_const hval).inter
      (measurableSet_le (g := fun _ ↦ (1 / 2 : ℝ)) hval measurable_const)
  let b : ℝ := Δ * ((ρ : Measure _) {v₀}).toReal
  have hb_nonneg : 0 ≤ b := mul_nonneg hΔ_pos.le ENNReal.toReal_nonneg
  let w : ℝ → ℝ := fun v ↦ (1 - v) / (5 * v ^ 2 - 4 * v + 1)
  have hw_cont : Continuous (fun v : Set.Icc (0 : ℝ) 1 ↦ w v.val) :=
    (continuous_const.sub continuous_subtypeVal).div
      (((continuous_const.mul (continuous_subtypeVal.pow 2)).sub
        (continuous_const.mul continuous_subtypeVal)).add continuous_const)
      fun v ↦ (show 0 < 5 * v.val ^ 2 - 4 * v.val + 1 by linarith [sq_nonneg (5 * v.val - 2)]).ne'
  have hw_nonneg : ∀ v : Set.Icc (0 : ℝ) 1, 0 ≤ w v.val := fun v ↦
    div_nonneg (sub_nonneg.mpr v.property.2)
      (show 0 < 5 * v.val ^ 2 - 4 * v.val + 1 by linarith [sq_nonneg (5 * v.val - 2)]).le
  let σ : Measure (Set.Icc (0 : ℝ) 1) :=
    ((ρ : Measure _).restrict S).withDensity fun v ↦ ENNReal.ofReal (Δ * w v.val)
  have hσ_fin : IsFiniteMeasure σ := by
    have hint : Integrable (fun v : Set.Icc (0 : ℝ) 1 ↦ Δ * w v.val)
        ((ρ : Measure _).restrict S) :=
      (continuous_const.mul hw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  let ψ : Set.Icc (0 : ℝ) 1 → ℝ := fun v ↦ 2 - v.val⁻¹
  have hψ_meas : Measurable ψ := measurable_const.sub measurable_subtypeVal.inv
  let μ : Measure ℝ := Measure.map ψ σ
  have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map σ ψ
  have hμ_supp : μ (Set.Iic (0 : ℝ))ᶜ = 0 := by
    rw [Measure.map_apply hψ_meas measurableSet_Iic.compl]
    refine measure_mono_null (s := ψ ⁻¹' (Set.Iic (0 : ℝ))ᶜ) (t := Sᶜ) ?_ ?_
    · intro v hv hvS
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Iic, not_le] at hv
      have h2le : 2 ≤ v.val⁻¹ := by rw [le_inv_comm₀ (by norm_num) hvS.1]; linarith [hvS.2]
      dsimp [ψ] at hv; linarith
    · rw [withDensity_apply _ hS_meas.compl]
      have hzero : ((ρ : Measure _).restrict S).restrict Sᶜ = 0 := by
        rw [Measure.restrict_restrict hS_meas.compl, Set.compl_inter_self, Measure.restrict_empty]
      simp [hzero]
  have hμ_eval : ∀ x > 0, ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ =
      ∫ v in S, (Δ * w v.val) * ((1 + x * ψ v) / (ψ v - x)) ∂(ρ : Measure _) := by
    intro x hx
    have hrest : μ.restrict (Set.Iic (0 : ℝ)) = μ :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ_supp)
    rw [hrest]
    have hf_meas : Measurable (fun y : ℝ ↦ (1 + x * y) / (y - x)) :=
      (measurable_const.add (measurable_const.mul measurable_id)).div
        (measurable_id.sub measurable_const)
    rw [integral_map hψ_meas.aemeasurable hf_meas.aestronglyMeasurable]
    have hd_meas : Measurable (fun v : Set.Icc (0 : ℝ) 1 ↦ ENNReal.ofReal (Δ * w v.val)) :=
      (continuous_const.mul hw_cont).measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun hS_meas fun v _ ↦ ?_
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg hΔ_pos.le (hw_nonneg v))]
  let C : ℝ := ∫ y in Set.Iic (0 : ℝ), (1 + 1 * y) / (y - 1) ∂μ
  refine ⟨f 1 - b - C, b, μ, hb_nonneg, hμ_fin, hμ_supp, fun x hx ↦ ?_⟩
  have hint_S : ∀ z > 0, IntegrableOn
      (fun v : Set.Icc (0 : ℝ) 1 ↦ (Δ * w v.val) * ((1 + z * ψ v) / (ψ v - z))) S
      (ρ : Measure _) := fun z hz ↦ by
    have hmeas : AEStronglyMeasurable
        (fun v : Set.Icc (0 : ℝ) 1 ↦ (Δ * w v.val) * ((1 + z * ψ v) / (ψ v - z)))
        ((ρ : Measure _).restrict S) :=
      ((continuous_const.mul hw_cont).measurable.mul
        ((measurable_const.add (measurable_const.mul hψ_meas)).div
          (hψ_meas.sub measurable_const))).aestronglyMeasurable
    refine Integrable.of_bound hmeas (Δ * 5 * (z + z⁻¹)) ?_
    refine (ae_restrict_iff' hS_meas).mpr (Eventually.of_forall fun v hv ↦ ?_)
    have hq : 1 / 5 ≤ 5 * v.val ^ 2 - 4 * v.val + 1 := by linarith [sq_nonneg (5 * v.val - 2)]
    have hw_le : w v.val ≤ 5 := by
      dsimp [w]
      rw [div_le_iff₀ (by linarith)]
      linarith [v.property.1]
    have hψ_nonpos : ψ v ≤ 0 := by
      have : 2 ≤ v.val⁻¹ := by rw [le_inv_comm₀ (by norm_num) hv.1]; linarith [hv.2]
      dsimp [ψ]; linarith
    have hker_le : |(1 + z * ψ v) / (ψ v - z)| ≤ z + z⁻¹ := by
      have hden_pos : 0 < z - ψ v := by linarith
      rw [abs_div, show |ψ v - z| = z - ψ v by rw [abs_of_neg (by linarith)]; ring]
      rw [div_le_iff₀ hden_pos]
      have h1 : |1 + z * ψ v| ≤ 1 + z * (-ψ v) := by
        calc |1 + z * ψ v| ≤ |1| + |z * ψ v| := abs_add_le _ _
          _ = 1 + z * (-ψ v) := by
              rw [abs_one, abs_mul, abs_of_pos hz, abs_of_nonpos hψ_nonpos]
      have h2 : 1 + z * (-ψ v) ≤ (z + z⁻¹) * (z - ψ v) := by
        have hz_sq : 0 ≤ z ^ 2 := sq_nonneg z
        have hz_inv : 0 ≤ z⁻¹ * (-ψ v) := mul_nonneg (inv_nonneg.mpr hz.le) (by linarith)
        have hmul : (z + z⁻¹) * (z - ψ v) = z ^ 2 + 1 + z * (-ψ v) + z⁻¹ * (-ψ v) := by
          field_simp [hz.ne']; ring
        linarith
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hΔ_pos.le (hw_nonneg v))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw_le hΔ_pos.le) hker_le (abs_nonneg _)
      (by positivity)
  have hsplit_set : {v : Set.Icc (0 : ℝ) 1 | v.val ≤ 1 / 2} = {v₀} ∪ S := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, S, Subtype.ext_iff, v₀]
    constructor
    · intro hv
      rcases eq_or_lt_of_le v.property.1 with h0 | hp
      · exact Or.inl h0.symm
      · exact Or.inr ⟨hp, hv⟩
    · rintro (h0 | ⟨_, hv⟩)
      · rw [h0]; norm_num
      · exact hv
  have hdisj_set : Disjoint ({v₀} : Set (Set.Icc (0 : ℝ) 1)) S :=
    Set.disjoint_singleton_left.mpr fun hv ↦ lt_irrefl (0 : ℝ) hv.1
  have hint_half : IntegrableOn (fun v : Set.Icc (0 : ℝ) 1 ↦
      (x - 1) / ((1 - 2 * v.val) + v.val * x)) {v : Set.Icc (0 : ℝ) 1 | v.val ≤ 1 / 2}
      (ρ : Measure _) := by
    have hmeas : AEStronglyMeasurable
        (fun v : Set.Icc (0 : ℝ) 1 ↦ (x - 1) / ((1 - 2 * v.val) + v.val * x))
        ((ρ : Measure _).restrict {v | v.val ≤ 1 / 2}) :=
      (measurable_const.div ((measurable_const.sub
        (measurable_const.mul measurable_subtypeVal)).add
          (measurable_subtypeVal.mul measurable_const))).aestronglyMeasurable
    refine Integrable.of_bound hmeas (|x - 1| / min 1 (x / 2)) ?_
    refine (ae_restrict_iff' (measurableSet_le measurable_subtypeVal measurable_const)).mpr
      (Eventually.of_forall fun v hv ↦ ?_)
    have hmin_pos : 0 < min 1 (x / 2) := lt_min zero_lt_one (half_pos hx)
    have hden_ge : min 1 (x / 2) ≤ (1 - 2 * v.val) + v.val * x := by
      have h1 : min 1 (x / 2) ≤ 1 := min_le_left _ _
      have h2 : min 1 (x / 2) ≤ x / 2 := min_le_right _ _
      nlinarith only [h1, h2, v.property.1, show v.val ≤ 1 / 2 from hv]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hmin_pos hden_ge)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hmin_pos hden_ge
  have hfx_split : f x - f 1 = b * (x - 1) +
      Δ * ∫ v in S, (x - 1) / ((1 - 2 * v.val) + v.val * x) ∂(ρ : Measure _) := by
    rw [hρ_eval x hx, hsplit_set,
      setIntegral_union hdisj_set hS_meas
        (hint_half.mono_set (hsplit_set ▸ Set.subset_union_left))
        (hint_half.mono_set (hsplit_set ▸ Set.subset_union_right))]
    rw [integral_singleton]
    simp only [v₀, mul_zero, sub_zero, smul_eq_mul, measureReal_def, b]
    ring
  have hdiff_μ : (∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ) - C =
      Δ * ∫ v in S, (x - 1) / ((1 - 2 * v.val) + v.val * x) ∂(ρ : Measure _) := by
    dsimp only [C]
    rw [hμ_eval x hx, hμ_eval 1 zero_lt_one, ← integral_sub (hint_S x hx) (hint_S 1 zero_lt_one)]
    have hcongr : Set.EqOn
        (fun v : Set.Icc (0 : ℝ) 1 ↦
          (Δ * w v.val) * ((1 + x * ψ v) / (ψ v - x)) -
          (Δ * w v.val) * ((1 + 1 * ψ v) / (ψ v - 1)))
        (fun v : Set.Icc (0 : ℝ) 1 ↦ Δ * ((x - 1) / ((1 - 2 * v.val) + v.val * x))) S := by
      intro v hv
      dsimp only
      rw [← mul_sub, mul_assoc, wolf_kernel_pullback_identity hx hv.1 hv.2]
    rw [setIntegral_congr_fun hS_meas hcongr, integral_const_mul]
  linarith

private theorem exists_weighted_probability_map
    (ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (vMap : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (hvMap : Continuous vMap)
    (w : Set.Icc (0 : ℝ) 1 → ℝ) (hw_cont : Continuous w) (hw_nonneg : ∀ u, 0 ≤ w u)
    (a : ℝ) (ha : 0 ≤ a) (hint : a * ∫ u, w u ∂(ν : Measure _) = 1) :
    ∃ ρ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      ∀ φ : C(Set.Icc (0 : ℝ) 1, ℝ),
        ∫ v, φ v ∂(ρ : Measure _) = a * ∫ u, w u * φ (vMap u) ∂(ν : Measure _) := by
  let μ : Measure (Set.Icc (0 : ℝ) 1) :=
    (ν : Measure _).withDensity fun u ↦ ENNReal.ofReal (a * w u)
  have hmeas : Measurable fun u ↦ ENNReal.ofReal (a * w u) :=
    (continuous_const.mul hw_cont).measurable.ennreal_ofReal
  have hnn : ∀ u, 0 ≤ a * w u := fun u ↦ mul_nonneg ha (hw_nonneg u)
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h_integrable : Integrable (fun u ↦ a * w u) (ν : Measure _) :=
      (continuous_const.mul hw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal h_integrable (Eventually.of_forall hnn),
      integral_const_mul, hint, ENNReal.ofReal_one]⟩
  refine ⟨⟨Measure.map vMap μ,
    (Measure.isProbabilityMeasure_map_iff hvMap.measurable.aemeasurable).mpr hprob⟩, fun φ ↦ ?_⟩
  change ∫ v, φ v ∂(Measure.map vMap μ) = _
  rw [integral_map hvMap.measurable.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hterm (u : Set.Icc (0 : ℝ) 1) :
      (ENNReal.ofReal (a * w u)).toReal • φ (vMap u) = a * (w u * φ (vMap u)) := by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hnn u), mul_assoc]
  simp_rw [hterm]
  exact integral_const_mul _ _

/-- **Loewner's integral representation (`(1) ⇒ (3)` of Wolf, Theorem 5.9, Eq. (5.19)):**
Every operator-monotone function `f` on `(0, ∞)` admits real constants `a, b` with `b ≥ 0` and a
finite Borel measure `μ` supported on `(-∞, 0]` such that
`f x = a + b * x + ∫ y in Set.Iic 0, (1 + x * y) / (y - x) ∂μ` for all `x > 0`. -/
theorem IsOperatorMonotoneOn.exists_loewner_integral_representation {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) f) :
    ∃ (a b : ℝ) (μ : Measure ℝ),
      0 ≤ b ∧ IsFiniteMeasure μ ∧ μ (Set.Iic (0 : ℝ))ᶜ = 0 ∧
      ∀ x > 0, f x = a + b * x + ∫ y in Set.Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ := by
  have hf12 : f 1 ≤ f 2 :=
    hf.monotoneOn (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)
  rcases eq_or_lt_of_le hf12 with heq | hlt
  · refine ⟨f 1, 0, 0, le_rfl, inferInstance, by simp, fun x hx ↦ ?_⟩
    simp [hf.eq_const_of_eq_one_two heq x hx]
  · let aSeq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 3)⁻¹
    have ha_pos : ∀ k, 0 < aSeq k := fun k ↦ by dsimp [aSeq]; positivity
    have ha_le : ∀ k, aSeq k ≤ 1 / 3 := fun k ↦ by
      dsimp [aSeq]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    have ha_lim : Tendsto aSeq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let cSeq : ℕ → ℝ := fun k ↦ f (1 + aSeq k) - f (aSeq k)
    obtain ⟨hc_pos, hrep_k⟩ := normalized_shift_loewner_representation hf hlt aSeq ha_pos ha_le
    change ∀ k, 0 < cSeq k at hc_pos
    choose νSeq hνSeq using hrep_k
    change ∀ k, ∀ t ≥ 0, (f (t + aSeq k) - f (aSeq k)) / cSeq k =
      ∫ u : Set.Icc (0 : ℝ) 1, loewnerElem u.val t ∂(νSeq k : Measure _) at hνSeq
    let Δ : ℝ := f 2 - f 1
    have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
    let vFun : ℕ → ℝ → ℝ := fun k u ↦ u / ((1 - u) + u * (2 - aSeq k))
    let wFun : ℕ → ℝ → ℝ := fun k u ↦
      (1 - u) / (((1 - u) + u * (2 - aSeq k)) * ((1 - u) + u * (1 - aSeq k)))
    have h1a (k : ℕ) : 0 < 1 - aSeq k := by linarith [ha_le k]
    have h2a (k : ℕ) : 0 < 2 - aSeq k := by linarith [ha_le k]
    have hvFun_mem : ∀ k (u : Set.Icc (0 : ℝ) 1), vFun k u.val ∈ Set.Icc (0 : ℝ) 1 := fun k u ↦ by
      have h2a : 1 < 2 - aSeq k := by linarith [ha_le k]
      have hden := loewnerElem_denom_pos u.property (by linarith : 0 < 2 - aSeq k)
      refine ⟨div_nonneg u.property.1 hden.le, (div_le_one hden).mpr ?_⟩
      nlinarith only [h2a, hden, u.property.2]
    have hvFun_le : ∀ k (u : Set.Icc (0 : ℝ) 1), vFun k u.val ≤ (2 - aSeq k)⁻¹ := fun k u ↦ by
      have h2a : 0 < 2 - aSeq k := by linarith [ha_le k]
      have hden := loewnerElem_denom_pos u.property h2a
      rw [div_le_iff₀ hden, inv_mul_eq_div, le_div_iff₀ h2a]
      linarith [u.property.1, u.property.2]
    let vMap : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun k u ↦ ⟨vFun k u.val, hvFun_mem k u⟩
    have hvMap_cont : ∀ k, Continuous (vMap k) := fun k ↦ by
      refine Continuous.subtype_mk ?_ _
      refine continuous_subtypeVal.div ?_ fun u ↦ ?_
      · exact (continuous_const.sub continuous_subtypeVal).add
          (continuous_subtypeVal.mul continuous_const)
      · exact (loewnerElem_denom_pos u.property (h2a k)).ne'
    have hwFun_nonneg : ∀ k (u : Set.Icc (0 : ℝ) 1), 0 ≤ wFun k u.val := fun k u ↦ by
      have hd1 := loewnerElem_denom_pos u.property (show 0 < 2 - aSeq k by linarith [ha_le k])
      have hd2 := loewnerElem_denom_pos u.property (show 0 < 1 - aSeq k by linarith [ha_le k])
      exact div_nonneg (sub_nonneg.mpr u.property.2) (mul_pos hd1 hd2).le
    have hwFun_cont : ∀ k, Continuous (fun u : Set.Icc (0 : ℝ) 1 ↦ wFun k u.val) := fun k ↦ by
      refine (continuous_const.sub continuous_subtypeVal).div ?_ fun u ↦ ?_
      · exact ((continuous_const.sub continuous_subtypeVal).add
          (continuous_subtypeVal.mul continuous_const)).mul
          ((continuous_const.sub continuous_subtypeVal).add
            (continuous_subtypeVal.mul continuous_const))
      · exact (mul_pos (loewnerElem_denom_pos u.property (h2a k))
          (loewnerElem_denom_pos u.property (h1a k))).ne'
    have hdiff_id : ∀ k (x : ℝ), aSeq k < x → ∀ u : Set.Icc (0 : ℝ) 1,
        loewnerElem u.val (x - aSeq k) - loewnerElem u.val (1 - aSeq k) =
          wFun k u.val * ((x - 1) / ((1 - 2 * vFun k u.val) + vFun k u.val * x)) := by
      intro k x hxa u
      have hxpos : 0 < x - aSeq k := by linarith
      have h1pos : 0 < 1 - aSeq k := by linarith [ha_le k]
      have h2pos : 0 < 2 - aSeq k := by linarith [ha_le k]
      have hdx := loewnerElem_denom_pos u.property hxpos
      have hd1 := loewnerElem_denom_pos u.property h1pos
      have hd2 := loewnerElem_denom_pos u.property h2pos
      have hdv : (1 - 2 * vFun k u.val) + vFun k u.val * x =
          ((1 - u.val) + u.val * (x - aSeq k)) / ((1 - u.val) + u.val * (2 - aSeq k)) := by
        dsimp [vFun]; field_simp [hd2.ne']; ring
      simp only [loewnerElem, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hxpos)),
        ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h1pos))]
      rw [hdv]
      have hrhs : wFun k u.val * ((x - 1) /
          (((1 - u.val) + u.val * (x - aSeq k)) / ((1 - u.val) + u.val * (2 - aSeq k)))) =
          (1 - u.val) * (x - 1) /
            (((1 - u.val) + u.val * (x - aSeq k)) * ((1 - u.val) + u.val * (1 - aSeq k))) := by
        dsimp [wFun]; field_simp [hdx.ne', hd1.ne', hd2.ne']
      rw [hrhs, div_sub_div _ _ hdx.ne' hd1.ne']
      congr 1; ring
    have hint_w : ∀ k, (cSeq k / Δ) * ∫ u : Set.Icc (0 : ℝ) 1, wFun k u.val ∂(νSeq k : Measure _) =
        1 := fun k ↦ by
      have h2 := hνSeq k (2 - aSeq k) (by linarith [ha_le k])
      have h1 := hνSeq k (1 - aSeq k) (by linarith [ha_le k])
      have e2 : 2 - aSeq k + aSeq k = 2 := by ring
      have e1 : 1 - aSeq k + aSeq k = 1 := by ring
      rw [e2] at h2; rw [e1] at h1
      have hi2 := (continuous_loewnerElem_param (2 - aSeq k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) (μ := (νSeq k : Measure _))
      have hi1 := (continuous_loewnerElem_param (1 - aSeq k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) (μ := (νSeq k : Measure _))
      have hsub : ∫ u : Set.Icc (0 : ℝ) 1, wFun k u.val ∂(νSeq k : Measure _) = Δ / cSeq k := by
        have hcongr : ∀ u : Set.Icc (0 : ℝ) 1,
            wFun k u.val = loewnerElem u.val (2 - aSeq k) - loewnerElem u.val (1 -
              aSeq k) := fun u ↦ by
          have := hdiff_id k 2 (by linarith [ha_le k]) u
          have hv2 : (2 - 1 : ℝ) / ((1 - 2 * vFun k u.val) + vFun k u.val * 2) = 1 := by ring
          rw [hv2, mul_one] at this
          exact this.symm
        simp_rw [hcongr]
        rw [integral_sub hi2 hi1, ← h2, ← h1]
        dsimp [Δ]; ring
      rw [hsub]
      field_simp [(hc_pos k).ne', hΔ_pos.ne']
    choose ρSeq hρ_int using fun k ↦
      exists_weighted_probability_map (νSeq k) (vMap k) (hvMap_cont k)
        (fun u ↦ wFun k u.val) (hwFun_cont k) (hwFun_nonneg k)
        (cSeq k / Δ) (div_pos (hc_pos k) hΔ_pos).le (hint_w k)
    obtain ⟨ρ, -, hρ_cl⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := ρSeq) (by simp)
    have hρ_supp : (ρ : Measure _) {v : Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) < v.val} = 0 := by
      refine loewner_weak_limit_support ρSeq ρ hρ_cl fun c hc ↦ ?_
      let φ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
        ⟨fun v ↦ max 0 (v.val - c),
          continuous_const.max (continuous_subtypeVal.sub continuous_const)⟩
      change ∀ᶠ k in atTop, ∫ v, φ v ∂(ρSeq k : Measure _) = 0
      have hlim_inv : Tendsto (fun k ↦ (2 - aSeq k)⁻¹) atTop (𝓝 (1 / 2)) := by
        have h2 : Tendsto (fun k ↦ 2 - aSeq k) atTop (𝓝 2) := by
          simpa using tendsto_const_nhds.sub ha_lim
        simpa [one_div] using h2.inv₀ (by norm_num)
      filter_upwards [hlim_inv.eventually (gt_mem_nhds hc)] with k hk
      rw [hρ_int k φ]
      have hzero : ∀ u : Set.Icc (0 : ℝ) 1, wFun k u.val * φ (vMap k u) = 0 := fun u ↦ by
        have hle : vFun k u.val ≤ c := (hvFun_le k u).trans hk.le
        have : φ (vMap k u) = 0 := max_eq_left (sub_nonpos.mpr hle)
        simp [this]
      simp [hzero]
    have hρ_eval : ∀ x > 0, f x - f 1 =
        Δ * ∫ v in {v : Set.Icc (0 : ℝ) 1 | v.val ≤ 1 / 2},
          (x - 1) / ((1 - 2 * v.val) + v.val * x) ∂(ρ : Measure _) := by
      intro x hx
      let r : ℝ := (2 - min (x / 2) (1 / 2))⁻¹
      let φx : C(Set.Icc (0 : ℝ) 1, ℝ) :=
        ⟨fun v ↦ (x - 1) / ((1 - 2 * min v.val r) + min v.val r * x),
          continuous_const.div
            ((continuous_const.sub (continuous_const.mul
              (continuous_subtypeVal.min continuous_const))).add
              ((continuous_subtypeVal.min continuous_const).mul continuous_const))
            fun v ↦ (loewner_cutoff_denom_pos hx v).ne'⟩
      have hev_const : ∀ᶠ k in atTop,
          ∫ v, φx v ∂(ρSeq k : Measure _) = (f x - f 1) / Δ := by
        have hm_pos : 0 < min (x / 2) (1 / 2) := lt_min (half_pos hx) (by norm_num)
        filter_upwards [ha_lim.eventually (gt_mem_nhds hm_pos)] with k hk
        have hxa : aSeq k < x := by
          have : min (x / 2) (1 / 2) ≤ x / 2 := min_le_left _ _
          linarith
        have hle_r : (2 - aSeq k)⁻¹ ≤ r :=
          inv_anti₀ (by linarith [min_le_right (x / 2) (1 / 2)]) (by linarith)
        rw [hρ_int k φx]
        have hcongr : ∀ u : Set.Icc (0 : ℝ) 1,
            wFun k u.val * φx (vMap k u) =
              loewnerElem u.val (x - aSeq k) - loewnerElem u.val (1 - aSeq k) := fun u ↦ by
          have hvle : vFun k u.val ≤ r := (hvFun_le k u).trans hle_r
          have hmin : min (vMap k u).val r = vFun k u.val := min_eq_left hvle
          rw [hdiff_id k x hxa u]
          change wFun k u.val * ((x - 1) /
            ((1 - 2 * min (vMap k u).val r) + min (vMap k u).val r * x)) = _
          rw [hmin]
        simp_rw [hcongr]
        have hix := (continuous_loewnerElem_param (x - aSeq k)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := (νSeq k : Measure _))
        have hi1 := (continuous_loewnerElem_param (1 - aSeq k)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) (μ := (νSeq k : Measure _))
        rw [integral_sub hix hi1, ← hνSeq k (x - aSeq k) (by linarith),
          ← hνSeq k (1 - aSeq k) (by linarith [ha_le k])]
        have ex : x - aSeq k + aSeq k = x := by ring
        have e1 : 1 - aSeq k + aSeq k = 1 := by ring
        rw [ex, e1]
        field_simp [(hc_pos k).ne', hΔ_pos.ne']
        ring
      have hρ_φx : ∫ v, φx v ∂(ρ : Measure _) = (f x - f 1) / Δ :=
        mapClusterPt_eq_of_tendsto (g := fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
            ∫ v, φx v ∂(μ : Measure _))
          hρ_cl (ProbabilityMeasure.continuous_integral_of_compactSpace φx)
          (tendsto_const_nhds.congr' (hev_const.mono fun _ h ↦ h.symm))
      have hr_ge : (1 / 2 : ℝ) ≤ r := by
        dsimp [r]
        have hm_pos : 0 < min (x / 2) (1 / 2) := lt_min (half_pos hx) (by norm_num)
        have h2m : 0 < 2 - min (x / 2) (1 / 2) := by linarith [min_le_right (x / 2) (1 / 2)]
        rw [one_div]
        exact inv_anti₀ (by simpa [one_div] using h2m) (by norm_num [one_div] at hm_pos ⊢; linarith)
      have hrestrict : (ρ : Measure _).restrict {v : Set.Icc (0 : ℝ) 1 | v.val ≤ 1 / 2} =
          (ρ : Measure _) := by
        refine Measure.restrict_eq_self_of_ae_mem ?_
        rw [ae_iff]
        convert hρ_supp using 2
        ext v; simp [not_le]
      rw [hrestrict]
      have hae_eq : (fun v : Set.Icc (0 : ℝ) 1 ↦ (x - 1) / ((1 - 2 * v.val) + v.val * x))
          =ᵐ[(ρ : Measure _)] φx := by
        have hae_le : ∀ᵐ v ∂(ρ : Measure (Set.Icc (0 : ℝ) 1)), v.val ≤ 1 / 2 := by
          rw [ae_iff]
          convert hρ_supp using 2
          ext v; simp [not_le]
        filter_upwards [hae_le] with v hv
        change _ = (x - 1) / ((1 - 2 * min v.val r) + min v.val r * x)
        rw [min_eq_left (hv.trans hr_ge)]
      rw [integral_congr_ae hae_eq, hρ_φx, mul_div_cancel₀ _ hΔ_pos.ne']
    exact loewner_integral_from_compact_representation Δ hΔ_pos ρ hρ_eval

end Matrix
