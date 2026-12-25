/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.OperatorConvexJensen
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import QICLean.Analysis.Measure.FiniteMeasureLimit
import QICLean.Channel.Convexity.LoewnerKreinMilman
import QICLean.Channel.Convexity.OperatorMonotoneDual
import QICLean.Channel.Convexity.OperatorMonotoneJensen
import QICLean.Channel.Convexity.OperatorMonotoneSplitting

/-!
# Loewner integral representation on `(0, ∞)`

This file derives Wolf's integral representation for operator-monotone functions on `(0, ∞)`
(Wolf, *Quantum Channels & Operations*, Theorem 5.9, Eq. (5.19), `(1) ⇒ (3)`) from the
Krein--Milman representation on `[0, ∞)` (`Matrix.exists_loewnerElem_integral_of_mem_loewnerSlice`).

The intermediate form is `Matrix.HasCompactLoewnerRep`: there is a finite measure `ρ` on `[0, 1]`
with `f x = f 1 + ∫ u, (x - 1) / ((1 - u) + u * x) ∂ρ` for all `x > 0`. For each `x > 0` the kernel
is continuous in `u ∈ [0, 1]`, and its value at `x = 2` is at least `1 / 2`. Hence such
representations pass to pointwise limits, by compactness of the finite measures of bounded mass on
`[0, 1]`.

1. The Krein--Milman representation gives this form for `f` operator monotone on `[0, ∞)`.
2. For `f` operator monotone on `(0, ∞)`, take the limit of `x ↦ f (x + 1 / (k + 1))`.
3. The substitution `y = 1 - u⁻¹` on `(0, 1]` turns the compact form into
   `f x = a + b * x + ∫ y in Set.Iic 0, (1 + x * y) / (y - x) ∂μ`, where `b` is the mass of `ρ`
   at `0`.

## Main results

* `Matrix.HasCompactLoewnerRep`, `Matrix.HasCompactLoewnerRep.of_tendsto`: the compact form and its
  stability under pointwise limits.
* `Matrix.IsOperatorMonotoneOn.hasCompactLoewnerRep`: every operator-monotone function on `(0, ∞)`
  has the compact form.
* `Matrix.IsOperatorMonotoneOn.eq_const_of_eq_one_two`: constancy on `(0, ∞)` when `f 1 = f 2`.
* `Matrix.IsOperatorMonotoneOn.exists_loewner_integral_representation`: Wolf Eq. (5.19) for every
  operator-monotone function on `(0, ∞)`.

## References

* F. Hansen, *The fast track to Löwner's theorem*, Linear Algebra Appl. 438 (2013), 4557–4571.
* M. M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5, Theorem 5.9, Eq. (5.19).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal ENNReal

namespace Matrix

/-- The compact form of the Loewner representation: for some finite measure `ρ` on `[0, 1]`,
`f x = f 1 + ∫ u, (x - 1) / ((1 - u) + u * x) ∂ρ` for all `x > 0`. -/
def HasCompactLoewnerRep (f : ℝ → ℝ) : Prop :=
  ∃ ρ : FiniteMeasure (Icc (0 : ℝ) 1), ∀ x > 0,
    f x = f 1 + ∫ u : Icc (0 : ℝ) 1, (x - 1) / ((1 - u.val) + u.val * x) ∂(ρ : Measure _)

theorem continuous_compactLoewnerKernel {x : ℝ} (hx : 0 < x) :
    Continuous fun u : Icc (0 : ℝ) 1 ↦ (x - 1) / ((1 - u.val) + u.val * x) :=
  continuous_const.div (by fun_prop) fun u ↦ (loewnerElem_denom_pos u.property hx).ne'

/-- A finite measure on `[0, 1]` is zero if some continuous positive function has integral zero. -/
theorem finiteMeasure_eq_zero_of_integral_eq_zero {k : Icc (0 : ℝ) 1 → ℝ} (hk : Continuous k)
    (hpos : ∀ u, 0 < k u) {ρ : Measure (Icc (0 : ℝ) 1)} [IsFiniteMeasure ρ]
    (h : ∫ u, k u ∂ρ = 0) : ρ = 0 := by
  have h0 := (integral_eq_zero_iff_of_nonneg (fun u ↦ (hpos u).le)
    (integrable_of_continuous_of_compactSpace hk ρ)).mp h
  rw [← ae_eq_bot, ← eventually_false_iff_eq_bot]
  exact h0.mono fun u hu ↦ (hpos u).ne' hu

/-- The compact form of the Loewner representation passes to pointwise limits. -/
theorem HasCompactLoewnerRep.of_tendsto {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hg : ∀ k, HasCompactLoewnerRep (g k))
    (hlim : ∀ x > 0, Tendsto (fun k ↦ g k x) atTop (𝓝 (f x))) : HasCompactLoewnerRep f := by
  choose ρ hρ using hg
  obtain ⟨C, hC⟩ := ((hlim 2 two_pos).sub (hlim 1 one_pos)).bddAbove_range
  have hmass (k : ℕ) : (ρ k).mass ≤ (2 * C).toNNReal := by
    have h1 : (ρ k).mass / 2 ≤ g k 2 - g k 1 := by
      rw [hρ k 2 two_pos, add_sub_cancel_left, div_eq_mul_one_div]
      calc ((ρ k).mass : ℝ) * (1 / 2) = ∫ _u, (1 / 2 : ℝ) ∂(ρ k : Measure _) := by
            rw [integral_const, smul_eq_mul]; rfl
        _ ≤ _ := by
            refine integral_mono (integrable_const _)
              (integrable_of_continuous_of_compactSpace
                (continuous_compactLoewnerKernel two_pos) _) fun u ↦ ?_
            have h0 := loewnerElem_denom_pos u.property two_pos
            rw [div_le_div_iff₀ two_pos h0]
            linarith [u.property.2]
    have h2 : g k 2 - g k 1 ≤ C := hC ⟨k, rfl⟩
    rw [Real.le_toNNReal_iff_coe_le (by linarith [(ρ k).mass.coe_nonneg])]
    linarith
  obtain ⟨σ, U, hU, hσ⟩ := exists_finiteMeasure_tendsto_integral hmass
  exact ⟨σ, fun x hx ↦ tendsto_nhds_unique ((hlim x hx).mono_left hU)
    ((((hlim 1 one_pos).mono_left hU).add (hσ _ (continuous_compactLoewnerKernel hx))).congr
      fun k ↦ (hρ k x hx).symm)⟩

/-- An operator-monotone function on `[0, ∞)` has the compact form of the Loewner
representation. -/
private theorem IsOperatorMonotoneOn.hasCompactLoewnerRep_of_Ici {g : ℝ → ℝ}
    (hg : IsOperatorMonotoneOn (Ici (0 : ℝ)) g) : HasCompactLoewnerRep g := by
  have hg0 : IsOperatorMonotoneOn (Ici (0 : ℝ)) fun t ↦ g t - g 0 :=
    (hg.add_const (-g 0)).congr fun _ _ ↦ by ring
  obtain ⟨c, hc, ν, hν⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∃ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
      ∀ t ≥ 0, g t - g 0 = c * ∫ u : Icc (0 : ℝ) 1, loewnerElem u.val t ∂(ν : Measure _) := by
    have h01 : 0 ≤ g 1 - g 0 :=
      sub_nonneg.mpr (IsOperatorMonotoneOn.monotoneOn hg self_mem_Ici
        (mem_Ici.mpr zero_le_one) zero_le_one)
    rcases h01.eq_or_lt with h | h
    · exact ⟨0, le_rfl, ⟨Measure.dirac 0, inferInstance⟩, fun t ht ↦ by
        simpa using eq_zero_of_opMon_zero_one hg0 (sub_self _) h.symm t ht⟩
    · obtain ⟨ν, hν⟩ := exists_loewnerElem_integral_of_mem_loewnerSlice
        (h := fun t ↦ if t < 0 then 0 else (g 1 - g 0)⁻¹ * (g t - g 0))
        ⟨(hg0.const_mul (inv_nonneg.mpr h01)).congr fun t ht ↦ by
            simp [not_lt.mpr (mem_Ici.mp ht)],
          by simp, by simp [h.ne', show ¬(1 : ℝ) < 0 by norm_num], fun t ht ↦ by simp [ht]⟩
      exact ⟨_, h01, ν, fun t ht ↦ by
        rw [← hν t]; simp [not_lt.mpr ht, mul_inv_cancel_left₀ h.ne']⟩
  obtain ⟨ρ, hρ⟩ := exists_finiteMeasure_integral_eq (ν := (ν : Measure (Icc (0 : ℝ) 1)))
    (w := fun u ↦ c * (1 - u.val)) (integrable_of_continuous_of_compactSpace (by fun_prop) _)
    (fun u ↦ mul_nonneg hc (sub_nonneg.mpr u.property.2)) measurable_id
  refine ⟨ρ, fun x hx ↦ ?_⟩
  have hint (t : ℝ) :=
    integrable_of_continuous_of_compactSpace (continuous_loewnerElem_param t) (ν : Measure _)
  have h : g x - g 1 = c * ∫ u : Icc (0 : ℝ) 1,
      (loewnerElem u.val x - loewnerElem u.val 1) ∂(ν : Measure _) := by
    rw [integral_sub (hint x) (hint 1), mul_sub, ← hν x hx.le, ← hν 1 zero_le_one]
    ring
  rw [← sub_eq_iff_eq_add', h, hρ _ (continuous_compactLoewnerKernel hx), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  have hD := (loewnerElem_denom_pos u.property hx).ne'
  simp only [smul_eq_mul]
  rw [loewnerElem_one, loewnerElem, ite_eq_right (not_le.mpr hx), id, mul_assoc]
  congr 1
  rw [← mul_div_assoc, div_sub_one hD]
  congr 1
  ring

/-- Every operator-monotone function on `(0, ∞)` has the compact form of the Loewner
representation: `f` is the pointwise limit of its translates `x ↦ f (x + 1 / (k + 1))`, which are
operator monotone on `[0, ∞)`. -/
theorem IsOperatorMonotoneOn.hasCompactLoewnerRep {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Ioi (0 : ℝ)) f) : HasCompactLoewnerRep f := by
  refine .of_tendsto (g := fun k x ↦ f (x + 1 / ((k : ℝ) + 1))) (fun k ↦
    (hf.comp_add_const fun t ht ↦ ?_).hasCompactLoewnerRep_of_Ici) fun x hx ↦ ?_
  · exact add_pos_of_nonneg_of_pos ht (by positivity)
  · refine (hf.continuousOn_Ioi_of_Ioi.continuousAt (Ioi_mem_nhds hx)).tendsto.comp ?_
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- A function with a compact Loewner representation and `f 1 = f 2` is constant on `(0, ∞)`. -/
theorem HasCompactLoewnerRep.eq_const_of_eq_one_two {f : ℝ → ℝ} (hf : HasCompactLoewnerRep f)
    (heq : f 1 = f 2) : ∀ x > 0, f x = f 1 := by
  obtain ⟨ρ, hρ⟩ := hf
  intro x hx
  have h0 : (ρ : Measure (Icc (0 : ℝ) 1)) = 0 :=
    finiteMeasure_eq_zero_of_integral_eq_zero (continuous_compactLoewnerKernel two_pos)
      (fun u ↦ div_pos (by norm_num) (loewnerElem_denom_pos u.property two_pos))
      (by linarith only [hρ 2 two_pos, heq])
  rw [hρ x hx, h0, integral_zero_measure, add_zero]

/-- An operator-monotone function on `(0, ∞)` with `f 1 = f 2` is constant on `(0, ∞)`. -/
theorem IsOperatorMonotoneOn.eq_const_of_eq_one_two {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Ioi (0 : ℝ)) f) (heq : f 1 = f 2) : ∀ x > 0, f x = f 1 :=
  hf.hasCompactLoewnerRep.eq_const_of_eq_one_two heq

/-- The substitution `y = 1 - u⁻¹`, which maps `(0, 1]` onto `(-∞, 0]`, turns the compact form into
the representation of Wolf, Eq. (5.19). The mass of `ρ` at `u = 0` is the coefficient of `x`. -/
theorem HasCompactLoewnerRep.exists_integral_Iic {f : ℝ → ℝ} (hf : HasCompactLoewnerRep f) :
    ∃ (a b : ℝ) (μ : Measure ℝ),
      0 ≤ b ∧ IsFiniteMeasure μ ∧ μ (Iic (0 : ℝ))ᶜ = 0 ∧
      ∀ x > 0, f x = a + b * x + ∫ y in Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ := by
  obtain ⟨ρ, hρ⟩ := hf
  let v₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hv₀ : MeasurableSet ({v₀}ᶜ : Set (Icc (0 : ℝ) 1)) := (measurableSet_singleton _).compl
  have hpos {u : Icc (0 : ℝ) 1} (hu : u ∈ ({v₀}ᶜ : Set _)) : 0 < u.val :=
    u.property.1.lt_of_ne fun h ↦ hu (Subtype.ext h.symm)
  let w : Icc (0 : ℝ) 1 → ℝ := fun u ↦ (u.val ^ 2 + (1 - u.val) ^ 2)⁻¹
  have hq (u : Icc (0 : ℝ) 1) : 0 < u.val ^ 2 + (1 - u.val) ^ 2 := by
    nlinarith [sq_nonneg (2 * u.val - 1)]
  have hw : Continuous w := Continuous.inv₀ (by fun_prop) fun u ↦ (hq u).ne'
  let ψ : Icc (0 : ℝ) 1 → ℝ := fun u ↦ 1 - u.val⁻¹
  have hψ : Measurable ψ := measurable_const.sub measurable_subtypeVal.inv
  have hψ0 {u : Icc (0 : ℝ) 1} (hu : u ∈ ({v₀}ᶜ : Set _)) : ψ u ≤ 0 :=
    sub_nonpos.mpr ((one_le_inv₀ (hpos hu)).mpr u.property.2)
  let σ : Measure (Icc (0 : ℝ) 1) := ((ρ : Measure _).restrict {v₀}ᶜ).withDensity
    fun u ↦ ENNReal.ofReal (w u)
  have hσ : IsFiniteMeasure σ :=
    isFiniteMeasure_withDensity_ofReal
      (integrable_of_continuous_of_compactSpace hw _).hasFiniteIntegral
  have hσ0 : ∀ᵐ u ∂σ, ψ u ∈ Iic (0 : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_iff' hv₀).mpr (Eventually.of_forall fun u hu ↦ hψ0 hu))
  have hμ0 : ∀ᵐ y ∂σ.map ψ, y ∈ Iic (0 : ℝ) :=
    (ae_map_iff hψ.aemeasurable measurableSet_Iic).mpr hσ0
  -- after the substitution the kernel, with its weight, is continuous on the whole of `[0, 1]`
  let q : ℝ → Icc (0 : ℝ) 1 → ℝ := fun x u ↦
    w u * (x * (1 - u.val) - u.val) / ((1 - u.val) + u.val * x)
  have hqc {x : ℝ} (hx : 0 < x) : Continuous (q x) :=
    Continuous.div (by fun_prop) (by fun_prop) fun u ↦ (loewnerElem_denom_pos u.property hx).ne'
  have hμ {x : ℝ} (hx : 0 < x) : ∫ y in Iic (0 : ℝ), (1 + x * y) / (y - x) ∂σ.map ψ =
      (∫ u, q x u ∂(ρ : Measure _)) - (ρ : Measure _).real {v₀} * x := by
    have hsplit := integral_add_compl (measurableSet_singleton v₀)
      (integrable_of_continuous_of_compactSpace (hqc hx) (ρ : Measure _))
    rw [integral_singleton, smul_eq_mul, show q x v₀ = x by simp [q, w, v₀]] at hsplit
    rw [← hsplit, add_sub_cancel_left, Measure.restrict_eq_self_of_ae_mem hμ0,
      integral_map hψ.aemeasurable (by fun_prop : Measurable fun y : ℝ ↦
        (1 + x * y) / (y - x)).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun hv₀ fun u hu ↦ ?_
    have hu0 := (hpos hu).ne'
    have hD := (loewnerElem_denom_pos u.property hx).ne'
    have hne : ψ u - x ≠ 0 := by linarith [hψ0 hu]
    simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (hq u).le), smul_eq_mul, q, w, mul_div_assoc]
    congr 1
    rw [div_eq_div_iff hne hD]
    simp only [ψ]
    field_simp
    ring
  refine ⟨f 1 - (ρ : Measure _).real {v₀} -
      ∫ y in Iic (0 : ℝ), (1 + 1 * y) / (y - 1) ∂σ.map ψ,
    (ρ : Measure _).real {v₀}, σ.map ψ, measureReal_nonneg, Measure.isFiniteMeasure_map _ _,
    hμ0, fun x hx ↦ ?_⟩
  have hker : ∫ u : Icc (0 : ℝ) 1, (x - 1) / ((1 - u.val) + u.val * x) ∂(ρ : Measure _) =
      (∫ u, q x u ∂(ρ : Measure _)) - ∫ u, q 1 u ∂(ρ : Measure _) := by
    rw [← integral_sub (integrable_of_continuous_of_compactSpace (hqc hx) _)
      (integrable_of_continuous_of_compactSpace (hqc one_pos) _)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hD := (loewnerElem_denom_pos u.property hx).ne'
    have hq0 := (hq u).ne'
    simp only [q, w, mul_one, sub_add_cancel, div_one, one_mul]
    rw [div_sub' hD, div_left_inj₀ hD, ← sub_eq_zero]
    field_simp
    ring
  rw [hρ x hx, hker, hμ hx, hμ one_pos]
  ring

/-- **Loewner's integral representation (`(1) ⇒ (3)` of Wolf, Theorem 5.9, Eq. (5.19)):**
Every operator-monotone function `f` on `(0, ∞)` admits real constants `a, b` with `b ≥ 0` and a
finite Borel measure `μ` supported on `(-∞, 0]` such that
`f x = a + b * x + ∫ y in Set.Iic 0, (1 + x * y) / (y - x) ∂μ` for all `x > 0`. -/
theorem IsOperatorMonotoneOn.exists_loewner_integral_representation {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn (Ioi (0 : ℝ)) f) :
    ∃ (a b : ℝ) (μ : Measure ℝ),
      0 ≤ b ∧ IsFiniteMeasure μ ∧ μ (Iic (0 : ℝ))ᶜ = 0 ∧
      ∀ x > 0, f x = a + b * x + ∫ y in Iic (0 : ℝ), (1 + x * y) / (y - x) ∂μ :=
  hf.hasCompactLoewnerRep.exists_integral_Iic

end Matrix
