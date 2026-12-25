/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import QICLean.Spectral.Filter.FilterLocality
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Aesop.Main

/-!
# Locality of time averages against kernels with stretched-exponential decay

Let `|k(t)| ≤ C₀ e^{-c₀ |t|^α}` with `0 < α ≤ 1`, and let `L` be a continuous linear map with
`‖L f(t)‖ ≤ ε + K e^{v|t| - m}`, as for the part of a Heisenberg evolution outside a region at
distance `m`, and `‖L f(t)‖ ≤ a`. Then `L` sends the average `∫ k(t) f(t) dt` to a vector of norm at
most `(K + a) C e^{-c m^α} + C ε`, with `C` and `c` depending only on `C₀`, `c₀`, `α` and `v`. For
the times `|t| ≤ m / (2v)` the first bound is at most `ε + K e^{-m/2}`; for the others the kernel is
small.

`SpectralFilter.norm_filterIntegral_sub_map_le` is the case of the kernel of the area-law
manuscript, with explicit constants.

## Main results

* `SpectralFilter.integrable_exp_neg_mul_abs_rpow` — `e^{-b|t|^α}` is integrable on the line.
* `SpectralFilter.exists_norm_map_integral_smul_le` — the bound above.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Section `sec:lemma`.
-/

@[expose] public section

open MeasureTheory Set

namespace SpectralFilter

/-- The stretched exponential `e^{-b |t|^α}` is integrable on the line. -/
theorem integrable_exp_neg_mul_abs_rpow {b α : ℝ} (hb : 0 < b) (hα : 0 < α) :
    Integrable fun t : ℝ ↦ Real.exp (-(b * |t| ^ α)) := by
  have hpos : IntegrableOn (fun t : ℝ ↦ Real.exp (-(b * |t| ^ α))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) hα hb).congr_fun
      (fun t ht ↦ by simp [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ ↦ Real.exp (-(b * |t| ^ α))) (Iic 0) := by
    have h := Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hpos
    rw [← neg_zero] at h
    simpa using h.comp_neg_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

universe uE uF

/-- **Locality of an average against a kernel with stretched-exponential decay.** If
`‖L f(t)‖ ≤ a` and `‖L f(t)‖ ≤ ε + K e^{v|t| - m}` for all `t`, then
`‖L ∫ k(t) f(t) dt‖ ≤ (K + a) C e^{-c m^α} + C ε`. The constants depend on the bound
`C₀ e^{-c₀ |t|^α}` of the kernel and on the velocity `v`. No measurability is assumed: the integral
of a function that is not integrable is zero. -/
theorem exists_norm_map_integral_smul_le {α C₀ c₀ v : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (hv : 0 < v) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {k : ℝ → ℝ},
      (∀ t, |k t| ≤ C₀ * Real.exp (-(c₀ * |t| ^ α))) →
      ∀ {E : Type uE} {F : Type uF} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : ℝ → E) (L : E →L[ℝ] F)
        {a K m ε : ℝ}, 0 ≤ K → 0 ≤ m → 0 ≤ ε → (∀ t, ‖L (f t)‖ ≤ a) →
        (∀ t, ‖L (f t)‖ ≤ ε + K * Real.exp (v * |t| - m)) →
        ‖L (∫ t, k t • f t)‖ ≤ (K + a) * (C * Real.exp (-(c * m ^ α))) + C * ε := by
  set J := ∫ t : ℝ, Real.exp (-(c₀ / 2 * |t| ^ α))
  have hJ : 0 ≤ J := integral_nonneg fun t ↦ (Real.exp_pos _).le
  set c := min (1 / 2) (c₀ / 2 * (1 / (2 * v)) ^ α)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨C₀ * Real.exp (1 / 2) * J + 1, c, by positivity, hc, ?_⟩
  intro k hk E F _ _ _ _ _ _ f L a K m ε hK hm hε hfa hfK
  have ha : 0 ≤ a := (norm_nonneg _).trans (hfa 0)
  have hmα : 0 ≤ m ^ α := Real.rpow_nonneg hm _
  have hhalf : 1 ≤ Real.exp (1 / 2 : ℝ) := Real.one_le_exp (by norm_num)
  -- The pointwise bound.
  have hpt (t : ℝ) : ‖k t • L (f t)‖ ≤ C₀ * Real.exp (1 / 2) *
      ((K + a) * Real.exp (-(c * m ^ α)) + ε) * Real.exp (-(c₀ / 2 * |t| ^ α)) := by
    have htα : 0 ≤ |t| ^ α := Real.rpow_nonneg (abs_nonneg t) _
    have hsplit : Real.exp (-(c₀ * |t| ^ α)) =
        Real.exp (-(c₀ / 2 * |t| ^ α)) * Real.exp (-(c₀ / 2 * |t| ^ α)) := by
      rw [← Real.exp_add]; ring_nf
    rw [norm_smul, Real.norm_eq_abs]
    rcases le_or_gt |t| (m / (2 * v)) with ht | ht
    · have hvt : v * |t| ≤ m / 2 := by
        calc v * |t| ≤ v * (m / (2 * v)) := by gcongr
          _ = m / 2 := by field_simp
      have hmexp : Real.exp (v * |t| - m) ≤ Real.exp (1 / 2) * Real.exp (-(c * m ^ α)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := neg_mul_le_sub_mul_rpow (c := 1) zero_le_one hm hα hα1
        have h2 : c * m ^ α ≤ 1 / 2 * m ^ α := by gcongr; exact min_le_left _ _
        linarith
      have hk1 : |k t| ≤ C₀ * Real.exp (-(c₀ / 2 * |t| ^ α)) := by
        refine (hk t).trans ?_
        gcongr
        linarith
      calc |k t| * ‖L (f t)‖
          ≤ C₀ * Real.exp (-(c₀ / 2 * |t| ^ α)) *
            (ε + K * (Real.exp (1 / 2) * Real.exp (-(c * m ^ α)))) := by
            gcongr
            exact (hfK t).trans (by gcongr)
        _ ≤ C₀ * Real.exp (-(c₀ / 2 * |t| ^ α)) * (Real.exp (1 / 2) * ε +
            (K + a) * (Real.exp (1 / 2) * Real.exp (-(c * m ^ α)))) := by
            gcongr
            · exact le_mul_of_one_le_left hε hhalf
            · linarith
        _ = _ := by ring
    · have hpow : c * m ^ α ≤ c₀ / 2 * |t| ^ α := by
        calc c * m ^ α ≤ c₀ / 2 * (1 / (2 * v)) ^ α * m ^ α := by gcongr; exact min_le_right _ _
          _ = c₀ / 2 * (m / (2 * v)) ^ α := by
            rw [mul_assoc, ← Real.mul_rpow (by positivity) hm]
            ring_nf
          _ ≤ c₀ / 2 * |t| ^ α := by gcongr
      calc |k t| * ‖L (f t)‖
          ≤ C₀ * (Real.exp (-(c₀ / 2 * |t| ^ α)) * Real.exp (-(c * m ^ α))) * a := by
            gcongr
            · refine (hk t).trans ?_
              rw [hsplit]
              gcongr
            · exact hfa t
        _ ≤ C₀ * (Real.exp (-(c₀ / 2 * |t| ^ α)) * Real.exp (-(c * m ^ α))) *
            (Real.exp (1 / 2) * (K + a)) := by
            gcongr
            nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (add_nonneg hK ha)]
        _ = C₀ * Real.exp (1 / 2) * ((K + a) * Real.exp (-(c * m ^ α)) + 0) *
            Real.exp (-(c₀ / 2 * |t| ^ α)) := by ring
        _ ≤ _ := by gcongr
  -- The integral.
  by_cases hint : Integrable fun t ↦ k t • f t
  · rw [← L.integral_comp_comm hint]
    simp only [map_smul]
    refine (norm_integral_le_of_norm_le
      ((integrable_exp_neg_mul_abs_rpow (half_pos hc₀) hα).const_mul _)
      (Filter.Eventually.of_forall hpt)).trans ?_
    rw [integral_const_mul]
    calc C₀ * Real.exp (1 / 2) * ((K + a) * Real.exp (-(c * m ^ α)) + ε) * J
        = ((K + a) * Real.exp (-(c * m ^ α)) + ε) * (C₀ * Real.exp (1 / 2) * J) := by ring
      _ ≤ ((K + a) * Real.exp (-(c * m ^ α)) + ε) * (C₀ * Real.exp (1 / 2) * J + 1) := by
          gcongr; linarith
      _ = _ := by ring
  · rw [integral_undef hint, map_zero, norm_zero]
    positivity

end SpectralFilter
