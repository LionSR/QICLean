/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QICLean.Init.EmptyIndex
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Gronwall inequality for a monotone function

A bounded monotone function `G` with `G t ≤ 1 + ∫₀ᵗ φ G` is at most `exp (∫₀ᵗ φ)`. No
continuity of `G` is assumed. Used in Isaac H. Kim, *Global Markov property of quantum Gibbs
states*, Sections 3–5.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace Complex

theorem monotone_gronwall_le_exp {T B : ℝ} (hT : 0 ≤ T) {G φ : ℝ → ℝ}
    (hG_mono : MonotoneOn G (Set.Icc 0 T)) (hG_bdd : ∀ t ∈ Set.Icc 0 T, G t ≤ B)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T)) (hφ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ φ t)
    (hgron : ∀ t ∈ Set.Icc 0 T, G t ≤ 1 + ∫ s in (0 : ℝ)..t, φ s * G s) :
    ∀ t ∈ Set.Icc 0 T, G t ≤ Real.exp (∫ s in (0 : ℝ)..t, φ s) := by
  set Φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, φ s
  set ψ : ℕ → ℝ → ℝ := fun k s ↦ Φ s ^ k / (k.factorial : ℝ)
  have hsub {t : ℝ} (ht : t ∈ Icc 0 T) : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hφ_int : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable φ volume 0 t := fun t ht ↦
    (hφ_cont.mono (by rw [Set.uIcc_of_le ht.1]; exact hsub ht)).intervalIntegrable
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) := by
    simpa [Φ, Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' (hφ_int T ⟨hT, le_rfl⟩) left_mem_uIcc
  have hint_k : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T →
      IntervalIntegrable (fun s ↦ φ s * ψ k s) volume 0 t := fun k t ht ↦
    ((hφ_cont.mono (hsub ht)).mul
      (((hΦ_cont.mono (hsub ht)).pow k).div_const _)).intervalIntegrable_of_Icc ht.1
  have hΦ_pow : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T →
      ∫ s in (0 : ℝ)..t, φ s * ψ k s = ψ (k + 1) t := fun k t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [ψ, Φ]
    · have hI := Set.Ioo_subset_Icc_self.trans (hsub ht)
      have hF_d : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (ψ (k + 1)) (φ s * ψ k s) s := fun s hs ↦ by
        have hΦ_d : HasDerivAt Φ (φ s) s := intervalIntegral.integral_hasDerivAt_right
          (hφ_int s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
          ((hφ_cont.mono hI).stronglyMeasurableAtFilter isOpen_Ioo s hs)
          (hφ_cont.continuousAt (mem_nhds_iff.mpr ⟨Set.Ioo 0 t, hI, isOpen_Ioo, hs⟩))
        convert (hΦ_d.pow (k + 1)).div_const ((k + 1).factorial : ℝ) using 1
        dsimp [ψ]; rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
      simpa [ψ, Φ] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (((hΦ_cont.mono (hsub ht)).pow (k + 1)).div_const _) hF_d (hint_k k ht)
  set M : ℝ := max B 0
  have hpicard : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T →
      G t ≤ (∑ k ∈ Finset.range n, ψ k t) + M * ψ n t := by
    intro n; induction n with
    | zero => intro t ht; have h : G t ≤ M := (hG_bdd t ht).trans (le_max_left B 0); simpa [ψ]
    | succ n ih =>
      intro t ht
      have hsum : ∀ S : Finset ℕ, IntervalIntegrable (fun s ↦ ∑ k ∈ S, φ s * ψ k s) volume 0 t ∧
          ∫ s in (0 : ℝ)..t, ∑ k ∈ S, φ s * ψ k s = ∑ k ∈ S, ψ (k + 1) t := fun S ↦
        Finset.induction_on S (by simp) fun a S ha hS ↦ by
          simp_rw [Finset.sum_insert ha]; exact ⟨(hint_k a ht).add hS.1,
            by rw [intervalIntegral.integral_add (hint_k a ht) hS.1, hΦ_pow a ht, hS.2]⟩
      set S := Finset.range n
      have hle := intervalIntegral.integral_mono_on ht.1
        (((hG_mono.mono (Set.uIcc_of_le ht.1 ▸ hsub ht)).intervalIntegrable).continuousOn_mul
          (Set.uIcc_of_le ht.1 ▸ hφ_cont.mono (hsub ht)))
        ((hsum S).1.add ((hint_k n ht).const_mul M)) fun s hs ↦ by
          rw [show (∑ k ∈ S, φ s * ψ k s) + M * (φ s * ψ n s) =
              φ s * ((∑ k ∈ S, ψ k s) + M * ψ n s) by rw [mul_add, Finset.mul_sum]; ring]
          exact mul_le_mul_of_nonneg_left (ih ⟨hs.1, hs.2.trans ht.2⟩)
            (hφ_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
      rw [intervalIntegral.integral_add (hsum S).1 ((hint_k n ht).const_mul M), (hsum S).2,
        intervalIntegral.integral_const_mul, hΦ_pow n ht] at hle
      have hsucc : 1 + ∑ k ∈ S, ψ (k + 1) t = ∑ k ∈ Finset.range (n + 1), ψ k t := by
        rw [Finset.sum_range_succ']; simp [ψ, S, add_comm]
      linarith [hgron t ht]
  intro t ht
  have hsum : HasSum (fun k : ℕ ↦ ψ k t) (Real.exp (Φ t)) :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (Φ t)
  exact ge_of_tendsto (by
      simpa using hsum.tendsto_sum_nat.add (hsum.summable.tendsto_atTop_zero.const_mul M))
    (Eventually.of_forall fun n ↦ hpicard n ht)

end Complex
