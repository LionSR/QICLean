/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.CurrentMoment
public import QICLean.ManyBody.ChargeTransport.StripFlow
import Mathlib.Tactic.Ring

/-!
# Currents evolved by the full and regional drives

Work term by term, so every interaction is debited once. A retained
current uses the escape weight. A missing current uses the distant
pair estimate. Both fit the same site moment.
-/

@[expose] public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {Γ D E S : Finset V}
  {R : ℕ} {x y : V} {W : ℕ → ℝ}

variable [Fintype V] {ι : Type*} {T : ι → Finset V} {i : ι}
  {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {q : V → Matrix (Config X) (Config X) ℂ} {m b : ℝ}

variable [Fintype ι] {Φ : ℝ → Interaction X T}
  {U Y Z : ℝ → Matrix (Config X) (Config X) ℂ} {t : ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

namespace IsCutCover

private theorem sum_cost {a : ι → ℝ} {f : ι → Op} {I : Finset ι} {c : ℝ}
    (hW : IsRadialWeight W) (ha : ∀ i, 0 ≤ a i) (hM : HasSiteMoment G T a W b)
    (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hf : ∀ i ∈ I, ‖f i‖ ≤ c * (2 * m * termMoment G W R (T i) (a i) / W R)) :
    ‖∑ i ∈ I, f i‖ ≤ c * (2 * b * (m * Fintype.card V / W R)) := by
  refine (norm_sum_le_of_le _ hf).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
  have hsum : ∑ i ∈ I, termMoment G W R (T i) (a i) ≤ Fintype.card V * b :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ ↦
      termMoment_nonneg hW (ha i)).trans (hM.sum_termMoment_le R)
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * m)) (hW.pos R).le).trans_eq (by ring)

/-- Evolution of one retained current, with its own contribution
to the incidence moment. -/
theorem norm_current_term_sub_le
    (h : IsCutCover G Γ D E R) (hW : IsRadialWeight W)
    (hΦ : IsChargeDrive Φ q U) (hY : IsRegionalFlow Φ D Y)
    (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m)
    (hb : 0 ≤ b) (hM : ∀ t ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ t).multiWeight W b)
    (ht : t ∈ Icc (0 : ℝ) 1) (hi : T i ⊆ D) :
    ‖(U t)ᴴ * chargeCurrent (Φ t) (regionCharge q) Γ i * U t -
      (Y t)ᴴ * chargeCurrent (Φ t) (regionCharge q) Γ i * Y t‖ ≤
      (exp (2 * b * t) - 1) * (2 * m * termMoment G W R (T i) ((Φ t).multiWeight i) / W R) := by
  refine (norm_propagator_sub_restrict_le_escape hΦ.hermitian hΦ.continuous hW hb hM
    hΦ.zero hΦ.deriv hY.zero hY.deriv hi (chargeCurrent_mem hΦ.charge Γ i) R ht).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h.escape_mul_norm_current hW hΦ.charge hm hm₀ (hΦ.conserves t ht i) hi)
    (sub_nonneg.mpr (one_le_exp (mul_nonneg (by positivity) ht.1)))

/-- An extensive bound on replacing the evolution of a regional
current by the flow generated within its region. -/
theorem norm_regionalCurrent_sub_le
    (h : IsCutCover G Γ D E R) (hW : IsRadialWeight W)
    (hΦ : IsChargeDrive Φ q U) (hY : IsRegionalFlow Φ D Y)
    (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m)
    (hb : 0 ≤ b) (hM : ∀ t ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ t).multiWeight W b)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(Y t)ᴴ * regionalCurrent (Φ t) q Γ D * Y t -
      (U t)ᴴ * regionalCurrent (Φ t) q Γ D * U t‖ ≤
      (exp (2 * b * t) - 1) * (2 * b * (m * Fintype.card V / W R)) := by
  rw [norm_sub_rev]
  simp only [regionalCurrent, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact sum_cost hW (Φ t).multiWeight_nonneg (hM t ht) hm₀
    (sub_nonneg.mpr (one_le_exp (mul_nonneg (by positivity) ht.1)))
    fun i hi ↦ h.norm_current_term_sub_le hW hΦ hY hm hm₀ hb hM ht (Finset.mem_filter.mp hi).2

/-- Error in decomposing the evolved total current, before integration. -/
theorem norm_total_current_sub_le
    (h : IsCutCover G Γ D E R) (hW : IsRadialWeight W)
    (hΦ : IsChargeDrive Φ q U) (hY : IsRegionalFlow Φ D Y) (hZ : IsRegionalFlow Φ E Z)
    (hm : ∀ v, ‖q v‖ ≤ m) (hm₀ : 0 ≤ m)
    (hb : 0 ≤ b) (hM : ∀ t ∈ Icc (0 : ℝ) 1, HasSiteMoment G T (Φ t).multiWeight W b)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * (∑ i, chargeCurrent (Φ t) (regionCharge q) Γ i) * U t -
      (Y t)ᴴ * regionalCurrent (Φ t) q Γ D * Y t -
      (Z t)ᴴ * regionalCurrent (Φ t) q Γ E * Z t‖ ≤
      exp (2 * b * t) * (2 * b * (m * Fintype.card V / W R)) := by
  simp only [regionalCurrent, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine sum_cost hW (Φ t).multiWeight_nonneg (hM t ht) hm₀ (exp_pos _).le fun i _ ↦ ?_
  have hn : 0 ≤ 2 * m * termMoment G W R (T i) ((Φ t).multiWeight i) / W R :=
    div_nonneg (mul_nonneg (by positivity)
      (termMoment_nonneg hW ((Φ t).multiWeight_nonneg _))) (hW.pos _).le
  have hl := mul_le_mul_of_nonneg_right
    (sub_le_self (exp (2 * b * t)) zero_le_one) hn
  by_cases hd : T i ⊆ D
  · rw [ite_eq_left hd]
    by_cases he : T i ⊆ E
    · have he' : T i = ∅ := by
        rw [← Finset.subset_empty, ← Finset.disjoint_iff_inter_eq_empty.mp h.disjoint]
        exact Finset.subset_inter hd he
      have hz := chargeCurrent_eq_zero (Γ := Γ) hΦ.charge (hΦ.conserves t ht i)
        (Or.inl (by rw [he']; exact Finset.empty_subset _))
      rw [ite_eq_left he, hz]
      simpa only [mul_zero, zero_mul, sub_zero, norm_zero] using mul_nonneg (exp_pos _).le hn
    rw [ite_eq_right he, mul_zero, zero_mul, sub_zero]
    exact (h.norm_current_term_sub_le hW hΦ hY hm hm₀ hb hM ht hd).trans hl
  rw [ite_eq_right hd, mul_zero, zero_mul, sub_zero]
  by_cases he : T i ⊆ E
  · rw [ite_eq_left he]
    exact (h.symm.norm_current_term_sub_le hW hΦ hZ hm hm₀ hb hM ht he).trans hl
  rw [ite_eq_right he, mul_zero, zero_mul, sub_zero,
    MatrixEvolution.norm_conjTranspose_mul_mul_eq
    (hΦ.unitary ht) (hΦ.unitary ht)]
  exact (h.norm_current_missed hW hΦ.charge hm hm₀ (hΦ.conserves t ht i) hd he).trans
    (le_mul_of_one_le_left hn (one_le_exp (mul_nonneg (by positivity) ht.1)))

end IsCutCover

end ManyBody
