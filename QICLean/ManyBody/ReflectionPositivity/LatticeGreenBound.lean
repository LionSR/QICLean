/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.MeanCosine
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A bound for the lattice Green function uniform in the volume

In dimension `d ≥ 3` the average over the nonzero wave vectors of `1/(1 - u(k))`, with
`u(k) = d⁻¹ ∑ⱼ cos kⱼ`, is bounded uniformly in the side length of the torus. The same holds for
`(1 - u(k))^{-p}` if `2p < d`. The proof bounds
`1 - u(k)` below by a constant multiple of `ℓ^{-2} ∏ⱼ max(1, |nⱼ|)^{2/d}` for `kⱼ = 2π nⱼ/ℓ`, with
the inequality of the arithmetic and geometric means, so that the sum factorizes.

## Main results

* `ManyBody.exists_sum_one_sub_meanCos_rpow_le`, `ManyBody.exists_sum_one_div_one_sub_meanCos_le`
-/

@[expose] public section

namespace ManyBody

/-- `∑_{n=1}^{N} n^{-s} ≤ N^{1-s}/(1-s)` for `0 ≤ s < 1`. -/
private theorem sum_rpow_neg_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-s) ≤ (N : ℝ) ^ (1 - s) / (1 - s) := by
  have hs : 0 < 1 - s := by linarith
  induction N with
  | zero => simp [Real.zero_rpow hs.ne']
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hb := rpow_one_add_le_one_add_mul_self (s := -(1 / ((N : ℝ) + 1)))
      (by rw [neg_le_neg_iff, div_le_one hN]; linarith [N.cast_nonneg (α := ℝ)])
      hs.le (by linarith : 1 - s ≤ 1)
    have hfrac : 1 + -(1 / ((N : ℝ) + 1)) = N / (N + 1) := by field_simp; ring
    rw [hfrac, Real.div_rpow N.cast_nonneg hN.le, div_le_iff₀ (by positivity)] at hb
    have hsplit : ((N : ℝ) + 1) ^ (-s) = ((N : ℝ) + 1) ^ (1 - s) / (N + 1) := by
      rw [← Real.rpow_sub_one hN.ne']; congr 1; ring
    have hgoal : (N : ℝ) ^ (1 - s) + (1 - s) * ((N : ℝ) + 1) ^ (-s) ≤
        ((N : ℝ) + 1) ^ (1 - s) := by
      rw [hsplit]
      calc _ ≤ (1 + (1 - s) * -(1 / ((N : ℝ) + 1))) * ((N : ℝ) + 1) ^ (1 - s) +
            (1 - s) * (((N : ℝ) + 1) ^ (1 - s) / (N + 1)) := by gcongr
        _ = _ := by ring
    push_cast
    rw [le_div_iff₀ hs] at ih ⊢
    linarith

variable {ℓ : ℕ} [NeZero ℓ]

/-- The distance of a residue to `0`. -/
private def cycDist (a : ZMod ℓ) : ℕ := min a.val (ℓ - a.val)

omit [NeZero ℓ] in
private theorem cycDist_nonneg (a : ZMod ℓ) : (0 : ℝ) ≤ cycDist a := Nat.cast_nonneg _

private theorem one_le_cycDist {a : ZMod ℓ} (h : a ≠ 0) : 1 ≤ cycDist a := by
  have h1 : 0 < a.val := Nat.pos_of_ne_zero fun h' ↦ h ((ZMod.val_eq_zero a).mp h')
  have h2 := ZMod.val_lt a
  exact le_min h1 (by omega)

private theorem one_sub_cos_ge (a : ZMod ℓ) :
    8 * (cycDist a : ℝ) ^ 2 / (ℓ : ℝ) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * a.val / ℓ) := by
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hlt := ZMod.val_lt a
  set x : ℝ := cycDist a / ℓ with hx
  have hx0 : 0 ≤ x := div_nonneg (cycDist_nonneg a) hℓ.le
  have hx2 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hℓ]
    have : 2 * cycDist a ≤ ℓ := by unfold cycDist; omega
    have : (2 : ℝ) * cycDist a ≤ ℓ := by exact_mod_cast this
    linarith
  have hcos : Real.cos (2 * Real.pi * a.val / ℓ) = Real.cos (2 * (Real.pi * x)) := by
    rcases le_total a.val (ℓ - a.val) with h | h
    · rw [hx, cycDist, min_eq_left h]; congr 1; ring
    · rw [hx, cycDist, min_eq_right h, Nat.cast_sub hlt.le, ← Real.cos_two_pi_sub]
      congr 1; field_simp
  have hsin : 2 * x ≤ Real.sin (Real.pi * x) := by
    have h := Real.mul_le_sin (x := Real.pi * x) (by positivity)
      (by nlinarith [Real.pi_pos])
    calc 2 * x = 2 / Real.pi * (Real.pi * x) := by field_simp
      _ ≤ _ := h
  have hsq : (2 * x) ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by gcongr
  rw [hcos, Real.cos_two_mul, mul_div_assoc, ← div_pow, ← hx]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]

/-- The sum of the weights of one component. -/
private theorem sum_weight_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    ∑ a : ZMod ℓ, (max 1 (cycDist a : ℝ)) ^ (-s) ≤ 3 / (1 - s) * (ℓ : ℝ) ^ (1 - s) := by
  have hs : 0 < 1 - s := by linarith
  have hℓ : (1 : ℝ) ≤ ℓ := by exact_mod_cast NeZero.pos ℓ
  let w : ℕ → ℝ := fun n ↦ (max 1 (n : ℝ)) ^ (-s)
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by positivity
  have hle : ∀ a : ZMod ℓ, (max 1 (cycDist a : ℝ)) ^ (-s) ≤ w a.val + w (ℓ - a.val) := by
    intro a
    rcases min_choice a.val (ℓ - a.val) with h | h
    · rw [cycDist, h]; exact le_add_of_nonneg_right (hw0 _)
    · rw [cycDist, h]; exact le_add_of_nonneg_left (hw0 _)
  have hval : ∀ f : ℕ → ℝ, ∑ a : ZMod ℓ, f a.val = ∑ n ∈ Finset.range ℓ, f n := by
    intro f
    refine Finset.sum_nbij' (fun a ↦ a.val) (fun n ↦ (n : ZMod ℓ))
      (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a)) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ ↦ ZMod.natCast_zmod_val a)
      (fun n hn ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)) (fun _ _ ↦ rfl)
  have hS := sum_rpow_neg_le h0 h1 ℓ
  have hw1 : ∀ n : ℕ, w (n + 1) = ((n : ℝ) + 1) ^ (-s) := fun n ↦ by
    simp only [w]
    push_cast
    rw [max_eq_right (by linarith [n.cast_nonneg (α := ℝ)])]
  have hA : ∑ n ∈ Finset.range ℓ, w (ℓ - n) ≤ (ℓ : ℝ) ^ (1 - s) / (1 - s) := by
    refine le_trans (le_of_eq ?_) hS
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have := Finset.mem_range.mp hn
    rw [← hw1, show ℓ - (ℓ - 1 - n) = n + 1 by omega]
  have hB : ∑ n ∈ Finset.range ℓ, w n ≤ 1 + (ℓ : ℝ) ^ (1 - s) / (1 - s) := by
    have hsub : ∑ n ∈ Finset.range ℓ, w n ≤ ∑ n ∈ Finset.range (ℓ + 1), w n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hw0 _
    refine hsub.trans ?_
    rw [Finset.sum_range_succ', add_comm]
    have : w 0 = 1 := by simp [w]
    rw [this]
    simpa only [hw1, add_le_add_iff_left] using hS
  have hone : 1 ≤ (ℓ : ℝ) ^ (1 - s) / (1 - s) := by
    rw [le_div_iff₀ hs]
    linarith [Real.one_le_rpow hℓ hs.le]
  calc _ ≤ ∑ a : ZMod ℓ, (w a.val + w (ℓ - a.val)) := Finset.sum_le_sum fun a _ ↦ hle a
    _ = ∑ n ∈ Finset.range ℓ, w n + ∑ n ∈ Finset.range ℓ, w (ℓ - n) := by
      rw [Finset.sum_add_distrib, hval w, hval fun n ↦ w (ℓ - n)]
    _ ≤ 3 * ((ℓ : ℝ) ^ (1 - s) / (1 - s)) := by linarith
    _ = _ := by ring

/-- The lower bound for `1 - u(k)` by a product over the components. -/
private theorem one_sub_meanCos_ge {d : ℕ} [NeZero d] {k : Torus d ℓ} (hk : k ≠ 0) :
    8 / (((d : ℝ) + 1) * (ℓ : ℝ) ^ 2) * ∏ j, (max 1 (cycDist (k j) : ℝ)) ^ (2 / (d : ℝ)) ≤
      1 - meanCos k := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  set D : ℝ := ∑ j, (cycDist (k j) : ℝ) ^ 2 with hD
  have hD1 : 1 ≤ D := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
    have h1 : (1 : ℝ) ≤ cycDist (k j) := by exact_mod_cast one_le_cycDist hj
    have h2 : (cycDist (k j) : ℝ) ^ 2 ≤ D :=
      Finset.single_le_sum (f := fun j ↦ (cycDist (k j) : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)
    nlinarith
  have hlow : 8 / (d * (ℓ : ℝ) ^ 2) * D ≤ 1 - meanCos k := by
    have hs : ∑ j, 8 * (cycDist (k j) : ℝ) ^ 2 / (ℓ : ℝ) ^ 2 ≤
        ∑ j, (1 - torusCos k (Pi.single j 1)) := Finset.sum_le_sum fun j _ ↦ by
      rw [torusCos_single]; exact one_sub_cos_ge (k j)
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
    calc 8 / (d * (ℓ : ℝ) ^ 2) * D = 1 / d * (8 * D / (ℓ : ℝ) ^ 2) := by field_simp
      _ ≤ 1 / d * (d - ∑ j, torusCos k (Pi.single j 1)) := by gcongr
      _ = 1 - meanCos k := by rw [meanCos]; field_simp
  have hmax : ∑ j, (max 1 (cycDist (k j) : ℝ)) ^ 2 ≤ (d + 1) * D := by
    have h1 : ∀ j, (max 1 (cycDist (k j) : ℝ)) ^ 2 ≤ 1 + (cycDist (k j) : ℝ) ^ 2 := fun j ↦ by
      rcases max_choice 1 (cycDist (k j) : ℝ) with h | h <;> rw [h] <;>
        nlinarith [sq_nonneg (cycDist (k j) : ℝ)]
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h1 j
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h2
    nlinarith
  have hamgm : ∏ j, (max 1 (cycDist (k j) : ℝ)) ^ (2 / (d : ℝ)) ≤
      ∑ j, 1 / (d : ℝ) * (max 1 (cycDist (k j) : ℝ)) ^ 2 := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin d ↦ 1 / (d : ℝ))
      (fun j ↦ (max 1 (cycDist (k j) : ℝ)) ^ 2) (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
      (fun _ _ ↦ by positivity)
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)) h
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast; ring
  rw [← Finset.mul_sum] at hamgm
  refine le_trans ?_ hlow
  calc _ ≤ 8 / (((d : ℝ) + 1) * (ℓ : ℝ) ^ 2) * (1 / d * ((d + 1) * D)) := by
        gcongr; exact hamgm.trans (by gcongr)
    _ = _ := by field_simp

/-- **Uniform bounds for powers of the lattice Green function.** For `0 ≤ 2p < d` there is a
constant `C` such that `ℓ^{-d} ∑_{k≠0} (1 - u(k))^{-p} ≤ C` for all side lengths `ℓ`. -/
theorem exists_sum_one_sub_meanCos_rpow_le {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (hd : 2 * p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℕ) [NeZero ℓ],
      ∑ k : Torus d ℓ with k ≠ 0, (1 - meanCos k) ^ (-p) ≤ C * (ℓ : ℝ) ^ d := by
  have hd0 : (0 : ℝ) < d := by linarith
  have : NeZero d := ⟨fun h ↦ by simp [h] at hd0⟩
  set s : ℝ := 2 * p / d with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by rw [hs, div_lt_one hd0]; exact hd
  have hs1' : 0 < 1 - s := by linarith
  refine ⟨(((d : ℝ) + 1) / 8) ^ p * (3 / (1 - s)) ^ d, by positivity, fun ℓ _ ↦ ?_⟩
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hterm : ∀ k : Torus d ℓ, k ≠ 0 → (1 - meanCos k) ^ (-p) ≤
      (((d : ℝ) + 1) / 8) ^ p * (ℓ : ℝ) ^ (2 * p) *
        ∏ j, (max 1 (cycDist (k j) : ℝ)) ^ (-s) := by
    intro k hk
    have hP : 0 < ∏ j, (max 1 (cycDist (k j) : ℝ)) ^ (2 / (d : ℝ)) :=
      Finset.prod_pos fun j _ ↦ by positivity
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (one_sub_meanCos_ge hk)
      (neg_nonpos.mpr hp)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) hP.le,
      ← Real.finsetProd_rpow _ _ fun j _ ↦ by positivity]
    congr 1
    · rw [show 8 / (((d : ℝ) + 1) * (ℓ : ℝ) ^ 2) = (((d : ℝ) + 1) / 8 * (ℓ : ℝ) ^ 2)⁻¹ by
        field_simp, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hℓ.le, Real.rpow_two]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      rw [hs]; ring
  have hprod : ∑ k : Torus d ℓ, ∏ j, (max 1 (cycDist (k j) : ℝ)) ^ (-s) =
      (∑ a : ZMod ℓ, (max 1 (cycDist a : ℝ)) ^ (-s)) ^ d := by
    exact (Fintype.sum_pow (fun a : ZMod ℓ ↦ (max 1 (cycDist a : ℝ)) ^ (-s)) d).symm
  have hpow : ((ℓ : ℝ) ^ (1 - s)) ^ d * (ℓ : ℝ) ^ (2 * p) = (ℓ : ℝ) ^ d := by
    rw [← Real.rpow_natCast ((ℓ : ℝ) ^ (1 - s)), ← Real.rpow_mul hℓ.le,
      ← Real.rpow_add hℓ, ← Real.rpow_natCast _ d]
    congr 1
    rw [hs]; field_simp; ring
  calc ∑ k : Torus d ℓ with k ≠ 0, (1 - meanCos k) ^ (-p)
      ≤ ∑ k : Torus d ℓ with k ≠ 0, (((d : ℝ) + 1) / 8) ^ p * (ℓ : ℝ) ^ (2 * p) *
          ∏ j, (max 1 (cycDist (k j) : ℝ)) ^ (-s) :=
        Finset.sum_le_sum fun k hk ↦ hterm k (Finset.mem_filter.mp hk).2
    _ ≤ ∑ k : Torus d ℓ, (((d : ℝ) + 1) / 8) ^ p * (ℓ : ℝ) ^ (2 * p) *
          ∏ j, (max 1 (cycDist (k j) : ℝ)) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
          mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ by positivity)
    _ = (((d : ℝ) + 1) / 8) ^ p * (ℓ : ℝ) ^ (2 * p) *
          (∑ a : ZMod ℓ, (max 1 (cycDist a : ℝ)) ^ (-s)) ^ d := by rw [← Finset.mul_sum, hprod]
    _ ≤ (((d : ℝ) + 1) / 8) ^ p * (ℓ : ℝ) ^ (2 * p) *
          (3 / (1 - s) * (ℓ : ℝ) ^ (1 - s)) ^ d := by
        gcongr
        exact sum_weight_le hs0 hs1
    _ = (((d : ℝ) + 1) / 8) ^ p * (3 / (1 - s)) ^ d *
          (((ℓ : ℝ) ^ (1 - s)) ^ d * (ℓ : ℝ) ^ (2 * p)) := by
        rw [mul_pow]; ring
    _ = _ := by rw [hpow]

/-- **Uniform bound for the lattice Green function.** For `d ≥ 3` there is a constant `C` such that
`ℓ^{-d} ∑_{k≠0} 1/(1 - u(k)) ≤ C` for all side lengths `ℓ`. -/
theorem exists_sum_one_div_one_sub_meanCos_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℕ) [NeZero ℓ],
      ∑ k : Torus d ℓ with k ≠ 0, 1 / (1 - meanCos k) ≤ C * (ℓ : ℝ) ^ d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  simpa only [Real.rpow_neg_one, one_div] using
    exists_sum_one_sub_meanCos_rpow_le (p := 1) zero_le_one (by linarith)

end ManyBody
