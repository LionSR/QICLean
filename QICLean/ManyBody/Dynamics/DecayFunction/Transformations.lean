/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.GraphBall
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import QICLean.ManyBody.Sites.Lattice.Chain
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# New decay functions from old ones

A decay function stays a decay function after multiplication by a factor `w` with
`w(d) w(e) ≤ w(d + e)`, after a change by bounded factors, after a change of its values on a ball,
and after a translation. The constants are explicit. The powers `(1 + ε d)^{-p}` with `p ≥ 1` have
the convolution constant `2^p N`, where `N` is their own sum. A pure exponential satisfies no
convolution condition with a constant independent of the graph.

## Main results

* `ManyBody.IsDecayFunction.mul_weight`: weighted decay functions.
* `ManyBody.IsDecayFunction.of_comparable`: change by bounded factors.
* `ManyBody.IsDecayFunction.step`, `ManyBody.IsDecayFunction.translate`: constant values on a ball,
  and translation.
* `ManyBody.isDecayFunction_rpow`: the powers `(1 + ε d)^{-p}`.
* `ManyBody.IsDecayFunction.card_graphBall_mul_le`: the growth of balls.
* `ManyBody.natCast_add_one_le_of_exp_convolution`: the exponential function on a path.

## References

* Nachtergaele, Sims and Young, arXiv:1810.02428, Section 3.1.1 and Appendix, Sections
  `app:sec_def_F`, `app:sec_weight_F` and `subsec:regsets`.
-/

public section

namespace ManyBody

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {F : ℕ∞ → ℝ} {N C : ℝ}

namespace IsDecayFunction

/-- **Weighted decay functions.** Let `w = e^{-g}` with values in `[0, 1]` be nonincreasing with
`w(d) w(e) ≤ w(d + e)`, that is, `g` is nonnegative, nondecreasing and subadditive. Then `w F` is a
decay function with the constants of `F`. Nachtergaele, Sims and Young, arXiv:1810.02428,
eq. `weightedF`. -/
theorem mul_weight (hF : IsDecayFunction G F N C) {w : ℕ∞ → ℝ} (hw0 : ∀ d, 0 ≤ w d)
    (hw1 : ∀ d, w d ≤ 1) (hw : Antitone w) (hwm : ∀ d e, w d * w e ≤ w (d + e)) :
    IsDecayFunction G (fun d ↦ w d * F d) N C where
  nonneg d := mul_nonneg (hw0 d) (hF.nonneg d)
  antitone _ _ h := mul_le_mul (hw h) (hF.antitone h) (hF.nonneg _) (hw0 _)
  sum_le x := (Finset.sum_le_sum fun _ _ ↦ mul_le_of_le_one_left (hF.nonneg _) (hw1 _)).trans
    (hF.sum_le x)
  sum_mul_le x y := calc
    _ ≤ ∑ z, w (G.edist x y) * (F (G.edist x z) * F (G.edist z y)) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_right ((hwm _ _).trans (hw G.edist_triangle))
        (mul_nonneg (hF.nonneg _) (hF.nonneg _))
    _ ≤ w (G.edist x y) * (C * F (G.edist x y)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hF.sum_mul_le x y) (hw0 _)
    _ = _ := by ring

/-- Multiplication by a constant `c ≥ 0` multiplies both constants by `c`; in particular `C⁻¹ F` has
the convolution constant one. Nachtergaele, Sims and Young, arXiv:1810.02428, the remark after
Theorem `thm:lrb`. -/
theorem const_mul (hF : IsDecayFunction G F N C) {c : ℝ} (hc : 0 ≤ c) :
    IsDecayFunction G (fun d ↦ c * F d) (c * N) (c * C) where
  nonneg d := mul_nonneg hc (hF.nonneg d)
  antitone _ _ h := mul_le_mul_of_nonneg_left (hF.antitone h) hc
  sum_le x := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hF.sum_le x) hc
  sum_mul_le x y := by
    simp only [mul_mul_mul_comm c, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hF.sum_mul_le x y) (mul_nonneg hc hc)).trans_eq (by ring)

/-- **Change by bounded factors.** If `F̃ ≤ K F` and `F ≤ L F̃`, then `F̃` is a decay function with
the constants `K N` and `K² L C`. -/
theorem of_comparable (hF : IsDecayFunction G F N C) (hC : 0 ≤ C) {F' : ℕ∞ → ℝ} {K L : ℝ}
    (hK : 0 ≤ K) (h0 : ∀ d, 0 ≤ F' d) (h : Antitone F') (hle : ∀ d, F' d ≤ K * F d)
    (hge : ∀ d, F d ≤ L * F' d) : IsDecayFunction G F' (K * N) (K ^ 2 * L * C) where
  nonneg := h0
  antitone := h
  sum_le x := (Finset.sum_le_sum fun _ _ ↦ hle _).trans <| by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hF.sum_le x) hK
  sum_mul_le x y := calc
    _ ≤ ∑ z, K ^ 2 * (F (G.edist x z) * F (G.edist z y)) := Finset.sum_le_sum fun z _ ↦
      (mul_le_mul (hle _) (hle _) (h0 _) (mul_nonneg hK (hF.nonneg _))).trans_eq (by ring)
    _ ≤ K ^ 2 * (C * F (G.edist x y)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hF.sum_mul_le x y) (sq_nonneg K)
    _ ≤ K ^ 2 * (C * (L * F' (G.edist x y))) := by gcongr; exact hge _
    _ = _ := by ring

/-- **Constant values on a ball.** Replacing the values of `F` up to the distance `a` by a constant
`c ≥ F(a)` gives a decay function with the convolution constant `max (c, F(0)) c C / F(a)²`, and the
sum grows at most by `c` times the size of a ball of radius `a`. Nachtergaele, Sims and Young,
arXiv:1810.02428, Proposition `prop:mod_F_1`. -/
theorem step (hF : IsDecayFunction G F N C) (hC : 0 ≤ C) {a : ℕ} {c v : ℝ} (ha : 0 < F a)
    (hc : F a ≤ c) (hv : ∀ x, ((graphBall G x a).card : ℝ) ≤ v) :
    IsDecayFunction G (fun d ↦ if d ≤ a then c else F d) (c * v + N)
      (max c (F 0) * (c * C) / F a ^ 2) := by
  have hc0 : 0 < c := ha.trans_le hc
  have h := hF.of_comparable (F' := fun d ↦ if d ≤ a then c else F d) (K := c / F a)
    (L := max c (F 0) / c) hC (by positivity)
    (fun d ↦ by split_ifs; exacts [hc0.le, hF.nonneg d])
    (fun d e hde ↦ by
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (hde.trans h1) h2
      · exact (hF.antitone (not_le.mp h1).le).trans hc
      · exact hF.antitone hde)
    (fun d ↦ by
      split_ifs with h
      · rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        exact mul_le_mul_of_nonneg_left (hF.antitone h) hc0.le
      · exact le_mul_of_one_le_left (hF.nonneg d) ((one_le_div ha).mpr hc))
    (fun d ↦ by
      split_ifs with h
      · rw [div_mul_cancel₀ _ hc0.ne']
        exact (hF.antitone zero_le).trans (le_max_right _ _)
      · exact le_mul_of_one_le_left (hF.nonneg d) ((one_le_div hc0).mpr (le_max_left _ _)))
  classical
  refine ⟨h.nonneg, h.antitone, fun x ↦ ?_, fun x y ↦ (h.sum_mul_le x y).trans_eq ?_⟩
  · calc _ ≤ ∑ y, ((if y ∈ graphBall G x a then c else 0) + F (G.edist x y)) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          simp only [mem_graphBall]
          split_ifs
          exacts [le_add_of_nonneg_right (hF.nonneg _), (zero_add _).ge]
      _ = c * (graphBall G x a).card + ∑ y, F (G.edist x y) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            nsmul_eq_mul, mul_comm]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hv x) hc0.le) (hF.sum_le x)
  · field_simp

/-- **Translation.** If `F(d) F(a) ≤ F(d + a)`, as for a weighted power, then the function with the
value `F(0)` up to the distance `a` and `F(d - a)` beyond it is a decay function with the constants
`N / F(a)` and `C / F(a)²`. Nachtergaele, Sims and Young, arXiv:1810.02428, Proposition
`prop:mod_F_2` (ii). -/
theorem translate (hF : IsDecayFunction G F N C) (hC : 0 ≤ C) {a : ℕ} (ha : 0 < F a)
    (hm : ∀ d, F d * F a ≤ F (d + a)) :
    IsDecayFunction G (fun d ↦ F (d - a)) ((F a)⁻¹ * N) (((F a)⁻¹) ^ 2 * 1 * C) :=
  hF.of_comparable hC (inv_nonneg.mpr ha.le) (fun d ↦ hF.nonneg _)
    (fun _ _ h ↦ hF.antitone (tsub_le_tsub_right h _))
    (fun d ↦ by
      rw [inv_mul_eq_div, le_div_iff₀ ha]
      exact (hm _).trans (hF.antitone le_tsub_add))
    fun d ↦ by rw [one_mul]; exact hF.antitone tsub_le_self

/-- **Growth of balls.** A ball of radius `r` has at most `N / F(r)` sites. Nachtergaele, Sims and
Young, arXiv:1810.02428, eq. `F-regular`. -/
theorem card_graphBall_mul_le (hF : IsDecayFunction G F N C) (x : V) (r : ℕ) :
    ((graphBall G x r).card : ℝ) * F r ≤ N := calc
  _ = ∑ _y ∈ graphBall G x r, F r := by rw [Finset.sum_const, nsmul_eq_mul]
  _ ≤ ∑ y ∈ graphBall G x r, F (G.edist x y) :=
    Finset.sum_le_sum fun _ hy ↦ hF.antitone (mem_graphBall.mp hy)
  _ ≤ ∑ y, F (G.edist x y) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hF.nonneg _
  _ ≤ N := hF.sum_le x

end IsDecayFunction

/-- **The powers.** For `p ≥ 1` and `ε ≥ 0` the function `(1 + ε d)^{-p}`, with the value `0` at the
distance `⊤`, is a decay function with the convolution constant `2^p N`, where `N` bounds its own
sums. Nachtergaele, Sims and Young, arXiv:1810.02428, eq. `poly_F_bd`. With
`IsDecayFunction.mul_weight` it gives the corrected bound of Proposition `prop:mod_F_2` (i): the sum
of the power without the weight occurs. See `docs/paper-gaps/nsy19_decay_functions.tex`. -/
theorem isDecayFunction_rpow {ε p : ℝ} (hε : 0 ≤ ε) (hp : 1 ≤ p)
    (hN : ∀ x, ∑ y, (if G.edist x y = ⊤ then 0 else ((1 + ε * (G.edist x y).toNat) ^ p)⁻¹) ≤ N) :
    IsDecayFunction G (fun d ↦ if d = ⊤ then 0 else ((1 + ε * d.toNat) ^ p)⁻¹) N (2 ^ p * N) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have h0 (d : ℕ∞) : 0 ≤ if d = ⊤ then 0 else ((1 + ε * d.toNat) ^ p)⁻¹ := by
    split_ifs <;> positivity
  refine ⟨h0, fun d e hde ↦ ?_, hN, fun x y ↦ ?_⟩
  · by_cases he : e = ⊤
    · simpa [he] using h0 d
    · have hd := ne_top_of_le_ne_top he hde
      have := ENat.toNat_le_toNat hde he
      simp only [he, hd, ite_false]
      gcongr
  set f : ℕ∞ → ℝ := fun d ↦ if d = ⊤ then 0 else ((1 + ε * d.toNat) ^ p)⁻¹
  -- midpoint convexity of the power
  have key (z : V) : f (G.edist x z) * f (G.edist z y) ≤
      2 ^ (p - 1) * (f (G.edist x z) + f (G.edist z y)) * f (G.edist x y) := by
    have hnn : 0 ≤ 2 ^ (p - 1) * (f (G.edist x z) + f (G.edist z y)) * f (G.edist x y) :=
      mul_nonneg (mul_nonneg (by positivity) (add_nonneg (h0 _) (h0 _))) (h0 _)
    by_cases h1 : G.edist x z = ⊤
    · simpa [f, h1] using hnn
    by_cases h2 : G.edist z y = ⊤
    · simpa [f, h2] using hnn
    have h12 : G.edist x z + G.edist z y ≠ ⊤ := by simp [h1, h2]
    have h3 : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top h12 G.edist_triangle
    have htri : ((G.edist x y).toNat : ℝ) ≤ (G.edist x z).toNat + (G.edist z y).toNat := by
      have := ENat.toNat_le_toNat (G.edist_triangle (u := x) (v := z) (w := y)) h12
      rw [ENat.toNat_add h1 h2] at this
      exact_mod_cast this
    simp only [f, h1, h2, h3, ite_false]
    set a := 1 + ε * ((G.edist x z).toNat : ℝ)
    set b := 1 + ε * ((G.edist z y).toNat : ℝ)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hle : (1 + ε * ((G.edist x y).toNat : ℝ)) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
      refine (Real.rpow_le_rpow (z := p) (y := a + b) (by positivity) ?_ hp0).trans
        (by exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha.le⟩ ⟨b, hb.le⟩ hp)
      have := mul_le_mul_of_nonneg_left htri hε
      simp only [a, b]
      linarith
    have hc : 0 < (1 + ε * ((G.edist x y).toNat : ℝ)) ^ p := by positivity
    refine ((le_div_iff₀ hc).mpr ?_).trans_eq (div_eq_mul_inv _ _)
    calc _ ≤ (a ^ p)⁻¹ * (b ^ p)⁻¹ * (2 ^ (p - 1) * (a ^ p + b ^ p)) := by gcongr
      _ = _ := by field_simp; ring
  calc _ ≤ ∑ z, 2 ^ (p - 1) * (f (G.edist x z) + f (G.edist z y)) * f (G.edist x y) :=
        Finset.sum_le_sum fun z _ ↦ key z
    _ = 2 ^ (p - 1) * (∑ z, f (G.edist x z) + ∑ z, f (G.edist y z)) * f (G.edist x y) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
        simp only [G.edist_comm (u := y)]
    _ ≤ 2 ^ (p - 1) * (N + N) * f (G.edist x y) := by
        have := add_le_add (hN x) (hN y)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (h0 _)
    _ = 2 ^ p * N * f (G.edist x y) := by
        rw [← two_mul, ← mul_assoc, ← Real.rpow_add_one two_ne_zero, sub_add_cancel]

/-- **The exponential function satisfies no uniform convolution condition.** On a path with `n + 1`
sites a convolution constant of `e^{-a d}` is at least `n + 1`: every site of the path lies on the
shortest walk between the ends. Nachtergaele, Sims and Young, arXiv:1810.02428, Section
`app:sec_weight_F`. -/
theorem natCast_add_one_le_of_exp_convolution {n : ℕ} {a C : ℝ}
    (h : ∀ x y, ∑ z, Real.exp (-(a * ((SimpleGraph.pathGraph (n + 1)).edist x z).toNat)) *
      Real.exp (-(a * ((SimpleGraph.pathGraph (n + 1)).edist z y).toNat)) ≤
        C * Real.exp (-(a * ((SimpleGraph.pathGraph (n + 1)).edist x y).toNat))) :
    (n : ℝ) + 1 ≤ C := by
  have h1 := h 0 (Fin.last n)
  simp only [SimpleGraph.pathGraph_edist, ENat.toNat_natCast, ← Real.exp_add] at h1
  rw [Finset.sum_congr rfl fun z _ ↦ show _ = Real.exp (-(a * n)) by
    have hz : (Nat.dist 0 z.val : ℝ) + Nat.dist z.val n = n := by
      have := z.is_le
      simp only [Nat.dist]
      exact_mod_cast (by omega : 0 - z.val + (z.val - 0) + (z.val - n + (n - z.val)) = n)
    rw [← neg_add, ← mul_add]
    exact congrArg (fun r : ℝ ↦ Real.exp (-(a * r))) hz] at h1
  simpa [Nat.dist, Real.exp_pos] using h1

end ManyBody
