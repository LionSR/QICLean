/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.Analysis.Real.StretchedExponential
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# The stretched-exponential decay functions

On a finite graph whose spheres of radius `d` have at most `Kg (d + 1) ^ kg` sites, the function
`F(d) = e^{-c d^α} (d + 1)^{-(kg + 2)}` is a decay function, with constants that depend on `Kg` and
`kg` only: not on the graph, the rate `c ≥ 0` or the exponent `0 < α ≤ 1`.

## Main results

* `ManyBody.sum_stretchedDecayFunction_le`: uniform summability.
* `ManyBody.stretchedDecayFunction_mul_le`: the pointwise form of the convolution condition.
* `ManyBody.exists_isDecayFunction_stretchedDecayFunction`: the decay function.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, eqs. `eq:uniint` and `eq:convc`
  and the remarks after eq. `eq:Fgrowth`; Nachtergaele, Sims and Young, arXiv:1810.02428,
  Section 3.
-/

@[expose] public section

namespace ManyBody

/-! ### The function of the distance -/

section Function

variable {c α : ℝ} {k : ℕ}

@[simp] theorem stretchedDecayFunction_top (c α : ℝ) (k : ℕ) :
    stretchedDecayFunction c α k ⊤ = 0 := by
  simp [stretchedDecayFunction]

@[simp] theorem stretchedDecayFunction_natCast (c α : ℝ) (k d : ℕ) :
    stretchedDecayFunction c α k d = Real.exp (-(c * (d : ℝ) ^ α)) / ((d : ℝ) + 1) ^ k := by
  simp [stretchedDecayFunction]

theorem stretchedDecayFunction_nonneg (c α : ℝ) (k : ℕ) (d : ℕ∞) :
    0 ≤ stretchedDecayFunction c α k d := by
  unfold stretchedDecayFunction
  split_ifs <;> positivity

/-- The exponential factor is at most one. -/
theorem stretchedDecayFunction_le_inv_pow (hc : 0 ≤ c) (d : ℕ) :
    stretchedDecayFunction c α k d ≤ 1 / ((d : ℝ) + 1) ^ k := by
  rw [stretchedDecayFunction_natCast]
  gcongr
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

/-- The stretched-exponential decay function is nonincreasing. -/
theorem antitone_stretchedDecayFunction (hc : 0 ≤ c) (hα : 0 ≤ α) (k : ℕ) :
    Antitone (stretchedDecayFunction c α k) := by
  intro d e hde
  induction e using ENat.recTopCoe with
  | top => simpa using stretchedDecayFunction_nonneg c α k d
  | coe e =>
    lift d to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top e) hde
    have hde' : (d : ℝ) ≤ e := by exact_mod_cast hde
    rw [stretchedDecayFunction_natCast, stretchedDecayFunction_natCast]
    gcongr

/-- **Beyond the distance `l`** the function is at most `e^{-c l^α}` times the function with rate
zero. -/
theorem stretchedDecayFunction_le_exp_mul (hc : 0 ≤ c) (hα : 0 ≤ α) (k : ℕ) {l : ℕ} {d : ℕ∞}
    (hl : (l : ℕ∞) ≤ d) :
    stretchedDecayFunction c α k d ≤
      Real.exp (-(c * (l : ℝ) ^ α)) * stretchedDecayFunction 0 α k d := by
  induction d using ENat.recTopCoe with
  | top => simp
  | coe d =>
    have hl' : (l : ℝ) ≤ d := by exact_mod_cast hl
    rw [stretchedDecayFunction_natCast, stretchedDecayFunction_natCast, zero_mul, neg_zero,
      Real.exp_zero, mul_one_div]
    gcongr

/-- **Beyond the distance `l`** a further power `m` of the distance gives a factor
`(l + 1)^{-m}`. -/
theorem stretchedDecayFunction_zero_add_le (α : ℝ) (k m : ℕ) {l : ℕ} {d : ℕ∞} (hl : (l : ℕ∞) ≤ d) :
    stretchedDecayFunction 0 α (k + m) d ≤
      1 / ((l : ℝ) + 1) ^ m * stretchedDecayFunction 0 α k d := by
  induction d using ENat.recTopCoe with
  | top => simp
  | coe d =>
    have hl' : (l : ℝ) ≤ d := by exact_mod_cast hl
    rw [stretchedDecayFunction_natCast, stretchedDecayFunction_natCast, zero_mul, neg_zero,
      Real.exp_zero, pow_add, one_div_mul_one_div, mul_comm (((l : ℝ) + 1) ^ m)]
    gcongr

/-- `1/((1 + d)(1 + e))^k ≤ 2^k/(1 + f)^k (1/(1 + d)^k + 1/(1 + e)^k)` for `f ≤ d + e`. -/
private theorem inv_pow_mul_inv_pow_le {a b x : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 1 ≤ x)
    (h : x + 1 ≤ a + b) (k : ℕ) :
    1 / a ^ k * (1 / b ^ k) ≤ 2 ^ k * (1 / a ^ k + 1 / b ^ k) * (1 / x ^ k) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  have key {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hxu : x ≤ 2 * u) :
      1 / u ^ k * (1 / v ^ k) ≤ 2 ^ k * (1 / v ^ k) * (1 / x ^ k) := by
    have h1 : 1 / u ^ k ≤ 2 ^ k * (1 / x ^ k) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
      gcongr
    calc _ ≤ 2 ^ k * (1 / x ^ k) * (1 / v ^ k) := by gcongr
      _ = _ := by ring
  rcases le_total a b with hab | hab
  · calc 1 / a ^ k * (1 / b ^ k) = 1 / b ^ k * (1 / a ^ k) := mul_comm _ _
      _ ≤ 2 ^ k * (1 / a ^ k) * (1 / x ^ k) := key hb0 ha0 (by linarith)
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · calc 1 / a ^ k * (1 / b ^ k) ≤ 2 ^ k * (1 / b ^ k) * (1 / x ^ k) := key ha0 hb0 (by linarith)
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-- **The pointwise convolution estimate.** For `f ≤ d + e`,
`F(d) F(e) ≤ 2^k (F₀(d) + F₀(e)) F(f)`, where `F₀` has rate zero. The exponential factor uses
`(d + e)^α ≤ d^α + e^α`. At distance `⊤` one factor of the left side vanishes. Bachmann,
Michalakis, Nachtergaele and Sims, arXiv:1102.0842, the remarks after eq. `eq:Fgrowth`. -/
theorem stretchedDecayFunction_mul_le (hc : 0 ≤ c) (hα : 0 < α) (hα1 : α ≤ 1) (k : ℕ)
    {d e f : ℕ∞} (h : f ≤ d + e) :
    stretchedDecayFunction c α k d * stretchedDecayFunction c α k e ≤
      2 ^ k * (stretchedDecayFunction 0 α k d + stretchedDecayFunction 0 α k e) *
        stretchedDecayFunction c α k f := by
  have hrhs : 0 ≤ 2 ^ k * (stretchedDecayFunction 0 α k d + stretchedDecayFunction 0 α k e) *
      stretchedDecayFunction c α k f :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg (stretchedDecayFunction_nonneg _ _ _ _)
      (stretchedDecayFunction_nonneg _ _ _ _))) (stretchedDecayFunction_nonneg _ _ _ _)
  induction d using ENat.recTopCoe with
  | top => simpa using hrhs
  | coe d =>
  induction e using ENat.recTopCoe with
  | top => simpa using hrhs
  | coe e =>
  lift f to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top (d + e)) (by simpa using h)
  have h' : (f : ℝ) ≤ d + e := by exact_mod_cast h
  have hpow : (f : ℝ) ^ α ≤ (d : ℝ) ^ α + (e : ℝ) ^ α :=
    (Real.rpow_le_rpow (Nat.cast_nonneg f) h' hα.le).trans
      (Real.rpow_add_le_add_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg e) hα.le hα1)
  have hexp : Real.exp (-(c * (d : ℝ) ^ α)) * Real.exp (-(c * (e : ℝ) ^ α)) ≤
      Real.exp (-(c * (f : ℝ) ^ α)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hpow hc]
  have hinv := inv_pow_mul_inv_pow_le (a := (d : ℝ) + 1) (b := (e : ℝ) + 1) (x := (f : ℝ) + 1)
    (by simp) (by simp) (by simp) (by linarith) k
  simp only [stretchedDecayFunction_natCast, zero_mul, neg_zero, Real.exp_zero]
  calc _ = (Real.exp (-(c * (d : ℝ) ^ α)) * Real.exp (-(c * (e : ℝ) ^ α))) *
        (1 / ((d : ℝ) + 1) ^ k * (1 / ((e : ℝ) + 1) ^ k)) := by ring
    _ ≤ Real.exp (-(c * (f : ℝ) ^ α)) * (2 ^ k * (1 / ((d : ℝ) + 1) ^ k +
        1 / ((e : ℝ) + 1) ^ k) * (1 / ((f : ℝ) + 1) ^ k)) := by gcongr
    _ = _ := by ring

end Function

/-! ### Summation over the sites -/

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **Summation over spheres.** On a graph whose sphere of radius `d` about `x` has at most `s d`
sites, a nonnegative function `f` of the distance with `f(⊤) = 0` and `s d * f d ≤ g d` has
`∑_y f(d(x, y))` at most any bound of the partial sums of `g`. -/
theorem sum_edist_le_of_card_sphere_le {f : ℕ∞ → ℝ} {g s : ℕ → ℝ} {S : ℝ} (x : V)
    (hs : ∀ d : ℕ, ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤ s d)
    (hf : ∀ d, 0 ≤ f d) (hf0 : f ⊤ = 0) (hg : ∀ d : ℕ, s d * f d ≤ g d)
    (hS : ∀ n, ∑ d ∈ Finset.range n, g d ≤ S) : ∑ y, f (G.edist x y) ≤ S := by
  classical
  set n := Finset.univ.sup (fun y ↦ (G.edist x y).toNat) + 1 with hn
  have hsplit : ∑ y, f (G.edist x y) = ∑ y with G.edist x y ≠ ⊤, f (G.edist x y) :=
    (Finset.sum_filter_of_ne (p := fun y ↦ G.edist x y ≠ ⊤) fun y _ hy h ↦
      hy (by rw [h, hf0])).symm
  have hmaps : ∀ y ∈ Finset.univ.filter (fun y ↦ G.edist x y ≠ ⊤),
      (G.edist x y).toNat ∈ Finset.range n := fun y _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun y ↦ (G.edist x y).toNat) (Finset.mem_univ y)))
  rw [hsplit, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum fun d _ ↦ ?_).trans (hS n)
  have hfib : ∀ y ∈ (Finset.univ.filter fun y ↦ G.edist x y ≠ ⊤).filter
      (fun y ↦ (G.edist x y).toNat = d), G.edist x y = d := fun y hy ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [← hy.2, ENat.natCast_toNat hy.1]
  calc _ = ∑ y ∈ (Finset.univ.filter fun y ↦ G.edist x y ≠ ⊤).filter
        (fun y ↦ (G.edist x y).toNat = d), f d :=
      Finset.sum_congr rfl fun y hy ↦ by rw [hfib y hy]
    _ ≤ ∑ y with G.edist x y = d, f d :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hfib y hy⟩) fun _ _ _ ↦ hf d
    _ = ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) * f d := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ s d * f d := mul_le_mul_of_nonneg_right (hs d) (hf d)
    _ ≤ g d := hg d

variable {Kg : ℝ} {kg : ℕ}

/-- **Uniform summability.** `∑_y F(d(x, y)) ≤ 2 |Kg|` for a graph whose spheres have at most
`Kg (d + 1) ^ kg` sites. Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842,
eq. `eq:uniint`. -/
theorem sum_stretchedDecayFunction_le {c α : ℝ} (hc : 0 ≤ c)
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (x : V) :
    ∑ y, stretchedDecayFunction c α (kg + 2) (G.edist x y) ≤ 2 * |Kg| := by
  refine sum_edist_le_of_card_sphere_le (g := fun d ↦ |Kg| * (1 / ((d : ℝ) + 1) ^ 2)) x (hG x)
    (stretchedDecayFunction_nonneg _ _ _) (by simp) (fun d ↦ ?_) fun n ↦ ?_
  · calc _ ≤ |Kg| * ((d : ℝ) + 1) ^ kg * (1 / ((d : ℝ) + 1) ^ (kg + 2)) := by
          gcongr
          · exact stretchedDecayFunction_nonneg _ _ _ _
          · exact le_abs_self Kg
          · exact stretchedDecayFunction_le_inv_pow hc d
      _ = _ := by rw [pow_add]; field_simp
  · rw [← Finset.mul_sum, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (Real.sum_range_one_div_add_one_sq_le n) (abs_nonneg _)

/-- **The tail beyond a distance `l`.** `∑_{y ∈ D} F(d(x, y)) ≤ 2 |Kg| e^{-c l^α}` when all sites
of `D` are at distance at least `l` from `x`. The rate of the exponential is not reduced: the
power in `F` compensates the growth of the spheres. -/
theorem sum_stretchedDecayFunction_le_exp {c α : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (x : V) {D : Finset V} {l : ℕ}
    (hl : ∀ y ∈ D, (l : ℕ∞) ≤ G.edist x y) :
    ∑ y ∈ D, stretchedDecayFunction c α (kg + 2) (G.edist x y) ≤
      2 * |Kg| * Real.exp (-(c * (l : ℝ) ^ α)) := by
  calc _ ≤ ∑ y ∈ D, Real.exp (-(c * (l : ℝ) ^ α)) *
        stretchedDecayFunction 0 α (kg + 2) (G.edist x y) :=
        Finset.sum_le_sum fun y hy ↦ stretchedDecayFunction_le_exp_mul hc hα _ (hl y hy)
    _ ≤ Real.exp (-(c * (l : ℝ) ^ α)) *
        ∑ y, stretchedDecayFunction 0 α (kg + 2) (G.edist x y) := by
        rw [← Finset.mul_sum]
        gcongr
        · exact fun y _ _ ↦ stretchedDecayFunction_nonneg _ _ _ _
        · exact D.subset_univ
    _ ≤ Real.exp (-(c * (l : ℝ) ^ α)) * (2 * |Kg|) := by
        gcongr
        exact sum_stretchedDecayFunction_le le_rfl hG x
    _ = _ := mul_comm _ _

/-- **The tail of a power beyond a distance `l`.** `∑_{y ∈ D} (d(x, y) + 1)^{-(kg + 2 + m)}` is at
most `2 |Kg| (l + 1)^{-m}` when all sites of `D` are at distance at least `l` from `x`. -/
theorem sum_stretchedDecayFunction_zero_add_le (α : ℝ)
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (m : ℕ) (x : V) {D : Finset V} {l : ℕ}
    (hl : ∀ y ∈ D, (l : ℕ∞) ≤ G.edist x y) :
    ∑ y ∈ D, stretchedDecayFunction 0 α (kg + 2 + m) (G.edist x y) ≤
      2 * |Kg| / ((l : ℝ) + 1) ^ m := by
  calc _ ≤ ∑ y ∈ D, 1 / ((l : ℝ) + 1) ^ m * stretchedDecayFunction 0 α (kg + 2) (G.edist x y) :=
        Finset.sum_le_sum fun y hy ↦ stretchedDecayFunction_zero_add_le α _ m (hl y hy)
    _ ≤ 1 / ((l : ℝ) + 1) ^ m * ∑ y, stretchedDecayFunction 0 α (kg + 2) (G.edist x y) := by
        rw [← Finset.mul_sum]
        gcongr
        · exact fun y _ _ ↦ stretchedDecayFunction_nonneg _ _ _ _
        · exact D.subset_univ
    _ ≤ 1 / ((l : ℝ) + 1) ^ m * (2 * |Kg|) := by
        gcongr
        exact sum_stretchedDecayFunction_le le_rfl hG x
    _ = _ := by ring

/-- The stretched-exponential functions are decay functions, with explicit constants. -/
theorem isDecayFunction_stretchedDecayFunction {c α : ℝ} (hc : 0 ≤ c) (hα : 0 < α) (hα1 : α ≤ 1)
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) :
    IsDecayFunction G (stretchedDecayFunction c α (kg + 2)) (2 * |Kg|)
      (2 ^ (kg + 2) * (4 * |Kg|)) where
  nonneg := stretchedDecayFunction_nonneg _ _ _
  antitone := antitone_stretchedDecayFunction hc hα.le _
  sum_le := sum_stretchedDecayFunction_le hc hG
  sum_mul_le x y := by
    have h1 := sum_stretchedDecayFunction_le (α := α) le_rfl hG x
    have h2 := sum_stretchedDecayFunction_le (α := α) le_rfl hG y
    calc _ ≤ ∑ z, 2 ^ (kg + 2) * (stretchedDecayFunction 0 α (kg + 2) (G.edist x z) +
          stretchedDecayFunction 0 α (kg + 2) (G.edist z y)) *
            stretchedDecayFunction c α (kg + 2) (G.edist x y) :=
          Finset.sum_le_sum fun z _ ↦ stretchedDecayFunction_mul_le hc hα hα1 _ G.edist_triangle
      _ = 2 ^ (kg + 2) * (∑ z, stretchedDecayFunction 0 α (kg + 2) (G.edist x z) +
          ∑ z, stretchedDecayFunction 0 α (kg + 2) (G.edist y z)) *
            stretchedDecayFunction c α (kg + 2) (G.edist x y) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [G.edist_comm (v := y)]
      _ ≤ _ := by
          gcongr
          · exact stretchedDecayFunction_nonneg _ _ _ _
          · linarith

universe uV

/-- **The stretched-exponential functions are decay functions, uniformly in the graph.** The
constants depend on the growth of the spheres only. Bachmann, Michalakis, Nachtergaele and Sims,
arXiv:1102.0842, eqs. `eq:uniint` and `eq:convc`. -/
theorem exists_isDecayFunction_stretchedDecayFunction (Kg : ℝ) (kg : ℕ) :
    ∃ N C : ℝ, 0 < N ∧ 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ c α : ℝ, 0 ≤ c → 0 < α → α ≤ 1 →
        IsDecayFunction G (stretchedDecayFunction c α (kg + 2)) N C := by
  refine ⟨2 * |Kg| + 1, 2 ^ (kg + 2) * (4 * |Kg|) + 1, by positivity, by positivity,
    fun {V} _ _ G hG c α hc hα hα1 ↦ ?_⟩
  have h := isDecayFunction_stretchedDecayFunction (G := G) hc hα hα1 hG
  exact ⟨h.nonneg, h.antitone, fun x ↦ (h.sum_le x).trans (by linarith), fun x y ↦
    (h.sum_mul_le x y).trans (mul_le_mul_of_nonneg_right (by linarith) (h.nonneg _))⟩

end ManyBody
