/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.Analysis.Real.StretchedExponential
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# The stretched-exponential decay functions

On a finite graph whose spheres of radius `d` have at most `Kg (d + 1) ^ kg` sites, the function
`F(d) = e^{-c d^α} (d + 1)^{-p}` with `p > kg + 1` is a decay function, with constants that depend
on `Kg`, `kg` and `p` only: not on the graph, the rate `c ≥ 0` or the exponent `0 < α ≤ 1`. The
power `p = kg + 2` is the usual choice.

## Main results

* `ManyBody.sum_stretchedDecayFunction_le`: uniform summability.
* `ManyBody.stretchedDecayFunction_mul_le`: the pointwise form of the convolution condition.
* `ManyBody.exists_isDecayFunction_stretchedDecayFunction`: the decay function with the power
  `kg + 2`.
* `ManyBody.exists_isDecayFunction_stretchedDecayFunction_of_lt`: any power `p > kg + 1`.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, eqs. `eq:uniint` and `eq:convc`
  and the remarks after eq. `eq:Fgrowth`; Nachtergaele, Sims and Young, arXiv:1810.02428,
  Appendix, Sections `sec:2_comm_ex` and `sec:3_common_weights`.
-/

@[expose] public section

namespace ManyBody

/-! ### The function of the distance -/

section Function

variable {c α p : ℝ}

@[simp] theorem stretchedDecayFunction_top (c α p : ℝ) :
    stretchedDecayFunction c α p ⊤ = 0 := by
  simp [stretchedDecayFunction]

@[simp] theorem stretchedDecayFunction_natCast (c α p : ℝ) (d : ℕ) :
    stretchedDecayFunction c α p d = Real.exp (-(c * (d : ℝ) ^ α)) / ((d : ℝ) + 1) ^ p := by
  simp [stretchedDecayFunction]

/-- The value at a finite distance for the natural power `kg + 2`. -/
theorem stretchedDecayFunction_add_two_natCast (c α : ℝ) (kg d : ℕ) :
    stretchedDecayFunction c α (kg + 2) d =
      Real.exp (-(c * (d : ℝ) ^ α)) / ((d : ℝ) + 1) ^ (kg + 2) := by
  rw [stretchedDecayFunction_natCast]
  exact_mod_cast congrArg _ (Real.rpow_natCast ((d : ℝ) + 1) (kg + 2))

theorem stretchedDecayFunction_nonneg (c α p : ℝ) (d : ℕ∞) :
    0 ≤ stretchedDecayFunction c α p d := by
  unfold stretchedDecayFunction
  split_ifs <;> positivity

/-- The exponential factor is at most one. -/
theorem stretchedDecayFunction_le_inv_rpow (hc : 0 ≤ c) (d : ℕ) :
    stretchedDecayFunction c α p d ≤ 1 / ((d : ℝ) + 1) ^ p := by
  rw [stretchedDecayFunction_natCast]
  gcongr
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

/-- The exponential factor is at most one, for a natural power. -/
theorem stretchedDecayFunction_le_inv_pow {k : ℕ} (hc : 0 ≤ c) (d : ℕ) :
    stretchedDecayFunction c α k d ≤ 1 / ((d : ℝ) + 1) ^ k := by
  simpa only [Real.rpow_natCast] using stretchedDecayFunction_le_inv_rpow (p := k) hc d

/-- The stretched-exponential decay function is nonincreasing. -/
theorem antitone_stretchedDecayFunction (hc : 0 ≤ c) (hα : 0 ≤ α) (p : ℝ)
    (hp : 0 ≤ p := by positivity) :
    Antitone (stretchedDecayFunction c α p) := by
  intro d e hde
  induction e using ENat.recTopCoe with
  | top => simpa using stretchedDecayFunction_nonneg c α p d
  | coe e =>
    lift d to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top e) hde
    have hde' : (d : ℝ) ≤ e := by exact_mod_cast hde
    rw [stretchedDecayFunction_natCast, stretchedDecayFunction_natCast]
    gcongr

/-- **Beyond the distance `l`** the function is at most `e^{-c l^α}` times the function with rate
zero. -/
theorem stretchedDecayFunction_le_exp_mul (hc : 0 ≤ c) (hα : 0 ≤ α) (p : ℝ) {l : ℕ} {d : ℕ∞}
    (hl : (l : ℕ∞) ≤ d) :
    stretchedDecayFunction c α p d ≤
      Real.exp (-(c * (l : ℝ) ^ α)) * stretchedDecayFunction 0 α p d := by
  induction d using ENat.recTopCoe with
  | top => simp
  | coe d =>
    have hl' : (l : ℝ) ≤ d := by exact_mod_cast hl
    rw [stretchedDecayFunction_natCast, stretchedDecayFunction_natCast, zero_mul, neg_zero,
      Real.exp_zero, mul_one_div]
    gcongr

/-- `1/((1 + d)(1 + e))^k ≤ 2^k/(1 + f)^k (1/(1 + d)^k + 1/(1 + e)^k)` for `f ≤ d + e`. -/
private theorem inv_rpow_mul_inv_rpow_le {a b x k : ℝ} (hk : 0 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : 1 ≤ x)
    (h : x + 1 ≤ a + b) :
    1 / a ^ k * (1 / b ^ k) ≤ 2 ^ k * (1 / a ^ k + 1 / b ^ k) * (1 / x ^ k) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  have key {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hxu : x ≤ 2 * u) :
      1 / u ^ k * (1 / v ^ k) ≤ 2 ^ k * (1 / v ^ k) * (1 / x ^ k) := by
    have h1 : 1 / u ^ k ≤ 2 ^ k * (1 / x ^ k) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← Real.mul_rpow zero_le_two hu.le]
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
theorem stretchedDecayFunction_mul_le (hc : 0 ≤ c) (hα : 0 < α) (hα1 : α ≤ 1) (hp : 0 ≤ p)
    {d e f : ℕ∞} (h : f ≤ d + e) :
    stretchedDecayFunction c α p d * stretchedDecayFunction c α p e ≤
      2 ^ p * (stretchedDecayFunction 0 α p d + stretchedDecayFunction 0 α p e) *
        stretchedDecayFunction c α p f := by
  have hrhs : 0 ≤ 2 ^ p * (stretchedDecayFunction 0 α p d + stretchedDecayFunction 0 α p e) *
      stretchedDecayFunction c α p f :=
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
  have hinv := inv_rpow_mul_inv_rpow_le (k := p) hp (a := (d : ℝ) + 1) (b := (e : ℝ) + 1)
    (x := (f : ℝ) + 1)
    (by simp) (by simp) (by simp) (by linarith)
  simp only [stretchedDecayFunction_natCast, zero_mul, neg_zero, Real.exp_zero]
  calc _ = (Real.exp (-(c * (d : ℝ) ^ α)) * Real.exp (-(c * (e : ℝ) ^ α))) *
        (1 / ((d : ℝ) + 1) ^ p * (1 / ((e : ℝ) + 1) ^ p)) := by ring
    _ ≤ Real.exp (-(c * (f : ℝ) ^ α)) * (2 ^ p * (1 / ((d : ℝ) + 1) ^ p +
        1 / ((e : ℝ) + 1) ^ p) * (1 / ((f : ℝ) + 1) ^ p)) := by gcongr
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

/-- **Uniform summability.** `∑_y F(d(x, y)) ≤ |Kg| S` for a graph whose spheres have at most
`Kg (d + 1) ^ kg` sites, if the partial sums of `(d + 1)^{kg - p}` are at most `S`. Bachmann,
Michalakis, Nachtergaele and Sims, arXiv:1102.0842, eq. `eq:uniint`. -/
theorem sum_stretchedDecayFunction_le_of_sum_le {c α p S : ℝ} (hc : 0 ≤ c)
    (hS : ∀ n, ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ kg / ((d : ℝ) + 1) ^ p ≤ S)
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (x : V) :
    ∑ y, stretchedDecayFunction c α p (G.edist x y) ≤ |Kg| * S := by
  refine sum_edist_le_of_card_sphere_le (g := fun d ↦ |Kg| * (((d : ℝ) + 1) ^ kg /
    ((d : ℝ) + 1) ^ p)) x (hG x) (stretchedDecayFunction_nonneg _ _ _) (by simp) (fun d ↦ ?_)
    fun n ↦ by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hS n) (abs_nonneg _)
  calc _ ≤ |Kg| * ((d : ℝ) + 1) ^ kg * (1 / ((d : ℝ) + 1) ^ p) := by
        gcongr
        · exact stretchedDecayFunction_nonneg _ _ _ _
        · exact le_abs_self Kg
        · exact stretchedDecayFunction_le_inv_rpow hc d
    _ = _ := by ring

/-- The partial sums of `(d + 1)^{kg - p}` for `p = kg + 2`. -/
private theorem sum_pow_div_rpow_add_two_le (kg n : ℕ) :
    ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ kg / ((d : ℝ) + 1) ^ ((kg : ℝ) + 2) ≤ 2 := by
  refine (Finset.sum_le_sum fun d _ ↦ le_of_eq ?_).trans
    (Real.sum_range_one_div_add_one_sq_le n)
  rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.rpow_two]
  field_simp

/-- **Uniform summability.** `∑_y F(d(x, y)) ≤ 2 |Kg|` for a graph whose spheres have at most
`Kg (d + 1) ^ kg` sites and the power `kg + 2`. Bachmann, Michalakis, Nachtergaele and Sims,
arXiv:1102.0842, eq. `eq:uniint`. -/
theorem sum_stretchedDecayFunction_le {c α : ℝ} (hc : 0 ≤ c)
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (x : V) :
    ∑ y, stretchedDecayFunction c α (kg + 2) (G.edist x y) ≤ 2 * |Kg| :=
  (sum_stretchedDecayFunction_le_of_sum_le hc (sum_pow_div_rpow_add_two_le kg) hG x).trans_eq
    (mul_comm _ _)

/-- **The tail beyond a distance `l`**, for any power: the sum over sites at distance at least `l`
from `x` is at most `e^{-c l^α}` times a bound of the sum with rate zero. -/
theorem sum_stretchedDecayFunction_le_exp_mul {c α p N : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (x : V)
    (hN : ∑ y, stretchedDecayFunction 0 α p (G.edist x y) ≤ N) {D : Finset V} {l : ℕ}
    (hl : ∀ y ∈ D, (l : ℕ∞) ≤ G.edist x y) :
    ∑ y ∈ D, stretchedDecayFunction c α p (G.edist x y) ≤
      N * Real.exp (-(c * (l : ℝ) ^ α)) := by
  calc _ ≤ ∑ y ∈ D, Real.exp (-(c * (l : ℝ) ^ α)) *
        stretchedDecayFunction 0 α p (G.edist x y) :=
        Finset.sum_le_sum fun y hy ↦ stretchedDecayFunction_le_exp_mul hc hα _ (hl y hy)
    _ ≤ Real.exp (-(c * (l : ℝ) ^ α)) *
        ∑ y, stretchedDecayFunction 0 α p (G.edist x y) := by
        rw [← Finset.mul_sum]
        gcongr
        · exact fun y _ _ ↦ stretchedDecayFunction_nonneg _ _ _ _
        · exact D.subset_univ
    _ ≤ _ := by rw [mul_comm]; gcongr

/-- **The tail beyond a distance `l`.** `∑_{y ∈ D} F(d(x, y)) ≤ 2 |Kg| e^{-c l^α}` when all sites
of `D` are at distance at least `l` from `x`. The rate of the exponential is not reduced: the
power in `F` compensates the growth of the spheres. -/
theorem sum_stretchedDecayFunction_le_exp {c α : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) (x : V) {D : Finset V} {l : ℕ}
    (hl : ∀ y ∈ D, (l : ℕ∞) ≤ G.edist x y) :
    ∑ y ∈ D, stretchedDecayFunction c α (kg + 2) (G.edist x y) ≤
      2 * |Kg| * Real.exp (-(c * (l : ℝ) ^ α)) :=
  sum_stretchedDecayFunction_le_exp_mul hc hα x (sum_stretchedDecayFunction_le le_rfl hG x) hl

/-- The stretched-exponential functions of any power `p ≥ 0` are decay functions, if they are
uniformly summable with rate zero. -/
theorem isDecayFunction_stretchedDecayFunction_of_sum_le {c α p N : ℝ} (hc : 0 ≤ c) (hα : 0 < α)
    (hα1 : α ≤ 1) (hp : 0 ≤ p) (hN : ∀ x, ∑ y, stretchedDecayFunction 0 α p (G.edist x y) ≤ N) :
    IsDecayFunction G (stretchedDecayFunction c α p) N (2 ^ p * (2 * N)) where
  nonneg := stretchedDecayFunction_nonneg _ _ _
  antitone := antitone_stretchedDecayFunction hc hα.le p hp
  sum_le x := by
    simpa [hα.ne'] using sum_stretchedDecayFunction_le_exp_mul hc hα.le x (hN x)
      (D := Finset.univ) (l := 0) (by simp)
  sum_mul_le x y := by
    have h1 := hN x
    have h2 := hN y
    calc _ ≤ ∑ z, 2 ^ p * (stretchedDecayFunction 0 α p (G.edist x z) +
          stretchedDecayFunction 0 α p (G.edist z y)) *
            stretchedDecayFunction c α p (G.edist x y) :=
          Finset.sum_le_sum fun z _ ↦ stretchedDecayFunction_mul_le hc hα hα1 hp G.edist_triangle
      _ = 2 ^ p * (∑ z, stretchedDecayFunction 0 α p (G.edist x z) +
          ∑ z, stretchedDecayFunction 0 α p (G.edist y z)) *
            stretchedDecayFunction c α p (G.edist x y) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [G.edist_comm (v := y)]
      _ ≤ _ := by
          gcongr
          · exact stretchedDecayFunction_nonneg _ _ _ _
          · linarith

/-- The stretched-exponential functions are decay functions, with explicit constants. -/
theorem isDecayFunction_stretchedDecayFunction {c α : ℝ} (hc : 0 ≤ c) (hα : 0 < α) (hα1 : α ≤ 1)
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) :
    IsDecayFunction G (stretchedDecayFunction c α (kg + 2)) (2 * |Kg|)
      (2 ^ (kg + 2) * (4 * |Kg|)) := by
  convert isDecayFunction_stretchedDecayFunction_of_sum_le hc hα hα1 (by positivity)
    (sum_stretchedDecayFunction_le (α := α) le_rfl hG) using 2
  · exact_mod_cast (Real.rpow_natCast 2 (kg + 2)).symm
  · ring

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

/-- **The decay functions with any power `p > kg + 1`**, uniformly in the graph, the rate and the
exponent. The constants depend on the growth of the spheres and on `p` only. The last bound is the
sum over the sites at distance at least `l`. -/
theorem exists_isDecayFunction_stretchedDecayFunction_of_lt (Kg : ℝ) {kg : ℕ} {p : ℝ}
    (hp : (kg : ℝ) + 1 < p) :
    ∃ N C : ℝ, 0 < N ∧ 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ c α : ℝ, 0 ≤ c → 0 < α → α ≤ 1 →
        IsDecayFunction G (stretchedDecayFunction c α p) N C ∧
        ∀ (x : V) (D : Finset V) (l : ℕ), (∀ y ∈ D, (l : ℕ∞) ≤ G.edist x y) →
          ∑ y ∈ D, stretchedDecayFunction c α p (G.edist x y) ≤
            N * Real.exp (-(c * (l : ℝ) ^ α)) := by
  have hsum : Summable fun d : ℕ ↦ ((d : ℝ) + 1) ^ kg / ((d : ℝ) + 1) ^ p := by
    refine ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr
      (show 1 < p - kg by linarith))).congr fun d ↦ ?_
    push_cast
    rw [Real.rpow_sub (by positivity), Real.rpow_natCast, one_div_div]
  set S := ∑' d : ℕ, ((d : ℝ) + 1) ^ kg / ((d : ℝ) + 1) ^ p
  have hS (n : ℕ) : ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ kg / ((d : ℝ) + 1) ^ p ≤ S :=
    hsum.sum_le_tsum _ fun d _ ↦ by positivity
  have hS0 : 0 ≤ S := tsum_nonneg fun d ↦ by positivity
  have hp0 : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) kg]
  refine ⟨|Kg| * S + 1, 2 ^ p * (2 * (|Kg| * S + 1)), by positivity, by positivity,
    fun G hG c α hc hα hα1 ↦ ?_⟩
  have hN (x) := (sum_stretchedDecayFunction_le_of_sum_le (α := α) le_rfl hS hG x).trans
    (le_add_of_nonneg_right zero_le_one)
  exact ⟨isDecayFunction_stretchedDecayFunction_of_sum_le hc hα hα1 hp0 hN,
    fun x D l hl ↦ sum_stretchedDecayFunction_le_exp_mul hc hα.le x (hN x) hl⟩

end ManyBody
