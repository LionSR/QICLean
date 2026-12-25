/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.Analysis.Real.StretchedExponential

/-!
# Decay bounds for terms on balls of rapid decay

A family of terms on balls, with norms of rapid decay in the radius, has a decay bound with every
power of the distance. If the terms of radius above `R` are removed, it has a decay bound with the
function `e^{-d / (R + 1)} (d + 1)^{-k}`, whose constant does not depend on `R`: on a ball of radius
`r ≤ R` the exponential is at least `e^{-2}`. The removed terms at one site have a total norm of
rapid decay in `R`.

## Main results

* `ManyBody.hasDecayBound_graphBall_of_le` — terms on balls, for any decay function.
* `ManyBody.exists_hasDecayBound_graphBall_pow` — rapid decay gives every power.
* `ManyBody.hasDecayBound_graphBall_truncated_of_tail`, `ManyBody.sum_graphBall_tail_le` — the
  terms of radius at most `R`, and those of radius above `R`, from a bound of the tails.
* `ManyBody.exists_hasDecayBound_graphBall_truncated` — the terms of radius at most `R`.
* `ManyBody.exists_sum_graphBall_tail_le` — the terms of radius above `R` at one site.
* `ManyBody.IsUniformlyLocal.hasDecayBound` — a uniformly local interaction.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV uX uk

section Ball

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Kg : ℝ} {kg : ℕ}

/-- The total weight of the balls that contain `x`, for a weight of the radius. -/
private theorem sum_graphBall_le
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) {g : ℕ → ℝ} (hg : ∀ r, 0 ≤ g r) (N : ℕ) (x : V) :
    ∑ k : V × Fin N with x ∈ graphBall G k.1 (k.2 : ℕ), g k.2 ≤
      |Kg| * ∑ r ∈ Finset.range N, ((r : ℝ) + 1) ^ (kg + 1) * g r := by
  rw [Finset.sum_filter, Fintype.sum_prod_type_right, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun r ↦ |Kg| * (((r : ℝ) + 1) ^ (kg + 1) * g r))]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have h1 : (Finset.univ.filter fun u ↦ x ∈ graphBall G u (r : ℕ)) = graphBall G x (r : ℕ) := by
    ext u
    simp [mem_graphBall, G.edist_comm]
  rw [← Finset.sum_filter, h1]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (card_graphBall_le_of_card_sphere_le hG x r) (hg _)

/-- **Decay bound of terms on balls.** If the weight `g r` of a ball of radius `r` satisfies
`g r (r + 1)^{kg + 3} ≤ B F(d)` for all `d ≤ 2 r`, the terms have the `F`-decay bound
`2 |Kg| B`. -/
theorem hasDecayBound_graphBall_of_le
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) {F : ℕ∞ → ℝ} (hF : ∀ d, 0 ≤ F d) {g : ℕ → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ r d : ℕ, d ≤ 2 * r → ((r : ℝ) + 1) ^ (kg + 3) * g r ≤ B * F d)
    {N : ℕ} {β : V × Fin N → ℝ} (hβ : ∀ k, β k ≤ g k.2) :
    HasDecayBound G (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ)) β F (2 * |Kg| * B) := by
  intro x y
  set g' : ℕ → ℝ := fun r ↦ B * F (G.edist x y) * (1 / ((r : ℝ) + 1) ^ (kg + 3)) with hg'
  have hFx := hF (G.edist x y)
  have hg'0 (r : ℕ) : 0 ≤ g' r := by positivity
  calc _ ≤ ∑ k : V × Fin N with x ∈ graphBall G k.1 (k.2 : ℕ), g' k.2 := by
        rw [← Finset.filter_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        split_ifs with hy
        · refine (hβ k).trans ?_
          have h1 : G.edist x y ≤ ((2 * (k.2 : ℕ) : ℕ) : ℕ∞) := by
            have hx := mem_graphBall.mp (Finset.mem_filter.mp hk).2
            calc G.edist x y ≤ G.edist x k.1 + G.edist k.1 y := G.edist_triangle
              _ ≤ (k.2 : ℕ) + (k.2 : ℕ) := add_le_add (by rwa [G.edist_comm]) (mem_graphBall.mp hy)
              _ = _ := by push_cast; ring
          obtain ⟨d, hd⟩ :=
            ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1)
          simp only [hg']
          rw [← hd, mul_one_div, le_div_iff₀ (by positivity), mul_comm]
          exact h _ d (by rw [← hd] at h1; exact_mod_cast h1)
        · exact hg'0 _
    _ ≤ |Kg| * ∑ r ∈ Finset.range N, ((r : ℝ) + 1) ^ (kg + 1) * g' r :=
        sum_graphBall_le hG hg'0 N x
    _ = |Kg| * (B * F (G.edist x y) * ∑ r ∈ Finset.range N, 1 / ((r : ℝ) + 1) ^ 2) := by
        rw [Finset.mul_sum (a := B * F (G.edist x y))]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [hg', pow_add _ kg 3, pow_add _ kg 1]
        field_simp
    _ ≤ |Kg| * (B * F (G.edist x y) * 2) := by
        gcongr
        exact Real.sum_range_one_div_add_one_sq_le N
    _ = _ := by ring

/-- **The terms of radius above `R` at one site**, for terms on balls of norm at most `f r`: their
total norm is at most `|Kg| φ(R)`, where `φ` bounds the tails of `∑_r (r + 1)^{kg + 1} f(r)`. -/
theorem sum_graphBall_tail_le
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) {f φ : ℕ → ℝ} (hf0 : ∀ r, 0 ≤ f r)
    (hφ : ∀ R N : ℕ, ∑ r ∈ Finset.Ico R N, ((r : ℝ) + 1) ^ (kg + 1) * f r ≤ φ R)
    (R : ℕ) {N : ℕ} {β : V × Fin N → ℝ} (hβ : ∀ k, β k ≤ f k.2) (x : V) :
    ∑ k : V × Fin N with x ∈ graphBall G k.1 (k.2 : ℕ) ∧ R < (k.2 : ℕ), β k ≤ |Kg| * φ R := by
  have hg (r : ℕ) : 0 ≤ if R ≤ r then f r else 0 := by
    split_ifs
    exacts [hf0 r, le_rfl]
  calc _ ≤ ∑ k : V × Fin N with x ∈ graphBall G k.1 (k.2 : ℕ),
        if R ≤ (k.2 : ℕ) then f k.2 else 0 := by
        rw [← Finset.filter_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs with h1 h2 h2
        · exact hβ k
        · exact absurd h1.le h2
        · exact hf0 _
        · exact le_rfl
    _ ≤ |Kg| * ∑ r ∈ Finset.range N, ((r : ℝ) + 1) ^ (kg + 1) * if R ≤ r then f r else 0 :=
        sum_graphBall_le (g := fun r ↦ if R ≤ r then f r else 0) hG hg N x
    _ = |Kg| * ∑ r ∈ Finset.Ico R N, ((r : ℝ) + 1) ^ (kg + 1) * f r := by
        congr 1
        simp only [mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext; simp; omega) fun _ _ ↦ rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (hφ R N) (abs_nonneg _)

/-- On a ball of radius `r ≤ R` the exponential `e^{-d / (R + 1)}` is at least `e^{-2}`. -/
private theorem one_le_exp_two_mul_exp {R r d : ℕ} (hr : r ≤ R) (hd : d ≤ 2 * r) :
    1 ≤ Real.exp 2 * Real.exp (-(1 / ((R : ℝ) + 1) * (d : ℝ) ^ (1 : ℝ))) := by
  rw [← Real.exp_add, Real.one_le_exp_iff, Real.rpow_one, one_div, inv_mul_eq_div]
  have h1 : (d : ℝ) ≤ 2 * ((R : ℝ) + 1) := by
    have : (d : ℝ) ≤ 2 * R := by exact_mod_cast hd.trans (by omega)
    linarith
  have h2 : (d : ℝ) / ((R : ℝ) + 1) ≤ 2 := (div_le_iff₀ (by positivity)).mpr h1
  linarith

/-- **The terms of radius at most `R`**, for terms on balls of norm at most `f r`: if the tails
`φ(R)` of `∑_r (r + 1)^{kg + 1} f(r)` are at most `B (R + 1)^{-p}`, these terms have a decay bound
with the function `e^{-d / (R + 1)} (d + 1)^{-p}`, whose constant does not depend on `R`. -/
theorem hasDecayBound_graphBall_truncated_of_tail
    (hG : ∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      Kg * ((d : ℝ) + 1) ^ kg) {f φ : ℕ → ℝ} (hf0 : ∀ r, 0 ≤ f r)
    (hφ : ∀ R N : ℕ, ∑ r ∈ Finset.Ico R N, ((r : ℝ) + 1) ^ (kg + 1) * f r ≤ φ R) {B p : ℝ}
    (hp : 0 ≤ p) (hB : 0 ≤ B) (hφB : ∀ R, φ R ≤ B / ((R : ℝ) + 1) ^ p) (R : ℕ) {N : ℕ}
    {β : V × Fin N → ℝ} (hβ : ∀ k, β k ≤ if (k.2 : ℕ) ≤ R then f k.2 else 0) :
    HasDecayBound G (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ)) β
      (stretchedDecayFunction (1 / ((R : ℝ) + 1)) 1 p) (|Kg| * (B * 2 ^ p * Real.exp 2)) := by
  intro x y
  have hF0 := stretchedDecayFunction_nonneg (1 / ((R : ℝ) + 1)) 1 p (G.edist x y)
  -- only the balls of radius at least half the distance contain both sites
  have hedist (k : V × Fin N) (hx : x ∈ graphBall G k.1 (k.2 : ℕ))
      (hy : y ∈ graphBall G k.1 (k.2 : ℕ)) : G.edist x y ≤ ((2 * (k.2 : ℕ) : ℕ) : ℕ∞) := by
    calc G.edist x y ≤ G.edist x k.1 + G.edist k.1 y := G.edist_triangle
      _ ≤ (k.2 : ℕ) + (k.2 : ℕ) := add_le_add
          (by rw [G.edist_comm]; exact mem_graphBall.mp hx) (mem_graphBall.mp hy)
      _ = _ := by push_cast; ring
  by_cases h : ∃ k : V × Fin N, (k.2 : ℕ) ≤ R ∧ x ∈ graphBall G k.1 (k.2 : ℕ) ∧
      y ∈ graphBall G k.1 (k.2 : ℕ)
  · obtain ⟨k₀, hk₀, hx₀, hy₀⟩ := h
    have h₀ := hedist k₀ hx₀ hy₀
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h₀)
    rw [← hd] at h₀ hedist ⊢
    set m := (d + 1) / 2 with hm
    have hg (r : ℕ) : 0 ≤ if m ≤ r then f r else 0 := by
      split_ifs
      exacts [hf0 r, le_rfl]
    have hdm : (d : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by
      have : d + 1 ≤ 2 * (m + 1) := by omega
      exact_mod_cast this
    calc _ ≤ ∑ k : V × Fin N with x ∈ graphBall G k.1 (k.2 : ℕ),
          if m ≤ (k.2 : ℕ) then f k.2 else 0 := by
          rw [← Finset.filter_filter, Finset.sum_filter]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          split_ifs with h1 h2 h2
          · refine (hβ k).trans ?_
            split_ifs
            exacts [le_rfl, hf0 _]
          · have h3 := hedist k (Finset.mem_filter.mp hk).2 h1
            have h4 : d ≤ 2 * (k.2 : ℕ) := by exact_mod_cast h3
            omega
          · exact hf0 _
          · exact le_rfl
      _ ≤ |Kg| * ∑ r ∈ Finset.range N, ((r : ℝ) + 1) ^ (kg + 1) * if m ≤ r then f r else 0 :=
          sum_graphBall_le (g := fun r ↦ if m ≤ r then f r else 0) hG hg N x
      _ = |Kg| * ∑ r ∈ Finset.Ico m N, ((r : ℝ) + 1) ^ (kg + 1) * f r := by
          congr 1
          simp only [mul_ite, mul_zero]
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext; simp; omega) fun _ _ ↦ rfl
      _ ≤ |Kg| * (B * 2 ^ p * (1 / ((d : ℝ) + 1) ^ p)) := by
          gcongr
          refine (hφ m N).trans ((hφB m).trans ?_)
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc,
            ← Real.mul_rpow zero_le_two (by positivity)]
          gcongr
      _ ≤ |Kg| * (B * 2 ^ p * (1 / ((d : ℝ) + 1) ^ p)) *
          (Real.exp 2 * Real.exp (-(1 / ((R : ℝ) + 1) * (d : ℝ) ^ (1 : ℝ)))) :=
          le_mul_of_one_le_right (by positivity)
            (one_le_exp_two_mul_exp hk₀ (by exact_mod_cast h₀))
      _ = _ := by rw [stretchedDecayFunction_natCast]; ring
  · refine (Finset.sum_nonpos fun k hk ↦ ?_).trans (by positivity)
    obtain ⟨-, hx, hy⟩ := Finset.mem_filter.mp hk
    exact (hβ k).trans_eq (ite_eq_right fun hk ↦ h ⟨k, hk, hx, hy⟩)

end Ball

variable {f : ℕ → ℝ}

/-- The bound of `hasDecayBound_graphBall_of_le` for a power of the distance. -/
private theorem exists_pow_mul_le (hf : HasRapidDecay f) (n k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r d : ℕ, d ≤ 2 * r →
      ((r : ℝ) + 1) ^ n * f r ≤ B * (1 / ((d : ℝ) + 1) ^ k) := by
  obtain ⟨B, hB, h⟩ := hf.exists_nonneg_bound (n + k)
  refine ⟨B * 2 ^ k, by positivity, fun r d hd ↦ ?_⟩
  have h1 : (d : ℝ) + 1 ≤ 2 * ((r : ℝ) + 1) := by
    have : (d : ℝ) ≤ 2 * r := by exact_mod_cast hd
    linarith
  have h2 := (le_div_iff₀ (by positivity)).mp ((le_abs_self _).trans (h r))
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  calc _ ≤ |((r : ℝ) + 1) ^ n * f r| * (2 * ((r : ℝ) + 1)) ^ k := by
        gcongr
        exact le_abs_self _
    _ = |f r| * ((r : ℝ) + 1) ^ (n + k) * 2 ^ k := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ n),
          mul_pow]
        ring
    _ ≤ _ := by
        gcongr
        exact (le_div_iff₀ (by positivity)).mp (h r)

/-- **Rapid decay gives a decay bound with every power** `(d + 1)^{-k}` of the distance. -/
theorem exists_hasDecayBound_graphBall_pow (Kg : ℝ) (kg k : ℕ) (hf : HasRapidDecay f) (α : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (N : ℕ) (β : V × Fin N → ℝ), (∀ k, β k ≤ f k.2) →
      HasDecayBound G (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ)) β
        (stretchedDecayFunction 0 α k) b := by
  obtain ⟨B, hB, h⟩ := exists_pow_mul_le hf (kg + 3) k
  refine ⟨2 * |Kg| * B, by positivity, fun G hG N β hβ ↦
    hasDecayBound_graphBall_of_le hG (stretchedDecayFunction_nonneg _ _ _) hB
      (fun r d hd ↦ ?_) hβ⟩
  simpa using h r d hd

/-- **The terms of radius at most `R`** have a decay bound with the function
`e^{-d / (R + 1)} (d + 1)^{-k}`, whose constant does not depend on `R`. -/
theorem exists_hasDecayBound_graphBall_truncated (Kg : ℝ) (kg k : ℕ) (hf : HasRapidDecay f) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (R N : ℕ) (β : V × Fin N → ℝ), (∀ k, β k ≤ if (k.2 : ℕ) ≤ R then f k.2 else 0) →
      HasDecayBound G (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ)) β
        (stretchedDecayFunction (1 / ((R : ℝ) + 1)) 1 k) b := by
  obtain ⟨B, hB, h⟩ := exists_pow_mul_le hf (kg + 3) k
  refine ⟨2 * |Kg| * (B * Real.exp 2), by positivity, fun G hG R N β hβ ↦
    hasDecayBound_graphBall_of_le (g := fun r ↦ if r ≤ R then f r else 0) hG
      (stretchedDecayFunction_nonneg _ _ _) (by positivity) (fun r d hd ↦ ?_) hβ⟩
  split_ifs with hr
  · rw [stretchedDecayFunction_natCast, Real.rpow_natCast]
    refine (h r d hd).trans ?_
    calc _ ≤ B * (1 / ((d : ℝ) + 1) ^ k) *
          (Real.exp 2 * Real.exp (-(1 / ((R : ℝ) + 1) * (d : ℝ) ^ (1 : ℝ)))) :=
          le_mul_of_one_le_right (by positivity) (one_le_exp_two_mul_exp hr hd)
      _ = _ := by ring
  · rw [mul_zero]
    have := stretchedDecayFunction_nonneg (1 / ((R : ℝ) + 1)) 1 k d
    positivity

/-- **The terms of radius above `R` at one site** have a total norm of rapid decay in `R`. -/
theorem exists_sum_graphBall_tail_le (Kg : ℝ) (kg : ℕ) (hf : HasRapidDecay f)
    (hf0 : ∀ r, 0 ≤ f r) :
    ∃ ε : ℕ → ℝ, HasRapidDecay ε ∧ (∀ R, 0 ≤ ε R) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (R N : ℕ) (β : V × Fin N → ℝ), (∀ k, β k ≤ f k.2) → ∀ x : V,
        ∑ k : V × Fin N with x ∈ graphBall G k.1 (k.2 : ℕ) ∧ R < (k.2 : ℕ), β k ≤ ε R := by
  obtain ⟨F, hF, hFa, hF0, hFs, -⟩ := (hf.pow_mul (kg + 1)).exists_antitone_tail
    fun r ↦ mul_nonneg (by positivity) (hf0 r)
  refine ⟨fun R ↦ |Kg| * F R, hF.const_mul _, fun R ↦ mul_nonneg (abs_nonneg _) (hF0 R), ?_⟩
  intro V _ _ G hG R N β hβ x
  exact sum_graphBall_tail_le hG hf0 hFs R hβ x

/-- **A uniformly local interaction** has an `F`-decay bound for every nonincreasing `F` that is
positive on its range `R`. -/
theorem IsUniformlyLocal.hasDecayBound {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}
    {G : SimpleGraph V} {Φ : Interaction X T} {R vR kg : ℕ} {b₀ Kg : ℝ}
    (hΦ : IsUniformlyLocal G Φ R vR b₀ Kg kg) {F : ℕ∞ → ℝ} (hF : Antitone F) (hF0 : ∀ d, 0 ≤ F d)
    {m : ℝ} (hm : 0 < m) (hR : m ≤ F R) :
    HasDecayBound G T (fun i ↦ ‖Φ.term i‖) F (|b₀| / m) := by
  intro x y
  by_cases h : ∃ i, x ∈ T i ∧ y ∈ T i
  · obtain ⟨i, hx, hy⟩ := h
    have h1 : m ≤ F (G.edist x y) := hR.trans (hF (hΦ.edist_le i x hx y hy))
    calc _ ≤ ∑ i with x ∈ T i, ‖Φ.term i‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.monotone_filter_right _ fun _ _ h ↦ h.1) fun _ _ _ ↦ norm_nonneg _
      _ ≤ |b₀| := (hΦ.sum_norm_le x).trans (le_abs_self _)
      _ ≤ |b₀| * (F (G.edist x y) / m) := le_mul_of_one_le_right (abs_nonneg _)
          ((one_le_div hm).mpr h1)
      _ = _ := by ring
  · rw [Finset.filter_false_of_mem fun i _ hi ↦ h ⟨i, hi⟩, Finset.sum_empty]
    have := hF0 (G.edist x y)
    positivity

end ManyBody
