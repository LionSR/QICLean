/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.ManyBody.Dynamics.DecayPropagation
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.Analysis.Real.PowerExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Propagation of terms on balls at one length

Let the terms of a Hermitian interaction act on balls of radius `r k` about sites `a k`, and let `ℓ`
be a length. If the norms about each site, weighted with `e^{4 r k / ℓ}`, have a sum that is small
compared with the inverse of `∑_v e^{-d(u, v) / ℓ}`, then `e^{-d / ℓ}` is a supersolution of the
integral equation for the commutators, and the propagator at the times in `[0, 1]` is localized at
the length `2 ℓ`. No velocity occurs, because the time is short on the scale of the interaction.

## Main results

* `ManyBody.exists_sum_lengthDecay_le`: `∑_v e^{-d(u, v) / ℓ} ≤ C ℓ^{kg + 1}`.
* `ManyBody.norm_propagator_sub_regionExpectation_le_of_length`: the propagation bound.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Nat

namespace ManyBody

universe uV

/-! ### The propagation bound at one length -/

/-- The exponential `e^{-d / ℓ}` of the distance, which vanishes at infinite distance. -/
noncomputable def lengthDecay (ℓ : ℝ) (d : ℕ∞) : ℝ :=
  if d = ⊤ then 0 else Real.exp (-((d.toNat : ℝ) / ℓ))

theorem lengthDecay_nonneg (ℓ : ℝ) (d : ℕ∞) : 0 ≤ lengthDecay ℓ d := by
  unfold lengthDecay
  split_ifs <;> positivity

@[simp] theorem lengthDecay_natCast (ℓ : ℝ) (d : ℕ) :
    lengthDecay ℓ d = Real.exp (-((d : ℝ) / ℓ)) := by
  simp [lengthDecay]

@[simp] theorem lengthDecay_top (ℓ : ℝ) : lengthDecay ℓ ⊤ = 0 := by
  simp [lengthDecay]

/-- Moving by a distance `m` costs a factor `e^{m / ℓ}`. -/
theorem lengthDecay_le_mul {ℓ : ℝ} (hℓ : 0 < ℓ) {d e : ℕ∞} {m : ℕ} (h : e ≤ m + d) :
    lengthDecay ℓ d ≤ Real.exp ((m : ℝ) / ℓ) * lengthDecay ℓ e := by
  induction d using ENat.recTopCoe with
  | top => simpa using mul_nonneg (Real.exp_pos _).le (lengthDecay_nonneg ℓ e)
  | coe d =>
    lift e to ℕ using ne_top_of_le_ne_top (by simp [← Nat.cast_add]) h
    have h' : (e : ℝ) ≤ m + d := by exact_mod_cast h
    rw [lengthDecay_natCast, lengthDecay_natCast, ← Real.exp_add, Real.exp_le_exp, ← sub_nonneg,
      show (m : ℝ) / ℓ + -(e / ℓ) - -(d / ℓ) = (m + d - e) / ℓ by ring]
    exact div_nonneg (by linarith) hℓ.le

/-- The sum of `e^{-d(u, v) / ℓ}` over the sites is at most a constant times `ℓ^{kg + 1}`. -/
theorem exists_sum_lengthDecay_le (Kg : ℝ) (kg : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type uV} [Fintype V] (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ ℓ : ℝ, 1 ≤ ℓ → ∀ u, ∑ v, lengthDecay ℓ (G.edist u v) ≤ C * ℓ ^ (kg + 1) := by
  refine ⟨|Kg| * (kg ! * 2 ^ kg * Real.exp 1 * 4) + 1, by
    simp only [le_add_iff_nonneg_left]; positivity, ?_⟩
  intro V _ G hG ℓ hℓ u
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  have h1 : Real.shellSumConst (1 / ℓ) kg ≤ kg ! * 2 ^ kg * Real.exp 1 * 4 * ℓ ^ (kg + 1) := by
    have h2 : 1 / (4 * ℓ) ≤ 1 - Real.exp (-(1 / ℓ / 2)) := by
      have hx : 0 < 1 / ℓ / 2 := by positivity
      have hx1 : 1 / ℓ / 2 ≤ 1 := by
        rw [div_div, div_le_one (by positivity)]; linarith
      have h3 : Real.exp (-(1 / ℓ / 2)) ≤ (1 + 1 / ℓ / 2)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ℓ / 2)])
      have h4 : (1 + 1 / ℓ / 2)⁻¹ ≤ 1 - 1 / ℓ / 2 / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith
      have h5 : 1 / (4 * ℓ) = 1 / ℓ / 2 / 2 := by field_simp; norm_num
      linarith
    have h6 : Real.exp (1 / ℓ / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
      rw [div_div, div_le_one (by positivity)]; linarith)
    unfold Real.shellSumConst
    calc _ ≤ kg ! * (2 / (1 / ℓ)) ^ kg * Real.exp 1 / (1 / (4 * ℓ)) := by gcongr
      _ = _ := by field_simp; ring
  refine (sum_edist_le_of_card_sphere_le (g := fun d ↦ |Kg| * (((d : ℝ) + 1) ^ kg *
    Real.exp (-(1 / ℓ * d)))) (S := |Kg| * Real.shellSumConst (1 / ℓ) kg) u (hG u)
    (lengthDecay_nonneg ℓ) (lengthDecay_top ℓ) (fun d ↦ ?_) fun n ↦ ?_).trans ?_
  · rw [lengthDecay_natCast, ← mul_assoc, one_div_mul_eq_div]
    gcongr
    exact le_abs_self Kg
  · rw [← Finset.mul_sum]
    gcongr
    exact Real.sum_add_one_pow_mul_exp_neg_le (by positivity) kg _
  · calc _ ≤ |Kg| * (kg ! * 2 ^ kg * Real.exp 1 * 4 * ℓ ^ (kg + 1)) := by gcongr
      _ ≤ _ := by
        rw [add_mul, one_mul, ← mul_assoc]
        exact le_add_of_nonneg_right (by positivity)

section Length

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V} {G : SimpleGraph V}
  {a : κ → V} {r : κ → ℕ}

/-- The terms that meet a region in the ball `B_q(u)`, counted by their centres. -/
private theorem sum_meeting_lengthDecay_le (hT : ∀ k, T k ⊆ graphBall G (a k) (r k)) {ℓ b M : ℝ}
    (hℓ : 0 < ℓ) {β : κ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (hb : ∀ u, ∑ k with a k = u, β k * Real.exp (4 * r k / ℓ) ≤ b)
    (hM : ∀ u, ∑ v, lengthDecay ℓ (G.edist u v) ≤ M) (hb0 : 0 ≤ b) {Y : Finset V} {u : V} {q : ℕ}
    (hY : Y ⊆ graphBall G u q) (y : V) :
    ∑ k, (if Disjoint Y (T k) then 0 else
        β k * (Real.exp (2 * r k / ℓ) * lengthDecay ℓ (G.edist (a k) y))) ≤
      b * M * (Real.exp (2 * q / ℓ) * lengthDecay ℓ (G.edist u y)) := by
  set w := Real.exp (2 * q / ℓ) * lengthDecay ℓ (G.edist u y) with hw
  have hw0 : 0 ≤ w := mul_nonneg (Real.exp_pos _).le (lengthDecay_nonneg _ _)
  calc _ ≤ ∑ k, β k * Real.exp (4 * r k / ℓ) * lengthDecay ℓ (G.edist u (a k)) * w := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have h0 := lengthDecay_nonneg ℓ (G.edist u (a k))
        split_ifs with hd
        · have := hβ k
          positivity
        obtain ⟨z, hz, hzT⟩ := Finset.not_disjoint_iff.mp hd
        have h1 : G.edist u (a k) ≤ (q + r k : ℕ) := by
          refine (G.edist_triangle (v := z)).trans ?_
          rw [Nat.cast_add]
          exact add_le_add (mem_graphBall.mp (hY hz))
            (by simpa only [G.edist_comm] using mem_graphBall.mp (hT k hzT))
        have h2 : G.edist u y ≤ (q + r k : ℕ) + G.edist (a k) y :=
          G.edist_triangle.trans (add_le_add_left h1 _)
        have h3 := lengthDecay_le_mul hℓ h2
        have h4 : 1 ≤ Real.exp (((q + r k : ℕ) : ℝ) / ℓ) * lengthDecay ℓ (G.edist u (a k)) := by
          have h5 := lengthDecay_le_mul hℓ (d := (0 : ℕ)) (e := G.edist u (a k)) (m := q + r k)
            (by rwa [Nat.cast_zero, add_zero])
          rwa [lengthDecay_natCast, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero] at h5
        have hβk := hβ k
        have h6 : Real.exp (2 * r k / ℓ) * Real.exp (((q + r k : ℕ) : ℝ) / ℓ) *
            Real.exp (((q + r k : ℕ) : ℝ) / ℓ) =
              Real.exp (4 * r k / ℓ) * Real.exp (2 * q / ℓ) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
        have h7 := lengthDecay_nonneg ℓ (G.edist u y)
        calc _ ≤ β k * (Real.exp (2 * r k / ℓ) * (Real.exp (((q + r k : ℕ) : ℝ) / ℓ) *
              lengthDecay ℓ (G.edist u y))) := by gcongr
          _ ≤ β k * (Real.exp (2 * r k / ℓ) * (Real.exp (((q + r k : ℕ) : ℝ) / ℓ) *
              lengthDecay ℓ (G.edist u y))) *
              (Real.exp (((q + r k : ℕ) : ℝ) / ℓ) * lengthDecay ℓ (G.edist u (a k))) :=
            le_mul_of_one_le_right (by positivity) h4
          _ = β k * (Real.exp (2 * r k / ℓ) * Real.exp (((q + r k : ℕ) : ℝ) / ℓ) *
              Real.exp (((q + r k : ℕ) : ℝ) / ℓ)) * lengthDecay ℓ (G.edist u (a k)) *
              lengthDecay ℓ (G.edist u y) := by ring
          _ = _ := by rw [h6, hw]; ring
    _ = (∑ v, (∑ k with a k = v, β k * Real.exp (4 * r k / ℓ)) * lengthDecay ℓ (G.edist u v)) *
          w := by
        rw [← Finset.sum_mul, ← Finset.sum_fiberwise Finset.univ a]
        congr 1
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    _ ≤ (∑ v, b * lengthDecay ℓ (G.edist u v)) * w := by
        gcongr with v
        · exact lengthDecay_nonneg _ _
        · exact hb v
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr
        exact hM u

/-- **Locality at the length `ℓ`.** Let the terms about each site have the total weight `b`, where
a term of radius `r` is counted with the factor `e^{4 r / ℓ}`, and let `2 b M ≤ 1`, where `M` bounds
the sum of `e^{-d / ℓ}` over the sites. Then the propagator moves an operator on `S` into the
neighbourhood of radius `l` up to `4 ‖A‖ |S| M' e^{-l / (2 ℓ)}`. -/
theorem norm_propagator_sub_regionExpectation_le_of_length
    (hT : ∀ k, T k ⊆ graphBall G (a k) (r k)) {ℓ b M M' : ℝ} (hℓ : 0 < ℓ)
    (hM : ∀ u, ∑ v, lengthDecay ℓ (G.edist u v) ≤ M)
    (hM' : ∀ u, ∑ v, lengthDecay (2 * ℓ) (G.edist u v) ≤ M') (hb0 : 0 ≤ b) (hbM : 2 * (b * M) ≤ 1)
    {Φ : ℝ → Interaction X T} {β : κ → ℝ}
    (hHerm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1))
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k)
    (hb : ∀ u, ∑ k with a k = u, β k * Real.exp (4 * r k / ℓ) ≤ b)
    {U : ℝ → Matrix (Config X) (Config X) ℂ} (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t)
    {S : Finset V} {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X S) (l : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - regionExpectation (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
      ‖A‖ * S.card * (4 * M' * Real.exp (-(l / (2 * ℓ)))) := by
  have hβ0 (k : κ) : 0 ≤ β k := (norm_nonneg _).trans (hβ 0 ⟨le_rfl, zero_le_one⟩ k)
  have hint (s : ℝ) : ∫ x in (0 : ℝ)..s, Real.exp x = Real.exp s - 1 := by
    rw [integral_exp, Real.exp_zero]
  have key (y : V) (s : ℝ) (hs : 0 ≤ s) {Y : Finset V} {u : V} {q : ℕ} (hY : Y ⊆ graphBall G u q) :
      2 * ∑ k, (if Disjoint Y (T k) then 0 else β k * ∫ x in (0 : ℝ)..s, Real.exp x *
        (Real.exp (2 * r k / ℓ) * lengthDecay ℓ (G.edist (a k) y))) ≤
      (Real.exp s - 1) * (Real.exp (2 * q / ℓ) * lengthDecay ℓ (G.edist u y)) := by
    have h1 := sum_meeting_lengthDecay_le hT hℓ hβ0 hb hM hb0 hY y
    have h2 : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp hs)
    have h3 := mul_nonneg (Real.exp_pos (2 * q / ℓ)).le (lengthDecay_nonneg ℓ (G.edist u y))
    calc _ = (Real.exp s - 1) * (2 * ∑ k, (if Disjoint Y (T k) then 0 else
          β k * (Real.exp (2 * r k / ℓ) * lengthDecay ℓ (G.edist (a k) y)))) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [intervalIntegral.integral_mul_const, hint]
          split_ifs <;> ring
      _ ≤ (Real.exp s - 1) * (2 * (b * M * (Real.exp (2 * q / ℓ) *
          lengthDecay ℓ (G.edist u y)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 zero_le_two) h2
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ h2
          rw [← mul_assoc 2]
          exact mul_le_of_le_one_left h3 hbM
  -- the terms that cross the boundary of a region are among those that meet it
  have hcross (Y : Finset V) (y : V) (s : ℝ) (hs : 0 ≤ s) :
      2 * ∑ k, (if Disjoint Y (T k) ∨ T k ⊆ Y then 0 else ∫ x in (0 : ℝ)..s, β k *
        (Real.exp x * (Real.exp (2 * r k / ℓ) * lengthDecay ℓ (G.edist (a k) y)))) ≤
      2 * ∑ k, (if Disjoint Y (T k) then 0 else β k * ∫ x in (0 : ℝ)..s, Real.exp x *
        (Real.exp (2 * r k / ℓ) * lengthDecay ℓ (G.edist (a k) y))) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) zero_le_two
    rw [intervalIntegral.integral_const_mul]
    have h0 : 0 ≤ β k * ∫ x in (0 : ℝ)..s, Real.exp x *
        (Real.exp (2 * r k / ℓ) * lengthDecay ℓ (G.edist (a k) y)) :=
      mul_nonneg (hβ0 k) (intervalIntegral.integral_nonneg hs fun x _ ↦ mul_nonneg
        (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (lengthDecay_nonneg _ _)))
    split_ifs with h1 h2 h2
    exacts [le_rfl, h0, (h1 (.inl h2)).elim, le_rfl]
  refine (norm_sub_regionExpectation_le _ _
    (fun y ↦ 4 * ‖A‖ * ∑ x ∈ S, lengthDecay ℓ (G.edist x y)) fun y hy B hB hBu ↦ ?_).trans ?_
  · have hyS : Disjoint S {y} := Finset.disjoint_singleton_right.mpr fun h ↦
      hy (subset_graphNeighborhood h)
    have hB1 := CStarRing.norm_le_one_of_mem_unitary hBu
    refine (norm_commutator_propagator_le_of_supersolution (β := fun k _ ↦ β k) hHerm hcont
      (fun _ ↦ continuous_const) (fun _ _ ↦ hβ0) (fun t ht k _ ↦ hβ t ht k) hU0 hU hyS hA hB
      (ψ := fun k s ↦ Real.exp s * (Real.exp (2 * r k / ℓ) * lengthDecay ℓ (G.edist (a k) y)))
      (fun k ↦ by fun_prop) (fun s hs k hd ↦ ?_) (fun s hs k _ ↦ ?_) ht).trans
      ((mul_le_mul_of_nonneg_left (hcross S y t ht.1) (by positivity)).trans ?_)
    · have h1 := mem_graphBall.mp (hT k (by simpa using hd))
      have h2 := lengthDecay_le_mul hℓ (d := (0 : ℕ)) (by simpa using h1)
      rw [lengthDecay_natCast, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero] at h2
      refine one_le_mul_of_one_le_of_one_le (Real.one_le_exp hs.1) (h2.trans ?_)
      gcongr
      · exact lengthDecay_nonneg _ _
      · linarith [Nat.cast_nonneg (α := ℝ) (r k)]
    · refine ((hcross (T k) y s hs.1).trans (key y s hs.1 (hT k))).trans ?_
      exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
        (mul_nonneg (Real.exp_pos _).le (lengthDecay_nonneg _ _))
    · have h1 : 2 * ∑ j, (if Disjoint S (T j) then 0 else β j * ∫ x in (0 : ℝ)..t, Real.exp x *
          (Real.exp (2 * r j / ℓ) * lengthDecay ℓ (G.edist (a j) y))) ≤
          2 * ∑ x ∈ S, lengthDecay ℓ (G.edist x y) := by
        have h0 (j : κ) : 0 ≤ β j * ∫ x in (0 : ℝ)..t, Real.exp x *
            (Real.exp (2 * r j / ℓ) * lengthDecay ℓ (G.edist (a j) y)) :=
          mul_nonneg (hβ0 j) (intervalIntegral.integral_nonneg ht.1 fun x _ ↦ mul_nonneg
            (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (lengthDecay_nonneg _ _)))
        have h2 : Real.exp t - 1 ≤ 2 := by
          have := Real.exp_le_exp.mpr ht.2
          linarith [Real.exp_one_lt_three]
        calc _ ≤ 2 * ∑ j, ∑ x ∈ S, (if Disjoint {x} (T j) then 0 else β j *
              ∫ x in (0 : ℝ)..t, Real.exp x *
                (Real.exp (2 * r j / ℓ) * lengthDecay ℓ (G.edist (a j) y))) := by
              gcongr with j
              have hnn : ∀ x ∈ S, 0 ≤ if Disjoint {x} (T j) then 0 else β j *
                  ∫ x in (0 : ℝ)..t, Real.exp x *
                    (Real.exp (2 * r j / ℓ) * lengthDecay ℓ (G.edist (a j) y)) := fun x _ ↦ by
                split_ifs
                exacts [le_rfl, h0 j]
              split_ifs with hd
              · exact Finset.sum_nonneg hnn
              · obtain ⟨x, hxS, hxT⟩ := Finset.not_disjoint_iff.mp hd
                simpa [hxT] using Finset.single_le_sum hnn hxS
          _ = ∑ x ∈ S, 2 * ∑ j, (if Disjoint {x} (T j) then 0 else β j *
              ∫ x in (0 : ℝ)..t, Real.exp x *
                (Real.exp (2 * r j / ℓ) * lengthDecay ℓ (G.edist (a j) y))) := by
              rw [Finset.sum_comm, Finset.mul_sum]
          _ ≤ ∑ x ∈ S, 2 * lengthDecay ℓ (G.edist x y) := by
              refine Finset.sum_le_sum fun x _ ↦ (key y t ht.1 (u := x) (q := 0)
                (by simp [mem_graphBall])).trans ?_
              rw [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, one_mul]
              exact mul_le_mul_of_nonneg_right h2 (lengthDecay_nonneg _ _)
          _ = _ := (Finset.mul_sum _ _ _).symm
      have h3 : 0 ≤ ∑ x ∈ S, lengthDecay ℓ (G.edist x y) :=
        Finset.sum_nonneg fun _ _ ↦ lengthDecay_nonneg _ _
      calc _ ≤ 2 * ‖A‖ * ‖B‖ * (2 * ∑ x ∈ S, lengthDecay ℓ (G.edist x y)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 2 * ‖A‖ * 1 * (2 * ∑ x ∈ S, lengthDecay ℓ (G.edist x y)) := by gcongr
        _ = _ := by ring
  · rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 (x) (hx : x ∈ S) : ∑ y ∈ (graphNeighborhood G S l)ᶜ, lengthDecay ℓ (G.edist x y) ≤
        M' * Real.exp (-(l / (2 * ℓ))) := by
      calc _ ≤ ∑ y ∈ (graphNeighborhood G S l)ᶜ,
            lengthDecay (2 * ℓ) (G.edist x y) * Real.exp (-(l / (2 * ℓ))) := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            have h2 := lt_edist_of_notMem_graphNeighborhood (Finset.mem_compl.mp hy) hx
            generalize G.edist x y = d at h2
            induction d using ENat.recTopCoe with
            | top => simp
            | coe d =>
              have h3 : (l : ℝ) < d := by exact_mod_cast h2
              rw [lengthDecay_natCast, lengthDecay_natCast, ← Real.exp_add, Real.exp_le_exp,
                ← sub_nonneg, show -((d : ℝ) / (2 * ℓ)) + -(l / (2 * ℓ)) - -(d / ℓ) =
                  (d - l) / (2 * ℓ) by field_simp; ring]
              exact div_nonneg (by linarith) (by positivity)
        _ ≤ (∑ y, lengthDecay (2 * ℓ) (G.edist x y)) * Real.exp (-(l / (2 * ℓ))) := by
            rw [← Finset.sum_mul]
            gcongr
            · exact fun _ _ _ ↦ lengthDecay_nonneg _ _
            · exact Finset.subset_univ _
        _ ≤ _ := by gcongr; exact hM' x
    calc _ ≤ 4 * ‖A‖ * (S.card • (M' * Real.exp (-(l / (2 * ℓ))))) := by
          gcongr
          exact Finset.sum_le_card_nsmul _ _ _ h1
      _ = _ := by rw [nsmul_eq_mul]; ring

end Length

end ManyBody
