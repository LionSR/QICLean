/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Moment

/-!
# Site moments with distinct entry and propagation costs

For each term incident to a site, the moment of the entry site is one.
Only the other sites pay the range weight. This gives two independent
strengths and an affine function of the weight, including for mixed arity.
-/

@[expose] public section

open Real Finset

namespace ManyBody

variable {V ι : Type*} {G : SimpleGraph V} {T : ι → Finset V} {W : ℕ → ℝ}
  {A B J : ℝ} {x : V} {S : Finset V} {R : ℕ} {a : ι → ℝ}

/-- Weight of a single term. Use the known zero-distance summand. -/
theorem IsRadialWeight.sum_dist_le (hW : IsRadialWeight W)
    (hx : x ∈ S) (hR : ∀ y ∈ S, G.edist x y ≤ (R : ℕ∞)) (N : ℕ) :
    ∑ y ∈ S, W (capDistance N (G.edist x y)) ≤ 1 + (S.card - 1 : ℝ) * W R := by
  classical
  rw [← sum_erase_add _ _ hx, SimpleGraph.edist_self, show capDistance N 0 = 0 by
    simp [capDistance], hW.zero, add_comm 1]
  refine add_le_add_left ?_ _
  refine (sum_le_sum fun y hy ↦ hW.mono (capDistance_le
    (hR y (mem_of_mem_erase hy)))).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨_, hx⟩),
    Nat.cast_one]

variable [DecidableEq V] [Fintype ι]

/-- Separate budgets for the entry site and all other sites. -/
theorem HasSiteMoment.of_range_split (hW : IsRadialWeight W) (ha : ∀ i, 0 ≤ a i)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (hA : ∀ x, ∑ i with x ∈ T i, ((T i).card - 1 : ℝ) * a i ≤ A)
    (hB : ∀ x, ∑ i with x ∈ T i, a i ≤ B) :
    HasSiteMoment G T a W (A * W R + B) := by
  intro N x
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (hA x) (hW.pos _).le) (hB x))
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hx := (mem_filter.mp hi).2
  exact (mul_le_mul_of_nonneg_left (hW.sum_dist_le hx (hR i x hx) N) (ha i)).trans_eq
    (by ring)

/-- Coarser bound in terms of a single support-size weighted budget. -/
theorem HasSiteMoment.of_range (hW : IsRadialWeight W) (ha : ∀ i, 0 ≤ a i)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    (hJ : ∀ x, ∑ i with x ∈ T i, (T i).card * a i ≤ J) :
    HasSiteMoment G T a W (J * W R) := by
  intro N x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hJ x) (hW.pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  have hx := (mem_filter.mp hi).2
  refine (mul_le_mul_of_nonneg_left (hW.sum_dist_le hx (hR i x hx) N) (ha i)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (hW.one_le R) (ha i)]

/-- Convert an arity cap to a moving-site budget. -/
theorem moving_cost_le {k : ℝ} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hk : 1 ≤ k) (hcard : ∀ i, 0 < w i → ((T i).card : ℝ) ≤ k)
    (h₂ : ∀ x, ∑ i with x ∈ T i, w i ≤ B) (x : V) :
    ∑ i with x ∈ T i, ((T i).card - 1 : ℝ) * w i ≤ (k - 1) * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₂ x) (sub_nonneg.mpr hk))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases (hw i).eq_or_lt with he | h
  · simp [← he]
  exact mul_le_mul_of_nonneg_right (sub_le_sub (hcard i h) le_rfl) h.le

/-- Uniform arity is only needed on terms carrying positive weight. -/
theorem HasSiteMoment.of_arity (hW : IsRadialWeight W) (ha : ∀ i, 0 ≤ a i)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ (R : ℕ∞))
    {k : ℝ} (hk : 1 ≤ k) (hcard : ∀ i, 0 < a i → ((T i).card : ℝ) ≤ k)
    (hB : ∀ x, ∑ i with x ∈ T i, a i ≤ B) :
    HasSiteMoment G T a W ((k - 1) * B * W R + B) := by
  exact .of_range_split hW ha hR (moving_cost_le ha hk hcard hB) hB

end ManyBody
