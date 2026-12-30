/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.Analysis.Real.PowerTail

/-!
# Power-law tails on graphs of polynomial sphere growth

Summing a kernel with power `p = kg+1+q` loses precisely `kg+1` powers.
The bound keeps any additional stretched exponential with its original rate.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {K c α q p : ℝ} {kg : ℕ}

omit [DecidableEq V] in
/-- Tail of any partial row, with a real exponent all the way down to the
summability threshold. Infinite distances contribute zero. -/
theorem sum_decay_tail_le (hc : 0 ≤ c) (hα : 0 ≤ α) (hq : 0 < q)
    (hp : p = (kg : ℝ) + (q + 1)) (x : V)
    (hs : ∀ d : ℕ, ((univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      K * ((d : ℝ) + 1) ^ kg) (D : Finset V) (l : ℕ)
    (hl : ∀ y ∈ D, (l : ℕ∞) < G.edist x y) :
    ∑ y ∈ D, stretchedDecayFunction c α p (G.edist x y) ≤
      |K| * Real.exp (-(c * ((l : ℝ) + 1) ^ α)) / (q * ((l : ℝ) + 1) ^ q) := by
  let f := fun d : ℕ∞ ↦ if (l : ℕ∞) < d then stretchedDecayFunction c α p d else 0
  let T := Real.exp (-(c * ((l : ℝ) + 1) ^ α))
  have ht : 0 < T := Real.exp_pos _
  have hf (d : ℕ∞) : 0 ≤ f d := by
    unfold f
    split
    · exact stretchedDecayFunction_nonneg _ _ _ _
    rfl
  calc
    _ = ∑ y ∈ D, f (G.edist x y) := sum_congr rfl fun y hy ↦ (ite_eq_left (hl y hy)).symm
    _ ≤ ∑ y, f (G.edist x y) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ hf _
    _ ≤ _ := by
      refine sum_edist_le_of_card_sphere_le
        (g := fun d ↦ |K| * T * (if l < d then 1 / ((d : ℝ) + 1) ^ (q + 1) else 0))
        x hs hf (by simp [f]) ?_ ?_
      · intro d
        by_cases hd : l < d
        · have he : Real.exp (-(c * (d : ℝ) ^ α)) ≤ T := by
            unfold T
            have : (l : ℝ) + 1 ≤ d := by exact_mod_cast hd
            gcongr
          have hd' : (l : ℕ∞) < d := Nat.cast_lt.mpr hd
          simp only [f, ite_eq_left hd', ite_eq_left hd, stretchedDecayFunction_natCast]
          rw [hp, Real.rpow_add (by positivity), Real.rpow_natCast]
          refine le_trans (b := |K| * ((d : ℝ) + 1) ^ kg *
            (T / (((d : ℝ) + 1) ^ kg * ((d : ℝ) + 1) ^ (q + 1)))) ?_ ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
              (div_le_div_of_nonneg_right he (by positivity)) (by positivity) (by positivity)
          exact le_of_eq (by field_simp)
        simp [f, hd]
      · intro n
        rw [← mul_sum, div_eq_mul_one_div (|K| * _)]
        exact mul_le_mul_of_nonneg_left (Real.sum_inv_rpow_tail_le hq l n) (by positivity)

/-- Tail from a region to the exterior of its closed `l`-neighbourhood. -/
theorem sum_decay_exterior_le (hc : 0 ≤ c) (hα : 0 ≤ α) (hq : 0 < q)
    (hp : p = (kg : ℝ) + (q + 1))
    (hs : ∀ x (d : ℕ), ((univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
      K * ((d : ℝ) + 1) ^ kg) (S : Finset V) (l : ℕ) :
    ∑ x ∈ S, ∑ y ∈ (graphNeighborhood G S l)ᶜ,
      stretchedDecayFunction c α p (G.edist x y) ≤
      S.card * (|K| * Real.exp (-(c * ((l : ℝ) + 1) ^ α)) / (q * ((l : ℝ) + 1) ^ q)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx ↦ sum_decay_tail_le hc hα hq hp x (hs x) _ l fun _ hy ↦ ?_
  exact lt_edist_of_notMem_graphNeighborhood (mem_compl.mp hy) hx

end ManyBody
