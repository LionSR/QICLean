/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.DisjointTerms
public import QICLean.Analysis.Optimization.IncidenceDuality
public import QICLean.Analysis.Real.MedianSeminorm

/-!
# Power objectives for a family of finite supports

At every field the optimized objective agrees with one feasible
packing which provides a lower bound at all other fields. Both
integral and fractional optimization have this property, even for
non-pair supports.
-/

@[expose] public section

open Finset

namespace Incidence

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {b : V → ℝ} {k : ℕ} {F : (V → ℝ) → ℝ} {f g : V → ℝ}

/-- Sum of the powered median costs against a packing. -/
noncomputable def powerSum (T : ι → Finset V) (w : ι → ℝ) (k : ℕ) (f : V → ℝ) : ℝ :=
  ∑ i, w i * (T i).medianCost f ^ k

/-- The value at each field is realized by a packing which is
feasible throughout the family. -/
def IsPowerProfile (T : ι → Finset V) (b : V → ℝ) (k : ℕ) (F : (V → ℝ) → ℝ) : Prop :=
  0 < k ∧ ∀ f, ∃ w, Packing T b w ∧ F f = powerSum T w k f ∧
    ∀ g, powerSum T w k g ≤ F g

/-- Integral matching value with unit budgets. -/
noncomputable def integralProfile (T : ι → Finset V) (k : ℕ) (f : V → ℝ) : ℝ :=
  matchingValue T (fun i ↦ (T i).medianCost f ^ k)

/-- Fractional value with arbitrary nonnegative budgets. -/
noncomputable def fractionalProfile (T : ι → Finset V) (b : V → ℝ) (k : ℕ) (f : V → ℝ) : ℝ :=
  sSup {r | ∃ w, Packing T b w ∧ powerSum T w k f = r}

theorem integralProfile_optimal (T : ι → Finset V) (hk : 0 < k) :
    IsPowerProfile T 1 k (integralProfile T k) := by
  classical
  refine ⟨hk, fun f ↦ ?_⟩
  obtain ⟨I, hi, he⟩ := exists_matchingValue T (fun i ↦ (T i).medianCost f ^ k)
  have hs (g : V → ℝ) : powerSum T (fun i ↦ if i ∈ I then 1 else 0) k g =
      ∑ i ∈ I, (T i).medianCost g ^ k := by
    simp only [powerSum, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  exact ⟨_, packing_of_disjoint hi.disjoint zero_le_one, ((hs f).trans he).symm,
    fun g ↦ (hs g).trans_le (hi.sum_le _)⟩

/-- Primal and dual attain the same fractional profile. -/
theorem fractionalProfile_optima [Fintype V] (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x) (hk : 0 < k)
    (f : V → ℝ) :
    ∃ w c, Packing T b w ∧ Cover T (fun i ↦ (T i).medianCost f ^ k) c ∧
      fractionalProfile T b k f = powerSum T w k f ∧
      fractionalProfile T b k f = ∑ x, b x * c x := by
  have hn (i : ι) (hi : 0 < (T i).medianCost f ^ k) : (T i).Nonempty := by
    by_contra! he
    have hz : (T i).medianCost f = 0 :=
      (medianCost_eq_zero_iff _ _).mpr ⟨0, by simp [he]⟩
    rw [hz, zero_pow hk.ne'] at hi
    exact lt_irrefl _ hi
  obtain ⟨w, c, hw, hc, he⟩ := exists_optimal_pair hb
    (fun i ↦ pow_nonneg (medianCost_nonneg (T i) f) k) hn
  have h : IsGreatest {r | ∃ w, Packing T b w ∧ powerSum T w k f = r}
      (powerSum T w k f) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (hv.le hc).trans_eq he.symm
  exact ⟨w, c, hw, hc, h.csSup_eq, h.csSup_eq.trans he⟩

theorem Packing.powerSum_le [Finite V] {w : ι → ℝ} (hw : Packing T b w)
    (hk : 0 < k) (f : V → ℝ) : powerSum T w k f ≤ fractionalProfile T b k f := by
  let := Fintype.ofFinite V
  have hb (x : V) : 0 ≤ b x := (sum_nonneg fun _ _ ↦ hw.1 _).trans (hw.2 x)
  obtain ⟨_, _, _, hc, _, he⟩ := fractionalProfile_optima T hb hk f
  exact (hw.le hc).trans_eq he.symm

theorem fractionalProfile_optimal [Finite V] (T : ι → Finset V) (hb : ∀ x, 0 ≤ b x) (hk : 0 < k) :
    IsPowerProfile T b k (fractionalProfile T b k) := by
  refine ⟨hk, fun f ↦ ?_⟩
  let := Fintype.ofFinite V
  obtain ⟨w, _, hw, _, he, _⟩ := fractionalProfile_optima T hb hk f
  exact ⟨w, hw, he, hw.powerSum_le hk⟩

theorem IsPowerProfile.le_fractional [Finite V] (h : IsPowerProfile T b k F) (f : V → ℝ) :
    F f ≤ fractionalProfile T b k f := by
  obtain ⟨_, hw, he, _⟩ := h.2 f
  exact he.trans_le (hw.powerSum_le h.1 f)

end Incidence
