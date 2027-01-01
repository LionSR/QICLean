/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.HeightVacuum
import Mathlib.Tactic.Linarith

/-!
# Weighted bounds for height eigenvectors

A potential with finite sublevel sets suffices for square summability
against any nonnegative weight with bounded ratios along the allowed
steps. One may truncate the weight without changing the ratio bound.
Outside one finite set the potential then absorbs the hopping term.
In particular the heights are square integrable in the vacuum of
[the compact QED problem, Theorem 2](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md)
once the potential is shown to have finite sublevel sets.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {ι J E : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {b : HilbertBasis (ι → ℤ) ℝ E} {r : ι → ℝ} {V : (ι → ℤ) → ℝ}
    {a : ℝ} {f : (ι → ℤ) → ℝ} {C : ℝ} {u : E}

omit [CompleteSpace E] in
private theorem repr_abs {α : Type*} (d : HilbertBasis α ℝ E) (x : E) :
    ∃ y : E, (∀ i, d.repr y i = |d.repr x i|) ∧ ‖y‖ ≤ ‖x‖ := by
  let z : lp (fun _ : α ↦ ℝ) 2 := ⟨_, (d.repr x).memℓp.norm⟩
  have he (i : α) : d.repr (d.repr.symm z) i = |d.repr x i| := by
    rw [d.repr.apply_symm_apply, ← Real.norm_eq_abs]
    rfl
  refine ⟨d.repr.symm z, he, ?_⟩
  simpa only [one_mul] using d.norm_le_mul_of_repr (x := d.repr.symm z) (y := x)
    zero_le_one fun i ↦ by rw [he, Real.norm_eq_abs, abs_abs, one_mul, Real.norm_eq_abs]

private theorem weighted_step (hr : ∀ i, 0 ≤ r i)
    (hu : ∀ x, (V x - a) * b.repr u x = b.repr (heightHopping b r u) x)
    (hf : ∀ x, 0 ≤ f x)
    (hstep : ∀ x j, f x ≤ C * f (heightStep j x))
    {y : E} (hy : ∀ x, b.repr y x = f x * |b.repr u x|) (x : ι → ℤ) :
    0 ≤ b.repr (heightHopping b r y) x ∧
    (V x - a) * b.repr y x ≤ C * b.repr (heightHopping b r y) x := by
  have hr' (j : ι × Bool) := hr j.1
  rw [heightHopping_repr]
  constructor
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hr' j)
      ((hy _).symm ▸ mul_nonneg (hf _) (abs_nonneg _))
  · calc
      _ = f x * ((V x - a) * |b.repr u x|) := by rw [hy, mul_left_comm]
      _ ≤ f x * |(V x - a) * b.repr u x| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)) (hf _)
      _ ≤ f x * ∑ j : ι × Bool, |r j.1 * b.repr u (heightStep j x)| := by
        rw [hu, heightHopping_repr]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (hf _)
      _ ≤ _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hy, abs_mul, abs_of_nonneg (hr' j), mul_left_comm (r j.1), ← mul_assoc C]
        exact mul_le_mul_of_nonneg_right (hstep x j) (mul_nonneg (hr' j) (abs_nonneg _))

private theorem weighted_norm (hr : ∀ i, 0 ≤ r i)
    (hu : ∀ x, (V x - a) * b.repr u x = b.repr (heightHopping b r u) x)
    (hf : ∀ x, 0 ≤ f x) (hC : 1 ≤ C)
    (hstep : ∀ x j, f x ≤ C * f (heightStep j x))
    {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x, V x ≤ a + C * (‖heightHopping b r‖ + 1) → f x ≤ M)
    {y : E} (hy : ∀ x, b.repr y x = f x * |b.repr u x|) :
    ‖y‖ ≤ (‖heightHopping b r‖ + 1) * M * ‖u‖ := by
  let B := heightHopping b r
  let D := ‖B‖ + 1
  have hd : 0 ≤ D := by unfold D; positivity
  obtain ⟨z, hz, hl⟩ := repr_abs b u
  have hp (x : ι → ℤ) := weighted_step hr hu hf hstep hy x
  have H (x : ι → ℤ) : D * b.repr y x ≤ D * M * b.repr z x + b.repr (B y) x := by
    have hn : 0 ≤ b.repr y x := by rw [hy]; exact mul_nonneg (hf _) (abs_nonneg _)
    rw [hz]
    by_cases h : V x ≤ a + C * D
    · refine le_add_of_le_of_nonneg ?_ (hp x).1
      rw [hy, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hF _ h) (abs_nonneg _)) hd
    · refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg hd hM) (abs_nonneg _)) ?_
      apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hC)
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (by linarith : C * D ≤ V x - a) hn).trans (hp x).2
  have H' : ‖D • y‖ ≤ 1 * ‖(D * M) • z + B y‖ := by
    refine b.norm_le_mul_of_repr zero_le_one fun x ↦ ?_
    have hn : 0 ≤ b.repr y x := by rw [hy]; exact mul_nonneg (hf _) (abs_nonneg _)
    have h := H x
    simp only [b.repr_apply_apply, inner_add_right, real_inner_smul_right] at hn h ⊢
    rw [Real.norm_of_nonneg (mul_nonneg hd hn), one_mul]
    exact h.trans (Real.le_norm_self _)
  rw [one_mul, norm_smul, Real.norm_of_nonneg hd] at H'
  have H'' := H'.trans ((norm_add_le _ _).trans (add_le_add le_rfl (B.le_opNorm y)))
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hd hM)] at H''
  change ‖y‖ ≤ D * M * ‖u‖
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (mul_nonneg hd hM))
  unfold D at H'' ⊢
  linarith only [H'']

/-- A weight with bounded ratios under unit jumps preserves square
summability of an eigenvector. The explicit estimate depends only on
hopping and a bound for the weight on one potential sublevel set.
There is no sign condition on the eigenvector. -/
theorem exists_weighted_height (hr : ∀ i, 0 ≤ r i)
    (hu : ∀ x, (V x - a) * b.repr u x = b.repr (heightHopping b r u) x)
    (hf : ∀ x, 0 ≤ f x) (hC : 1 ≤ C)
    (hstep : ∀ x j, f x ≤ C * f (heightStep j x))
    {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x, V x ≤ a + C * (‖heightHopping b r‖ + 1) → f x ≤ M) :
    ∃ z, (∀ x, b.repr z x = f x * |b.repr u x|) ∧
      ‖z‖ ≤ (‖heightHopping b r‖ + 1) * M * ‖u‖ := by
  let d (n : ℕ) (x : ι → ℤ) := min (f x) (n : ℝ)
  have dn (n : ℕ) (x : ι → ℤ) : 0 ≤ d n x := le_min (hf x) (Nat.cast_nonneg n)
  have ds (n : ℕ) (x : ι → ℤ) (j : ι × Bool) : d n x ≤ C * d n (heightStep j x) := by
    unfold d
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hC)]
    exact le_min ((min_le_left ..).trans (hstep _ _))
      ((min_le_right ..).trans (le_mul_of_one_le_left (Nat.cast_nonneg n) hC))
  obtain ⟨z, hz, _⟩ := repr_abs b u
  choose T _ hT using fun n ↦ b.exists_multiplier (d := d n) (Nat.cast_nonneg n)
    (fun x ↦ by rw [Real.norm_of_nonneg (dn n x)]; exact min_le_right ..)
  let F (n : ℕ) := b.repr (T n z)
  have hrepr (n : ℕ) (x : ι → ℤ) : b.repr (T n z) x = d n x * |b.repr u x| := by
    rw [hT, hz]
  have hnorm (n : ℕ) : ‖F n‖ ≤ (‖heightHopping b r‖ + 1) * M * ‖u‖ := by
    unfold F
    rw [b.repr.norm_map]
    exact weighted_norm hr hu (dn n) hC (ds n) hM
      (fun x hx ↦ (min_le_left ..).trans (hF x hx)) (hrepr n)
  let g (x : ι → ℤ) := f x * |b.repr u x|
  have ht : Tendsto (fun n ↦ ⇑(F n)) atTop (𝓝 g) := by
    refine tendsto_pi_nhds.mpr fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n hn
    change f x * |b.repr u x| = b.repr (T n z) x
    rw [hrepr]
    unfold d
    rw [min_eq_left hn]
  have hb : Bornology.IsBounded (Set.range F) :=
    isBounded_iff_forall_norm_le.mpr ⟨_, Set.forall_mem_range.mpr hnorm⟩
  let q : lp (fun _ : ι → ℤ ↦ ℝ) 2 := ⟨g, lp.memℓp_of_tendsto hb ht⟩
  refine ⟨b.repr.symm q, fun x ↦ ?_, ?_⟩
  · rw [b.repr.apply_symm_apply]
    rfl
  · rw [b.repr.symm.norm_map]
    exact lp.norm_le_of_tendsto (F := F) (.of_forall hnorm) ht

/-- With finite sublevels, one may multiply any eigenvector by any
function dominated by a weight with bounded ratios under unit jumps. -/
theorem exists_mul_height (hr : ∀ i, 0 ≤ r i)
    (hfin : ∀ s : ℝ, {x | V x ≤ s}.Finite)
    (hu : ∀ x, (V x - a) * b.repr u x = b.repr (heightHopping b r u) x)
    {g : (ι → ℤ) → ℝ} (hg : ∀ x, |g x| ≤ f x) (hC : 1 ≤ C)
    (hstep : ∀ x j, f x ≤ C * f (heightStep j x)) :
    ∃ z, ∀ x, b.repr z x = g x * b.repr u x := by
  obtain ⟨M, hM⟩ := ((hfin (a + C * (‖heightHopping b r‖ + 1))).image f).bddAbove
  obtain ⟨y, hy, _⟩ := exists_weighted_height hr hu
    (fun x ↦ (abs_nonneg _).trans (hg x)) hC hstep (le_max_left 0 M)
    (fun x hx ↦ (hM (mem_image_of_mem f hx)).trans (le_max_right ..))
  let G (x : ι → ℤ) := g x * b.repr u x
  have hm : Memℓp G 2 := by
    refine (b.repr y).memℓp.mono fun x ↦ ?_
    rw [hy, Real.norm_eq_abs]
    unfold G
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _)
  let z : lp (fun _ : ι → ℤ ↦ ℝ) 2 := ⟨G, hm⟩
  refine ⟨b.repr.symm z, fun x ↦ ?_⟩
  rw [b.repr.apply_symm_apply]
  rfl

omit [Fintype ι] in
/-- A unit jump changes the absolute height at one site by at most one. -/
theorem abs_height_le_step (i : ι) (x : ι → ℤ) (j : ι × Bool) :
    |(x i : ℝ)| ≤ |(heightStep j x i : ℝ)| + 1 := by
  calc
    _ ≤ |(x i : ℝ) - heightStep j x i| + |(heightStep j x i : ℝ)| :=
      by simpa only [sub_add_cancel] using
        abs_add_le ((x i : ℝ) - heightStep j x i) (heightStep j x i : ℝ)
    _ ≤ 1 + |(heightStep j x i : ℝ)| := by
      refine add_le_add_left ?_ _
      obtain ⟨k, s⟩ := j
      by_cases hi : i = k <;> cases s <;> simp [heightStep, hi]
    _ = _ := add_comm _ _

/-- Even when the potential grows slowly, every exponential in one
absolute height preserves square summability of an eigenvector. -/
theorem exists_exp_height (hr : ∀ i, 0 ≤ r i)
    (hfin : ∀ s : ℝ, {x | V x ≤ s}.Finite)
    (hu : ∀ x, (V x - a) * b.repr u x = b.repr (heightHopping b r u) x)
    (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    ∃ z, ∀ x, b.repr z x = Real.exp (t * |(x i : ℝ)|) * b.repr u x := by
  refine exists_mul_height hr hfin hu (f := fun x ↦ Real.exp (t * |(x i : ℝ)|))
    (fun _ ↦ (abs_of_pos (Real.exp_pos _)).le) (Real.one_le_exp_iff.mpr ht) ?_
  intro x j
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (abs_height_le_step i x j) ht]

/-- Joint exponential moments. For a finite number of sites one can
use the sum of the exponents as a bound for the change at one jump. -/
theorem exists_exp_sum_heights (hr : ∀ i, 0 ≤ r i)
    (hfin : ∀ s : ℝ, {x | V x ≤ s}.Finite)
    (hu : ∀ x, (V x - a) * b.repr u x = b.repr (heightHopping b r u) x)
    {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    ∃ z, ∀ x, b.repr z x = Real.exp (∑ i, t i * |(x i : ℝ)|) * b.repr u x := by
  refine exists_mul_height hr hfin hu (f := fun x ↦ Real.exp (∑ i, t i * |(x i : ℝ)|))
    (fun _ ↦ (abs_of_pos (Real.exp_pos _)).le)
    (C := Real.exp (∑ i, t i)) (Real.one_le_exp_iff.mpr (Finset.sum_nonneg fun i _ ↦ ht i)) ?_
  intro x j
  rw [← Real.exp_add, Real.exp_le_exp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  linarith only [mul_le_mul_of_nonneg_left (abs_height_le_step i x j) (ht i)]

/-- Every height observable is square integrable in the vacuum. -/
theorem IsHeightSpectrum.exists_heights
    {v : HilbertBasis J ℝ E} {e : J → ℝ} {o : J} {S : ℝ → E →L[ℝ] E} {w : E}
    (h : IsHeightSpectrum b r V v e o S w) (hfin : ∀ s : ℝ, {x | V x ≤ s}.Finite) :
    ∃ u : ι → E, ∀ i x, b.repr (u i) x = (x i : ℝ) * b.repr w x := by
  have hw (x : ι → ℤ) : (V x - e o) * b.repr w x = b.repr (heightHopping b r w) x := by
    rw [sub_mul, ← h.eigenvector]
    exact add_sub_cancel_left ..
  apply Classical.axiomOfChoice (r := fun i (y : E) ↦ ∀ x, b.repr y x = (x i : ℝ) * b.repr w x)
  intro i
  refine exists_mul_height (fun j ↦ (h.flow.rate_pos j).le) hfin hw
    (f := fun x ↦ |(x i : ℝ)| + 1) (fun x ↦ le_add_of_nonneg_right zero_le_one)
    (one_le_two) ?_
  intro x j
  linarith only [abs_height_le_step i x j, abs_nonneg (heightStep j x i : ℝ)]

end ProbabilityTheory
