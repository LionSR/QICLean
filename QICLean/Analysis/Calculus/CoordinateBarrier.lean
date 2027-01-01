/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# An invariant set for a system of coordinate equations

For a heat equation on an infinite set the time derivative need not be
uniformly bounded in space. One can still prove that the solution stays
in a given compact set. It suffices to find curves in the set with the
right initial velocities, and a weight controlling the velocity at a
coordinate where two functions first touch after adding the weight.

The intended application is the passage to continuous time in Theorem 2
of [the compact QED problem](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md).
Here the set and the evolution are arbitrary.
-/

@[expose] public section

open Set Filter Topology

variable {ι : Type*} {K : Set (ι → ℝ)}

private theorem closed_approximation (hK : IsCompact K) {u r : ℝ → ι → ℝ}
    (hu : ∀ i, Continuous fun t ↦ u t i) (hr : ∀ i, Continuous fun t ↦ r t i) :
    IsClosed {t | ∃ f ∈ K, ∀ i, |f i - u t i| ≤ r t i} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P : Set (ℝ × K) := {z | ∀ i, |z.2.val i - u z.1 i| ≤ r z.1 i}
  have hP : IsClosed P := by
    unfold P
    rw [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le
      (((continuous_apply i |>.comp (continuous_subtypeVal.comp continuous_snd)).sub
        ((hu i).comp continuous_fst)).abs) ((hr i).comp continuous_fst)
  have he : {t | ∃ f ∈ K, ∀ i, |f i - u t i| ≤ r t i} = Prod.fst '' P := by
    ext t
    constructor
    · rintro ⟨f, hf, he⟩
      exact ⟨(t, ⟨f, hf⟩), he, rfl⟩
    · rintro ⟨⟨t, f⟩, he, rfl⟩
      exact ⟨f.val, f.property, he⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hP

private theorem right_nonneg {v : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivWithinAt v a (Ioi 0) 0)
    (h₀ : 0 ≤ v 0) (ha : v 0 = 0 → 0 < a) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ v h := by
  rcases h₀.eq_or_lt with h | h
  · have H := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hd
    filter_upwards [H.eventually (lt_mem_nhds (ha h.symm)), self_mem_nhdsWithin] with t ht ht'
    change 0 < slope v 0 t at ht
    rw [slope_def_field, ← h, sub_zero, sub_zero, lt_div_iff₀ ht', zero_mul] at ht
    exact ht.le
  · exact (hd.continuousWithinAt.eventually (lt_mem_nhds h)).mono fun _ ht ↦ le_of_lt ht

private theorem right_shift {v : ℝ → ℝ} {a s : ℝ} (hs : 0 ≤ s)
    (hd : HasDerivWithinAt v a (Ici 0) s) :
    HasDerivWithinAt (fun h ↦ v (s + h)) a (Ioi 0) 0 := by
  have H := hd.comp_of_eq 0 (((hasDerivAt_id' (0 : ℝ)).const_add s).hasDerivWithinAt
    (s := Ioi 0)) (fun _ hx ↦ add_nonneg hs (le_of_lt hx)) (add_zero s).symm
  simpa only [Function.comp_def, mul_one] using H

variable {L : (ι → ℝ) → ι → ℝ} {w : ι → ℝ} {A : ℝ}

/-- At a contact the velocity difference is strictly smaller than the
velocity of the barrier. Away from contact one only needs continuity. -/
private theorem right_barrier
    (hc : ∀ (f g : ι → ℝ) (c : ℝ), 0 < c → (∀ j, f j - g j ≤ c * w j) →
      ∀ i, f i - g i = c * w i → L f i - L g i < c * A * w i)
    {f g : ℝ → ι → ℝ} {r : ℝ → ℝ}
    (hf : ∀ i, HasDerivWithinAt (fun h ↦ f h i) (L (f 0) i) (Ioi 0) 0)
    (hg : ∀ i, HasDerivWithinAt (fun h ↦ g h i) (L (g 0) i) (Ioi 0) 0)
    (hr : HasDerivWithinAt r (r 0 * A) (Ioi 0) 0) (hp : 0 < r 0)
    (hb : ∀ j, f 0 j - g 0 j ≤ r 0 * w j) (i : ι) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), f h i - g h i ≤ r h * w i := by
  have H := (hr.mul_const (w i)).fun_sub ((hf i).fun_sub (hg i))
  exact (right_nonneg H (sub_nonneg.mpr (hb i)) fun he ↦
    sub_pos.mpr (hc _ _ _ hp hb i (sub_eq_zero.mp he).symm)).mono fun _ ht ↦ sub_nonneg.mp ht

private theorem remove_barrier (hK : IsCompact K) {u v : ι → ℝ}
    (hb : ∀ ε : ℝ, 0 < ε → ∃ f ∈ K, ∀ i, |f i - u i| ≤ ε * v i) : u ∈ K := by
  have H := closed_approximation hK (u := fun _ ↦ u) (r := fun ε i ↦ ε * v i)
    (fun _ ↦ continuous_const) (fun _ ↦ continuous_id.mul continuous_const)
  obtain ⟨f, hf, he⟩ := H.mem_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Ioi 0) tendsto_id)
    (eventually_mem_nhdsWithin.mono hb)
  have heq : f = u := by
    ext i
    simpa [sub_eq_zero] using he i
  exact heq ▸ hf

/-- A compact set of bounded real arrays is invariant under a system
of coordinate equations if it admits curves with the prescribed
initial velocities and the vector field obeys a comparison at contact.

The positive weight `w` has finite sublevel sets. At a coordinate where
`f - g` touches `c * w` from below, its velocity must be less than that
of the growing barrier `c * exp (A * t) * w` at time zero. Compactness
is in the product topology. No norm differentiability is required. -/
theorem IsCompact.mem_of_coordinate_ode (hK : IsCompact K)
    (htan : ∀ f ∈ K, ∃ g : ℝ → ι → ℝ, g 0 = f ∧ (∀ᶠ h in 𝓝[>] (0 : ℝ), g h ∈ K) ∧
      ∀ i, HasDerivWithinAt (fun h ↦ g h i) (L f i) (Ioi 0) 0)
    (hw : ∀ i, 0 < w i) (hfin : ∀ b : ℝ, {i | w i < b}.Finite)
    (hA : 0 ≤ A)
    (hc : ∀ (f g : ι → ℝ) (c : ℝ), 0 < c → (∀ j, f j - g j ≤ c * w j) →
      ∀ i, f i - g i = c * w i → L f i - L g i < c * A * w i)
    {u : ℝ → ι → ℝ} (h₀ : u 0 ∈ K)
    (hsol : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s ↦ u s i) (L (u t) i) (Ici 0) t)
    {T B : ℝ} (hT : 0 ≤ T)
    (hb : ∀ t ∈ Icc 0 T, ∀ f ∈ K, ∀ i, |f i - u t i| ≤ B) :
    u T ∈ K := by
  apply remove_barrier hK (v := fun i ↦ Real.exp (A * T) * w i)
  intro ε hε
  let r (t : ℝ) := ε * Real.exp (A * t)
  let S := {t : ℝ | ∃ f ∈ K, ∀ i, |f i - u t i| ≤ r t * w i}
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    have hu (i : ι) : ContinuousOn (fun s ↦ u s i) (Ici 0) :=
      fun s hs ↦ (hsol s hs i).continuousWithinAt
    have H := closed_approximation hK (u := fun t ↦ u (max t 0)) (r := fun t i ↦ r t * w i)
      (fun i ↦ (hu i).comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0)
      (fun i ↦ ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul continuous_const)
    convert H.inter (isClosed_Icc (a := 0) (b := T)) using 1
    ext t
    by_cases ht : 0 ≤ t
    · simp [S, max_eq_left ht]
    · simp [S, ht]
  have hstart : (0 : ℝ) ∈ S := by
    refine ⟨u 0, h₀, fun i ↦ ?_⟩
    simp only [sub_self, abs_zero]
    exact mul_nonneg (mul_pos hε (Real.exp_pos _)).le (hw i).le
  have hadv : ∀ t ∈ S ∩ Ico 0 T, S ∈ 𝓝[>] t := by
    rintro t ⟨⟨f, hf, hdist⟩, ht, ht'⟩
    obtain ⟨g, rfl, hgK, hg⟩ := htan f hf
    let v := fun h : ℝ ↦ u (t + h)
    have hv (i : ι) : HasDerivWithinAt (fun h ↦ v h i) (L (v 0) i) (Ioi 0) 0 := by
      simpa only [v, add_zero] using right_shift ht (hsol t ht i)
    have hr : HasDerivWithinAt (fun h ↦ r (t + h)) (r (t + 0) * A) (Ioi 0) 0 := by
      have H := ((((hasDerivAt_id' (0 : ℝ)).const_add t).const_mul A).exp.const_mul ε)
      simpa only [r, mul_one, mul_assoc] using H.hasDerivWithinAt (s := Ioi 0)
    have hp : 0 < r (t + 0) := mul_pos hε (Real.exp_pos _)
    have near : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i ∈ {i | w i < B / ε},
        |g h i - u (t + h) i| ≤ r (t + h) * w i := by
      rw [(hfin _).eventually_all]
      intro i _
      have d (j : ι) : |g 0 j - v 0 j| ≤ r (t + 0) * w j := by
        simpa only [v, add_zero] using hdist j
      filter_upwards [right_barrier hc hg hv hr hp (fun j ↦ (abs_sub_le_iff.mp (d j)).1) i,
        right_barrier hc hv hg hr hp (fun j ↦ (abs_sub_le_iff.mp (d j)).2) i] with h h₁ h₂
      exact abs_sub_le_iff.mpr ⟨h₁, h₂⟩
    have hlim : Tendsto (fun s ↦ s - t) (𝓝[>] t) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_mem_nhdsWithin.mono fun x hs ↦ sub_pos.mpr (show t < x from hs)⟩
      simpa only [sub_self, id_eq] using
        ((tendsto_nhdsWithin_of_tendsto_nhds (a := t) (s := Ioi t) tendsto_id).sub
          (tendsto_const_nhds (x := t)))
    filter_upwards [hlim.eventually hgK, hlim.eventually near, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht')] with s hgs hnear hts hsT
    refine ⟨g (s - t), hgs, fun i ↦ ?_⟩
    by_cases hi : w i < B / ε
    · simpa only [add_sub_cancel] using hnear i hi
    have hs : 0 ≤ s := ht.trans (le_of_lt hts)
    refine (hb s ⟨hs, le_of_lt hsT⟩ _ hgs i).trans ?_
    have he : ε ≤ r s := le_mul_of_one_le_right hε.le (Real.one_le_exp (mul_nonneg hA hs))
    rw [not_lt, div_le_iff₀ hε, mul_comm] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right he (hw i).le)
  have hmem := hclosed.Icc_subset_of_forall_mem_nhdsWithin hstart hadv (right_mem_Icc.mpr hT)
  simpa only [S, mem_ofPred, r, mul_assoc] using hmem
