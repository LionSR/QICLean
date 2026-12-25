/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import QICLean.Analysis.Metric.BallNet

/-!
# Short chains along a continuous path

A continuous path in a bounded subset of a finite-dimensional normed space can have infinite
length, but its ends are joined by a chain of points of the path with consecutive distances at most
`ε` and with at most polynomially many points in `1 / ε`: once the path has left the neighbourhood of
a point of an `ε`-net for the last time, that point is not needed again.

## Main results

* `exists_chain_of_cells`: a chain along a path that meets finitely many cells.
* `exists_chain_of_continuousOn`: a chain along a path in a ball of a finite-dimensional space.
-/

public section

open Set

/-- **A chain along a path with finitely many cells.** Let `f` be continuous on `[0, 1]`, and let `q`
assign to each parameter one of finitely many cells such that `f` varies by at most `ε` between two
parameters of the same cell. Then `f 0` and `f 1` are joined by a chain of values of `f` with
consecutive distances at most `2 ε`, with at most one step for each cell. -/
theorem exists_chain_of_cells {X κ : Type*} [PseudoMetricSpace X] [Fintype κ] {f : ℝ → X}
    (hf : ContinuousOn f (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) (q : ℝ → κ)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, q s = q t → dist (f s) (f t) ≤ ε) :
    ∃ (k : ℕ) (t : ℕ → ℝ), k ≤ Fintype.card κ ∧ t 0 = 0 ∧ t k = 1 ∧
      (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧ ∀ i < k, dist (f (t i)) (f (t (i + 1))) ≤ 2 * ε := by
  classical
  suffices h : ∀ (n : ℕ) (F : Finset κ), F.card = n → ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ r ∈ Icc s 1, q r ∈ F) → ∃ (k : ℕ) (t : ℕ → ℝ), k ≤ n ∧ t 0 = s ∧ t k = 1 ∧
        (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧ ∀ i < k, dist (f (t i)) (f (t (i + 1))) ≤ 2 * ε from
    h _ Finset.univ rfl 0 ⟨le_rfl, zero_le_one⟩ fun _ _ ↦ Finset.mem_univ _
  intro n
  induction n with
  | zero =>
    intro F hF s hs hsF
    have := hsF s ⟨le_rfl, hs.2⟩
    rw [Finset.card_eq_zero.mp hF] at this
    exact absurd this (Finset.notMem_empty _)
  | succ n ih =>
    intro F hF s hs hsF
    -- the last time at which the path is in the cell of `s`
    set T : Set ℝ := {r | r ∈ Icc s 1 ∧ q r = q s}
    have hsT : s ∈ T := ⟨⟨le_rfl, hs.2⟩, rfl⟩
    have hbdd : BddAbove T := ⟨1, fun r hr ↦ hr.1.2⟩
    set σ := sSup T
    have hsσ : s ≤ σ := le_csSup hbdd hsT
    have hσ1 : σ ≤ 1 := csSup_le ⟨s, hsT⟩ fun r hr ↦ hr.1.2
    have hσ : σ ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hsσ, hσ1⟩
    obtain ⟨η, hη, hηf⟩ := Metric.continuousOn_iff.mp hf σ hσ (ε / 2) (by positivity)
    obtain ⟨r, hrT, hr⟩ := exists_lt_of_lt_csSup ⟨s, hsT⟩ (show σ - η < σ by linarith)
    have hrσ : r ≤ σ := le_csSup hbdd hrT
    have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hrT.1.1, hrT.1.2⟩
    have hsr : dist (f s) (f r) ≤ ε := hq s hs r hr01 hrT.2.symm
    have hrσ' : dist (f r) (f σ) ≤ ε / 2 :=
      (hηf r hr01 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).le
    set r' := min 1 (σ + η / 2)
    have hσr' : σ ≤ r' := le_min hσ1 (by linarith)
    have hr' : r' ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.trans hσr', min_le_left _ _⟩
    have hσr'd : dist (f r') (f σ) ≤ ε / 2 :=
      (hηf r' hr' (by
        have := min_le_right 1 (σ + η / 2)
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).le
    have hstep : dist (f s) (f r') ≤ 2 * ε := by
      have h1 := dist_triangle (f s) (f r) (f r')
      have h2 := dist_triangle_right (f r) (f r') (f σ)
      linarith
    rcases eq_or_lt_of_le hr'.2 with h1 | h1
    · refine ⟨1, fun i ↦ if i = 0 then s else 1, by omega, by simp, by simp, fun i ↦ ?_,
        fun i hi ↦ ?_⟩
      · dsimp only
        split_ifs
        exacts [hs, ⟨zero_le_one, le_rfl⟩]
      · obtain rfl : i = 0 := by omega
        simpa [h1] using hstep
    · have h2 : r' = σ + η / 2 := by
        rcases min_choice 1 (σ + η / 2) with h | h
        · exact absurd h h1.ne
        · exact h
      obtain ⟨k, t, hk, ht0, htk, ht, hstep'⟩ := ih (F.erase (q s))
        (by rw [Finset.card_erase_of_mem (hsF s ⟨le_rfl, hs.2⟩), hF]; rfl) r' hr' fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxq ↦ by
            have : x ≤ σ := le_csSup hbdd ⟨⟨hsσ.trans (hσr'.trans hx.1), hx.2⟩, hxq⟩
            linarith [hx.1], hsF x ⟨hsσ.trans (hσr'.trans hx.1), hx.2⟩⟩
      refine ⟨k + 1, fun i ↦ Nat.casesOn i s t, by omega, rfl, htk, fun i ↦ ?_, fun i hi ↦ ?_⟩
      · cases i with
        | zero => exact hs
        | succ i => exact ht i
      · cases i with
        | zero => simpa [ht0] using hstep
        | succ i => exact hstep' i (by omega)

/-- **Short chains along a continuous path.** In a finite-dimensional real normed space, the ends of
a path in a ball are joined by at most `(C / ε) ^ n` steps of length at most `ε` between points of
the path, for `0 < ε ≤ 1`, where `n` is the dimension. The constant depends only on the ball. -/
theorem exists_chain_of_continuousOn (J : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : ℝ → E},
      ContinuousOn f (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ J) → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ (k : ℕ) (t : ℕ → ℝ), (k : ℝ) ≤ (C / ε) ^ Module.finrank ℝ E ∧ t 0 = 0 ∧ t k = 1 ∧
        (∀ i, t i ∈ Icc (0 : ℝ) 1) ∧ ∀ i < k, ‖f (t i) - f (t (i + 1))‖ ≤ ε := by
  set K := max J 1
  have hK : 0 < K := lt_max_of_lt_right one_pos
  refine ⟨1 + 8 * K, by linarith, fun {E _ _ _ f} hf hJ ε hε hε1 ↦ ?_⟩
  have hη : 0 < ε / (4 * K) := by positivity
  have hnorm (v : E) : ‖K⁻¹ • v‖ = ‖v‖ / K := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hK.le, inv_mul_eq_div]
  obtain ⟨S, -, hcard, hnet⟩ := Metric.exists_finset_net_of_subset_closedBall hη
    (A := (fun s ↦ K⁻¹ • f s) '' Icc 0 1) (by
      rintro _ ⟨s, hs, rfl⟩
      rw [mem_closedBall_zero_iff, hnorm]
      exact (div_le_one hK).mpr ((hJ s hs).trans (le_max_left _ _)))
  choose! c hcS hc using fun s (hs : s ∈ Icc (0 : ℝ) 1) ↦ hnet _ (mem_image_of_mem _ hs)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  classical
  obtain ⟨k, t, hk, ht0, htk, ht, hstep⟩ := exists_chain_of_cells hf (ε := ε / 2) (by positivity)
    (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then (⟨c s, hcS s hs⟩ : S) else ⟨c 0, hcS 0 h0⟩)
    fun s hs r hr h ↦ by
      have h1 : c s = c r := by simpa only [hs, hr, dite_true, Subtype.mk.injEq] using h
      have h2 := dist_triangle_right (K⁻¹ • f s) (K⁻¹ • f r) (c s)
      have h3 : dist (K⁻¹ • f s) (K⁻¹ • f r) = dist (f s) (f r) / K := by
        rw [dist_eq_norm, ← smul_sub, hnorm, ← dist_eq_norm]
      have h4 := hc s hs
      have h5 := hc r hr
      rw [← h1] at h5
      rw [h3] at h2
      have h6 := (div_le_iff₀ hK).mp (h2.trans (add_le_add h4 h5))
      calc _ ≤ _ := h6
        _ = ε / 2 := by field_simp; norm_num
  rw [Fintype.card_coe] at hk
  refine ⟨k, t, ((Nat.cast_le.mpr hk).trans hcard).trans ?_, ht0, htk, ht, fun i hi ↦ ?_⟩
  · have h1 : 2 / (ε / (4 * K)) = 8 * K / ε := by field_simp; norm_num
    have h2 : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    rw [h1, add_div]
    gcongr
  · rw [← dist_eq_norm]
    exact (hstep i hi).trans_eq (by ring)
