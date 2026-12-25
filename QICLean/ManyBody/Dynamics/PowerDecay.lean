/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.RapidDecay
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power decay and sums over powers of two

The error bounds of the stability theorems are explicit functions of the tail of the perturbation.
This file follows the exponent of a power law through the operations that occur in them. Rapid decay
is power decay with every exponent, so that the statements for rapid decay are special cases.

A sum over all radii `r ≥ R` of a function of size `r^{-p}` has size `R^{1-p}`. If only the radii
that are powers of two occur, the sum has the size `R^{-p}` of its first term, and no power is lost.
The function `dyadicFloor` rounds a radius down to a power of two; the radii with
`dyadicFloor r = r` are zero and the powers of two.

## Main definitions

* `ManyBody.dyadicFloor` — the largest power of two that is at most `r`, and `0` for `r = 0`.

## Main results

* `ManyBody.hasRapidDecay_iff_forall_hasPowerDecay`.
* `ManyBody.exists_least_tail` — the least bound of the tails of a series.
* `ManyBody.exists_sum_Ico_pow_mul_le`, `ManyBody.exists_sum_Ico_dyadic_le` — the tails of a power
  law over all radii and over the powers of two.
* `ManyBody.exists_antitone_tail_of_sum_le`, `ManyBody.HasPowerDecay.exists_antitone_majorant` —
  nonincreasing bounds that keep the rate.
* `ManyBody.HasPowerDecay.exists_cutoff_profile` — the choice of a cutoff of the radius.
-/

@[expose] public section

namespace ManyBody

/-! ### Closure properties -/

namespace HasPowerDecay

variable {f g : ℕ → ℝ} {p q : ℝ}

theorem exists_nonneg_bound (hf : HasPowerDecay f p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, |f r| ≤ C / ((r : ℝ) + 1) ^ p := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, by simpa using (abs_nonneg _).trans (hC 0), hC⟩

/-- A function dominated by one with power decay has the same decay. -/
theorem mono (hg : HasPowerDecay g p) (h : ∀ r, |f r| ≤ |g r|) : HasPowerDecay f p :=
  hg.imp fun _ hC r ↦ (h r).trans (hC r)

theorem of_le (hf : HasPowerDecay f p) (hq : q ≤ p) : HasPowerDecay f q := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg_bound
  refine ⟨C, fun r ↦ (hC r).trans ?_⟩
  gcongr
  exact le_add_of_nonneg_left (Nat.cast_nonneg r)

theorem add (hf : HasPowerDecay f p) (hg : HasPowerDecay g p) :
    HasPowerDecay (fun r ↦ f r + g r) p := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun r ↦ (abs_add_le _ _).trans (by rw [add_div]; exact add_le_add (hC r) (hD r))⟩

theorem const_mul (hf : HasPowerDecay f p) (a : ℝ) : HasPowerDecay (fun r ↦ a * f r) p := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|a| * C, fun r ↦ ?_⟩
  rw [abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC r) (abs_nonneg a)

/-- A factor `(r + 1)^k` costs the power `k`. -/
theorem pow_mul (hf : HasPowerDecay f p) (k : ℕ) :
    HasPowerDecay (fun r ↦ ((r : ℝ) + 1) ^ k * f r) (p - k) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun r ↦ ?_⟩
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos (pow_pos hr k), Real.rpow_sub hr, Real.rpow_natCast, div_div_eq_mul_div,
    mul_comm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (hC r) (by positivity)

theorem sqrt (hf : HasPowerDecay f p) : HasPowerDecay (fun r ↦ √(f r)) (p / 2) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨√C, fun r ↦ ?_⟩
  have hr : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  rw [abs_of_nonneg (Real.sqrt_nonneg _), show ((r : ℝ) + 1) ^ (p / 2) = √(((r : ℝ) + 1) ^ p) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr]; ring_nf, ← Real.sqrt_div' _ (by positivity)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hC r))

/-- Power decay in `φ r` when `(r + 1)^s ≤ K (φ r + 1)`. -/
theorem comp_of_rpow_le (hf : HasPowerDecay f p) (hp : 0 ≤ p) {φ : ℕ → ℕ} {K s : ℝ} (hK : 0 ≤ K)
    (hφ : ∀ r : ℕ, ((r : ℝ) + 1) ^ s ≤ K * ((φ r : ℝ) + 1)) :
    HasPowerDecay (fun r ↦ f (φ r)) (s * p) := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg_bound
  refine ⟨C * K ^ p, fun r ↦ (hC (φ r)).trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc,
    ← Real.mul_rpow hK (by positivity), Real.rpow_mul (by positivity)]
  gcongr
  exact hφ r

/-- Power decay is preserved when the radius `r` is replaced by `φ r` with `r + 1 ≤ K (φ r + 1)`. -/
theorem comp_of_le (hf : HasPowerDecay f p) (hp : 0 ≤ p) {φ : ℕ → ℕ} {K : ℕ}
    (hφ : ∀ r, r + 1 ≤ K * (φ r + 1)) : HasPowerDecay (fun r ↦ f (φ r)) p := by
  simpa only [one_mul] using hf.comp_of_rpow_le hp (s := 1) (Nat.cast_nonneg K)
    fun r ↦ by rw [Real.rpow_one]; exact_mod_cast hφ r

/-- The radius `r^{1 - η}` in place of `r` costs the factor `1 - η` of the exponent. -/
theorem comp_floor_rpow (hf : HasPowerDecay f p) (hp : 0 ≤ p) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1) :
    HasPowerDecay (fun r : ℕ ↦ f ⌊(r : ℝ) ^ (1 - η)⌋₊) ((1 - η) * p) := by
  refine hf.comp_of_rpow_le hp zero_le_two fun r ↦ ?_
  have h1 := Real.rpow_add_le_add_rpow (Nat.cast_nonneg (α := ℝ) r) zero_le_one
    (sub_nonneg.mpr hη) (by linarith : 1 - η ≤ 1)
  rw [Real.one_rpow] at h1
  linarith [Nat.lt_floor_add_one ((r : ℝ) ^ (1 - η)),
    Nat.cast_nonneg (α := ℝ) ⌊(r : ℝ) ^ (1 - η)⌋₊]

theorem tendsto_zero (hf : HasPowerDecay f p) (hp : 0 < p) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := hf
  refine squeeze_zero_norm (a := fun r : ℕ ↦ C / ((r : ℝ) + 1) ^ p) hC ?_
  exact ((tendsto_rpow_atTop hp).comp (Filter.tendsto_atTop_add_const_right _ 1
    tendsto_natCast_atTop_atTop)).const_div_atTop C

end HasPowerDecay

/-- Rapid decay is power decay with every exponent. -/
theorem hasRapidDecay_iff_forall_hasPowerDecay {f : ℕ → ℝ} :
    HasRapidDecay f ↔ ∀ p, HasPowerDecay f p := by
  refine ⟨fun h p ↦ ?_, fun h q ↦ by simpa only [HasPowerDecay, Real.rpow_natCast] using h q⟩
  have h1 : HasPowerDecay f (⌈p⌉₊ : ℝ) := by
    simpa only [HasPowerDecay, Real.rpow_natCast] using h ⌈p⌉₊
  exact h1.of_le (Nat.le_ceil p)

/-- A function dominated by one with a stretched-exponential rate has the same rate. -/
theorem HasStretchedRate.mono {f g : ℕ → ℝ} {α : ℝ} (hg : HasStretchedRate g α)
    (h : ∀ r, |f r| ≤ |g r|) : HasStretchedRate f α := by
  obtain ⟨C, c, hC, hc, hg⟩ := hg
  exact ⟨C, c, hC, hc, fun r ↦ (h r).trans (hg r)⟩

/-! ### Tails -/

/-- **The least bound of the tails** of a series of nonnegative terms with bounded partial sums. -/
theorem exists_least_tail {w : ℕ → ℝ} (hw : ∀ r, 0 ≤ w r) {B : ℝ}
    (hB : ∀ N, ∑ r ∈ Finset.range N, w r ≤ B) :
    ∃ φ : ℕ → ℝ, Antitone φ ∧ (∀ R, 0 ≤ φ R) ∧
      (∀ R N : ℕ, ∑ r ∈ Finset.Ico R N, w r ≤ φ R) ∧
      ∀ (R : ℕ) (c : ℝ), (∀ N, ∑ r ∈ Finset.Ico R N, w r ≤ c) → φ R ≤ c := by
  have hbdd (R : ℕ) : BddAbove (Set.range fun N ↦ ∑ r ∈ Finset.Ico R N, w r) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨N, rfl⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) fun r _ _ ↦ hw r).trans (hB N)
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
  refine ⟨fun R ↦ ⨆ N, ∑ r ∈ Finset.Ico R N, w r, fun R R' h ↦ ?_,
    fun R ↦ Real.iSup_nonneg fun N ↦ Finset.sum_nonneg fun r _ ↦ hw r,
    fun R N ↦ le_ciSup (hbdd R) N, fun R c h ↦ ciSup_le h⟩
  exact ciSup_mono (hbdd R) fun N ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_left h) fun r _ _ ↦ hw r

/-- A telescoping bound of a tail. -/
private theorem sum_Ico_le_of_le_sub {w u : ℕ → ℝ} (hu : ∀ r, 0 ≤ u r)
    (h : ∀ r, w r ≤ u r - u (r + 1)) (R N : ℕ) : ∑ r ∈ Finset.Ico R N, w r ≤ u R := by
  rcases le_total N R with hN | hN
  · rw [Finset.Ico_eq_empty_of_le hN, Finset.sum_empty]
    exact hu R
  · have h1 : ∑ r ∈ Finset.Ico R N, w r ≤ u R - u N := by
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ N hN ih =>
        rw [Finset.sum_Ico_succ_top hN]
        linarith [h N]
    linarith [hu N]

/-- `t (x + 1)^{-(t + 1)} ≤ x^{-t} - (x + 1)^{-t}`. -/
private theorem mul_inv_rpow_le_sub {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) :
    t * (1 / (x + 1) ^ (t + 1)) ≤ 1 / x ^ t - 1 / (x + 1) ^ t := by
  have hx1 : 0 < x + 1 := by linarith
  have h1 : 1 / (x + 1) ≤ Real.log ((x + 1) / x) := by
    refine le_of_eq_of_le ?_ (Real.one_sub_inv_le_log_of_pos (div_pos hx1 hx))
    field_simp
    ring
  have h2 : 1 + t * (1 / (x + 1)) ≤ ((x + 1) / x) ^ t := by
    rw [Real.rpow_def_of_pos (div_pos hx1 hx), mul_comm (Real.log _)]
    have h3 := Real.add_one_le_exp (t * Real.log ((x + 1) / x))
    have h4 := mul_le_mul_of_nonneg_left h1 ht
    linarith
  have h5 : 1 / x ^ t = ((x + 1) / x) ^ t * (1 / (x + 1) ^ t) := by
    rw [Real.div_rpow hx1.le hx.le]
    field_simp
  have h6 : 0 < 1 / (x + 1) ^ t := by positivity
  rw [h5, Real.rpow_add hx1, Real.rpow_one]
  calc _ = (1 + t * (1 / (x + 1))) * (1 / (x + 1) ^ t) - 1 / (x + 1) ^ t := by
        field_simp
        ring
    _ ≤ _ := by gcongr

/-- **The tail of a power law over all radii.** If `f` decays with the exponent `p > k + 1`, the sum
of `(r + 1)^k |f r|` over `r ≥ R` decays with the exponent `p - k - 1`. -/
theorem exists_sum_Ico_pow_mul_le {f : ℕ → ℝ} {p : ℝ} (hf : HasPowerDecay f p) {k : ℕ}
    (hp : (k : ℝ) + 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R N : ℕ, ∑ r ∈ Finset.Ico R N, ((r : ℝ) + 1) ^ k * |f r| ≤
      C / ((R : ℝ) + 1) ^ (p - k - 1) := by
  obtain ⟨C, hC0, hC⟩ := (hf.pow_mul k).exists_nonneg_bound
  set t := p - k - 1 with ht
  have ht0 : 0 < t := by linarith
  refine ⟨C * 2 ^ (t + 1) / t, by positivity, fun R N ↦ ?_⟩
  refine (sum_Ico_le_of_le_sub (u := fun r ↦ C * 2 ^ (t + 1) / t * (1 / ((r : ℝ) + 1) ^ t))
    (fun r ↦ by positivity) (fun r ↦ ?_) R N).trans_eq (by ring)
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h1 := mul_inv_rpow_le_sub ht0.le hr
  have h2 : 1 / ((r : ℝ) + 1) ^ (t + 1) ≤ 2 ^ (t + 1) * (1 / ((r : ℝ) + 1 + 1) ^ (t + 1)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← Real.mul_rpow zero_le_two hr.le]
    gcongr
    linarith
  calc ((r : ℝ) + 1) ^ k * |f r| = |((r : ℝ) + 1) ^ k * f r| := by
        rw [abs_mul, abs_of_pos (pow_pos hr k)]
    _ ≤ C / ((r : ℝ) + 1) ^ (p - k) := hC r
    _ = C * (1 / ((r : ℝ) + 1) ^ (t + 1)) := by rw [ht, sub_add_cancel, mul_one_div]
    _ ≤ C * (2 ^ (t + 1) * (1 / ((r : ℝ) + 1 + 1) ^ (t + 1))) := by gcongr
    _ = C * 2 ^ (t + 1) / t * (t * (1 / ((r : ℝ) + 1 + 1) ^ (t + 1))) := by field_simp
    _ ≤ C * 2 ^ (t + 1) / t * (1 / ((r : ℝ) + 1) ^ t - 1 / ((r : ℝ) + 1 + 1) ^ t) := by gcongr
    _ = _ := by push_cast; ring

/-- **A nonincreasing bound of the tails** of a series of nonnegative terms whose tails decay with
the exponent `a`. It keeps the exponent, rapid decay and every stretched-exponential rate. -/
theorem exists_antitone_tail_of_sum_le {w : ℕ → ℝ} (hw0 : ∀ r, 0 ≤ w r) {C a : ℝ}
    (hw : ∀ R N : ℕ, ∑ r ∈ Finset.Ico R N, w r ≤ C / ((R : ℝ) + 1) ^ a) :
    ∃ φ : ℕ → ℝ, Antitone φ ∧ (∀ R, 0 ≤ φ R) ∧
      (∀ R N : ℕ, ∑ r ∈ Finset.Ico R N, w r ≤ φ R) ∧ HasPowerDecay φ a ∧
      (HasRapidDecay w → HasRapidDecay φ) ∧
      ∀ α, 0 < α → α ≤ 1 → HasStretchedRate w α → HasStretchedRate φ α := by
  obtain ⟨φ, hφa, hφ0, hφ, hle⟩ := exists_least_tail hw0 (B := C) fun N ↦ by
    simpa using hw 0 N
  have hF (h : HasRapidDecay w) : ∃ F : ℕ → ℝ, HasRapidDecay F ∧ (∀ R, |φ R| ≤ |F R|) ∧
      ∀ α, 0 < α → α ≤ 1 → HasStretchedRate w α → HasStretchedRate F α := by
    obtain ⟨F, hF, -, hF0, hFs, hFr⟩ := h.exists_antitone_tail hw0
    exact ⟨F, hF, fun R ↦ by
      rw [abs_of_nonneg (hφ0 R), abs_of_nonneg (hF0 R)]; exact hle R _ (hFs R), hFr⟩
  refine ⟨φ, hφa, hφ0, hφ, ⟨C, fun R ↦ ?_⟩, fun h ↦ ?_, fun α hα hα1 h ↦ ?_⟩
  · rw [abs_of_nonneg (hφ0 R)]
    exact hle R _ (hw R)
  · obtain ⟨F, hF, hle, -⟩ := hF h
    exact hF.mono hle
  · obtain ⟨F, -, hle, hr⟩ := hF (h.hasRapidDecay hα)
    exact (hr α hα hα1 h).mono hle

/-- **A nonincreasing majorant** of a function with power decay. Its value at `0` is at least `1`,
and it keeps the exponent, rapid decay and every stretched-exponential rate. -/
theorem HasPowerDecay.exists_antitone_majorant {f : ℕ → ℝ} {p : ℝ} (hf : HasPowerDecay f p)
    (hp : 0 ≤ p) :
    ∃ F : ℕ → ℝ, Antitone F ∧ (∀ r, 0 ≤ F r) ∧ 1 ≤ F 0 ∧ (∀ r, |f r| ≤ F r) ∧
      HasPowerDecay F p ∧ (HasRapidDecay f → HasRapidDecay F) ∧
      ∀ α, 0 < α → HasStretchedRate f α → HasStretchedRate F α := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg_bound
  set h : ℕ → ℝ := fun r ↦ max |f r| (if r = 0 then 1 else 0) with hh
  have hh0 (r : ℕ) : 0 ≤ h r := (abs_nonneg _).trans (le_max_left _ _)
  have hhC (r m : ℕ) : h (r + m) ≤ (C + 1) / ((r : ℝ) + 1) ^ p := by
    refine max_le ((hC _).trans ?_) ?_
    · push_cast
      gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    · split_ifs with h0
      · obtain rfl : r = 0 := by omega
        simpa using hC0
      · positivity
  have hbdd (r : ℕ) : BddAbove (Set.range fun m ↦ h (r + m)) :=
    ⟨_, by rintro _ ⟨m, rfl⟩; exact hhC r m⟩
  set F : ℕ → ℝ := fun r ↦ ⨆ m, h (r + m) with hFdef
  have hF0 (r : ℕ) : 0 ≤ F r := Real.iSup_nonneg fun m ↦ hh0 _
  have hhF (r : ℕ) : h r ≤ F r := le_ciSup (hbdd r) 0
  have hrap (h1 : HasRapidDecay f) : ∃ F' : ℕ → ℝ, HasRapidDecay F' ∧ (∀ r, |F r| ≤ |F' r|) ∧
      ∀ α, 0 < α → HasStretchedRate f α → HasStretchedRate F' α := by
    obtain ⟨F', hF', hF'a, hF'0, hF'1, hle, hr⟩ := h1.exists_antitone_majorant
    refine ⟨F', hF', fun r ↦ ?_, hr⟩
    rw [abs_of_nonneg (hF0 r), abs_of_nonneg (hF'0 r)]
    refine ciSup_le fun m ↦ (max_le (hle _) ?_ : h (r + m) ≤ F' (r + m)).trans
      (hF'a (Nat.le_add_right r m))
    split_ifs with h0
    exacts [h0 ▸ hF'1, hF'0 _]
  refine ⟨F, fun r s hrs ↦ ciSup_le fun m ↦ ?_, hF0, (by simp [hh] : (1 : ℝ) ≤ h 0).trans (hhF 0),
    fun r ↦ (le_max_left _ _).trans (hhF r), ⟨C + 1, fun r ↦ ?_⟩, fun h1 ↦ ?_, fun α hα h1 ↦ ?_⟩
  · have h1 := le_ciSup (hbdd r) (s - r + m)
    rwa [show r + (s - r + m) = s + m by omega] at h1
  · rw [abs_of_nonneg (hF0 r)]
    exact ciSup_le (hhC r)
  · obtain ⟨F', hF', hle, -⟩ := hrap h1
    exact hF'.mono hle
  · obtain ⟨F', -, hle, hr⟩ := hrap (h1.hasRapidDecay hα)
    exact (hr α hα h1).mono hle

/-! ### Cutoffs of the radius -/

/-- The distance `j` in units of the cutoff `j^{1-η}` is at least `j^η / 2`. -/
theorem rpow_div_two_le_div_floor {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (j : ℕ) :
    (j : ℝ) ^ η / 2 ≤ 1 / ((⌊(j : ℝ) ^ (1 - η)⌋₊ : ℝ) + 1) * j := by
  obtain rfl | hj := Nat.eq_zero_or_pos j
  · simp [Real.zero_rpow hη.ne']
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by positivity
  have h1 : (⌊(j : ℝ) ^ (1 - η)⌋₊ : ℝ) + 1 ≤ 2 * (j : ℝ) ^ (1 - η) := by
    linarith [Nat.floor_le (Real.rpow_nonneg hj0.le (1 - η)),
      Real.one_le_rpow hj1 (sub_nonneg.mpr hη1)]
  rw [one_div_mul_eq_div, div_le_div_iff₀ two_pos (by positivity)]
  calc _ ≤ (j : ℝ) ^ η * (2 * (j : ℝ) ^ (1 - η)) := by gcongr
    _ = (j : ℝ) ^ (η + (1 - η)) * 2 := by rw [Real.rpow_add hj0]; ring
    _ = _ := by rw [add_sub_cancel, Real.rpow_one]

/-- **The choice of the cutoff.** A localization error `C (e^{-c (l / (R + 1))^β} + φ R)` for every
cutoff `R`, where `φ` decays with the exponent `a`, gives with `R = l^{1 - η}` an error that decays
with any exponent `ν < a`. If `φ` decays rapidly, so does this error. -/
theorem HasPowerDecay.exists_cutoff_profile {φ : ℕ → ℝ} {a ν : ℝ} (hφ : HasPowerDecay φ a)
    (hφ0 : ∀ r, 0 ≤ φ r) (ha : 0 < a) (hν : ν < a) {C c β : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hβ : 0 < β) :
    ∃ (E : ℕ → ℝ) (ρ : ℕ → ℕ), (∀ l, 0 ≤ E l) ∧ HasPowerDecay E ν ∧
      (HasRapidDecay φ → HasRapidDecay E) ∧
      ∀ l : ℕ, C * (Real.exp (-(c * (1 / ((ρ l : ℝ) + 1) * l) ^ β)) + φ (ρ l)) ≤ E l := by
  obtain ⟨η, hη, hη1, hνη⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ν ≤ (1 - η) * a := by
    refine ⟨min ((a - ν) / a) 2⁻¹, lt_min (div_pos (sub_pos.mpr hν) ha) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (min_le_left ((a - ν) / a) 2⁻¹) ha.le
    rw [div_mul_cancel₀ _ ha.ne'] at h1
    linarith
  set ρ : ℕ → ℕ := fun l ↦ ⌊(l : ℝ) ^ (1 - η)⌋₊
  have hs : HasRapidDecay fun l : ℕ ↦ Real.exp (-(c * (1 / 2) ^ β * (l : ℝ) ^ (η * β))) :=
    hasRapidDecay_exp_rpow (by positivity) (by positivity)
  have hρ (b : ℝ) (hb : 0 ≤ b) (h : HasPowerDecay φ b) :
      HasPowerDecay (fun l ↦ φ (ρ l)) ((1 - η) * b) := h.comp_floor_rpow hb hη.le hη1.le
  refine ⟨fun l ↦ C * (Real.exp (-(c * (1 / 2) ^ β * (l : ℝ) ^ (η * β))) + φ (ρ l)), ρ,
    fun l ↦ mul_nonneg hC (add_nonneg (Real.exp_pos _).le (hφ0 _)), ?_, fun h ↦ ?_, fun l ↦ ?_⟩
  · exact ((hasRapidDecay_iff_forall_hasPowerDecay.mp hs ν).add
      ((hρ a ha.le hφ).of_le hνη)).const_mul C
  · refine (hs.add (hasRapidDecay_iff_forall_hasPowerDecay.mpr fun p ↦ ?_)).const_mul C
    have h1 : 0 < 1 - η := by linarith
    refine (hρ (|p| / (1 - η)) (by positivity)
      (hasRapidDecay_iff_forall_hasPowerDecay.mp h _)).of_le ?_
    rw [mul_div_cancel₀ _ h1.ne']
    exact le_abs_self p
  · have h1 := rpow_div_two_le_div_floor hη hη1.le l
    beta_reduce
    gcongr C * (Real.exp (-?_) + _)
    rw [mul_assoc, Real.rpow_mul (Nat.cast_nonneg l), ← Real.mul_rpow (by norm_num) (by positivity)]
    gcongr c * ?_ ^ β
    linarith

/-! ### Powers of two -/

/-- The largest power of two that is at most `r`, and `0` for `r = 0`. -/
def dyadicFloor (r : ℕ) : ℕ := if r = 0 then 0 else 2 ^ Nat.log 2 r

@[simp] theorem dyadicFloor_zero : dyadicFloor 0 = 0 := rfl

theorem dyadicFloor_of_ne_zero {r : ℕ} (hr : r ≠ 0) : dyadicFloor r = 2 ^ Nat.log 2 r :=
  ite_eq_right hr

theorem dyadicFloor_le (r : ℕ) : dyadicFloor r ≤ r := by
  rcases eq_or_ne r 0 with rfl | hr
  · rfl
  · rw [dyadicFloor_of_ne_zero hr]
    exact Nat.pow_log_le_self 2 hr

theorem lt_two_mul_dyadicFloor {r : ℕ} (hr : r ≠ 0) : r < 2 * dyadicFloor r := by
  rw [dyadicFloor_of_ne_zero hr, ← pow_succ']
  exact Nat.lt_pow_succ_log_self one_lt_two r

theorem monotone_dyadicFloor : Monotone dyadicFloor := by
  intro r s h
  rcases eq_or_ne r 0 with rfl | hr
  · exact Nat.zero_le _
  · rw [dyadicFloor_of_ne_zero hr, dyadicFloor_of_ne_zero (by omega)]
    exact Nat.pow_le_pow_right two_pos (Nat.log_mono_right h)

/-- Half of the next radius is at most the rounded radius. -/
theorem succ_div_two_le_dyadicFloor (r : ℕ) : (r + 1) / 2 ≤ dyadicFloor r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have := lt_two_mul_dyadicFloor hr
    omega

/-- The rounded radius only changes at the powers of two. -/
theorem dyadicFloor_succ_eq {r : ℕ} (h : dyadicFloor (r + 1) ≠ r + 1) :
    dyadicFloor (r + 1) = dyadicFloor r := by
  have h1 := dyadicFloor_le (r + 1)
  have h0 : r ≠ 0 := by
    rintro rfl
    exact h (by simp [dyadicFloor])
  refine le_antisymm ?_ (monotone_dyadicFloor (Nat.le_succ r))
  have h2 : dyadicFloor (r + 1) ≤ r := by omega
  rw [dyadicFloor_of_ne_zero (Nat.succ_ne_zero r)] at h2 ⊢
  rw [dyadicFloor_of_ne_zero h0]
  exact Nat.pow_le_pow_right two_pos ((Nat.le_log_iff_pow_le one_lt_two h0).mpr h2)

/-- If `r + 1` is a power of two, the rounded radius of `r` plus one is at most `2 / 3 (r + 2)`. -/
theorem three_mul_dyadicFloor_add_one_le {r : ℕ} (h : dyadicFloor (r + 1) = r + 1) :
    3 * (dyadicFloor r + 1) ≤ 2 * (r + 2) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have h0 : r + 1 ≠ 0 := r.succ_ne_zero
  have h1 := dyadicFloor_le r
  have h2 : dyadicFloor r < dyadicFloor (r + 1) := by omega
  have h3 := lt_two_mul_dyadicFloor hr
  rw [dyadicFloor_of_ne_zero hr, dyadicFloor_of_ne_zero h0] at h2
  have h4 := Nat.pow_le_pow_right two_pos ((Nat.pow_lt_pow_iff_right one_lt_two).mp h2)
  rw [Nat.succ_eq_add_one, pow_succ', ← dyadicFloor_of_ne_zero hr,
    ← dyadicFloor_of_ne_zero h0] at h4
  omega

/-- **The tail of a power law over the powers of two.** If `f` decays with the exponent `p > k`, the
sum of `(r + 1)^k |f r|` over the powers of two `r ≥ R` decays with the exponent `p - k`. A sum over
all radii would lose one more power. -/
theorem exists_sum_Ico_dyadic_le {f : ℕ → ℝ} {p : ℝ} (hf : HasPowerDecay f p) {k : ℕ}
    (hp : (k : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R N : ℕ, ∑ r ∈ Finset.Ico R N,
      ((r : ℝ) + 1) ^ k * (if dyadicFloor r = r then |f r| else 0) ≤
        C / ((R : ℝ) + 1) ^ (p - k) := by
  obtain ⟨C, hC0, hC⟩ := (hf.pow_mul k).exists_nonneg_bound
  set t := p - k with ht
  have ht0 : 0 < t := by linarith
  set c : ℝ := (3 / 2) ^ t - 1 with hc
  have hc0 : 0 < c := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ht0)
  -- the telescoping majorant
  set v : ℕ → ℝ := fun r ↦ 1 / ((dyadicFloor (r - 1) : ℝ) + 1) ^ t with hv
  have hv0 (r : ℕ) : 0 ≤ v r := by positivity
  refine ⟨C * (c⁻¹ * 2 ^ t + 1), by positivity, fun R N ↦ ?_⟩
  refine (sum_Ico_le_of_le_sub (u := fun r ↦ C * (c⁻¹ * v r + if r = 0 then 1 else 0))
    (fun r ↦ ?_) (fun r ↦ ?_) R N).trans ?_
  · have := hv0 r
    split_ifs <;> positivity
  · rw [← mul_sub]
    simp only [Nat.succ_ne_zero, ite_false, add_zero]
    have hterm : ((r : ℝ) + 1) ^ k * |f r| ≤ C * (1 / ((r : ℝ) + 1) ^ t) := by
      rw [mul_one_div]
      refine le_of_eq_of_le ?_ (hC r)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ k)]
    cases r with
    | zero => simpa [hv] using hterm
    | succ r =>
      simp only [Nat.succ_ne_zero, ite_false, add_zero, ← mul_sub]
      have hmono : v (r + 2) ≤ v (r + 1) := by
        simp only [hv]
        have : (dyadicFloor (r + 1 - 1) : ℝ) ≤ dyadicFloor (r + 2 - 1) := by
          exact_mod_cast monotone_dyadicFloor (by omega)
        gcongr
      split_ifs with h
      · refine hterm.trans (mul_le_mul_of_nonneg_left ?_ hC0)
        rw [← div_eq_inv_mul, le_div_iff₀ hc0]
        have h1 : v (r + 2) = 1 / (((r + 1 : ℕ) : ℝ) + 1) ^ t := by
          simp only [hv, show r + 2 - 1 = r + 1 from rfl, h]
        -- the rounded radius grows by the factor `3 / 2`
        have h2 : (3 / 2 : ℝ) * ((dyadicFloor r : ℝ) + 1) ≤ ((r + 1 : ℕ) : ℝ) + 1 := by
          have h4 : (3 : ℝ) * ((dyadicFloor r : ℝ) + 1) ≤ 2 * (((r + 1 : ℕ) : ℝ) + 1) := by
            exact_mod_cast three_mul_dyadicFloor_add_one_le h
          linarith
        have h3 : (3 / 2 : ℝ) ^ t * (1 / (((r + 1 : ℕ) : ℝ) + 1) ^ t) ≤ v (r + 1) := by
          simp only [hv, Nat.add_sub_cancel]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
            ← Real.mul_rpow (by norm_num) (by positivity)]
          gcongr
        rw [h1, hc]
        linarith
      · rw [mul_zero]
        exact mul_nonneg hC0 (mul_nonneg (inv_nonneg.mpr hc0.le) (sub_nonneg.mpr hmono))
  · rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have h1 : v R ≤ 2 ^ t / ((R : ℝ) + 1) ^ t := by
      simp only [hv]
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← Real.mul_rpow zero_le_two (by positivity)]
      gcongr
      have h2 := succ_div_two_le_dyadicFloor (R - 1)
      have h3 : R + 1 ≤ 2 * (dyadicFloor (R - 1) + 1) := by omega
      exact_mod_cast h3
    rw [add_div, mul_div_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc0.le)) ?_
    split_ifs with h
    · simp [h]
    · positivity

end ManyBody
