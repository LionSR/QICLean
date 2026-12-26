/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.DividedDifference
public import QICLean.Channel.Convexity.OperatorConvexJensen
import Mathlib.Analysis.Calculus.Deriv.Shift
import QICLean.Channel.Convexity.OperatorMonotoneDual
import Mathlib.Analysis.BoundedVariation
import QICLean.Channel.Convexity.KrausTheorem
import QICLean.Channel.Convexity.OperatorMonotoneJensen

/-!
# Hansen's splitting lemma for operator-monotone functions

This file proves the extreme-point splitting step in Hansen's Krein--Milman proof of Loewner's
theorem. Let `h` be operator monotone on `[0, ∞)` with `0 ≤ h 0` and `h 1 = 1`.

If `h` is differentiable at `c > 0`, Kraus's theorem for the operator-convex functions `-h` and
`x ↦ x * h x` at the base point `c` shows that `t ↦ -(h t - h c) / (t - c)` and
`t ↦ t * (h t - h c) / (t - c)` are operator monotone on `(0, ∞)`. As a monotone function, `h` is
differentiable almost everywhere, so one may let `c → 1` along points of differentiability; the
values at `t = 1` are bounded and converge along a subsequence. If `h` is continuous at `0`, then
the two limits are operator monotone on `[0, ∞)`.

## Main results

* `Matrix.IsOperatorMonotoneOn.continuousOn_Ioi_of_Ioi`: every operator-monotone function on
  `(0, ∞)` is continuous on `(0, ∞)`.
* `Matrix.IsOperatorMonotoneOn.Ici_of_Ioi_continuousOn`: continuous extension from `(0, ∞)` to
  `[0, ∞)` preserves operator monotonicity.
* `Matrix.IsOperatorConvexOn.isOperatorMonotoneOn_dividedDiff_of_mem`: Kraus's theorem at an
  arbitrary base point.
* `Matrix.IsOperatorMonotoneOn.exists_dividedDiff_split_Ioi` and
  `Matrix.IsOperatorMonotoneOn.exists_dividedDiff_split`: Hansen's extreme-point splitting lemma.

## References

* F. Hansen, *The fast track to Löwner's theorem*, Linear Algebra Appl. 438 (2013), 4557–4571.
* M. M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric NormedSpace Real Set Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Continuity on `(0, ∞)` and extension to `[0, ∞)` -/

section ContinuityExtension

/-- Every operator-monotone function on `(0, ∞)` is continuous on `(0, ∞)`. -/
theorem IsOperatorMonotoneOn.continuousOn_Ioi_of_Ioi {q : ℝ → ℝ}
    (hq : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) q) : ContinuousOn q (Set.Ioi (0 : ℝ)) := by
  intro u hu
  have hupos : 0 < u := hu
  have hshift : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun x ↦ q (x + u / 2)) :=
    hq.comp_add_const fun x hx ↦ by
      have hx' : 0 ≤ x := hx
      change 0 < x + u / 2; linarith
  have hca : ContinuousAt (fun x ↦ q (x + u / 2)) (u / 2) :=
    hshift.continuousOn_Ioi.continuousAt (isOpen_Ioi.mem_nhds (half_pos hupos))
  let τ : ℝ → ℝ := fun z ↦ z - u / 2
  have hca' : ContinuousAt (fun x ↦ q (x + u / 2)) (τ u) := by
    convert hca using 1; dsimp [τ]; ring
  have hsub : ContinuousAt τ u := by fun_prop
  have hcomp : ContinuousAt ((fun x ↦ q (x + u / 2)) ∘ τ) u := hca'.comp hsub
  have heq : ((fun x ↦ q (x + u / 2)) ∘ τ) = q := funext fun z ↦ by
    simp only [Function.comp_def, τ]; ring_nf
  rw [heq] at hcomp
  exact hcomp.continuousWithinAt

/-- If `q` is operator monotone on `(0, ∞)` and continuous on `[0, ∞)`, then `q` is operator
monotone on `[0, ∞)`. -/
theorem IsOperatorMonotoneOn.Ici_of_Ioi_continuousOn {q : ℝ → ℝ}
    (hq : IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) q)
    (hcont : ContinuousOn q (Set.Ici (0 : ℝ))) :
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) q := by
  intro m A B hA hB hspecA hspecB hAB
  have hA_psd : A.PosSemidef := hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    hspecA (hA.eigenvalues_mem_spectrum_real i)
  have hB_psd : B.PosSemidef := hB.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    hspecB (hB.eigenvalues_mem_spectrum_real i)
  refine le_of_tendsto_of_tendsto (tendsto_cfc_add_inv_nat hcont hA_psd)
    (tendsto_cfc_add_inv_nat hcont hB_psd) (Filter.Eventually.of_forall fun k ↦ ?_)
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hAk : (A + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
    rw [add_comm]; exact (PosDef.one.smul hk).add_posSemidef hA_psd
  have hBk : (B + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
    rw [add_comm]; exact (PosDef.one.smul hk).add_posSemidef hB_psd
  have hspA : spectrum ℝ (A + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ)) ⊆
      Set.Ioi 0 := fun x hx ↦ by
    rw [hAk.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx; exact hAk.eigenvalues_pos i
  have hspB : spectrum ℝ (B + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ)) ⊆
      Set.Ioi 0 := fun x hx ↦ by
    rw [hBk.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx; exact hBk.eigenvalues_pos i
  have hle : A + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤
      B + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.le_iff] at hAB ⊢; simpa [add_sub_add_right_eq_sub] using hAB
  exact hq m _ _ hAk.isHermitian hBk.isHermitian hspA hspB hle

end ContinuityExtension

/-! ### Hansen's splitting lemma -/

section HansenSplitting

/-- Kraus's theorem with the base point `c ∈ I` in place of `0`. -/
theorem IsOperatorConvexOn.isOperatorMonotoneOn_dividedDiff_of_mem {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {c : ℝ}
    (hc : c ∈ I) (hfd : DifferentiableAt ℝ f c) :
    IsOperatorMonotoneOn I (fun x ↦ dividedDiff f x c) := by
  let φ : ℝ → ℝ := fun s ↦ f (s + c) + -f c
  have hφ : IsOperatorMonotoneOn ((· + c) ⁻¹' I) (fun x ↦ dividedDiff φ x 0) :=
    ((hf.comp_add_const fun _ hx ↦ hx).add_const (-f c)).isOperatorMonotoneOn_dividedDiff
      (hI_open.preimage (by fun_prop)) (hI_conv.translate_preimage_left c)
      (by simpa using hc)
      ((differentiableAt_comp_add_const.mpr (by simpa using hfd)).add_const _) (by simp)
  refine (hφ.comp_add_const (c := -c) fun x hx ↦ by simpa using hx).congr fun x _ ↦ ?_
  rcases eq_or_ne x c with rfl | hx
  · simp [φ, deriv_comp_add_const]
  · have h : x + -c ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
    simp [dividedDiff_of_ne _ hx, dividedDiff_of_ne _ h, φ, sub_eq_add_neg]

/-- An operator-monotone function on `[0, ∞)` is differentiable at points decreasing to `1`. -/
private theorem exists_seq_differentiableAt {h : ℝ → ℝ} (hh : MonotoneOn h (Set.Ici (0 : ℝ))) :
    ∃ c : ℕ → ℝ, (∀ k, c k ∈ Set.Ioo 1 2 ∧ DifferentiableAt ℝ h (c k)) ∧
      Tendsto c atTop (𝓝 1) := by
  have hex (k : ℕ) : ∃ x ∈ Set.Ioo (1 : ℝ) (1 + 1 / ((k : ℝ) + 1)), DifferentiableAt ℝ h x := by
    have hae := hh.ae_differentiableWithinAt_of_mem
    by_contra! hno
    have h0 : volume (Set.Ioo (1 : ℝ) (1 + 1 / ((k : ℝ) + 1))) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
      exact fun h' ↦ hno x hx ((h' (Set.mem_Ici.mpr (by linarith [hx.1]))).differentiableAt
        (Ici_mem_nhds (by linarith [hx.1])))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, add_sub_cancel_left] at h0
    exact h0.not_gt (by positivity)
  choose c hc hcd using hex
  refine ⟨c, fun k ↦ ⟨⟨(hc k).1, (hc k).2.trans_le ?_⟩, hcd k⟩, ?_⟩
  · have : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)])
      (by positivity)
    linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ (hc k).1.le) (fun k ↦ (hc k).2.le)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1

/-- **Hansen's splitting lemma on `(0, ∞)`:** if `h` is operator monotone on `[0, ∞)` with
`0 ≤ h 0` and `h 1 = 1`, then for some `α` the divided difference
`g(t) := if t = 1 then α else (h t - 1) / (t - 1)` is such that `t ↦ 1 - g t` and `t ↦ t * g t` are
operator monotone on `(0, ∞)`. No continuity at `0` is assumed. -/
theorem IsOperatorMonotoneOn.exists_dividedDiff_split_Ioi {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h) (hh0 : 0 ≤ h 0) (hh1 : h 1 = 1) :
    ∃ α : ℝ,
      let g : ℝ → ℝ := fun t ↦ if t = 1 then α else (h t - 1) / (t - 1)
      IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) (fun t ↦ 1 - g t) ∧
      IsOperatorMonotoneOn (Set.Ioi (0 : ℝ)) (fun t ↦ t * g t) := by
  -- Kraus's theorem for `-h` and `x ↦ x * h x` at base points `c k → 1`
  obtain ⟨c, hc, hc1⟩ := exists_seq_differentiableAt hh.monotoneOn
  have hc0 (k : ℕ) : 0 < c k := one_pos.trans (hc k).1.1
  have hneg (k : ℕ) : IsOperatorMonotoneOn (Set.Ioi 0) (fun t ↦ -dividedDiff h t (c k)) := by
    refine ((hh.isOperatorConvexOn_neg.subset
      Set.Ioi_subset_Ici_self).isOperatorMonotoneOn_dividedDiff_of_mem isOpen_Ioi (convex_Ioi 0)
      (hc0 k) (hc k).2.neg).congr fun t _ ↦ ?_
    rcases eq_or_ne t (c k) with rfl | ht
    · simp [deriv.fun_neg]
    · simp only [dividedDiff_of_ne _ ht]
      ring
  have hmul (k : ℕ) : IsOperatorMonotoneOn (Set.Ioi 0) (fun t ↦ t * dividedDiff h t (c k)) := by
    refine (((hh.isOperatorConvexOn_id_mul.subset
      Set.Ioi_subset_Ici_self).isOperatorMonotoneOn_dividedDiff_of_mem isOpen_Ioi (convex_Ioi 0)
      (hc0 k) (differentiableAt_id.mul (hc k).2)).add_const (-h (c k))).congr fun t _ ↦ ?_
    rcases eq_or_ne t (c k) with rfl | ht
    · have hd := ((hasDerivAt_id' (c k)).mul (hc k).2.hasDerivAt).deriv
      simp only [dividedDiff_self]
      refine (congrArg (· + _) hd).trans ?_
      ring
    · simp only [dividedDiff_of_ne _ ht]
      have := sub_ne_zero.mpr ht
      field_simp
      ring
  -- the values at `1` are bounded
  have hbdd (k : ℕ) : dividedDiff h 1 (c k) ∈ Set.Icc 0 (2 * h 2) := by
    obtain ⟨⟨h1, h2⟩, -⟩ := hc k
    have hhc := hh.monotoneOn (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (hc0 k).le) h1.le
    have hhc2 := hh.monotoneOn (Set.mem_Ici.mpr (hc0 k).le) (Set.mem_Ici.mpr zero_le_two) h2.le
    have hhalf := hh.monotoneOn Set.self_mem_Ici (Set.mem_Ici.mpr (one_half_pos (α := ℝ)).le)
      one_half_pos.le
    refine ⟨?_, ?_⟩
    · rw [dividedDiff_of_ne _ h1.ne]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hhc) (sub_nonpos.mpr h1.le)
    · have h3 := (hneg k).monotoneOn (Set.mem_Ioi.mpr one_half_pos) (Set.mem_Ioi.mpr one_pos)
        one_half_lt_one.le
      refine (neg_le_neg_iff.mp h3).trans ?_
      rw [dividedDiff_comm, dividedDiff_of_ne _ (by linarith : c k ≠ 1 / 2),
        div_le_iff₀ (by linarith)]
      nlinarith
  obtain ⟨α, -, σ, hσ, hα⟩ := isCompact_Icc.tendsto_subseq hbdd
  let g : ℝ → ℝ := fun t ↦ if t = 1 then α else (h t - 1) / (t - 1)
  have hg1 : g 1 = α := ite_eq_left rfl
  have hg {t : ℝ} (ht : t ≠ 1) : g t = (h t - 1) / (t - 1) := ite_eq_right ht
  have hhcont : ContinuousAt h 1 := hh.continuousOn_Ioi.continuousAt (Ioi_mem_nhds one_pos)
  have hlim (t : ℝ) : Tendsto (fun k ↦ dividedDiff h t (c (σ k))) atTop (𝓝 (g t)) := by
    have hcσ := hc1.comp hσ.tendsto_atTop
    rcases eq_or_ne t 1 with rfl | ht
    · rwa [hg1]
    · rw [hg ht]
      refine (((hh1 ▸ hhcont.tendsto).comp hcσ).const_sub (h t) |>.div (hcσ.const_sub t)
        (sub_ne_zero.mpr ht)).congr' ?_
      filter_upwards [hcσ.eventually_ne ht.symm] with k hk
      exact (dividedDiff_of_ne h (Ne.symm hk)).symm
  exact ⟨α, ((isOperatorMonotoneOn_of_tendsto (.of_forall fun k ↦ hneg (σ k))
      fun t _ ↦ (hlim t).neg).add_const 1).congr fun t _ ↦ neg_add_eq_sub _ _,
    isOperatorMonotoneOn_of_tendsto (.of_forall fun k ↦ hmul (σ k))
      fun t _ ↦ (hlim t).const_mul t⟩

/-- **Hansen's splitting lemma:** If `h` is operator monotone on `[0, ∞)`, continuous at `0`,
with `h 0 = 0` and `h 1 = 1`, then there exists `α ∈ [0, 1]` such that the divided difference
`g(t) := if t = 1 then α else (h t - 1) / (t - 1)` satisfies both
`IsOperatorMonotoneOn (Set.Ici 0) (fun t ↦ 1 - g t)` and
`IsOperatorMonotoneOn (Set.Ici 0) (fun t ↦ t * g t)`. -/
theorem IsOperatorMonotoneOn.exists_dividedDiff_split {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h)
    (hcont0 : ContinuousWithinAt h (Set.Ici (0 : ℝ)) 0)
    (hh0 : h 0 = 0) (hh1 : h 1 = 1) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1,
      let g : ℝ → ℝ := fun t ↦ if t = 1 then α else (h t - 1) / (t - 1)
      IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ 1 - g t) ∧
      IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun t ↦ t * g t) := by
  obtain ⟨α, hL, hR⟩ := hh.exists_dividedDiff_split_Ioi hh0.ge hh1
  let g : ℝ → ℝ := fun t ↦ if t = 1 then α else (h t - 1) / (t - 1)
  have hg1 : g 1 = α := ite_eq_left rfl
  have hg {t : ℝ} (ht : t ≠ 1) : g t = (h t - 1) / (t - 1) := ite_eq_right ht
  -- `g` is continuous at `0`, so both functions remain operator monotone on `[0, ∞)`
  have hgcont : ContinuousOn g (Set.Ici 0) := by
    intro t ht
    rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht
    · refine ((hcont0.sub continuousWithinAt_const).div
        (continuousWithinAt_id.sub continuousWithinAt_const) (by norm_num)).congr_of_eventuallyEq
        ?_ (hg zero_ne_one)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht using hg ht.ne
    · have h1 : ContinuousAt (fun s ↦ 1 - (1 - g s)) t :=
        (hL.continuousOn_Ioi_of_Ioi.continuousAt (Ioi_mem_nhds ht)).const_sub 1
      rw [show (fun s ↦ 1 - (1 - g s)) = g from funext fun s ↦ sub_sub_cancel _ _] at h1
      exact h1.continuousWithinAt
  have hL' := hL.Ici_of_Ioi_continuousOn (continuousOn_const.sub hgcont)
  have hR' := hR.Ici_of_Ioi_continuousOn (continuousOn_id.mul hgcont)
  refine ⟨α, ⟨?_, ?_⟩, hL', hR'⟩
  · simpa using hR'.monotoneOn Set.self_mem_Ici (Set.mem_Ici.mpr zero_le_one) zero_le_one
  · simpa [hh0] using hL'.monotoneOn Set.self_mem_Ici (Set.mem_Ici.mpr zero_le_one) zero_le_one

end HansenSplitting

end Matrix
