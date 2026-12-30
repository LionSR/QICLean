/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.Pinsker
public import QICLean.Analysis.Real.VajdaConvexity

/-!
# Sharp trace-norm bounds on relative entropy

Finite relative entropy excludes trace norm two. On the entire
remaining interval Vajda's function and its explicit approximations
apply, without faithfulness of the reference.
-/

@[expose] public section

open Real Set
open scoped Matrix ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hσ : σ.PosSemidef) (hu : σ.trace = 1)
    (hs : ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0)

include hρ ht hσ hu hs

/-- The distance of two states of finite relative entropy is strictly
smaller than the diameter of state space. -/
theorem traceNorm_sub_lt_two_of_support : traceNorm (ρ - σ) < 2 := by
  obtain ⟨a, b, ha, hb, hd, h0, _⟩ := exists_binary_relativeEntropy hρ ht hσ hu hs
  rcases hb.1.eq_or_lt with he | he
  · linarith only [hd, he, h0 he.symm]
  linarith only [hd, ha.2, he]

/-- **Vajda's inequality** for quantum states with the finite-entropy
support condition. -/
theorem vajda_le_quantumRelativeEntropy :
    vajda (traceNorm (ρ - σ)) ≤ quantumRelativeEntropy ρ σ := by
  obtain ⟨t, h, he⟩ := exists_spechtResponse
    ⟨traceNorm_nonneg _, traceNorm_sub_lt_two_of_support hρ ht hσ hu hs⟩
  rw [vajda_eq h he]
  exact traceNorm_sub_mul_sub_logSpecht_le hρ ht hσ hu hs h

/-- The explicit high-order bound including the logarithmic tail. -/
theorem pinskerCurve_le_quantumRelativeEntropy :
    pinskerCurve (traceNorm (ρ - σ)) ≤ quantumRelativeEntropy ρ σ :=
  (pinskerCurve_le_vajda
    ⟨traceNorm_nonneg _, traceNorm_sub_lt_two_of_support hρ ht hσ hu hs⟩).trans
    (vajda_le_quantumRelativeEntropy hρ ht hσ hu hs)

/-- The twelfth-order polynomial estimate for all finite relative entropies. -/
theorem pinskerPoly_le_quantumRelativeEntropy :
    pinskerPoly (traceNorm (ρ - σ)) ≤ quantumRelativeEntropy ρ σ :=
  (pinskerPoly_le_pinskerCurve
    ⟨traceNorm_nonneg _, traceNorm_sub_lt_two_of_support hρ ht hσ hu hs⟩).trans
    (pinskerCurve_le_quantumRelativeEntropy hρ ht hσ hu hs)

omit hρ ht hσ hu hs in
/-- Weighted lower bound for an ensemble of pairs. The correction is
half the variance of the trace norms. -/
theorem vajda_mean_add_variance_le_sum_quantumRelativeEntropy
    {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {ρ σ : ∀ i, Matrix (n i) (n i) ℂ}
    (hr : ∀ i, (ρ i).PosSemidef) (htr : ∀ i, (ρ i).trace = 1)
    (hq : ∀ i, (σ i).PosSemidef) (htq : ∀ i, (σ i).trace = 1)
    (hk : ∀ i (v : n i → ℂ), σ i *ᵥ v = 0 → ρ i *ᵥ v = 0) :
    let d (i : ι) := traceNorm (ρ i - σ i)
    let m := ∑ i, w i * d i
    vajda m + (∑ i, w i * (d i - m) ^ 2) / 2 ≤ ∑ i, w i * quantumRelativeEntropy (ρ i) (σ i) := by
  have hd (i : ι) : traceNorm (ρ i - σ i) ∈ Ico (0 : ℝ) 2 :=
    ⟨traceNorm_nonneg _,
      traceNorm_sub_lt_two_of_support (hr i) (htr i) (hq i) (htq i) (hk i)⟩
  exact (vajda_mean_add_variance_le hw hs hd).trans
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (vajda_le_quantumRelativeEntropy (hr i) (htr i) (hq i) (htq i) (hk i)) (hw i))

end Matrix
