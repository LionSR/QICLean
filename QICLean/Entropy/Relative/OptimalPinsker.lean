/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Relative.SymmetricPinsker
public import QICLean.Entropy.Relative.PinskerCurve
import QICLean.Analysis.TraceNorm.Diagonal

/-!
# Optimal Pinsker curves

At every fixed trace norm below two the smallest possible relative
entropy is the Legendre transform of the log Specht ratio. The extremum
is attained on a faithful commuting qubit pair. A second pair attains
the lower bound on the sum of forward and reverse divergences.
-/

@[expose] public section

open Real Set
open scoped Matrix ComplexOrder

/-- The exponential tilt at the optimal reference probability achieves
the binary affine bound. -/
theorem binaryRelativeEntropy_spechtTilt {w : ℝ} (hw : 0 < w) :
    binaryRelativeEntropy (spechtTilt w) (spechtWeight w) =
      w * (spechtTilt w - spechtWeight w) - logSpecht w := by
  obtain ⟨hb, _, _, hz, hc⟩ := spechtWeight_spec hw
  have hp := (binaryPartition_pos (Ioo_subset_Icc_self hb) w).trans_eq hz
  have ha : spechtTilt w / spechtWeight w = exp w / expSecant w := by
    rw [spechtTilt]
    field_simp [hb.1.ne']
  have hq : (1 - spechtTilt w) / (1 - spechtWeight w) = (expSecant w)⁻¹ := by
    rw [hc]
    field_simp [sub_ne_zero.mpr hb.2.ne']
  rw [binaryRelativeEntropy, ha, hq, log_inv, log_div (exp_pos _).ne' hp.ne',
    log_exp, ← log_binaryPartition_spechtWeight hw, hz]
  ring

namespace Matrix

/-- A binary distribution as a diagonal qubit state. -/
noncomputable def binaryState (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun i ↦ ((![a, 1 - a] i : ℝ) : ℂ)

/-- Faithfulness of the interior of the binary simplex. -/
theorem binaryState_posDef {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    (binaryState a).PosDef := by
  rw [binaryState, posDef_diagonal_iff]
  intro i
  apply Complex.zero_lt_real.mpr
  fin_cases i
  · exact ha.1
  · exact sub_pos.mpr ha.2

@[simp]
theorem trace_binaryState (a : ℝ) : (binaryState a).trace = 1 := by
  simp [binaryState, trace_diagonal, Fin.sum_univ_two]

/-- Exact preservation of twice the difference. -/
theorem traceNorm_binaryState_sub (a b : ℝ) :
    traceNorm (binaryState a - binaryState b) = 2 * |a - b| := by
  rw [binaryState, binaryState, diagonal_sub, traceNorm_diagonal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  rw [show 1 - a - (1 - b) = b - a by ring, abs_sub_comm b a, two_mul]

/-- Binary relative entropy on the interior of the simplex. -/
theorem quantumRelativeEntropy_binaryState {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    quantumRelativeEntropy (binaryState a) (binaryState b) = binaryRelativeEntropy a b := by
  rw [binaryState, binaryState, quantumRelativeEntropy_diagonal_ofReal,
    Fin.sum_univ_two, binaryRelativeEntropy, log_div ha.1.ne' hb.1.ne',
    log_div (sub_pos.mpr ha.2).ne' (sub_pos.mpr hb.2).ne']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub]

/-- The kernel of a faithful state is contained in the kernel of every matrix. -/
theorem PosDef.ker_le_any {n : Type*} [Fintype n] {σ : Matrix n n ℂ}
    (hs : σ.PosDef) (ρ : Matrix n n ℂ) (v : n → ℂ) (hv : σ *ᵥ v = 0) : ρ *ᵥ v = 0 := by
  rw [show v = 0 from hs.mulVec_injective (hv.trans (mulVec_zero _).symm), mulVec_zero]

variable {d c : ℝ}

/-- Interior binary distributions giving the exact Vajda curve. -/
theorem exists_binary_pinsker_extremizer (hd : d ∈ Ico (0 : ℝ) 2) :
    ∃ a b : ℝ, a ∈ Ioo (0 : ℝ) 1 ∧ b ∈ Ioo (0 : ℝ) 1 ∧ a - b = d / 2 ∧
      binaryRelativeEntropy a b = vajda d := by
  rcases hd.1.eq_or_lt with h | h
  · subst d
    have hp : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    exact ⟨_, _, hp, hp, by norm_num, by norm_num [binaryRelativeEntropy]⟩
  obtain ⟨w, hw, he⟩ := exists_spechtTilt_sub_eq
    (show d / 2 ∈ Ioo (0 : ℝ) 1 from ⟨by positivity, by linarith [hd.2]⟩)
  obtain ⟨hb, ha, _, _, _⟩ := spechtWeight_spec hw
  have ht : 0 < w / 2 := by positivity
  have hk : spechtResponse (w / 2) = d := by
    rw [spechtResponse, ← spechtTilt_deriv ht, show 2 * (w / 2) = w by ring, he]
    ring
  refine ⟨_, _, ha, hb, he, ?_⟩
  rw [binaryRelativeEntropy_spechtTilt hw, vajda_eq ht.le hk, he, show 2 * (w / 2) = w by ring]
  ring

/-- At every trace norm `d < 2` a faithful commuting qubit pair realizes
the minimum relative entropy. -/
theorem exists_qubit_pinsker_extremizer (hd : d ∈ Ico (0 : ℝ) 2) :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosDef ∧ ρ.trace = 1 ∧ σ.PosDef ∧ σ.trace = 1 ∧
      Commute ρ σ ∧ traceNorm (ρ - σ) = d ∧ quantumRelativeEntropy ρ σ = vajda d := by
  obtain ⟨a, b, ha, hb, he, h⟩ := exists_binary_pinsker_extremizer hd
  refine ⟨_, _, binaryState_posDef ha, trace_binaryState _,
    binaryState_posDef hb, trace_binaryState _, ?_, ?_,
    (quantumRelativeEntropy_binaryState ha hb).trans h⟩
  · rw [Commute, SemiconjBy, binaryState, binaryState, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  rw [traceNorm_binaryState_sub, he, abs_of_nonneg (by linarith [hd.1])]
  ring

/-- **Optimal quantum Pinsker inequality.** A dimension-independent
lower bound at fixed trace norm holds exactly up to Vajda's function. -/
theorem quantumRelativeEntropy_lower_bound_iff (hd : d ∈ Ico (0 : ℝ) 2) :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ),
      ρ.PosSemidef → ρ.trace = 1 → σ.PosSemidef → σ.trace = 1 →
      (∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) →
      traceNorm (ρ - σ) = d → c ≤ quantumRelativeEntropy ρ σ) ↔ c ≤ vajda d := by
  constructor
  · intro h
    obtain ⟨ρ, σ, hr, htr, hs, hts, _, he, he'⟩ := exists_qubit_pinsker_extremizer hd
    exact (h _ ρ σ hr.posSemidef htr hs.posSemidef hts (hs.ker_le_any ρ) he).trans_eq he'
  rintro h n _ _ ρ σ hr htr hs hts hk rfl
  exact h.trans (vajda_le_quantumRelativeEntropy hr htr hs hts hk)

private theorem sym_binary (hd : d ∈ Ico (0 : ℝ) 2) :
    binaryRelativeEntropy ((1 + d / 2) / 2) ((1 - d / 2) / 2) = d * artanh (d / 2) := by
  have ha : 0 < 1 + d / 2 := by linarith [hd.1]
  have hb : 0 < 1 - d / 2 := by linarith [hd.2]
  rw [binaryRelativeEntropy, show 1 - (1 + d / 2) / 2 = (1 - d / 2) / 2 by ring,
    show 1 - (1 - d / 2) / 2 = (1 + d / 2) / 2 by ring,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
    artanh_eq_half_log ⟨by linarith [hd.1], by linarith [hd.2]⟩,
    log_div ha.ne' hb.ne', log_div hb.ne' ha.ne']
  ring

/-- A faithful two-level example realizes the symmetric Pinsker bound
with the same value for both relative entropies. -/
theorem exists_qubit_symmetric_pinsker_extremizer (hd : d ∈ Ico (0 : ℝ) 2) :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosDef ∧ ρ.trace = 1 ∧ σ.PosDef ∧ σ.trace = 1 ∧
      traceNorm (ρ - σ) = d ∧ quantumRelativeEntropy ρ σ = d * artanh (d / 2) ∧
      quantumRelativeEntropy σ ρ = d * artanh (d / 2) := by
  have ha : (1 + d / 2) / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hd.1, hd.2]
  have hb : (1 - d / 2) / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hd.1, hd.2]
  refine ⟨_, _, binaryState_posDef ha, trace_binaryState _, binaryState_posDef hb,
    trace_binaryState _, ?_, ?_, ?_⟩
  · rw [traceNorm_binaryState_sub, show (1 + d / 2) / 2 - (1 - d / 2) / 2 = d / 2 by ring,
      abs_of_nonneg (by linarith [hd.1])]
    ring
  · rw [quantumRelativeEntropy_binaryState ha hb, sym_binary hd]
  rw [quantumRelativeEntropy_binaryState hb ha, ← sym_binary hd,
    binaryRelativeEntropy, binaryRelativeEntropy,
    show 1 - (1 + d / 2) / 2 = (1 - d / 2) / 2 by ring,
    show 1 - (1 - d / 2) / 2 = (1 + d / 2) / 2 by ring, add_comm]

end Matrix
