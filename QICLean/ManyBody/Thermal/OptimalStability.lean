/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.CorrelationStability
public import QICLean.ManyBody.Thermal.GibbsStability
import QICLean.ManyBody.Thermal.BondResponse
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# The optimal dimension-free moduli of thermal stability

The same finite cyclic examples simultaneously test Gibbs perturbation
and thermal decoupling bounds. Limits are taken only in the degeneracies
at a fixed temperature. The upper bounds allow noncommuting terms.
-/

@[expose] public section

open Matrix Finset ManyBody.GlobalMarkov
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {R β c : ℝ}

private theorem sharp_distance
    (h : ∀ (n : ℕ) [NeZero n] (H : Matrix (Fin 2 → ZMod n) (Fin 2 → ZMod n) ℂ),
      H.IsHermitian → ‖H‖ = 1 →
      productOfMarginals (X := fun _ : Fin 2 ↦ ZMod n) (gibbsState β H) {0} {0}ᶜ =
        gibbsState β 0 → traceNorm (gibbsState β 0 - gibbsState β H) ≤ c) :
    2 * Real.tanh (|β| / 2) ≤ c := by
  obtain ⟨p, hp, he⟩ := Real.exists_binaryTilt_sub_eq_tanh β
  rw [← Real.abs_tanh_half, ← he]
  refine Real.le_of_rational_degeneracies (f := fun p ↦ 2 * |Real.binaryTilt p (2 * β) - p|)
    hp (continuousAt_const.mul ((Real.continuousAt_binaryTilt hp _).sub continuousAt_id).abs) ?_
  intro n m inst hm
  obtain ⟨H, hh, hn, hτ, hd, _⟩ := SumBond.exists_response β n m hm
  rw [← hd, hτ]
  exact h n H hh hn hτ

private theorem sharp_reverse
    (h : ∀ (n : ℕ) [NeZero n] (H : Matrix (Fin 2 → ZMod n) (Fin 2 → ZMod n) ℂ),
      H.IsHermitian → ‖H‖ = 1 →
      productOfMarginals (X := fun _ : Fin 2 ↦ ZMod n) (gibbsState β H) {0} {0}ᶜ =
        gibbsState β 0 → quantumRelativeEntropy (gibbsState β 0) (gibbsState β H) ≤ c) :
    Real.logSpecht (2 * |β|) ≤ c := by
  obtain ⟨q, hq, he⟩ := Real.exists_binaryTiltInformation_eq_logSpecht_abs (-(2 * β))
  rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
  let p := Real.binaryTilt q (-(2 * β))
  have hp := Real.binaryTilt_mem hq (-(2 * β))
  have heq : Real.binaryTilt p (2 * β) = q := by
    simpa only [neg_neg] using Real.binaryTilt_neg hq (-(2 * β))
  rw [← he, ← heq]
  refine Real.le_of_rational_degeneracies
    (f := fun p ↦ Real.binaryTiltInformation (Real.binaryTilt p (2 * β)) (-(2 * β)))
    hp ((Real.continuousAt_binaryTiltInformation
      (Real.binaryTilt_mem hp _) _).comp (f := fun x ↦ Real.binaryTilt x (2 * β))
        (Real.continuousAt_binaryTilt hp _)) ?_
  intro n m inst hm
  obtain ⟨H, hh, hn, hτ, _, _, hd⟩ := SumBond.exists_response β n m hm
  rw [← hd, hτ]
  exact h n H hh hn hτ

/-- **Best universal perturbation modulus in trace norm.** -/
theorem GlobalMarkov.traceNorm_gibbsState_sub_bound_iff (hR : 0 ≤ R) :
    (∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
      (β γ : ℝ) (H K : Matrix n n ℂ),
      H.IsHermitian → K.IsHermitian → ‖γ • K - β • H‖ ≤ R →
        traceNorm (gibbsState β H - gibbsState γ K) ≤ c) ↔ 2 * Real.tanh (R / 2) ≤ c := by
  constructor
  · intro h
    rw [← abs_of_nonneg hR]
    refine sharp_distance (β := R) fun n _ H hh hn _ ↦
      h _ R R 0 H isHermitian_zero hh ?_
    rw [smul_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, hn, mul_one]
  intro h n _ _ _ β γ H K hH hK hd
  have hu := traceNorm_gibbsState_sub_le_tanh hH hK β γ 0
  rw [zero_smul, sub_zero] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_left (Real.strictMono_tanh.monotone
    (div_le_div_of_nonneg_right hd (by norm_num))) (by norm_num)).trans h)

/-- **Best universal perturbation modulus in relative entropy.** -/
theorem GlobalMarkov.quantumRelativeEntropy_gibbsState_bound_iff (hR : 0 ≤ R) :
    (∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
      (β γ : ℝ) (H K : Matrix n n ℂ),
      H.IsHermitian → K.IsHermitian → ‖γ • K - β • H‖ ≤ R →
        quantumRelativeEntropy (gibbsState β H) (gibbsState γ K) ≤ c) ↔
      Real.logSpecht (2 * R) ≤ c := by
  constructor
  · intro h
    rw [← abs_of_nonneg hR]
    refine sharp_reverse (β := R) fun n _ H hh hn _ ↦
      h _ R R 0 H isHermitian_zero hh ?_
    rw [smul_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, hn, mul_one]
  intro h n _ _ _ β γ H K hH hK hd
  have hu := quantumRelativeEntropy_gibbsState_le_logSpecht hH hK β γ 0
  rw [zero_smul, sub_zero] at hu
  exact hu.trans ((Real.logSpecht_mono (by positivity) (by gcongr)).trans h)

/-- **Best thermal distance to independence** for a unit crossing interaction. -/
theorem traceNorm_productOfMarginals_gibbsState_bound_iff :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (X : V → Type)
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
      (A : Finset V) (L R H K : Matrix (Config X) (Config X) ℂ),
      L ∈ supportedOperators X A → R ∈ supportedOperators X Aᶜ →
      H.IsHermitian → H = L + K + R → K.IsHermitian → ‖K‖ ≤ 1 →
        traceNorm (productOfMarginals (gibbsState β H) A Aᶜ - gibbsState β H) ≤ c) ↔
      2 * Real.tanh (|β| / 2) ≤ c := by
  constructor
  · intro h
    refine sharp_distance fun n _ H hh hn hτ ↦ ?_
    rw [← hτ]
    exact h (Fin 2) (fun _ ↦ ZMod n) {0} 0 0 H H (zero_mem _) (zero_mem _)
      hh (by simp) hh hn.le
  intro h V _ _ X _ _ _ A L R H K hL hR hH he _ hn
  have hu := traceNorm_productOfMarginals_sub_gibbsState_le_tanh hL hR hH he β hn
  rw [mul_one] at hu
  exact hu.trans h

/-- **Best reverse relative entropy** of the product of the marginals
relative to the joint Gibbs state, with a unit coupling. -/
theorem quantumRelativeEntropy_productOfMarginals_bound_iff :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (X : V → Type)
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
      (A : Finset V) (L R H K : Matrix (Config X) (Config X) ℂ),
      L ∈ supportedOperators X A → R ∈ supportedOperators X Aᶜ →
      H.IsHermitian → H = L + K + R → K.IsHermitian → ‖K‖ ≤ 1 →
        quantumRelativeEntropy (productOfMarginals (gibbsState β H) A Aᶜ) (gibbsState β H) ≤ c) ↔
      Real.logSpecht (2 * |β|) ≤ c := by
  constructor
  · intro h
    refine sharp_reverse fun n _ H hh hn hτ ↦ ?_
    rw [← hτ]
    exact h (Fin 2) (fun _ ↦ ZMod n) {0} 0 0 H H (zero_mem _) (zero_mem _)
      hh (by simp) hh hn.le
  intro h V _ _ X _ _ _ A L R H K hL hR hH he hK hn
  have hu := quantumRelativeEntropy_productOfMarginals_le_logSpecht hL hR hH he β hK 0
  rw [zero_smul, sub_zero] at hu
  have hw := mul_le_of_le_one_right (abs_nonneg β) hn
  exact hu.trans ((Real.logSpecht_mono (by positivity)
    (mul_le_mul_of_nonneg_left hw (by norm_num))).trans h)

end ManyBody
