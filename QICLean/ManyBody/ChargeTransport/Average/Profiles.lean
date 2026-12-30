/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Average.Torus
public import QICLean.ManyBody.Dynamics.Propagation.AveragedEnvelope
public import QICLean.ManyBody.Dynamics.Propagation.TruncatedGrowth
import Mathlib.Tactic.Ring

/-!
# Optimized errors at both boundaries of a torus

Use the truncated strength and volume-averaged tail at all positive
cutoffs. There is no uniform propagation assumption on the full
interaction. The local bound works on any finite graph.
-/

public section

open Matrix Set Real
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section Local

variable {f g : ℕ → ℝ}
variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
    {G : SimpleGraph V} {S : Finset V} {L d l K : ℕ} {t : ℝ}

variable [Fintype V] {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {A : Matrix (Config X) (Config X) ℂ}

theorem HasAveragedBound.tail_le {a : ι → ℝ} (h : HasAveragedBound G T a f g)
    (hv : (Fintype.card V : ℝ) ≤ (L : ℝ) ^ d) (hK : 0 < K) :
    diameterTail G T a K ≤ (L : ℝ) ^ d * |f K| :=
  (h.tail K hK).trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hv (abs_nonneg _)))

theorem HasAveragedBound.strength_le {a : ι → ℝ} (h : HasAveragedBound G T a f g)
    (hK : 0 < K) (x : V) : truncatedStrength G T a K x ≤ |g K| :=
  (h.strength K hK x).trans (le_abs_self _)

/-- Each observable can optimize over all positive cutoffs,
independently of the strip width and the other observables. -/
theorem norm_propagator_sub_regionExpectation_le_averaged
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hc : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hU₀ : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    (hv : (Fintype.card V : ℝ) ≤ (L : ℝ) ^ d)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, HasAveragedBound G T (Φ s).multiWeight f g)
    (hA : A ∈ supportedOperators X S) (l : ℕ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t - regionExpectation (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
      ‖A‖ * S.card * (2 * t * averagedEnvelope d 0 f g L (l + 1)) := by
  have ht₀ := ht.1
  rw [← mul_assoc]
  refine le_mul_averagedEnvelope (by positivity) fun K hK ↦ ?_
  refine (norm_propagator_sub_regionExpectation_le_of_diameterTail hH hc hU₀ hU
    hK (abs_nonneg (g K)) (fun s hs ↦ (hb s hs).strength_le hK)
    (fun s hs ↦ (hb s ⟨hs.1, hs.2.trans ht.2⟩).tail_le hv hK) hA l ht).trans ?_
  simp only [averagedCost, pow_zero, one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (cutoffPropagation_le_mul K |g K| ht (l + 1))) (by positivity)) (le_of_eq ?_)
  ring

end Local

private theorem current_cost {t b η P : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ b)
    (hη : 0 ≤ η) (hp : 0 ≤ P) :
    2 * (exp 1 * b * (t * P) + (1 + 2 * b * t) * η) ≤
      (1 + 2 * exp 1 * b) * (P + 2 * η) := by
  rw [mul_add, mul_add (1 + _)]
  refine add_le_add ?_ ?_
  · have htP := mul_le_of_le_one_left hp ht.2
    rw [add_mul, one_mul, mul_assoc 2 (exp 1), ← mul_assoc 2 (exp 1 * b)]
    exact (mul_le_mul_of_nonneg_left htP (by positivity : 0 ≤ 2 * (exp 1 * b))).trans
      (le_add_of_nonneg_left hp)
  · rw [mul_left_comm 2]
    have ht' := ht.2.trans (Real.one_le_exp zero_le_one)
    have ht₀ := ht.1
    have h : 2 * b * t ≤ 2 * exp 1 * b := by
      rw [mul_right_comm 2 (exp 1)]
      gcongr
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl h) (by positivity)

variable {d L w K : ℕ} {m b M t α δ ε η : ℝ} {j : Fin d}

variable [NeZero L] {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset (Fin d → ZMod L)}
  {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}

variable {Φ : ℝ → Interaction X T} {U : ℝ → Matrix (Config X) (Config X) ℂ}
  {Ua : ZMod L → ℝ → Matrix (Config X) (Config X) ℂ}
variable {f g : ℕ → ℝ}

/-- Joint optimized locality, transport and current estimates.
Transport starts at zero, so its error has an extra factor of time. -/
theorem IsChargeDrive.torus_of_averagedStrength
    (hΦ : IsChargeDrive Φ q U) (j : Fin d) (hw : w + w < L / 2)
    (hm : ∀ v, ‖q v‖ ≤ m)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1,
      HasAveragedBound (torusGraph d L) T (Φ s).multiWeight f g)
    (hUa : ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
      IsRegionalFlow Φ (torusStrip j a w) (Ua a))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasStripBounds Φ q U Ua j w t
      (fun l ↦ 2 * t * averagedEnvelope d 0 f g L (l + 1))
      (m * (L : ℝ) ^ d * t * averagedEnvelope d 0 f g L (w + 1))
      (m * (L : ℝ) ^ d * averagedEnvelope d 1 f g L (w + 1)) := by
  have hm₀ := (norm_nonneg _).trans (hm 0)
  have ht₀ := ht.1
  have hv := (card_torus_sites d L).le
  have h (K : ℕ) (hK : 0 < K) := hΦ.torus_of_diameterTail j hw hm hK
    (abs_nonneg (g K)) (fun s hs ↦ (hb s hs).strength_le hK)
    (fun s hs ↦ (hb s ⟨hs.1, hs.2.trans ht.2⟩).tail_le hv hK) hUa ht
  refine ⟨fun _ _ hA l ↦ norm_propagator_sub_regionExpectation_le_averaged
    hΦ.hermitian hΦ.continuous hΦ.zero hΦ.deriv hv hb hA l ht, ?_, ?_⟩
  · refine le_mul_averagedEnvelope (by positivity) fun K hK ↦ (h K hK).increment.trans ?_
    simp only [averagedCost, pow_zero, one_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (cutoffPropagation_le_mul K |g K| ht (w + 1)) le_rfl) (by positivity)) (le_of_eq ?_)
    ring
  intro a ha
  refine le_mul_averagedEnvelope (by positivity) fun K hK ↦ ((h K hK).current a ha).trans ?_
  simp only [averagedCost, pow_one]
  rw [mul_assoc 2 m, mul_assoc 2, mul_left_comm 2 (m * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc := current_cost ht (abs_nonneg (g K)) (by positivity : 0 ≤ (L : ℝ) ^ d * |f K|)
    (cutoffPropagation_nonneg K (abs_nonneg (g K)) zero_le_one (w + 1))
  rw [← mul_assoc 2 (_ ^ d : ℝ)] at hc
  refine le_trans ?_ hc
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (cutoffPropagation_le_mul K |g K| ht (w + 1))
      (by positivity)) le_rfl) zero_le_two

end ManyBody
