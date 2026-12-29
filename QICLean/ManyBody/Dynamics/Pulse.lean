/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.WeakLink
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.ProjectedEvolution
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite schedules with a constraint on each Hamiltonian

The same time-dependent model can implement a gate on one edge or many
simultaneous interactions. A schedule records exactly the final matrix and
the elapsed time. Its realization is a Lipschitz unitary path.

* `pulse_on_pair` gives a rotation on two exchanged vectors.
* `Schedule.adjoint` reverses a control under symmetric constraints.
* `Schedule.exists_control` and `PulseControl.isEvolution` produce the dynamical
  witnesses used for signalling bounds.
-/

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

namespace ManyBody.WeakLink

variable {n : Type*} [DecidableEq n]

/-- The time-t exponential of i times a real multiple of a Hermitian involution. -/
noncomputable def involutionPulse (S : Matrix n n ℂ) (j t : ℝ) : Matrix n n ℂ :=
  Real.cos (j * t) • (1 : Matrix n n ℂ) + Real.sin (j * t) • (Complex.I • S)

/-- A quarter turn realizes the involution up to a global phase. -/
theorem involutionPulse_quarter (S : Matrix n n ℂ) {j : ℝ} (hj : 0 < j) :
    involutionPulse S j (Real.pi / 2 * j⁻¹) = Complex.I • S := by
  simp [involutionPulse, show j * (Real.pi / 2 * j⁻¹) = Real.pi / 2 by field_simp]

variable [Fintype n]

/-- A Hamiltonian exchanging two vectors with strength j effects an exact
rotation on their span. No normalization or independence is required. -/
theorem pulse_on_pair {H : Matrix n n ℂ} {φ ψ : n → ℂ} {j : ℝ}
    (hφ : H *ᵥ φ = j • ψ) (hψ : H *ᵥ ψ = j • φ) (t : ℝ) :
    H.hermitianUnitaryPath t *ᵥ φ = Real.cos (j * t) • φ +
      Real.sin (j * t) • (Complex.I • ψ) := by
  have hp : H *ᵥ (φ + ψ) = (j : ℂ) • (φ + ψ) := by
    rw [mulVec_add, hφ, hψ, Complex.coe_smul, smul_add, add_comm]
  have hm : H *ᵥ (φ - ψ) = ((-j : ℝ) : ℂ) • (φ - ψ) := by
    rw [mulVec_sub, hφ, hψ, Complex.coe_smul, neg_smul, smul_sub, neg_sub]
  have he := congrArg₂ (· + ·) (SpectralFilter.hermitianUnitaryPath_mulVec hp t)
    (SpectralFilter.hermitianUnitaryPath_mulVec hm t)
  rw [← mulVec_add, show φ + ψ + (φ - ψ) = (2 : ℂ) • φ by rw [two_smul]; abel,
    mulVec_smul] at he
  refine (smul_right_inj (show (2 : ℂ) ≠ 0 by norm_num)).mp (he.trans ?_)
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, mul_neg, Complex.cos_neg,
    Complex.sin_neg, mul_comm (t : ℂ), ← Complex.ofReal_mul, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, two_smul]
  simp only [add_smul, smul_add, smul_sub, neg_mul, neg_smul, mul_smul, Complex.coe_smul]
  abel

/-- Closed form of the exponential for an involution. -/
theorem path_involution {S : Matrix n n ℂ} (hs : S * S = 1) (j t : ℝ) :
    (j • S).hermitianUnitaryPath t = involutionPulse S j t := by
  apply Matrix.mulVec_injective
  funext φ
  rw [involutionPulse, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, smul_mulVec]
  exact pulse_on_pair (smul_mulVec j S φ) (by rw [smul_mulVec, mulVec_mulVec, hs, one_mulVec]) t

/-- A pulse with a Hermitian involution is unitary. -/
theorem involutionPulse_mem_unitary {S : Matrix n n ℂ} (hs : S.IsHermitian) (hs' : S * S = 1)
    (j t : ℝ) : involutionPulse S j t ∈ unitary (Matrix n n ℂ) := by
  rw [← path_involution hs']
  exact SpectralFilter.hermitianUnitaryPath_mem_unitary (hs.smul (IsSelfAdjoint.all _)) t

/-- A Lipschitz unitary path starting at the identity. Almost every instant
has a generator obeying the constraint P. -/
structure PulseControl (P : Matrix n n ℂ → Prop) (T : ℝ) (U : ℝ → Matrix n n ℂ) : Prop where
  /-- Initial condition. -/
  start : U 0 = 1
  /-- Lipschitz continuity on the time interval. -/
  lip : ∃ K, LipschitzOnWith K U (Icc 0 T)
  /-- Unitarity. -/
  unitary : ∀ t ∈ Icc 0 T, U t ∈ _root_.unitary (Matrix n n ℂ)
  /-- Local equation with a generator satisfying P. -/
  generator : ∀ᵐ t, t ∈ Icc 0 T → ∃ H : Matrix n n ℂ, P H ∧
    HasDerivAt U (Complex.I • (H * U t)) t

variable {P : Matrix n n ℂ → Prop} {T τ : ℝ} {U : ℝ → Matrix n n ℂ} {H : Matrix n n ℂ}

/-- Append a constant Hamiltonian of arbitrary nonnegative duration. -/
theorem PulseControl.append (hU : PulseControl P T U) (hT : 0 ≤ T)
    (hp : P H) (hs : H.IsHermitian) (hτ : 0 ≤ τ) :
    ∃ W, PulseControl P (T + τ) W ∧ W (T + τ) = H.hermitianUnitaryPath τ * U T := by
  let t := T + τ
  let R (r : ℝ) := H.hermitianUnitaryPath (r - T) * U T - U T
  let W (r : ℝ) := U (min r T) + R (max r T)
  have hTt : T ≤ t := le_add_of_nonneg_right (by positivity)
  have hleft {r : ℝ} (hr : r ≤ T) : W r = U r := by
    simp [W, R, min_eq_left hr, max_eq_right hr]
  have hright {r : ℝ} (hr : T ≤ r) : W r = H.hermitianUnitaryPath (r - T) * U T := by
    simp [W, R, min_eq_right hr, max_eq_left hr]
  have hW : ∃ K, LipschitzOnWith K W (Icc 0 t) := by
    have hR : ContDiff ℝ 1 R := by
      have hd := H.contDiff_hermitianUnitaryPath 1
      exact ((hd.comp (contDiff_id.sub contDiff_const)).mul contDiff_const).sub contDiff_const
    obtain ⟨K, hk⟩ := hU.lip
    obtain ⟨L, hl'⟩ := hR.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc T t)
      isCompact_Icc
    have hf : MapsTo (fun r : ℝ ↦ min r T) (Icc 0 t) (Icc 0 T) :=
      fun _ hr ↦ ⟨le_min hr.1 hT, min_le_right _ _⟩
    have hg : MapsTo (fun r : ℝ ↦ max r T) (Icc 0 t) (Icc T t) :=
      fun _ hr ↦ ⟨le_max_right _ _, max_le hr.2 hTt⟩
    exact ⟨_, (hk.comp (LipschitzWith.id.min_const T).lipschitzOnWith hf).add
      (hl'.comp (LipschitzWith.id.max_const T).lipschitzOnWith hg)⟩
  refine ⟨W, ?_, ?_⟩
  · refine ⟨(hleft hT).trans hU.start, hW, ?_, ?_⟩
    · intro r hr
      rcases le_total r T with h | h
      · rw [hleft h]
        exact hU.unitary _ ⟨hr.1, h⟩
      rw [hright h]
      exact mul_mem (SpectralFilter.hermitianUnitaryPath_mem_unitary hs _)
        (hU.unitary _ ⟨hT, le_rfl⟩)
    · have hn : ∀ᵐ r : ℝ, r ≠ T := by
        rw [ae_iff]
        simp
      filter_upwards [hU.generator, hn] with r hr hn' hrt
      rcases lt_or_gt_of_ne hn' with h | h
      · obtain ⟨A, he, hd⟩ := hr ⟨hrt.1, h.le⟩
        refine ⟨A, he, ?_⟩
        rw [hleft h.le]
        exact hd.congr_of_eventuallyEq
          ((gt_mem_nhds h).mono fun _ hu ↦ hleft (le_of_lt hu))
      refine ⟨H, hp, ?_⟩
      have hd' : HasDerivAt H.hermitianUnitaryPath
          (Complex.I • (H * H.hermitianUnitaryPath (r - T))) (r - T) := by
        rw [← smul_mul_assoc]
        exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H) _
      have hd := (hd'.scomp r
        ((hasDerivAt_id' r).sub_const T)).mul_const (U T)
      rw [hright h.le]
      simp only [one_smul, smul_mul_assoc, mul_assoc] at hd ⊢
      exact hd.congr_of_eventuallyEq
        ((lt_mem_nhds h).mono fun _ hu ↦ hright (le_of_lt hu))
  · change W t = _
    rw [hright hTt, show t - T = τ by unfold t; ring]

/-- The constant identity control has zero duration. -/
theorem PulseControl.zero (P : Matrix n n ℂ → Prop) :
    PulseControl P 0 (fun _ ↦ (1 : Matrix n n ℂ)) := by
  refine ⟨rfl, ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩, fun _ _ ↦ one_mem _, ?_⟩
  have hn : ∀ᵐ r : ℝ, r ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with r hr hrt
  exact (hr (le_antisymm hrt.2 hrt.1)).elim

/-- A finite product of exponential pulses. Only the currently active
Hamiltonian is tested against the constraint P. -/
inductive Schedule (P : Matrix n n ℂ → Prop) : ℝ → Matrix n n ℂ → Prop
  | nil : Schedule P 0 1
  | step {T τ : ℝ} {W H : Matrix n n ℂ} : Schedule P T W → P H → H.IsHermitian →
      0 ≤ τ → Schedule P (T + τ) (H.hermitianUnitaryPath τ * W)

namespace Schedule

variable {W R : Matrix n n ℂ}

/-- The duration is nonnegative. -/
theorem nonneg (h : Schedule P T W) : 0 ≤ T := by
  induction h with
  | nil => exact le_rfl
  | step _ _ _ ht ih => exact add_nonneg ih ht

/-- A single allowed pulse. -/
theorem single (hp : P H) (hs : H.IsHermitian) (ht : 0 ≤ T) :
    Schedule P T (H.hermitianUnitaryPath T) := by
  simpa only [zero_add, mul_one] using (Schedule.nil.step hp hs ht)

/-- Concatenate in time order, multiplying the endpoint matrices in reverse order. -/
theorem trans (h : Schedule P T W) (h' : Schedule P τ R) : Schedule P (T + τ) (R * W) := by
  induction h' with
  | nil => simpa only [add_zero, one_mul]
  | step _ hp hh ht ih =>
    rw [← add_assoc, mul_assoc]
    exact ih.step hp hh ht

/-- Reversing an allowed schedule takes the same time under sign-symmetric constraints. -/
theorem adjoint (h : Schedule P T W) (hp : ∀ H, P H → P (-H)) : Schedule P T Wᴴ := by
  induction h with
  | nil => rw [conjTranspose_one]; exact .nil
  | @step T τ W H _ hH hh ht ih =>
    have hs : (H.hermitianUnitaryPath τ)ᴴ = (-H).hermitianUnitaryPath τ := by
      rw [SpectralFilter.hermitianUnitaryPath_conjTranspose hh]
      simp only [hermitianUnitaryPath, neg_smul, smul_neg]
    rw [conjTranspose_mul, hs, add_comm]
    exact (single (hp H hH) hh.neg ht).trans ih

/-- Each schedule is realized by a Lipschitz control, including the specified final matrix. -/
theorem exists_control (h : Schedule P T W) :
    ∃ U, PulseControl P T U ∧ U T = W := by
  induction h with
  | nil => exact ⟨_, PulseControl.zero _, rfl⟩
  | step h hp hh ht ih =>
    obtain ⟨U, hu, rfl⟩ := ih
    exact hu.append h.nonneg hp hh ht

/-- The final operator is unitary. -/
theorem unitary (h : Schedule P T W) : W ∈ _root_.unitary (Matrix n n ℂ) := by
  obtain ⟨U, hu, rfl⟩ := h.exists_control
  exact hu.unitary T ⟨h.nonneg, le_rfl⟩

end Schedule

/-- An instantaneous constraint implying all cut bounds suffices on a controlled path. -/
theorem PulseControl.isEvolution {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)] {p : V → ℕ} {J : ℕ → ℝ}
    {P : Matrix (Config X) (Config X) ℂ → Prop} {U : ℝ → Matrix (Config X) (Config X) ℂ}
    (h : PulseControl P T U) (ht : 0 ≤ T)
    (hp : ∀ H, P H → H.IsHermitian ∧ ∀ c, 0 < c → HasBond p c (J c) H) :
    IsEvolution p J T U := by
  obtain ⟨K, hk⟩ := h.lip
  refine ⟨LipschitzOnWith.absolutelyContinuousOnInterval (K := K) ?_, h.unitary, ?_⟩
  · rwa [uIcc_of_le ht]
  filter_upwards [h.generator] with t ht' hmem
  obtain ⟨H, hH, hd⟩ := ht' hmem
  exact ⟨H, (hp H hH).1, hd, (hp H hH).2⟩

end ManyBody.WeakLink
