/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.SeparatorAreaLaw
public import QICLean.Entropy.Relative.Specht
import QICLean.Analysis.Real.BinaryTilt

/-!
# Thermal area laws with the exact width dependence

For a crossing interaction whose dimensionless spectral width is at
most `w`, Specht's ratio bounds the mutual information. This improves
both the linear and quadratic estimates, and is stable under changes
of energy origin. On a commuting model we charge this cost separately
at each site of a separator.
-/

@[expose] public section

open Finset Matrix ManyBody.GlobalMarkov SimpleGraph
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

section Cut

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A : Finset V}
    {L R H K ρ : Matrix (Config X) (Config X) ℂ} (hL : L ∈ supportedOperators X A)
    (hR : R ∈ supportedOperators X Aᶜ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (he : H = L + K + R) (β : ℝ)

include hL hR hH hK he

/-- Width bound with an explicit correction for departure from equilibrium. -/
theorem stateMutualInformation_le_logSpecht_add {l w : ℝ} (hw : 0 ≤ w)
    (hs : ∀ x ∈ spectrum ℝ (β • K), x ∈ Set.Icc l (l + w))
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤
      Real.logSpecht w + quantumRelativeEntropy ρ (gibbsState β H) +
        β * (K * (gibbsState β H - ρ)).trace.re := by
  have h := trace_change_sub_relativeEntropy_le_logSpecht (hK.smul (IsSelfAdjoint.all β))
    (productOfMarginals_posSemidef disjoint_compl_right (union_compl A) hρ)
    (trace_productOfMarginals disjoint_compl_right (union_compl A) ht)
    (gibbsState_posDef β hH) (gibbsState_trace β hH) hw hs
  rw [Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul] at h
  have hb := stateMutualInformation_add_relativeEntropy_eq disjoint_compl_right (union_compl A)
    hL hR hH he β hρ ht
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re] at h hb ⊢
  linarith only [h, hb]

/-- **Sharp thermal mutual information bound in terms of spectral width.** -/
theorem stateMutualInformation_gibbsState_le_logSpecht {l w : ℝ} (hw : 0 ≤ w)
    (hs : ∀ x ∈ spectrum ℝ (β • K), x ∈ Set.Icc l (l + w)) :
    stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) A Aᶜ ≤
      Real.logSpecht w := by
  simpa using stateMutualInformation_le_logSpecht_add hL hR hH hK he β hw hs
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH)

/-- Norm form. A bound `J` on the total crossing interaction gives width `2|β|J`. -/
theorem stateMutualInformation_gibbsState_le_logSpecht_of_norm {J : ℝ} (hJ : ‖K‖ ≤ J) :
    stateMutualInformation (gibbsState β H) (gibbsState_isHermitian β hH) A Aᶜ ≤
      Real.logSpecht (2 * (|β| * J)) := by
  have hj := (norm_nonneg _).trans hJ
  refine stateMutualInformation_gibbsState_le_logSpecht hL hR hH hK he β
    (l := -(|β| * J)) (by positivity) ?_
  intro x hx
  rw [show -(|β| * J) + 2 * (|β| * J) = |β| * J by ring]
  apply abs_le.mp
  refine (spectrum.norm_le_norm_of_mem hx).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hJ (abs_nonneg _)

end Cut

namespace Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {ι : Type*} [Fintype ι]
    {S : ι → Finset V} (Φ : Interaction X S) (hh : ∀ i, (Φ.term i).IsHermitian)
    {A U : Finset V}
    {J : ℝ} (hJ : ∀ x, Φ.bondStrength x ≤ J)
    (hc : Pairwise fun i j ↦ Commute (Φ.term i) (Φ.term j))
    (hs : ∀ i, S i ⊆ A \ U ∪ U ∨ S i ⊆ U ∪ (Aᶜ \ U))

include hh

/-- Sum the exact temperature costs over a separator. A noncommuting
system incurs at most the additional Markov gap. -/
theorem stateMutualInformation_le_logSpecht_sum_add_medGap (hs' :
    ∀ i, S i ⊆ A \ U ∪ U ∨ S i ⊆ U ∪ (Aᶜ \ U)) (β : ℝ) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
      (∑ x ∈ U, Real.logSpecht (2 * (|β| * Φ.bondStrength x))) +
        medGap (cut_tripartition A U) β Φ := by
  have hH := Φ.isHermitian_hamiltonian hh
  refine (stateMutualInformation_le_sum_add_mixedCMI (gibbsState_posSemidef β hH)
    (gibbsState_trace β hH) A U).trans (add_le_add ?_
      (gibbsState_mixedCMI_le_medGap (cut_tripartition A U) hh hs' β))
  refine sum_le_sum fun x _ ↦ ?_
  obtain ⟨K, hK, M, hM, he⟩ := Φ.exists_hamiltonian_eq_add_crossing {x}
  exact stateMutualInformation_gibbsState_le_logSpecht_of_norm hK hM hH
    (Φ.isHermitian_partialHamiltonian fun i _ ↦ hh i) he β le_rfl

include hc

include hs in
/-- Nonuniform sharp temperature dependence for commuting terms. -/
theorem stateMutualInformation_le_logSpecht_sum (β : ℝ) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
      ∑ x ∈ U, Real.logSpecht (2 * (|β| * Φ.bondStrength x)) := by
  have h := Φ.stateMutualInformation_le_logSpecht_sum_add_medGap hh hs β
  rwa [medGap_eq_zero_of_pairwise_commute (cut_tripartition A U) hh hs hc, add_zero] at h

include hJ

/-- Exact envelope using only the number of sites required by a graph separator. -/
theorem stateMutualInformation_le_logSpecht_of_separator {G : SimpleGraph V} {r k : ℕ}
    (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, G.edist x y ≤ r)
    (hsep : ∃ W : Finset V, IsGraphSeparated G (A \ W) (Aᶜ \ W) r ∧ W.card ≤ k)
    (hj : 0 ≤ J) (β : ℝ) :
    stateMutualInformation (gibbsState β Φ.hamiltonian)
        (gibbsState_isHermitian β (Φ.isHermitian_hamiltonian hh)) A Aᶜ ≤
      k * Real.logSpecht (2 * (|β| * J)) := by
  obtain ⟨W, hW, hk⟩ := hsep
  refine (Φ.stateMutualInformation_le_logSpecht_sum hh hc
    (fun i ↦ hW.support_split (hd i)) β).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
    (Real.logSpecht_nonneg (by positivity)))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x _ ↦ Real.logSpecht_mono ?_ ?_
  · have := Φ.bondStrength_nonneg x
    positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hJ x) (abs_nonneg _)) (by norm_num)

end Interaction

end ManyBody
