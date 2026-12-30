/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.JointAreaBound
public import QICLean.Analysis.Real.PairedArea
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Area law from paired cuts without commutativity

The cost depends only on sites of a separating set and ignores
one-site fields. At equilibrium the price per site is at most
three quarters of the squared field at every temperature.
The price retains a logarithmic saving at large fields.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
    {Φ : Interaction X S} {w : ι → ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

namespace Interaction.IsCouplingWeight

variable [∀ v, Nonempty (X v)] {ρ : Matrix (Config X) (Config X) ℂ}
    (hw : Φ.IsCouplingWeight w) (hH : Φ.hamiltonian.IsHermitian) (β : ℝ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
local notation "E" => quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)

include hw hH

include hρ ht in
/-- One-site mutual information with free-energy error. The coupling
norm is taken modulo local fields on either side of the site. -/
theorem single_site_information_le (x : V) :
    let t := |β| * siteCoupling S w x
    stateMutualInformation ρ hρ.isHermitian {x} {x}ᶜ ≤
      Real.logSpecht (2 * t) + E + t * √(2 * E) := by
  let t := |β| * siteCoupling S w x
  have hn : 0 ≤ t := mul_nonneg (abs_nonneg _) (siteCoupling_nonneg S w hw.nonneg x)
  obtain ⟨L, hL, R, hR, K, he, hk, hK⟩ := hw.split hH {x}
  have hu : |β| * ‖K‖ ≤ t := mul_le_mul_of_nonneg_left hK (abs_nonneg _)
  have hs : ∀ y ∈ spectrum ℝ (β • K), y ∈ Set.Icc (-t) (-t + 2 * t) := by
    intro y hy
    rw [show -t + 2 * t = t by ring]
    apply abs_le.mp
    refine (spectrum.norm_le_norm_of_mem hy).trans ?_
    rwa [norm_smul, Real.norm_eq_abs]
  refine (stateMutualInformation_le_logSpecht_add hL hR hH hk he β
    (show 0 ≤ 2 * t by positivity) hs hρ ht).trans (add_le_add le_rfl ?_)
  have hd : traceNorm (gibbsState β Φ.hamiltonian - ρ) ≤ √(2 * E) := by
    rw [traceNorm_sub_comm]
    exact Real.le_sqrt_of_sq_le (by
      linarith only [half_traceNorm_sq_le_relativeEntropy_gibbsState hH hρ ht β])
  have h := abs_re_trace_mul_sub_le ((gibbsState_trace β hH).trans ht.symm) K 0
  rw [zero_smul, sub_zero] at h
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg β)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hu hd (traceNorm_nonneg _) hn

variable {A U : Finset V} (hs : ∀ i, S i ⊆ A \ U ∪ U ∨ S i ⊆ U ∪ (Aᶜ \ U))
include hs

include hρ ht in
/-- **Adaptive noncommuting area law away from equilibrium.** The
field at each site can be bounded separately. Only the values on
the separator enter, with no degree or local dimension factor. -/
theorem stateMutualInformation_le_robustArea {b : V → ℝ}
    (hb : ∀ x ∈ U, |β| * siteCoupling S w x ≤ b x) :
    stateMutualInformation ρ hρ.isHermitian A Aᶜ ≤
      E + ∑ x ∈ U, Real.robustArea (b x) E := by
  let t (x : V) := |β| * siteCoupling S w x
  refine (hw.stateMutualInformation_le_adaptive hH β hρ ht (b := t) (fun _ ↦ le_rfl) hs).trans
    (add_le_add le_rfl (sum_le_sum fun x hx ↦ ?_))
  have hn : 0 ≤ t x := mul_nonneg (abs_nonneg _) (siteCoupling_nonneg S w hw.nonneg x)
  refine le_trans ?_ (Real.robustArea_mono hn (hb x hx) E)
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (add_le_add (hw.single_site_information_le hH β hρ ht x) le_rfl) zero_le_two)

/-- **Paired-cut area law.** No termwise Hermiticity or commutation
assumption. All fields away from the separator are unrestricted. -/
theorem stateMutualInformation_gibbsState_le_pairedArea {b : V → ℝ}
    (hb : ∀ x ∈ U, |β| * siteCoupling S w x ≤ b x) :
    stateMutualInformation (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A Aᶜ ≤
      ∑ x ∈ U, Real.pairedArea (b x) := by
  have h := hw.stateMutualInformation_le_robustArea hH β
    (gibbsState_posSemidef β hH) (gibbsState_trace β hH) hs hb
  refine h.trans ?_
  simp only [quantumRelativeEntropy_self, zero_add]
  exact sum_le_sum fun x hx ↦ (Real.robustArea_zero ((mul_nonneg (abs_nonneg β)
    (siteCoupling_nonneg S w hw.nonneg x)).trans (hb x hx))).le

/-- A dimension-free three-quarter constant at all temperatures,
with a sum of squares instead of the square of the boundary weight. -/
theorem stateMutualInformation_gibbsState_le_three_quarters :
    stateMutualInformation (gibbsState β Φ.hamiltonian) (gibbsState_isHermitian β hH) A Aᶜ ≤
      3 * β ^ 2 / 4 * ∑ x ∈ U, siteCoupling S w x ^ 2 := by
  refine (hw.stateMutualInformation_gibbsState_le_pairedArea hH β hs
    (b := fun x ↦ |β| * siteCoupling S w x) (fun _ _ ↦ le_rfl)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  refine ((Real.pairedArea_le_min (mul_nonneg (abs_nonneg β)
    (siteCoupling_nonneg S w hw.nonneg x))).trans (min_le_right _ _)).trans_eq ?_
  rw [mul_pow, sq_abs]
  ring

end Interaction.IsCouplingWeight

end ManyBody
