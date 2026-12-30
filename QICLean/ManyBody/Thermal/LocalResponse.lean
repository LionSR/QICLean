/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.CouplingBudget
public import QICLean.ManyBody.Thermal.QuadraticAreaLaw
public import QICLean.ManyBody.Thermal.RobustDecoupling
public import QICLean.Analysis.Real.ThermalArea

/-!
# Site-dependent response of a local interaction

The change in a term when a cut is decoupled can be estimated
using either side of its support, with the operator norm taken
modulo the separate regional algebras. The budgets are needed
only where a site is actually charged.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}
    {Φ : Interaction X S} {w : ι → ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- The empty cut has no correlations, including for singular states. -/
theorem productOfMarginals_empty {ρ : Matrix (Config X) (Config X) ℂ}
    (ht : ρ.trace = 1) : productOfMarginals ρ ∅ univ = ρ := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun M ↦ ?_
  exact trace_productOfMarginals_mul_right (by simp) (empty_union _) ht
    (by rw [supportedOperators_univ]; exact trivial)

/-- Dimensionless change of energy contributed by one matrix when a
state is replaced by the product of its marginals at a cut. -/
noncomputable def cutEnergyChange (β : ℝ) (ρ : Matrix (Config X) (Config X) ℂ)
    (A : Finset V) (K : Matrix (Config X) (Config X) ℂ) :=
  β * (K * (productOfMarginals ρ A Aᶜ - ρ)).trace.re

theorem cutEnergyChange_compl (β : ℝ) (ρ : Matrix (Config X) (Config X) ℂ)
    (A : Finset V) (K : Matrix (Config X) (Config X) ℂ) :
    cutEnergyChange β ρ Aᶜ K = cutEnergyChange β ρ A K := by
  rw [cutEnergyChange, cutEnergyChange, compl_compl, productOfMarginals_compl]

namespace Interaction.IsCouplingWeight

omit [Fintype ι] in
/-- The weighted cut controls every local energy difference. -/
theorem cutEnergyChange_le (hw : Φ.IsCouplingWeight w) (β : ℝ)
    {ρ : Matrix (Config X) (Config X) ℂ} (ht : ρ.trace = 1) (D : Finset V) (i : ι) :
    cutEnergyChange β ρ D (Φ.term i) ≤
      |β| * w i * traceNorm (productOfMarginals ρ D Dᶜ - ρ) := by
  obtain ⟨L, hL, R, hR, hK⟩ := hw i D
  have ht' := trace_productOfMarginals disjoint_compl_right (union_compl D) ht
  have hb := abs_re_trace_mul_sub_le (ht'.trans ht.symm) (Φ.term i - (L + R)) 0
  rw [zero_smul, sub_zero, trace_mul_comm, Matrix.mul_sub, Matrix.mul_add,
    Matrix.sub_mul _ _ L, Matrix.sub_mul _ _ R, trace_sub, trace_add, trace_sub, trace_sub,
    trace_productOfMarginals_mul_left disjoint_compl_right (union_compl D) ht hL,
    trace_productOfMarginals_mul_right disjoint_compl_right (union_compl D) ht hR,
    sub_self, sub_self, add_zero, sub_zero, trace_mul_comm] at hb
  refine (le_abs_self _).trans ?_
  unfold cutEnergyChange
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_right hK (traceNorm_nonneg _))) (abs_nonneg _)

variable [∀ v, Nonempty (X v)] {ρ : Matrix (Config X) (Config X) ℂ}
    (hw : Φ.IsCouplingWeight w) (hH : Φ.hamiltonian.IsHermitian) (β : ℝ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {b : V → ℝ}
    (hb : ∀ x, |β| * siteCoupling S w x ≤ b x)
local notation "E" => quantumRelativeEntropy ρ (gibbsState β Φ.hamiltonian)

include hw hH hρ ht hb

/-- A local cut can use a distinct field budget at each site. -/
theorem traceNorm_productOfMarginals_sub_le_sum (D : Finset V) :
    traceNorm (productOfMarginals ρ D Dᶜ - ρ) ≤ ∑ x ∈ D, Real.thermalResponse (b x) E := by
  rcases D.eq_empty_or_nonempty with rfl | hd
  · simp [productOfMarginals_empty ht]
  have hn (x) := (mul_nonneg (abs_nonneg β) (siteCoupling_nonneg S w hw.nonneg x)).trans (hb x)
  obtain ⟨L, hL, R, hR, K, he, _, hK⟩ := hw.split hH D
  have hu : |β| * ‖K - (0 : ℝ) • (1 : Op)‖ ≤ ∑ x ∈ D, b x := by
    rw [zero_smul, sub_zero]
    refine (mul_le_mul_of_nonneg_left (hK.trans
      (sum_crossingTerms_le_sum_siteCoupling S w hw.nonneg D)) (abs_nonneg β)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun x _ ↦ hb x
  exact (le_min (traceNorm_productOfMarginals_sub_lt_two hρ ht D).le
    (traceNorm_productOfMarginals_sub_le_tanh_add_sqrt hL hR hH he β hρ ht hu)).trans
    (Real.thermalResponse_sum_le hn hd _)

/-- The entire coupling cost may be charged to either side of the
support, using the smaller sum of local response bounds. -/
theorem cutEnergyChange_le_min (A : Finset V) (i : ι) :
    cutEnergyChange β ρ A (Φ.term i) ≤ |β| * w i *
      min (∑ x ∈ S i ∩ A, Real.thermalResponse (b x) E)
        (∑ x ∈ S i \ A, Real.thermalResponse (b x) E) := by
  have h (D : Finset V) : cutEnergyChange β ρ D (Φ.term i) ≤
      |β| * w i * ∑ x ∈ S i ∩ D, Real.thermalResponse (b x) E := by
    have he : cutEnergyChange β ρ D (Φ.term i) = cutEnergyChange β ρ (S i ∩ D) (Φ.term i) := by
      unfold cutEnergyChange
      rw [trace_mul_comm, trace_mul_comm (Φ.term i), Matrix.sub_mul, Matrix.sub_mul, trace_sub,
        trace_sub, trace_productOfMarginals_mul_inter ρ D (Φ.mem i)]
    rw [he]
    exact (hw.cutEnergyChange_le β ht _ i).trans (mul_le_mul_of_nonneg_left
      (hw.traceNorm_productOfMarginals_sub_le_sum hH β hρ ht hb _) (mul_nonneg
        (abs_nonneg _) (hw.nonneg i)))
  rw [mul_min_of_nonneg _ _ (mul_nonneg (abs_nonneg β) (hw.nonneg i)), le_min_iff]
  exact ⟨h A, by simpa only [sdiff_eq_inter_compl, cutEnergyChange_compl] using h Aᶜ⟩

end Interaction.IsCouplingWeight

end ManyBody
