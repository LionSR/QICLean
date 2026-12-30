/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Thermal.ProjectionBond
import QICLean.Analysis.TraceNorm.ProjectionDistance
import QICLean.Analysis.Exponential.Involution
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Analysis.TraceNorm.RectangularTraceNorm

/-!
# Trace distance for a two-level interaction

At a cut with flat conditional projection means, the product of
marginals is the maximally mixed state. The change in the probability
of the projector accounts for the full trace distance.
-/

@[expose] public section

open Matrix NormedSpace ManyBody.GlobalMarkov
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody

/-- The distance to infinite temperature for a two-level Hamiltonian. -/
theorem traceNorm_gibbsState_projection_sub_uniform
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {P : Matrix n n ℂ}
    (hP : P.IsHermitian) (hs : P * P = P) {p : ℝ}
    (ht : P.trace.re = Fintype.card n * p) (hp : p ∈ Set.Icc (0 : ℝ) 1) (w : ℝ) :
    traceNorm (gibbsState (-w) P - (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) =
      2 * |p * Real.exp w / Real.binaryPartition p w - p| := by
  let N : ℝ := Fintype.card n
  let z := Real.binaryPartition p w
  have hn : 0 < N := by unfold N; positivity
  have hz : 0 < z := Real.binaryPartition_pos hp w
  let c := (N * z)⁻¹ * (Real.exp w - 1)
  have hc : (N * z)⁻¹ - N⁻¹ = -(c * p) := by
    unfold c
    field_simp
    unfold z Real.binaryPartition
    ring
  have he : gibbsState (-w) P - N⁻¹ • (1 : Matrix n n ℂ) = c • (P - p • (1 : Matrix n n ℂ)) := by
    unfold gibbsState
    dsimp only
    rw [neg_neg, trace_exp_smul_projection hP hs ht, hP.exp_smul_of_idempotent hs,
      smul_add, smul_smul]
    change (N * z)⁻¹ • (1 : Matrix n n ℂ) + c • P - N⁻¹ • (1 : Matrix n n ℂ) = _
    rw [add_sub_right_comm, ← sub_smul, hc, neg_smul, mul_smul, smul_sub]
    abel
  have hq : p * Real.exp w / z - p = c * (N * p * (1 - p)) := by
    unfold c
    field_simp
    unfold z Real.binaryPartition
    ring
  have hnn := mul_nonneg (mul_nonneg hn.le hp.1) (sub_nonneg.mpr hp.2)
  rw [he, ← Complex.coe_smul, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    traceNorm_centered_projection hP hs ht hp, hq,
    abs_mul c (N * p * (1 - p)), abs_of_nonneg hnn]
  unfold N
  ring

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A : Finset V}
    {P ρ : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Two flat conditional means imply a maximally mixed product state. -/
theorem productOfMarginals_eq_uniform
    (ha : regionExpectation A ρ = (Fintype.card (Config X) : ℝ)⁻¹ • (1 : Op))
    (hb : regionExpectation Aᶜ ρ = (Fintype.card (Config X) : ℝ)⁻¹ • (1 : Op)) :
    productOfMarginals ρ A Aᶜ = (Fintype.card (Config X) : ℝ)⁻¹ • (1 : Op) := by
  let ω := gibbsState 0 (0 : Op)
  have hu : ω = (Fintype.card (Config X) : ℝ)⁻¹ • (1 : Op) := by
    simp only [ω, gibbsState, smul_zero, exp_zero, trace_one, Complex.natCast_re]
  have he (D : Finset V) (h : regionExpectation D ρ = (Fintype.card (Config X) : ℝ)⁻¹ • (1 : Op)) :
      regionMatrix ρ D = regionMatrix ω D := by
    rw [← regionMatrix_regionExpectation D, h, ← regionMatrix_regionExpectation D ω, hu,
      regionExpectation_real_smul, regionExpectation_one]
  have h0 : (0 : Op).IsHermitian := isHermitian_zero
  have hh := half_traceNorm_sq_le_stateMutualInformation
    (gibbsState_posSemidef 0 h0) (gibbsState_trace 0 h0) A
  rw [stateMutualInformation_gibbsState_zero disjoint_compl_right] at hh
  have hk : traceNorm (productOfMarginals ω A Aᶜ - ω) = 0 := by nlinarith
  have hp := sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp hk)
  rw [productOfMarginals, he A ha, he Aᶜ hb]
  exact hp.trans hu

/-- Exact distance from the product of marginals for a projection bond. -/
theorem traceNorm_productOfMarginals_sub_projection
    (hP : P.IsHermitian) (hs : P * P = P) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ha : regionExpectation A P = p • (1 : Op))
    (hb : regionExpectation Aᶜ P = p • (1 : Op)) (w : ℝ) :
    traceNorm (productOfMarginals (gibbsState (-w) P) A Aᶜ - gibbsState (-w) P) =
      2 * |p * Real.exp w / Real.binaryPartition p w - p| := by
  rw [productOfMarginals_eq_uniform (regionExpectation_gibbsState_projection hP hs hp ha w)
    (regionExpectation_gibbsState_projection hP hs hp hb w), traceNorm_sub_comm]
  exact traceNorm_gibbsState_projection_sub_uniform hP hs (trace_projection_of_flat ha) hp w

end ManyBody
