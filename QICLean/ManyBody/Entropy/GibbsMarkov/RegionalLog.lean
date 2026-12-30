/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.MarginalExtension
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import QICLean.Analysis.Exponential.TraceExponentialPerturbation
import QICLean.Entropy.Relative.KleinInequality
import QICLean.ManyBody.Sites.Twirl

/-!
# Logarithmic residual for thermal conditional information

For a Boltzmann exponent `M` put `K_D(M) = log E_D(exp M)`.
Scalar shifts cancel in the residual `M - K_D - K_E + K_{D∩E}`.
Its Gibbs mean is the conditional information, and its action on
traceless perturbations describes the first variation of the
Markov free energy.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.GlobalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {A B C : Finset V}
    {L R H ρ : Matrix (Config X) (Config X) ℂ}
local notation "Mat" D => Matrix (RegionConfig X D) (RegionConfig X D) ℂ
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Effective logarithmic weight, placed on the full system. -/
noncomputable def regionLog (D : Finset V) (M : Op) : Op :=
  CFC.log (regionExpectation D (exp M))

/-- Difference of the joint and the three regional log weights. -/
noncomputable def logResidual (D E : Finset V) (M : Op) : Op :=
  M - regionLog D M - regionLog E M + regionLog (D ∩ E) M

omit [∀ v, Nonempty (X v)] in
/-- The logarithmic weight belongs to its region algebra. -/
theorem regionLog_mem (D : Finset V) (M : Op) :
    regionLog D M ∈ supportedOperators X D :=
  cfc_mem_supportedOperators Real.log (regionExpectation_mem_supportedOperators _ _)

omit [∀ v, Nonempty (X v)] in
/-- The residual has a split whenever the exponent does. -/
theorem jointFluctuation_logResidual {D E : Finset V}
    (h : jointFluctuation D E H = 0) :
    jointFluctuation D E (logResidual D E H) = 0 := by
  obtain ⟨M, hm, N, hn, he⟩ := jointFluctuation_eq_zero_iff.mp h
  refine jointFluctuation_eq_zero_iff.mpr ⟨_, sub_mem hm (regionLog_mem D H), _,
    add_mem (sub_mem hn (regionLog_mem E H))
      (supportedOperators_mono Finset.inter_subset_right (regionLog_mem (D ∩ E) H)), ?_⟩
  unfold logResidual
  conv_lhs =>
    lhs
    lhs
    lhs
    rw [he]
  abel

omit [∀ v, DecidableEq (X v)] in
/-- All reductions of a strictly positive operator are strictly positive. -/
theorem regionMatrix_posDef (hρ : ρ.PosDef) (D : Finset V) : (regionMatrix ρ D).PosDef :=
  (hρ.submatrix (cutEquiv X D).symm.injective).partialTraceRight

/-- The regional log weight is the placed log of the Gibbs marginal
plus an explicit scalar normalization. -/
theorem regionLog_eq_place (hH : H.IsHermitian) (β : ℝ) (D : Finset V) :
    regionLog D ((-β) • H) =
      place D (CFC.log (regionMatrix (gibbsState β H) D)) +
        Real.log ((exp ((-β) • H)).trace.re / Fintype.card (ComplConfig X D)) • (1 : Op) := by
  let M := exp ((-β) • H)
  let d := Fintype.card (ComplConfig X D)
  have hz : 0 < M.trace.re := (Complex.pos_iff.mp
    (hH.smul (IsSelfAdjoint.all (-β))).posDef_exp.trace_pos).1
  have hd : 0 < (d : ℝ) := by unfold d; positivity
  have hσ := regionMatrix_posDef (gibbsState_posDef β hH) D
  have hm : (CFC.log (regionMatrix (gibbsState β H) D)).IsHermitian := IsSelfAdjoint.log
  have he : regionExpectation D M =
      exp (place D (CFC.log (regionMatrix (gibbsState β H) D)) +
        Real.log (M.trace.re / d) • (1 : Op)) := by
    rw [exp_add_smul_one, Real.exp_log (div_pos hz hd), ← place_exp,
      CFC.exp_log _ hσ.isStrictlyPositive]
    have ht : M.trace.re⁻¹ • regionExpectation D M =
        (d : ℝ)⁻¹ • place D (regionMatrix (gibbsState β H) D) := by
      rw [← regionExpectation_real_smul, ← marginalLift_regionMatrix, marginalLift,
        ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.coe_smul]
      rfl
    rw [div_eq_mul_inv, mul_smul, ← ht, smul_inv_smul₀ hz.ne']
  exact (congrArg CFC.log he).trans (CFC.log_exp _ ((isHermitian_place hm).add
    (isHermitian_one.smul (IsSelfAdjoint.all _))).isSelfAdjoint)

/-- Strict positivity is preserved by regional expectations. -/
theorem posDef_regionExpectation (hρ : ρ.PosDef) (D : Finset V) :
    (regionExpectation D ρ).PosDef := by
  have hp := regionMatrix_posDef hρ D
  have hm : (CFC.log (regionMatrix ρ D)).IsHermitian := IsSelfAdjoint.log
  have he := (isHermitian_place hm).posDef_exp
  rw [← place_exp, CFC.exp_log _ hp.isStrictlyPositive] at he
  rw [← marginalLift_regionMatrix, marginalLift, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.coe_smul]
  exact he.smul (by positivity)

/-- The logarithmic residual is invariant under the choice of energy zero. -/
theorem logResidual_add_smul_one (D E : Finset V) (hH : H.IsHermitian) (c : ℝ) :
    logResidual D E (H + c • (1 : Op)) = logResidual D E H := by
  have h (S : Finset V) : regionLog S (H + c • (1 : Op)) = regionLog S H + c • 1 := by
    have hh : (regionLog S H).IsHermitian := IsSelfAdjoint.log
    conv_rhs => rw [← CFC.log_exp _ (hh.add
      (isHermitian_one.smul (IsSelfAdjoint.all c))).isSelfAdjoint]
    rw [regionLog, exp_add_smul_one, regionExpectation_real_smul, exp_add_smul_one, regionLog,
      CFC.exp_log _ (posDef_regionExpectation hH.posDef_exp S).isStrictlyPositive]
  simp only [logResidual, h]
  abel

/-- The logarithmic residual has exactly the Gibbs conditional
information as its mean. -/
theorem gibbsState_mixedCMI_eq_trace_logResidual (hp : IsTripartition A B C)
    (hH : H.IsHermitian) (β : ℝ) :
    mixedCMI (gibbsState β H) (gibbsState_isHermitian β hH) A B C =
    (gibbsState β H * logResidual (A ∪ B) (B ∪ C) ((-β) • H)).trace.re := by
  let M := exp ((-β) • H)
  have hm : M.IsHermitian := (hH.smul (IsSelfAdjoint.all (-β))).posDef_exp.isHermitian
  have he (S : Finset V) : vonNeumannEntropy (regionExpectation S M)
      (isHermitian_regionExpectation hm) = -(M * regionLog S ((-β) • H)).trace.re := by
    rw [vonNeumannEntropy_eq_neg_trace_mul_log]
    exact congrArg (fun z : ℂ ↦ -z.re) (trace_regionExpectation_mul M (regionLog_mem S _))
  rw [gibbsState_mixedCMI_eq_entropyDifference hp hH, entropyDifference, he, he, he,
    vonNeumannEntropy_eq_neg_trace_mul_log, CFC.log_exp _
      (hH.smul (IsSelfAdjoint.all _)).isSelfAdjoint]
  unfold gibbsState
  simp only [logResidual, Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    mul_add, mul_sub, trace_add, trace_sub, Complex.add_re, Complex.sub_re, M]
  ring

/-- Entropy variation about a thermal reference, evaluated on a full
matrix with a positive regional reduction. No positivity of the
joint perturbation is required. -/
theorem regionEntropyOf_sub_eq (hH : H.IsHermitian) (β : ℝ) (D : Finset V)
    (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    regionEntropyOf (gibbsState β H) (gibbsState_isHermitian β hH) D -
      regionEntropyOf ρ hρ D =
      quantumRelativeEntropy (regionMatrix ρ D) (regionMatrix (gibbsState β H) D) +
        ((ρ - gibbsState β H) * regionLog D ((-β) • H)).trace.re := by
  have hu : (regionMatrix ρ D).IsHermitian := partialTraceRight_isHermitian (hρ.submatrix _)
  have hs := (regionMatrix_posDef (gibbsState_posDef β hH) D).isHermitian
  rw [regionEntropyOf, regionEntropyOf,
    quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log hu,
    vonNeumannEntropy_eq_neg_trace_mul_log hs, regionLog_eq_place hH, mul_add,
    Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, trace_sub, ht,
    gibbsState_trace β hH, sub_self, smul_zero, add_zero, sub_mul, trace_sub,
    trace_mul_place, trace_mul_place, Complex.sub_re]
  ring

end ManyBody.GlobalMarkov
