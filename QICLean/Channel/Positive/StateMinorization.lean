/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.PartialTrace
public import QICLean.Channel.Positive.TraceMemoryCoefficient
import QICLean.Channel.Schmidt.MaximalOverlap
import QICLean.Channel.TraceNormContractivity
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Algebra.Matrix.MatrixAux

/-!
# State-level Markov–Dobrushin minorization

A positive semidefinite common lower bound to the outputs of pure states
is a lower bound to every state output. Equivalently, subtracting its
trace-and-prepare map leaves a positive map. The largest mass of such a lower
bound is attained and controls the exact trace-memory coefficient.

See Pathirana, *Asymptotic Replacement for Quantum Channel Products*,
Definition 2.5 and Proposition 2.6. State-level order corresponds to positivity
of the residual map; complete positivity of the residual is a stronger
condition and is not imposed here.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.Frobenius
open Finset

noncomputable section

namespace Matrix

variable {a b c : ℕ}

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ

/-- Admissible state-level minorants: positive matrices below every pure output. -/
def stateMinorants (T : Mat a →ₗ[ℂ] Mat b) : Set (Mat b) :=
  {B | B.PosSemidef ∧ ∀ ψ : Fin a → ℂ, IsUnitVector ψ → B ≤ T (pureStateProj ψ)}

/-- The Markov–Dobrushin mass, defined as a supremum of real traces of minorants. -/
def stateMinorizationMass (T : Mat a →ₗ[ℂ] Mat b) : ℝ :=
  sSup ((fun B : Mat b => B.trace.re) '' stateMinorants T)

/-- A pure-output lower bound is equivalent to positivity of the linear
residual obtained by subtracting the corresponding trace-and-prepare map. -/
theorem mem_stateMinorants_iff_positive_residual
    {T : Mat a →ₗ[ℂ] Mat b} {B : Mat b} :
    B ∈ stateMinorants T ↔
      B.PosSemidef ∧ IsPositiveMap (T - tracePrepareMap (α := Fin a) B) := by
  let R := T - tracePrepareMap (α := Fin a) B
  have hR (ψ : Fin a → ℂ) (hψ : IsUnitVector ψ) :
      R (pureStateProj ψ) = T (pureStateProj ψ) - B := by
    change (T - tracePrepareMap (α := Fin a) B) (pureStateProj ψ) = _
    rw [LinearMap.sub_apply, tracePrepareMap_apply,
      (pureStateProj_mem_densityMatrices hψ).2, one_smul]
  constructor
  · rintro ⟨hB, h⟩
    refine ⟨hB, ?_⟩
    intro X hX
    have hspec : X = ∑ i, (hX.1.eigenvalues i : ℂ) •
        pureStateProj (fun j => hX.1.eigenvectorUnitary j i) := by
      simpa only [pureStateProj] using hX.eq_sum_eigenvalue_smul_eigenprojector
    change (R X).PosSemidef
    rw [congrArg R hspec, map_sum]
    simp only [map_smul]
    apply posSemidef_sum
    intro i _
    have hu := eigenvectorUnitary_isUnitVector hX.1 i
    rw [hR _ hu]
    exact (le_iff.mp (h _ hu)).smul (by exact_mod_cast hX.eigenvalues_nonneg i)
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun ψ hψ => le_iff.mpr ?_⟩
    have hψ' := h _ (Matrix.posSemidef_vecMulVec_self_star ψ)
    rwa [show T (pureStateProj ψ) - B = R (pureStateProj ψ) from (hR ψ hψ).symm]

/-- Testing on pure states is equivalent to testing on all density matrices. -/
theorem mem_stateMinorants_iff_le_density_outputs
    {T : Mat a →ₗ[ℂ] Mat b} {B : Mat b} :
    B ∈ stateMinorants T ↔ B.PosSemidef ∧ ∀ P ∈ densityMatrices a, B ≤ T P := by
  constructor
  · intro h
    obtain ⟨hB, hR⟩ := mem_stateMinorants_iff_positive_residual.1 h
    refine ⟨hB, fun P hP => le_iff.mpr ?_⟩
    have h := hR P hP.1
    rwa [LinearMap.sub_apply, tracePrepareMap_apply, hP.2, one_smul] at h
  · rintro ⟨hB, h⟩
    exact ⟨hB, fun ψ hψ => h _ (pureStateProj_mem_densityMatrices hψ)⟩

/-- The zero matrix is an admissible lower bound for every positive map. -/
theorem zero_mem_stateMinorants {T : Mat a →ₗ[ℂ] Mat b} (hT : IsPositiveMap T) :
    0 ∈ stateMinorants T :=
  ⟨PosSemidef.zero,
    fun ψ _ => nonneg_iff_posSemidef.mpr (hT _ (Matrix.posSemidef_vecMulVec_self_star ψ))⟩

/-- Each admissible lower bound for a trace-preserving map has trace between
zero and one, as long as there exists an input density matrix. -/
theorem stateMinorant_trace_mem_Icc {T : Mat a →ₗ[ℂ] Mat b}
    (htr : IsTracePreservingMap T) {τ : Mat a} (hτ : τ ∈ densityMatrices a)
    {B : Mat b} (hB : B ∈ stateMinorants T) :
    B.trace.re ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hpos, hle⟩ := mem_stateMinorants_iff_le_density_outputs.1 hB
  have h := (le_iff.mp (hle τ hτ)).trace_nonneg
  rw [trace_sub, htr, hτ.2] at h
  have hupper := (Complex.nonneg_iff.mp h).1
  exact ⟨(Complex.nonneg_iff.mp hpos.trace_nonneg).1, by simpa using hupper⟩

/-- The admissible set is compact in finite dimension. Closedness is inherited
from the cone for each pure-input constraint; one density output bounds the trace. -/
theorem isCompact_stateMinorants {T : Mat a →ₗ[ℂ] Mat b}
    (htr : IsTracePreservingMap T) {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    IsCompact (stateMinorants T) := by
  have : ProperSpace (Mat b) := FiniteDimensional.proper_rclike ℂ _
  have hclosed : IsClosed (stateMinorants T) := by
    have hs : stateMinorants T =
        {B : Mat b | B.PosSemidef} ∩
          ⋂ ψ : Fin a → ℂ, ⋂ _ : IsUnitVector ψ,
            {B : Mat b | (T (pureStateProj ψ) - B).PosSemidef} := by
      ext B
      simp only [stateMinorants, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Matrix.le_iff]
    rw [hs]
    exact isClosed_setOfPred_posSemidef.inter
      (isClosed_iInter fun ψ => isClosed_iInter fun _ =>
        isClosed_setOfPred_posSemidef.preimage (continuous_const.sub continuous_id))
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    ((posSemidef_trace_bounded_isBounded (D := b) 1).subset ?_)
  intro B hB
  have hpos := (mem_stateMinorants_iff_le_density_outputs.1 hB).1
  refine ⟨hpos, ?_⟩
  rw [hpos.isHermitian.trace_eq_ofReal_re, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (stateMinorant_trace_mem_Icc htr hτ hB).1]
  exact (stateMinorant_trace_mem_Icc htr hτ hB).2

private theorem bddAbove_stateMinorantTraces {T : Mat a →ₗ[ℂ] Mat b}
    (htr : IsTracePreservingMap T) {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    BddAbove ((fun B : Mat b => B.trace.re) '' stateMinorants T) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  exact (stateMinorant_trace_mem_Icc htr hτ hB).2

/-- Any feasible minorant's mass is at most the Markov–Dobrushin mass. -/
theorem trace_le_stateMinorizationMass {T : Mat a →ₗ[ℂ] Mat b}
    (htr : IsTracePreservingMap T) {τ : Mat a} (hτ : τ ∈ densityMatrices a)
    {B : Mat b} (hB : B ∈ stateMinorants T) :
    B.trace.re ≤ stateMinorizationMass T :=
  le_csSup (bddAbove_stateMinorantTraces htr hτ) ⟨B, hB, rfl⟩

/-- A positive trace-preserving map with an input state has a trace-maximal
admissible common lower bound. This asserts attainment, not uniqueness in order. -/
theorem exists_stateMinorant_trace_eq_mass {T : Mat a →ₗ[ℂ] Mat b}
    (hT : IsPositiveMap T) (htr : IsTracePreservingMap T)
    {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    ∃ B ∈ stateMinorants T, B.trace.re = stateMinorizationMass T := by
  have hcont : Continuous fun B : Mat b => B.trace.re :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  obtain ⟨B, hB, hmax⟩ := (isCompact_stateMinorants htr hτ).exists_isMaxOn
    ⟨0, zero_mem_stateMinorants hT⟩ hcont.continuousOn
  refine ⟨B, hB, le_antisymm (trace_le_stateMinorizationMass htr hτ hB) ?_⟩
  apply csSup_le
    (show ((fun B : Mat b => B.trace.re) '' stateMinorants T).Nonempty from
      ⟨B.trace.re, ⟨B, hB, rfl⟩⟩)
  rintro _ ⟨C, hC, rfl⟩
  exact hmax hC

/-- The attained Markov–Dobrushin mass belongs to the unit interval. -/
theorem stateMinorizationMass_mem_Icc {T : Mat a →ₗ[ℂ] Mat b}
    (hT : IsPositiveMap T) (htr : IsTracePreservingMap T)
    {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    stateMinorizationMass T ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨B, hB, hmass⟩ := exists_stateMinorant_trace_eq_mass hT htr hτ
  rw [← hmass]
  exact stateMinorant_trace_mem_Icc htr hτ hB

/-- The mass of any state-level minorant gives a trace-memory bound, even if
the residual is positive but not completely positive. -/
theorem traceMemoryCoefficient_le_one_sub_minorant_trace {T : Mat a →ₗ[ℂ] Mat b}
    (htr : IsTracePreservingMap T) {τ : Mat a} (hτ : τ ∈ densityMatrices a)
    {B : Mat b} (hB : B ∈ stateMinorants T) :
    traceMemoryCoefficient T ≤ 1 - B.trace.re := by
  let R := T - tracePrepareMap (α := Fin a) B
  obtain ⟨hpos, hR⟩ := mem_stateMinorants_iff_positive_residual.1 hB
  have hscale (X : Mat a) : (R X).trace = ((1 - B.trace.re : ℝ) : ℂ) * X.trace := by
    change ((T - tracePrepareMap (α := Fin a) B) X).trace = _
    rw [LinearMap.sub_apply, trace_sub, htr, tracePrepareMap_trace,
      Complex.ofReal_sub, Complex.ofReal_one, ← hpos.isHermitian.trace_eq_ofReal_re]
    ring
  have hc := sub_nonneg.mpr (stateMinorant_trace_mem_Icc htr hτ hB).2
  apply (traceMemoryCoefficient_isLeast T).2
  refine ⟨hc, fun H hH htrH => ?_⟩
  have heq : R H = T H := by simp [R, tracePrepareMap_apply, htrH]
  rw [← heq]
  exact traceNorm_map_le_of_positive_of_scaledTrace hR hscale hH

/-- The optimal state-level Markov–Dobrushin bound on trace memory
(Pathirana, Proposition 2.6). -/
theorem traceMemoryCoefficient_le_one_sub_stateMinorizationMass {T : Mat a →ₗ[ℂ] Mat b}
    (hT : IsPositiveMap T) (htr : IsTracePreservingMap T)
    {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    traceMemoryCoefficient T ≤ 1 - stateMinorizationMass T := by
  obtain ⟨B, hB, hmass⟩ := exists_stateMinorant_trace_eq_mass hT htr hτ
  rw [← hmass]
  exact traceMemoryCoefficient_le_one_sub_minorant_trace htr hτ hB

/-- Completely positive domination by a trace-and-prepare map implies
state-level feasibility of its prepared matrix. -/
theorem mem_stateMinorants_of_isCPMap_residual {T : Mat a →ₗ[ℂ] Mat b}
    {B : Mat b} (hB : B.PosSemidef)
    (h : IsCPMap (T - tracePrepareMap (α := Fin a) B)) :
    B ∈ stateMinorants T :=
  mem_stateMinorants_iff_positive_residual.2 ⟨hB, h.isPositiveMap⟩

/-- Two consecutive minorants combine into a minorant for the composition.
The retained mass from the second minorant is scaled by the unassigned
trace of the first. -/
theorem comp_stateMinorant {T : Mat a →ₗ[ℂ] Mat b} {S : Mat b →ₗ[ℂ] Mat c}
    (hTtr : IsTracePreservingMap T) (hS : IsPositiveMap S)
    {τ : Mat a} (hτ : τ ∈ densityMatrices a)
    {B : Mat b} {C : Mat c} (hB : B ∈ stateMinorants T) (hC : C ∈ stateMinorants S) :
    S B + ((1 - B.trace.re : ℝ) : ℂ) • C ∈ stateMinorants (S.comp T) := by
  obtain ⟨hBpos, hBle⟩ := mem_stateMinorants_iff_le_density_outputs.1 hB
  obtain ⟨hCpos, hCres⟩ := mem_stateMinorants_iff_positive_residual.1 hC
  have ha : 0 ≤ 1 - B.trace.re := sub_nonneg.mpr (stateMinorant_trace_mem_Icc hTtr hτ hB).2
  apply mem_stateMinorants_iff_le_density_outputs.2
  refine ⟨(hS B hBpos).add (hCpos.smul (by exact_mod_cast ha)), ?_⟩
  intro P hP
  have hd : (T P - B).PosSemidef := le_iff.mp (hBle P hP)
  have ht : (T P - B).trace = ((1 - B.trace.re : ℝ) : ℂ) := by
    rw [trace_sub, hTtr, hP.2, Complex.ofReal_sub, Complex.ofReal_one,
      ← hBpos.isHermitian.trace_eq_ofReal_re]
  have hres := hCres _ hd
  rw [LinearMap.sub_apply, tracePrepareMap_apply, ht, map_sub, sub_sub] at hres
  exact le_iff.mpr hres

/-- For positive trace-preserving maps in sequence, the optimal complementary
minorization mass is submultiplicative. The input state rules out an empty
domain and its image supplies a state for the intermediate dimension. -/
theorem one_sub_stateMinorizationMass_comp_le
    {T : Mat a →ₗ[ℂ] Mat b} {S : Mat b →ₗ[ℂ] Mat c}
    (hT : IsPositiveMap T) (hS : IsPositiveMap S)
    (hTtr : IsTracePreservingMap T) (hStr : IsTracePreservingMap S)
    {τ : Mat a} (hτ : τ ∈ densityMatrices a) :
    1 - stateMinorizationMass (S.comp T) ≤
      (1 - stateMinorizationMass S) * (1 - stateMinorizationMass T) := by
  have hTτ : T τ ∈ densityMatrices b := ⟨hT _ hτ.1, (hTtr _).trans hτ.2⟩
  obtain ⟨B, hB, hBmass⟩ := exists_stateMinorant_trace_eq_mass hT hTtr hτ
  obtain ⟨C, hC, hCmass⟩ := exists_stateMinorant_trace_eq_mass hS hStr hTτ
  have hcomp (X : Mat a) : ((S.comp T) X).trace = X.trace :=
    (hStr _).trans (hTtr _)
  have hbound := trace_le_stateMinorizationMass hcomp hτ
    (comp_stateMinorant hTtr hS hτ hB hC)
  rw [trace_add, Complex.add_re, hStr, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    hBmass, hCmass] at hbound
  linarith only [hbound]

/-- A diagonal matrix unit with entry `1` is a pure coordinate density matrix. -/
theorem single_mem_densityMatrices {d : ℕ} (i : Fin d) :
    Matrix.single i i (1 : ℂ) ∈ densityMatrices d := by
  refine ⟨?_, by simp⟩
  rw [← diagonal_single, posSemidef_diagonal_iff]
  intro j
  by_cases hj : j = i <;> simp [hj]

/-- Distinct diagonal coordinate projectors are distinct matrices. -/
theorem single_diag_ne_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (Matrix.single i i (1 : ℂ) : Matrix (Fin d) (Fin d) ℂ) ≠ Matrix.single j j 1 := by
  intro he
  have h := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => A i i) he
  simp [hij.symm] at h

/-- Every dimension at least two admits two distinct density matrices, witnessed by
distinct diagonal coordinate projectors. -/
theorem exists_ne_densityMatrices {d : ℕ} (hd : 2 ≤ d) :
    ∃ P ∈ densityMatrices d, ∃ Q ∈ densityMatrices d, P ≠ Q :=
  ⟨_, single_mem_densityMatrices ⟨0, by omega⟩,
   _, single_mem_densityMatrices ⟨1, by omega⟩,
   single_diag_ne_of_ne (by simp [Fin.ext_iff])⟩

end Matrix
