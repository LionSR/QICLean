/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.ProbabilityTripleCenter
public import QICLean.Channel.POVM.ProjectiveDiameter
public import QICLean.Channel.Positive.TraceMemoryCoefficient
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
public import QICLean.Channel.Positive.MeasurePrepareBinary
import QICLean.Channel.POVM.TraceMemory
import QICLean.Channel.TraceNormContractivity
import QICLean.Analysis.TraceNorm.JordanSupport

/-!
# Optimal replacement for three-outcome measurement readout

For ordinary density inputs, the best fixed readout approximation is
determined by the smallest and largest eigenvalues of the three effects.
The centers range over all output density matrices or all output matrices,
respectively. The error is measured in the unhalved trace norm; no reference
system is included.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder Matrix MatrixOrder

noncomputable section

local notation "Mat " d:max => Matrix (Fin d) (Fin d) ℂ

namespace Matrix

variable {n : ℕ}

/-- A density matrix's diagonal is a probability vector. -/
theorem density_diagonal_probability {C : Mat 3} (hC : C ∈ densityMatrices 3) :
    ProbabilityTriple.IsProbability (fun i ↦ (C i i).re) := by
  refine ⟨fun i ↦ (Complex.nonneg_iff.mp (hC.1.diag_nonneg (i := i))).1, ?_⟩
  simpa only [trace, diag, Complex.re_sum, Complex.one_re] using congrArg Complex.re hC.2

/-- Embedding nonnegative real coordinates of unit sum gives a diagonal density matrix. -/
theorem diagonal_ofReal_mem_densityMatrices {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : diagonal (fun i ↦ (p i : ℂ)) ∈ densityMatrices n := by
  constructor
  · exact posSemidef_diagonal_iff.mpr fun i ↦ Complex.nonneg_iff.mpr ⟨hp i, rfl⟩
  · rw [trace_diagonal, ← Complex.ofReal_sum, hs, Complex.ofReal_one]

/-- Discarding the off-diagonal entries of a Hermitian matrix cannot increase its trace norm. -/
theorem traceNorm_diagonal_diag_le {H : Mat n} (hH : H.IsHermitian) :
    traceNorm (diagonal H.diag) ≤ traceNorm H := by
  let T := (diagonalLinearMap (Fin n) ℂ ℂ).comp (diagLinearMap (Fin n) ℂ ℂ)
  have hpos (C : Mat n) (hC : C.PosSemidef) : (T C).PosSemidef := by
    change (diagonal C.diag).PosSemidef
    exact posSemidef_diagonal_iff.mpr fun _ ↦ hC.diag_nonneg
  have htr (C : Mat n) : (T C).trace = C.trace := trace_diagonal C.diag
  exact traceNorm_map_le_of_positive_of_tracePreserving hpos htr hH

end Matrix

namespace POVM

variable {d : ℕ} (E : POVM d 3)

/-- The three real output coordinates, viewed as functions of the input matrix. -/
def probabilityTriple (P : Mat d) (i : Fin 3) : ℝ := (E.ops i * P).trace.re

/-- All attainable probability triples of a three-outcome measurement. -/
def attainableTriples : Set (Fin 3 → ℝ) := E.probabilityTriple '' densityMatrices d

/-- Measurement readout has nonnegative coordinates of total mass one. -/
theorem probabilityTriple_isProbability {P : Mat d} (hP : P ∈ densityMatrices d) :
    ProbabilityTriple.IsProbability (E.probabilityTriple P) :=
  ⟨fun i ↦ (E.posSemidef i).re_trace_mul_nonneg hP.1, E.sum_effectReadout_probabilities hP⟩

/-- The diagonal readout error is the absolute-sum error of the real coordinates. -/
theorem traceNorm_readout_sub_diagonal_eq_error {P : Mat d} (hP : P ∈ densityMatrices d)
    (p : Fin 3 → ℝ) :
    traceNorm (effectReadoutMap E.ops P - diagonal (fun i ↦ (p i : ℂ))) =
      ProbabilityTriple.error (E.probabilityTriple P) p := by
  rw [E.effectReadoutMap_apply_density hP, diagonal_sub]
  have h : (fun i ↦ ((E.ops i * P).trace.re : ℂ) - (p i : ℂ)) =
      fun i ↦ ((E.probabilityTriple P i - p i : ℝ) : ℂ) := by
    funext i
    exact (Complex.ofReal_sub _ _).symm
  rw [h, traceNorm_diagonal_ofReal]
  rfl

/-- The diagonal of a density center has no larger error against any readout. -/
theorem tripleError_le_traceNorm_readout_sub_density {P : Mat d} (hP : P ∈ densityMatrices d)
    {C : Mat 3} (hC : C ∈ densityMatrices 3) :
    ProbabilityTriple.error (E.probabilityTriple P) (fun i ↦ (C i i).re) ≤
      traceNorm (effectReadoutMap E.ops P - C) := by
  let A := effectReadoutMap E.ops P
  let x : Fin 3 → ℂ := fun i ↦ ((C i i).re : ℂ)
  have hD : A.PosSemidef := effectReadoutMap_positive E.ops E.posSemidef P hP.1
  have hCdiag : C.diag = x := by
    funext i
    have hi : ((C i i).re : ℂ) = C i i :=
      Complex.ext rfl (Complex.nonneg_iff.mp (hC.1.diag_nonneg (i := i))).2
    exact hi.symm
  have hA : diagonal A.diag = A := by
    dsimp only [A]
    rw [E.effectReadoutMap_apply_density hP, diag_diagonal]
  have hproj : diagonal (A - C).diag = A - diagonal x := by
    rw [diag_sub]
    change diagonal (fun i ↦ A.diag i - C.diag i) = _
    rw [← diagonal_sub, hA, hCdiag]
  have h := traceNorm_diagonal_diag_le (hD.isHermitian.sub hC.1.isHermitian)
  rw [hproj] at h
  rw [← E.traceNorm_readout_sub_diagonal_eq_error hP]
  exact h

variable [Nonempty (Fin d)]

/-- The coordinate extrema are the smallest and largest eigenvalues of each effect. -/
def tripleExtrema : ProbabilityTriple.Extrema E.attainableTriples where
  lower i := minEigenvalue (E.posSemidef i).isHermitian
  upper i := maxEigenvalue (E.posSemidef i).isHermitian
  probability q hq := by
    obtain ⟨P, hP, rfl⟩ := hq
    exact E.probabilityTriple_isProbability hP
  bounds q hq i := by
    obtain ⟨P, hP, rfl⟩ := hq
    have hr := (E.posSemidef i).isHermitian.image_re_trace_mul_densityMatrices
    have hp := hr ▸ Set.mem_image_of_mem (fun X : Mat d ↦ (E.ops i * X).trace.re) hP
    exact hp
  attainLower i := by
    let h := (E.posSemidef i).isHermitian
    have hm : minEigenvalue h ∈ Set.Icc (minEigenvalue h) (maxEigenvalue h) :=
      ⟨le_rfl, (minEigenvalue_le h (Classical.choice inferInstance)).trans (le_maxEigenvalue h _)⟩
    obtain ⟨P, hP, hPi⟩ := h.image_re_trace_mul_densityMatrices.symm ▸ hm
    exact ⟨E.probabilityTriple P, Set.mem_image_of_mem _ hP, hPi⟩
  attainUpper i := by
    let h := (E.posSemidef i).isHermitian
    have hm : maxEigenvalue h ∈ Set.Icc (minEigenvalue h) (maxEigenvalue h) :=
      ⟨(minEigenvalue_le h (Classical.choice inferInstance)).trans (le_maxEigenvalue h _), le_rfl⟩
    obtain ⟨P, hP, hPi⟩ := h.image_re_trace_mul_densityMatrices.symm ▸ hm
    exact ⟨E.probabilityTriple P, Set.mem_image_of_mem _ hP, hPi⟩

/-- The output trace diameter is twice the greatest individual effect width. -/
theorem isGreatest_outputStateTraceNorms_triple :
    IsGreatest (outputStateTraceNorms (effectReadoutMap E.ops))
      (2 * E.tripleExtrema.width) := by
  have hg := E.tripleExtrema.isGreatest_pairError
  have he {P Q : Mat d} (hP : P ∈ densityMatrices d) (hQ : Q ∈ densityMatrices d) :
      traceNorm (effectReadoutMap E.ops P - effectReadoutMap E.ops Q) =
        ProbabilityTriple.error (E.probabilityTriple P) (E.probabilityTriple Q) := by
    rw [E.effectReadoutMap_apply_density hQ]
    exact E.traceNorm_readout_sub_diagonal_eq_error hP _
  constructor
  · obtain ⟨q, ⟨P, hP, rfl⟩, p, ⟨Q, hQ, rfl⟩, h⟩ := hg.1
    exact ⟨P, hP, Q, hQ, h.trans (he hP hQ).symm⟩
  · rintro R ⟨P, hP, Q, hQ, rfl⟩
    rw [he hP hQ]
    exact hg.2 ⟨_, Set.mem_image_of_mem _ hP, _, Set.mem_image_of_mem _ hQ, rfl⟩

/-- For three outcomes, the trace-memory coefficient is the greatest single effect width. -/
theorem traceMemoryCoefficient_effectReadout_triple :
    traceMemoryCoefficient (effectReadoutMap E.ops) = E.tripleExtrema.width := by
  have h := E.isGreatest_outputStateTraceNorms_triple.csSup_eq
  rw [sSup_outputStateTraceNorms] at h
  linarith

/-- The exact minimax replacement radius over all output density matrices.
A diagonal density matrix attains it; off-diagonal entries cannot improve it. -/
theorem isLeast_triple_densityCenterError :
    IsLeast {R : ℝ | ∃ C ∈ densityMatrices 3, ∀ P ∈ densityMatrices d,
      traceNorm (effectReadoutMap E.ops P - C) ≤ R}
      (max E.tripleExtrema.width
        (max (2 * E.tripleExtrema.upperExcess / 3) (2 * E.tripleExtrema.lowerDeficit / 3))) := by
  rw [← E.tripleExtrema.two_mul_probabilityRadius]
  have hl := E.tripleExtrema.isLeast_probabilityCenterError
  constructor
  · obtain ⟨p, hp, herr⟩ := hl.1
    refine ⟨diagonal (fun i ↦ (p i : ℂ)), diagonal_ofReal_mem_densityMatrices hp.1 hp.2, ?_⟩
    intro P hP
    rw [E.traceNorm_readout_sub_diagonal_eq_error hP]
    exact herr _ (Set.mem_image_of_mem _ hP)
  · rintro R ⟨C, hC, herr⟩
    refine hl.2 ⟨fun i ↦ (C i i).re, density_diagonal_probability hC, ?_⟩
    rintro q ⟨P, hP, rfl⟩
    exact (E.tripleError_le_traceNorm_readout_sub_density hP hC).trans (herr P hP)

/-- With no normalization restriction the explicit scalar center lifts to a
positive semidefinite matrix attaining the half-diameter bound. -/
theorem triple_positiveCenter_attains :
    ∃ C : Mat 3, C.PosSemidef ∧ ∀ P ∈ densityMatrices d,
      traceNorm (effectReadoutMap E.ops P - C) ≤ E.tripleExtrema.width := by
  let p := E.tripleExtrema.unrestrictedCenter
  refine ⟨diagonal (fun i ↦ (p i : ℂ)), posSemidef_diagonal_iff.mpr (fun i ↦
    Complex.nonneg_iff.mpr ⟨E.tripleExtrema.unrestrictedCenter_nonneg i, rfl⟩), ?_⟩
  intro P hP
  rw [E.traceNorm_readout_sub_diagonal_eq_error hP]
  exact E.tripleExtrema.error_unrestrictedCenter_le (Set.mem_image_of_mem _ hP)

/-- The exact minimax replacement radius over arbitrary output matrices,
including non-Hermitian ones, is half the output diameter. -/
theorem isLeast_triple_unrestrictedCenterError :
    IsLeast {R : ℝ | ∃ C : Mat 3, ∀ P ∈ densityMatrices d,
      traceNorm (effectReadoutMap E.ops P - C) ≤ R} E.tripleExtrema.width := by
  constructor
  · obtain ⟨C, _, hC⟩ := E.triple_positiveCenter_attains
    exact ⟨C, hC⟩
  · rintro R ⟨C, hC⟩
    obtain ⟨P, hP, Q, hQ, hdiam⟩ := E.isGreatest_outputStateTraceNorms_triple.1
    have h := traceNorm_sub_le_add (effectReadoutMap E.ops P - C)
      (effectReadoutMap E.ops Q - C)
    rw [sub_sub_sub_cancel_right, ← hdiam] at h
    linarith [hC P hP, hC Q hQ]

/-- Normalizing the replacement center increases the optimal error by at most
a factor of four thirds. The comparison also holds when both radii vanish. -/
theorem triple_densityCenterError_bounds :
    let w := traceMemoryCoefficient (effectReadoutMap E.ops)
    let R := max E.tripleExtrema.width
      (max (2 * E.tripleExtrema.upperExcess / 3) (2 * E.tripleExtrema.lowerDeficit / 3))
    w ≤ R ∧ R ≤ 4 * w / 3 := by
  dsimp only
  rw [E.traceMemoryCoefficient_effectReadout_triple, ← E.tripleExtrema.two_mul_probabilityRadius]
  exact E.tripleExtrema.probabilityCenterError_bounds

end POVM

namespace POVM

/-- Measuring in the three-coordinate basis followed by uniform outcome noise.
The parameter is the probability of retaining the basis outcome. -/
def noisyBasisTriple (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) : POVM 3 3 where
  ops i := ((((1 - s) / 3 : ℝ) : ℂ) • (1 : Mat 3)) + single i i (s : ℂ)
  posSemidef i := by
    refine (PosSemidef.one.smul (by exact_mod_cast show 0 ≤ (1 - s) / 3 by linarith)).add ?_
    rw [← diagonal_single, posSemidef_diagonal_iff]
    intro j
    by_cases h : j = i
    · simpa [h] using (Complex.nonneg_iff.mpr ⟨h₀, rfl⟩ : 0 ≤ (s : ℂ))
    · simp [Pi.single, h]
  sum_eq_one := by
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, sum_single_eq_diagonal]
    rw [show (diagonal (fun _ : Fin 3 ↦ (s : ℂ))) = (s : ℂ) • (1 : Mat 3) by
      have h := diagonal_smul (s : ℂ) (1 : Fin 3 → ℂ)
      have hf : (s : ℂ) • (1 : Fin 3 → ℂ) = (fun _ ↦ (s : ℂ)) := by
        funext i
        change (s : ℂ) * 1 = _
        exact mul_one _
      rwa [diagonal_one', hf] at h]
    rw [← add_smul]
    have h : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    rw [h]
    push_cast
    have hc : (3 : ℂ) * ((1 - (s : ℂ)) / 3) + (s : ℂ) = 1 := by ring
    rw [hc, one_smul]

/-- On density inputs, the noisy basis measurement adds a uniform offset to the scaled diagonal. -/
theorem noisyBasisTriple_probability (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1)
    {P : Mat 3} (hP : P ∈ densityMatrices 3) (i : Fin 3) :
    (noisyBasisTriple s h₀ h₁).probabilityTriple P i = (1 - s) / 3 + s * (P i i).re := by
  change (((((1 - s) / 3 : ℝ) : ℂ) • (1 : Mat 3) + single i i (s : ℂ)) * P).trace.re = _
  rw [add_mul, smul_mul_assoc, one_mul, trace_add, trace_smul, hP.2, smul_eq_mul, mul_one]
  rw [trace_mul_comm (single i i (s : ℂ)) P, trace_mul_single]
  simp [Complex.mul_re, mul_comm]

private theorem noisyBasisTriple_endpoints (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1)
    (i : Fin 3) :
    (noisyBasisTriple s h₀ h₁).tripleExtrema.lower i = (1 - s) / 3 ∧
      (noisyBasisTriple s h₀ h₁).tripleExtrema.upper i = (1 - s) / 3 + s := by
  let E := noisyBasisTriple s h₀ h₁
  let e := E.tripleExtrema
  let P (j : Fin 3) : Mat 3 := diagonal (fun k ↦ (((if j = k then 1 else 0) : ℝ) : ℂ))
  have hP (j : Fin 3) : P j ∈ densityMatrices 3 := by
    apply diagonal_ofReal_mem_densityMatrices
    · intro k
      split <;> norm_num
    · simp
  have hex (j : Fin 3) :
      E.probabilityTriple (P j) i = (1 - s) / 3 + s * (if j = i then 1 else 0) := by
    rw [noisyBasisTriple_probability s h₀ h₁ (hP j)]
    simp [P]
  have hr {X : Mat 3} (hX : X ∈ densityMatrices 3) :
      E.probabilityTriple X i ∈ Set.Icc ((1 - s) / 3) ((1 - s) / 3 + s) := by
    rw [noisyBasisTriple_probability s h₀ h₁ hX]
    have hp := density_diagonal_probability hX
    have hi : (X i i).re ≤ 1 := by
      rw [← hp.2]
      exact Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
    exact ⟨le_add_of_nonneg_right (mul_nonneg h₀ (hp.1 i)), by
      simpa only [mul_one] using add_le_add_right (mul_le_mul_of_nonneg_left hi h₀) ((1 - s) / 3)⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have hmin := (e.bounds _ (Set.mem_image_of_mem E.probabilityTriple (hP j)) i).1
  have hmax := (e.bounds _ (Set.mem_image_of_mem E.probabilityTriple (hP i)) i).2
  rw [hex, ite_eq_right hj, mul_zero, add_zero] at hmin
  rw [hex, ite_eq_left rfl, mul_one] at hmax
  obtain ⟨_, ⟨X, hX, rfl⟩, hXi⟩ := e.attainLower i
  obtain ⟨_, ⟨Y, hY, rfl⟩, hYi⟩ := e.attainUpper i
  exact ⟨le_antisymm hmin (hXi ▸ (hr hX).1), le_antisymm (hYi ▸ (hr hY).2) hmax⟩

/-- The factor four thirds is attained by genuine quantum measurements, even with
strictly positive uniform noise: their ordinary unrestricted radius is the
retention probability, and their density-center radius is four thirds of it. -/
theorem noisyBasisTriple_exact_centerErrors (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    let E := noisyBasisTriple s h₀ h₁
    IsLeast {R : ℝ | ∃ C : Mat 3, ∀ P ∈ densityMatrices 3,
      traceNorm (effectReadoutMap E.ops P - C) ≤ R} s ∧
    IsLeast {R : ℝ | ∃ C ∈ densityMatrices 3, ∀ P ∈ densityMatrices 3,
      traceNorm (effectReadoutMap E.ops P - C) ≤ R} (4 * s / 3) := by
  let E := noisyBasisTriple s h₀ h₁
  let e := E.tripleExtrema
  have hlo i : e.lower i = (1 - s) / 3 := (noisyBasisTriple_endpoints s h₀ h₁ i).1
  have hhi i : e.upper i = (1 - s) / 3 + s := (noisyBasisTriple_endpoints s h₀ h₁ i).2
  have hw : e.width = s := by
    let w (i : Fin 3) := e.upper i - e.lower i
    change max (w 0) (max (w 1) (w 2)) = s
    have hh i : w i = s := by dsimp [w]; rw [hlo, hhi]; ring
    simp [hh]
  have hL : e.upperExcess = 2 * s := by
    simp only [ProbabilityTriple.Extrema.upperExcess, Fin.sum_univ_three, hhi]
    ring
  have hU : e.lowerDeficit = s := by
    simp only [ProbabilityTriple.Extrema.lowerDeficit, Fin.sum_univ_three, hlo]
    ring
  have hu := E.isLeast_triple_unrestrictedCenterError
  have hd := E.isLeast_triple_densityCenterError
  change IsLeast _ e.width at hu
  change IsLeast _ (max e.width (max (2 * e.upperExcess / 3) (2 * e.lowerDeficit / 3))) at hd
  rw [hw] at hu
  rw [hw, hL, hU, max_eq_left (by linarith : 2 * s / 3 ≤ 2 * (2 * s) / 3),
    max_eq_right (by linarith : s ≤ 2 * (2 * s) / 3),
    show 2 * (2 * s) / 3 = 4 * s / 3 by ring] at hd
  exact ⟨hu, hd⟩

end POVM
