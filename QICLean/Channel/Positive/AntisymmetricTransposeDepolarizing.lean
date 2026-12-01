/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QICLean.Algebra.Hermitian.MaximallyMixed
import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Channel.Positive.Examples
import QICLean.Channel.Positive.StateMinorization

/-!
# Strict contraction without state minorization

The antisymmetric transpose-depolarizing endpoint has no nonzero common
positive lower bound for its output states, even though its trace-memory
coefficient is exactly `1/(d-1)`. The coefficient is attained by two
coordinate pure states, including after any number of iterations.

The channel is the negative endpoint in Datta, Holevo and Suhov,
*Additivity for transpose depolarizing channels*, equations (5) and (6).
-/

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "q" => (((d : ℝ) - 1)⁻¹)

/-- The antisymmetric endpoint is the normalized reduction map after transposition. -/
def antisymmetricTransposeDepolarizing (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  ((((d : ℝ) - 1)⁻¹ : ℝ) : ℂ) •
    (reductionMap d 1).comp (transposeLinearMapComplex (Fin d))

/-- The channel acts by `A ↦ (tr(A) I - Aᵀ)/(d - 1)`. -/
theorem antisymmetricTransposeDepolarizing_apply (A : Mat) :
    antisymmetricTransposeDepolarizing d A =
      ((q : ℝ) : ℂ) • (A.trace • (1 : Mat) - Aᵀ) := by
  rw [antisymmetricTransposeDepolarizing, LinearMap.smul_apply,
    reductionMap_one_comp_transpose_apply]

/-- The normalization preserves the trace when the dimension is at least two. -/
theorem trace_antisymmetricTransposeDepolarizing (hd : 2 ≤ d) (A : Mat) :
    (antisymmetricTransposeDepolarizing d A).trace = A.trace := by
  rw [antisymmetricTransposeDepolarizing_apply, trace_smul, trace_sub, trace_smul,
    trace_one, trace_transpose]
  simp only [Fintype.card_fin, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one]
  have h : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  field_simp

private theorem inv_dimension_sub_one_nonneg (hd : 2 ≤ d) : 0 ≤ q := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact inv_nonneg.mpr (by linarith)

/-- Complete copositivity of the reduction map gives complete positivity
of the endpoint. -/
theorem antisymmetricTransposeDepolarizing_isKrausCPTP (hd : 2 ≤ d) :
    IsKrausCPTP (antisymmetricTransposeDepolarizing d) := by
  have : NeZero d := ⟨by omega⟩
  have hcp : IsCPMap ((reductionMap d 1).comp (transposeLinearMapComplex (Fin d))) :=
    reductionMap_one_isCompletelyCopositiveMap
  exact isKrausCPTP_of_isKrausCP_trace_preserving
    ((isKrausCP_iff_isCPMap.mpr hcp).nonneg_smul (inv_dimension_sub_one_nonneg hd))
    (trace_antisymmetricTransposeDepolarizing hd)

private theorem transpose_isometry_on_density_differences {P Q : Mat}
    (hP : P ∈ densityMatrices d) (hQ : Q ∈ densityMatrices d) :
    traceNorm (Qᵀ - Pᵀ) = traceNorm (P - Q) := by
  let T := transposeLinearMapComplex (Fin d)
  have hpos : IsPositiveMap T := fun _ h => h.transpose
  have htr (A : Mat) : (T A).trace = A.trace := trace_transpose A
  have hle := traceNorm_map_sub_map_le_of_positive_of_tracePreserving hpos htr
    hQ.1 hP.1 hQ.2 hP.2
  have hre := traceNorm_map_sub_map_le_of_positive_of_tracePreserving hpos htr
    hP.1.transpose hQ.1.transpose
    (by simpa only [trace_transpose] using hP.2)
    (by simpa only [trace_transpose] using hQ.2)
  change traceNorm (Qᵀ - Pᵀ) ≤ traceNorm (Q - P) at hle
  change traceNorm (Pᵀᵀ - Qᵀᵀ) ≤ traceNorm (Pᵀ - Qᵀ) at hre
  have hsymm (X Y : Mat) : traceNorm (X - Y) = traceNorm (Y - X) := by
    rw [← neg_sub Y X, ← neg_one_smul ℂ, traceNorm_smul, norm_neg, norm_one, one_mul]
  rw [transpose_transpose, transpose_transpose, hsymm Pᵀ Qᵀ] at hre
  exact le_antisymm (hle.trans_eq (hsymm Q P)) hre

/-- Every pair of density matrices has its trace distance scaled by the
same factor. -/
theorem traceNorm_sub_antisymmetricTransposeDepolarizing (hd : 2 ≤ d)
    {P Q : Mat} (hP : P ∈ densityMatrices d) (hQ : Q ∈ densityMatrices d) :
    traceNorm (antisymmetricTransposeDepolarizing d P -
      antisymmetricTransposeDepolarizing d Q) = q * traceNorm (P - Q) := by
  rw [antisymmetricTransposeDepolarizing_apply, antisymmetricTransposeDepolarizing_apply,
    hP.2, hQ.2, one_smul, ← smul_sub,
    show (1 - Pᵀ) - (1 - Qᵀ) = Qᵀ - Pᵀ by abel,
    traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_dimension_sub_one_nonneg hd),
    transpose_isometry_on_density_differences hP hQ]

private theorem coordinate_mem_density (i : Fin d) :
    Matrix.single i i (1 : ℂ) ∈ densityMatrices d := by
  refine ⟨?_, by simp⟩
  rw [← diagonal_single, posSemidef_diagonal_iff]
  intro j
  by_cases hj : j = i <;> simp [hj]

private theorem exists_ne_density (hd : 2 ≤ d) :
    ∃ P ∈ densityMatrices d, ∃ Q ∈ densityMatrices d, P ≠ Q := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  refine ⟨_, coordinate_mem_density i, _, coordinate_mem_density j, ?_⟩
  intro he
  have h := congrArg (fun A : Mat => A i i) he
  simp [hij.symm] at h

/-- On coordinate input `i` the output vanishes in coordinate `i`. -/
theorem antisymmetricTransposeDepolarizing_single_apply_diag (i : Fin d) :
    antisymmetricTransposeDepolarizing d (Matrix.single i i 1) i i = 0 := by
  simp [antisymmetricTransposeDepolarizing_apply, transpose_single]

/-- Every positive common minorant vanishes: the coordinate states test
all diagonal entries of the putative minorant. -/
theorem eq_zero_of_mem_stateMinorants_antisymmetricTransposeDepolarizing
    {B : Mat} (hB : B ∈ stateMinorants (antisymmetricTransposeDepolarizing d)) :
    B = 0 := by
  obtain ⟨hb, hle⟩ := mem_stateMinorants_iff_le_density_outputs.1 hB
  apply hb.trace_eq_zero_iff.mp
  rw [Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  have hs := Matrix.le_iff.mp (hle _ (coordinate_mem_density i))
  have hi := hs.diag_nonneg (i := i)
  rw [Matrix.sub_apply, antisymmetricTransposeDepolarizing_single_apply_diag, zero_sub,
    neg_nonneg] at hi
  exact le_antisymm hi hb.diag_nonneg

/-- The state-level minorization mass is zero. -/
theorem stateMinorizationMass_antisymmetricTransposeDepolarizing (hd : 2 ≤ d) :
    stateMinorizationMass (antisymmetricTransposeDepolarizing d) = 0 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨B, hB, hmax⟩ := exists_stateMinorant_trace_eq_mass
    (antisymmetricTransposeDepolarizing_isKrausCPTP hd).isKrausCP.isPositiveMap
    (trace_antisymmetricTransposeDepolarizing hd)
    (τ := (maximallyMixedOn : Mat)) ⟨maximallyMixedOn_posSemidef, maximallyMixedOn_trace⟩
  rw [eq_zero_of_mem_stateMinorants_antisymmetricTransposeDepolarizing hB,
    trace_zero, Complex.zero_re] at hmax
  exact hmax.symm

private theorem antisymmetricTransposeDepolarizing_mapsTo (hd : 2 ≤ d) :
    Set.MapsTo (antisymmetricTransposeDepolarizing d) (densityMatrices d) (densityMatrices d) := by
  intro P hP
  exact ⟨(antisymmetricTransposeDepolarizing_isKrausCPTP hd).isKrausCP.map_posSemidef hP.1,
    (trace_antisymmetricTransposeDepolarizing hd P).trans hP.2⟩

private theorem antisymmetricTransposeDepolarizing_pow_mapsTo (hd : 2 ≤ d) (n : ℕ) :
    Set.MapsTo ((antisymmetricTransposeDepolarizing d) ^ n)
      (densityMatrices d) (densityMatrices d) := by
  induction n with
  | zero => intro P hP; simpa using hP
  | succ n ih =>
    rw [pow_succ']
    exact (antisymmetricTransposeDepolarizing_mapsTo hd).comp ih

/-- Scaling on density differences is exactly multiplicative for powers
of this channel. -/
theorem traceNorm_sub_antisymmetricTransposeDepolarizing_pow (hd : 2 ≤ d) (n : ℕ)
    {P Q : Mat} (hP : P ∈ densityMatrices d) (hQ : Q ∈ densityMatrices d) :
    traceNorm (((antisymmetricTransposeDepolarizing d) ^ n) P -
      ((antisymmetricTransposeDepolarizing d) ^ n) Q) = q ^ n * traceNorm (P - Q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (antisymmetricTransposeDepolarizing d)]
    change traceNorm (antisymmetricTransposeDepolarizing d
      (((antisymmetricTransposeDepolarizing d) ^ n) P) -
      antisymmetricTransposeDepolarizing d (((antisymmetricTransposeDepolarizing d) ^ n) Q)) = _
    have hmap := antisymmetricTransposeDepolarizing_pow_mapsTo hd n
    rw [traceNorm_sub_antisymmetricTransposeDepolarizing hd (hmap hP) (hmap hQ),
      ih, pow_succ' q, mul_assoc]

/-- The power bound is sharp, including the identity at exponent zero. -/
theorem traceMemoryCoefficient_antisymmetricTransposeDepolarizing_pow
    (hd : 2 ≤ d) (n : ℕ) :
    traceMemoryCoefficient ((antisymmetricTransposeDepolarizing d) ^ n) = q ^ n := by
  have hscale {P Q : Mat} (hP : P ∈ densityMatrices d) (hQ : Q ∈ densityMatrices d) :=
    traceNorm_sub_antisymmetricTransposeDepolarizing_pow hd n hP hQ
  apply le_antisymm
  · exact traceMemoryCoefficient_le_of_density _ (pow_nonneg (inv_dimension_sub_one_nonneg hd) n)
      (fun _ hP _ hQ => (hscale hP hQ).le)
  · obtain ⟨P, hP, Q, hQ, hne⟩ := exists_ne_density hd
    have h := traceNorm_map_sub_le_traceMemoryCoefficient
      ((antisymmetricTransposeDepolarizing d) ^ n) hP hQ
    rw [hscale hP hQ] at h
    exact le_of_mul_le_mul_right h ((traceNorm_pos_iff _).2 (sub_ne_zero.mpr hne))

/-- The one-step trace-memory coefficient is `1/(d-1)`. -/
theorem traceMemoryCoefficient_antisymmetricTransposeDepolarizing (hd : 2 ≤ d) :
    traceMemoryCoefficient (antisymmetricTransposeDepolarizing d) = q := by
  simpa only [pow_one] using traceMemoryCoefficient_antisymmetricTransposeDepolarizing_pow hd 1

/-- From dimension three onward the channel is strictly contractive,
despite having no nonzero common state minorant. -/
theorem traceMemoryCoefficient_antisymmetricTransposeDepolarizing_lt_one (hd : 3 ≤ d) :
    traceMemoryCoefficient (antisymmetricTransposeDepolarizing d) < 1 := by
  rw [traceMemoryCoefficient_antisymmetricTransposeDepolarizing (by omega)]
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Squaring the channel gives an ordinary depolarizing map, with identity
weight `q²` and replacement weight `1 - q²`. -/
theorem antisymmetricTransposeDepolarizing_sq_apply (hd : 2 ≤ d) (A : Mat) :
    ((antisymmetricTransposeDepolarizing d) ^ 2) A =
      ((q ^ 2 : ℝ) : ℂ) • A +
        A.trace • (((1 - q ^ 2 : ℝ) : ℂ) • (maximallyMixedOn : Mat)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hscalar : q - q ^ 2 = (1 - q ^ 2) * (d : ℝ)⁻¹ := by
    have h₀ : (d : ℝ) ≠ 0 := by linarith
    have h₁ : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [pow_two]
  change antisymmetricTransposeDepolarizing d (antisymmetricTransposeDepolarizing d A) = _
  rw [antisymmetricTransposeDepolarizing_apply, trace_antisymmetricTransposeDepolarizing hd,
    antisymmetricTransposeDepolarizing_apply, transpose_smul, transpose_sub, transpose_smul,
    transpose_one, transpose_transpose, smul_sub, smul_sub, smul_sub,
    maximallyMixedOn]
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hscalar
  push_cast at hc ⊢
  simp only [smul_smul, pow_two] at hc ⊢
  rw [← hc]
  module

private theorem inv_dimension_sub_one_le_one (hd : 2 ≤ d) : q ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact inv_le_one_of_one_le₀ (by linarith)

/-- The replacement term in the two-step formula is a CP minorant:
the residual is the identity channel times a nonnegative scalar. -/
theorem isKrausCP_antisymmetricTransposeDepolarizing_sq_residual (hd : 2 ≤ d) :
    IsKrausCP ((antisymmetricTransposeDepolarizing d) ^ 2 -
      tracePrepareMap (α := Fin d) (((1 - q ^ 2 : ℝ) : ℂ) • (maximallyMixedOn : Mat))) := by
  have he : (antisymmetricTransposeDepolarizing d) ^ 2 -
      tracePrepareMap (α := Fin d) (((1 - q ^ 2 : ℝ) : ℂ) • (maximallyMixedOn : Mat)) =
      ((q ^ 2 : ℝ) : ℂ) • (LinearMap.id : Module.End ℂ Mat) := by
    ext A
    simp [antisymmetricTransposeDepolarizing_sq_apply hd, tracePrepareMap_apply]
  rw [he]
  exact isKrausCPTP_id.isKrausCP.nonneg_smul (sq_nonneg _)

/-- The two-step minorant is optimal even among all state minorants.
For `d ≥ 3` this shows that one step has zero minorization mass but two
steps have positive mass, attained with a CP residual. -/
theorem stateMinorizationMass_antisymmetricTransposeDepolarizing_sq (hd : 2 ≤ d) :
    stateMinorizationMass ((antisymmetricTransposeDepolarizing d) ^ 2) = 1 - q ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  let T := antisymmetricTransposeDepolarizing d
  let B : Mat := ((1 - q ^ 2 : ℝ) : ℂ) • maximallyMixedOn
  have hτ : (maximallyMixedOn : Mat) ∈ densityMatrices d :=
    ⟨maximallyMixedOn_posSemidef, maximallyMixedOn_trace⟩
  have hq : q ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (inv_dimension_sub_one_nonneg hd)
      (inv_dimension_sub_one_le_one hd) 2
  have hB : B.PosSemidef := maximallyMixedOn_posSemidef.smul
    (by exact_mod_cast sub_nonneg.mpr hq)
  have hminor : B ∈ stateMinorants (T ^ 2) :=
    mem_stateMinorants_of_isKrausCP_residual hB
      (isKrausCP_antisymmetricTransposeDepolarizing_sq_residual hd)
  have htr (A : Mat) : ((T ^ 2) A).trace = A.trace := by
    rw [pow_two]
    change (T (T A)).trace = A.trace
    rw [trace_antisymmetricTransposeDepolarizing hd, trace_antisymmetricTransposeDepolarizing hd]
  have hmass : B.trace.re = 1 - q ^ 2 := by
    simp only [B, trace_smul, maximallyMixedOn_trace, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hlow := trace_le_stateMinorizationMass htr hτ hminor
  rw [hmass] at hlow
  have hpos := (antisymmetricTransposeDepolarizing_isKrausCPTP hd).isKrausCP.isPositiveMap
  have hpos₂ : IsPositiveMap (T ^ 2) := by
    rw [pow_two]
    exact fun A hA => hpos (T A) (hpos A hA)
  have hup := traceMemoryCoefficient_le_one_sub_stateMinorizationMass hpos₂ htr hτ
  rw [traceMemoryCoefficient_antisymmetricTransposeDepolarizing_pow hd] at hup
  exact le_antisymm (by linarith) hlow

end Matrix
