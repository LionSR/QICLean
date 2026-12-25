/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Optimization.FiniteSpikeCenter
public import QICLean.Channel.Positive.BasisMeasurePrepareReplacement
public import QICLean.Channel.POVM.ProjectiveDiameter
import QICLean.Channel.POVM.TraceMemory
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Analysis.TraceNorm.Variational

/-!
# Exact replacement radii of noisy coordinate measurements

For a fixed real trace of the replacement, the uniform diagonal center
is optimal, even among complex matrices and against entangled inputs.
The finite-reference reduction to the basis preparations and the
absolute-sum minimax theorem give the exact value. In particular, density
centers and unrestricted centers have different optimal radii at positive
retention in dimension three or greater.
-/

@[expose] public section

open Finset
open scoped Matrix ComplexOrder

noncomputable section

namespace Matrix

variable {d r : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" k:max => Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ

/-- The absolute real diagonal entries of an arbitrary complex matrix
sum to at most its trace norm. A diagonal sign unitary certifies the bound. -/
theorem sum_abs_re_diag_le_traceNorm (A : Mat) :
    (∑ i, |(A i i).re|) ≤ traceNorm A := by
  let v (i : Fin d) : ℂ := if 0 ≤ (A i i).re then 1 else -1
  let U := diagonal v
  have hU : U ∈ unitaryGroup (Fin d) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, show U = diagonal v from rfl,
      diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : 0 ≤ (A i i).re <;> simp [v, h]
  have htr : (Aᴴ * U).trace.re = ∑ i, |(A i i).re| := by
    simp only [U, trace, diag, mul_diagonal, Complex.re_sum, conjTranspose_apply]
    apply sum_congr rfl
    intro i _
    by_cases h : 0 ≤ (A i i).re
    · simp [v, h, abs_of_nonneg h]
    · simp [v, h, abs_of_neg (not_le.mp h)]
  rw [← htr]
  exact (Complex.re_le_norm _).trans (norm_trace_conjTranspose_mul_unitary_le A hU)

/-- The diagonal preparation with baseline `b` and increment `s` at
the measured coordinate. Normalization is not imposed by the definition. -/
def spikeBasisPreparation (b s : ℝ) (i : Fin d) : Mat :=
  diagonal fun j => (FiniteSpike.vertex b s i j : ℂ)

/-- The constant diagonal center of prescribed mass. -/
def uniformTraceCenter (d : ℕ) (t : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  diagonal fun _ => ((t / (d : ℝ) : ℝ) : ℂ)

/-- The trace of the constant diagonal center equals its prescribed mass. -/
theorem trace_uniformTraceCenter [NeZero d] (t : ℝ) :
    (uniformTraceCenter d t).trace = (t : ℂ) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [uniformTraceCenter, trace_diagonal, ← Complex.ofReal_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd]

/-- The uniform center is positive semidefinite at nonnegative mass. -/
theorem uniformTraceCenter_posSemidef {t : ℝ} (ht : 0 ≤ t) :
    (uniformTraceCenter d t).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  exact Complex.nonneg_iff.mpr ⟨div_nonneg ht (Nat.cast_nonneg d), rfl⟩

/-- At prescribed mass one the constant center is a density matrix. -/
theorem uniformTraceCenter_one_mem_densityMatrices [NeZero d] :
    uniformTraceCenter d 1 ∈ densityMatrices d :=
  ⟨uniformTraceCenter_posSemidef zero_le_one, by simpa using trace_uniformTraceCenter (d := d) 1⟩

/-- The exact trace-norm error from each vertex to the uniform center. -/
theorem traceNorm_spikeBasisPreparation_sub_uniform [NeZero d] (b s t : ℝ) (i : Fin d) :
    traceNorm (spikeBasisPreparation b s i - uniformTraceCenter d t) =
      FiniteSpike.radius d b s t := by
  have h : spikeBasisPreparation b s i - uniformTraceCenter d t =
      diagonal (fun j => ((FiniteSpike.vertex b s i j - t / (d : ℝ) : ℝ) : ℂ)) := by
    simp only [spikeBasisPreparation, uniformTraceCenter, diagonal_sub, Complex.ofReal_sub]
  rw [h, traceNorm_diagonal_ofReal, FiniteSpike.sum_abs_vertex_sub_uniform]

/-- The uniform center attains its error bound on all joint states
with any finite untouched reference. -/
theorem traceNorm_spikeBasis_replacement_uniform_le [NeZero d] (b s t : ℝ)
    {X : Joint r} (hX : X.PosSemidef) (htr : X.trace = 1) :
    traceNorm (tensorMapId (basisMeasurePrepare (spikeBasisPreparation b s)) X -
      tensorMapId (tracePrepareMap (α := Fin d) (uniformTraceCenter d t)) X) ≤
      FiniteSpike.radius d b s t := by
  exact traceNorm_basisMeasurePrepare_replacement_le _ _
    (fun i => (traceNorm_spikeBasisPreparation_sub_uniform b s t i).le) X hX htr

/-- No complex center with the same real trace can improve on the
uniform error bound, even for one prescribed nonempty reference. -/
theorem spikeBasis_replacement_lower_of_real_trace [NeZero d] [NeZero r]
    (b s t : ℝ) {ζ : Mat} (hζ : ζ.trace.re = t) {C : ℝ}
    (hC : ∀ X : Joint r, X.PosSemidef → X.trace = 1 →
      traceNorm (tensorMapId (basisMeasurePrepare (spikeBasisPreparation b s)) X -
        tensorMapId (tracePrepareMap (α := Fin d) ζ) X) ≤ C) :
    FiniteSpike.radius d b s t ≤ C := by
  have hs : (∑ j, (ζ j j).re) = t := by
    simpa only [trace, diag, Complex.re_sum] using hζ
  refine FiniteSpike.radius_le_of_bounds b s t hs fun i => ?_
  have h := sum_abs_re_diag_le_traceNorm (spikeBasisPreparation b s i - ζ)
  simp only [Matrix.sub_apply, spikeBasisPreparation, diagonal_apply_eq, Complex.sub_re,
    Complex.ofReal_re] at h
  exact h.trans ((basisMeasurePrepare_reference_replacement_le_iff (r := r)
    (spikeBasisPreparation b s) ζ C).mp hC i)

/-- The exact finite-reference minimax error at prescribed real trace;
the uniform center attains it for every nonempty reference dimension. -/
theorem isLeast_spikeBasis_replacement_of_real_trace [NeZero d] [NeZero r] (b s t : ℝ) :
    IsLeast
      {C : ℝ | ∃ ζ : Mat, ζ.trace.re = t ∧
        ∀ X : Joint r, X.PosSemidef → X.trace = 1 →
          traceNorm (tensorMapId (basisMeasurePrepare (spikeBasisPreparation b s)) X -
            tensorMapId (tracePrepareMap (α := Fin d) ζ) X) ≤ C}
      (FiniteSpike.radius d b s t) := by
  constructor
  · have htr : (uniformTraceCenter d t).trace.re = t := by
      rw [trace_uniformTraceCenter, Complex.ofReal_re]
    exact ⟨uniformTraceCenter d t, htr,
      fun _ hp ht => traceNorm_spikeBasis_replacement_uniform_le b s t hp ht⟩
  · rintro C ⟨ζ, ht, hC⟩
    exact spikeBasis_replacement_lower_of_real_trace b s t ht hC

/-- Coordinate measurement with retention probability `s` and uniform
classical output noise. The outcome records are stored in the same basis. -/
def noisyBasisReadout (d : ℕ) (s : ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  basisMeasurePrepare (spikeBasisPreparation ((1 - s) / (d : ℝ)) s)

/-- The noisy readout is the channel of the diagonal effects with
uniform background and one boosted coordinate per outcome. -/
theorem noisyBasisReadout_eq_effectReadoutMap (s : ℝ) :
    noisyBasisReadout d s =
      effectReadoutMap (spikeBasisPreparation ((1 - s) / (d : ℝ)) s) := by
  ext X a b
  simp only [noisyBasisReadout, basisMeasurePrepare_apply, effectReadoutMap_apply]
  by_cases hab : a = b
  · subst b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      spikeBasisPreparation, diagonal_apply_eq,
      trace, diag, diagonal_mul]
    refine sum_congr rfl fun i _ => ?_
    have he : FiniteSpike.vertex ((1 - s) / (d : ℝ)) s i a =
        FiniteSpike.vertex ((1 - s) / (d : ℝ)) s a i := by
      simp only [FiniteSpike.vertex, eq_comm (a := a)]
    rw [he, mul_comm]
  · simp [Matrix.sum_apply, Matrix.smul_apply, spikeBasisPreparation, hab]

/-- The noisy coordinate readout is trace preserving and completely
positive for retention probabilities between zero and one. -/
theorem isChannel_noisyBasisReadout [NeZero d] {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    IsChannel (noisyBasisReadout d s) := by
  apply basisMeasurePrepare_isChannel
  intro i
  let b := (1 - s) / (d : ℝ)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hs1) (Nat.cast_nonneg d)
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  refine ⟨PosSemidef.diagonal fun j => Complex.nonneg_iff.mpr ⟨?_, rfl⟩, ?_⟩
  · change 0 ≤ FiniteSpike.vertex b s i j
    unfold FiniteSpike.vertex
    split_ifs
    · exact add_nonneg hb hs
    · exact hb
  · change (spikeBasisPreparation b s i).trace = 1
    rw [spikeBasisPreparation, trace_diagonal, ← Complex.ofReal_sum, FiniteSpike.sum_vertex]
    have h : (d : ℝ) * b + s = 1 := by
      dsimp only [b]
      field_simp [hd]
      ring
    simp [h]

/-- Scaling a map scales its trace-memory coefficient; adding any
fixed trace replacement leaves differences of density inputs unchanged. -/
theorem traceMemoryCoefficient_smul_add_tracePrepareMap {a b : ℕ}
    (T : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ)
    (c : ℂ) (ζ : Matrix (Fin b) (Fin b) ℂ) :
    traceMemoryCoefficient (c • T + tracePrepareMap ζ) = ‖c‖ * traceMemoryCoefficient T := by
  let R := c • T + tracePrepareMap ζ
  have he {P Q : Matrix (Fin a) (Fin a) ℂ} (hP : P ∈ densityMatrices a)
      (hQ : Q ∈ densityMatrices a) :
      traceNorm (R P - R Q) = ‖c‖ * traceNorm (T P - T Q) := by
    change traceNorm ((c • T P + tracePrepareMap ζ P) -
      (c • T Q + tracePrepareMap ζ Q)) = _
    rw [tracePrepareMap_apply, tracePrepareMap_apply, hP.2, hQ.2, one_smul,
      add_sub_add_right_eq_sub, ← smul_sub, traceNorm_smul]
  change traceMemoryCoefficient R = _
  apply le_antisymm
  · apply traceMemoryCoefficient_le_of_density _ (mul_nonneg (norm_nonneg _)
      (traceMemoryCoefficient_nonneg _))
    intro P hP Q hQ
    rw [he hP hQ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (traceNorm_map_sub_le_traceMemoryCoefficient T hP hQ)
      (norm_nonneg _)
  · by_cases hc : ‖c‖ = 0
    · simpa only [hc, zero_mul] using traceMemoryCoefficient_nonneg R
    have hc' : 0 < ‖c‖ := (norm_nonneg _).lt_of_ne (Ne.symm hc)
    have hback : traceMemoryCoefficient T ≤ traceMemoryCoefficient R / ‖c‖ := by
      apply traceMemoryCoefficient_le_of_density _
        (div_nonneg (traceMemoryCoefficient_nonneg _) hc'.le)
      intro P hP Q hQ
      have hh := traceNorm_map_sub_le_traceMemoryCoefficient R hP hQ
      rw [he hP hQ] at hh
      rw [div_mul_eq_mul_div, le_div_iff₀ hc', mul_comm (traceNorm (T P - T Q))]
      exact hh
    simpa only [mul_comm (traceMemoryCoefficient T)] using (le_div_iff₀ hc').mp hback

/-- Uniform classical noise is a fixed trace replacement plus a scalar
multiple of the exact coordinate measurement. -/
theorem noisyBasisReadout_eq_smul_add_tracePrepareMap (s : ℝ) :
    noisyBasisReadout d s =
      (s : ℂ) • basisMeasurePrepare (fun i : Fin d => single i i 1) +
        tracePrepareMap (diagonal fun _ : Fin d => (((1 - s) / (d : ℝ) : ℝ) : ℂ)) := by
  let b := ((1 - s) / (d : ℝ) : ℝ)
  let A : Mat := diagonal fun _ => (b : ℂ)
  have hp (i : Fin d) : spikeBasisPreparation b s i = (s : ℂ) • single i i 1 + A := by
    ext j k
    by_cases hjk : j = k
    · subst k
      by_cases h : j = i
      · subst j
        simp [spikeBasisPreparation, A, FiniteSpike.vertex, add_comm]
      · simp [spikeBasisPreparation, A, FiniteSpike.vertex, h, Ne.symm h]
    · have h : ¬(i = j ∧ i = k) := fun h => hjk (h.1.symm.trans h.2)
      simp [spikeBasisPreparation, A, hjk, h]
  apply LinearMap.ext
  intro X
  change basisMeasurePrepare (spikeBasisPreparation b s) X =
    (s : ℂ) • basisMeasurePrepare (fun i : Fin d => single i i 1) X +
      tracePrepareMap A X
  simp only [basisMeasurePrepare_apply, hp, smul_add, sum_add_distrib, tracePrepareMap_apply,
    ← sum_smul]
  congr 1
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_comm (X i i) (s : ℂ)]

/-- With at least two outcomes, the trace-memory coefficient of the
noisy measurement is exactly the retention probability. -/
theorem traceMemoryCoefficient_noisyBasisReadout (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    traceMemoryCoefficient (noisyBasisReadout d s) = s := by
  rw [noisyBasisReadout_eq_smul_add_tracePrepareMap,
    traceMemoryCoefficient_smul_add_tracePrepareMap,
    traceMemoryCoefficient_basisMeasurePrepare_orthogonal hd, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs]

/-- Exact error of the noisy basis readout for centers of prescribed
real trace. The formula is independent of the nonempty reference size. -/
theorem isLeast_noisyBasisReadout_replacement_of_real_trace [NeZero d] [NeZero r]
    (s t : ℝ) :
    IsLeast
      {C : ℝ | ∃ ζ : Mat, ζ.trace.re = t ∧
        ∀ X : Joint r, X.PosSemidef → X.trace = 1 →
          traceNorm (tensorMapId (noisyBasisReadout d s) X -
            tensorMapId (tracePrepareMap (α := Fin d) ζ) X) ≤ C}
      (|s + (1 - s - t) / (d : ℝ)| + ((d : ℝ) - 1) * |(1 - s - t) / (d : ℝ)|) := by
  have he : FiniteSpike.radius d ((1 - s) / (d : ℝ)) s t =
      |s + (1 - s - t) / (d : ℝ)| + ((d : ℝ) - 1) * |(1 - s - t) / (d : ℝ)| := by
    unfold FiniteSpike.radius
    have hu : (1 - s) / (d : ℝ) + s - t / (d : ℝ) = s + (1 - s - t) / (d : ℝ) := by ring
    have hv : (1 - s) / (d : ℝ) - t / (d : ℝ) = (1 - s - t) / (d : ℝ) := by ring
    rw [hu, hv]
  rw [← he]
  exact isLeast_spikeBasis_replacement_of_real_trace _ _ _

private theorem radius_noisy_one [NeZero d] {s : ℝ} (hs : 0 ≤ s) :
    FiniteSpike.radius d ((1 - s) / (d : ℝ)) s 1 =
      2 * s * (1 - 1 / (d : ℝ)) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne d))
  have h₁ : (1 - s) / (d : ℝ) + s - 1 / (d : ℝ) = s * (1 - 1 / (d : ℝ)) := by
    field_simp [hd]
    ring
  have h₂ : (1 - s) / (d : ℝ) - 1 / (d : ℝ) = -(s / (d : ℝ)) := by ring
  have hn : 0 ≤ 1 - 1 / (d : ℝ) := sub_nonneg.mpr
    ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd1)).mpr (by simpa only [one_mul] using hd1))
  rw [FiniteSpike.radius, h₁, h₂, abs_neg, abs_of_nonneg (mul_nonneg hs hn),
    abs_of_nonneg (div_nonneg hs (Nat.cast_nonneg d))]
  field_simp [hd]
  ring

/-- Density replacements for the noisy basis channel have optimal
unhalved trace-norm error `2 * s * (1 - 1 / d)` for every nonempty
finite reference. The uniform density matrix attains the bound. -/
theorem isLeast_noisyBasisReadout_density_replacement [NeZero d] [NeZero r]
    {s : ℝ} (hs : 0 ≤ s) :
    IsLeast
      {C : ℝ | ∃ ζ ∈ densityMatrices d, ∀ X : Joint r, X.PosSemidef → X.trace = 1 →
        traceNorm (tensorMapId (noisyBasisReadout d s) X -
          tensorMapId (tracePrepareMap (α := Fin d) ζ) X) ≤ C}
      (2 * s * (1 - 1 / (d : ℝ))) := by
  rw [← radius_noisy_one hs]
  constructor
  · exact ⟨uniformTraceCenter d 1, uniformTraceCenter_one_mem_densityMatrices,
      fun _ hX htr => traceNorm_spikeBasis_replacement_uniform_le _ _ _ hX htr⟩
  · rintro C ⟨ζ, hζ, hC⟩
    exact spikeBasis_replacement_lower_of_real_trace _ _ 1
      (by rw [hζ.2, Complex.one_re]) hC

/-- For at least two outcomes the unrestricted optimal error is `s`.
It is attained by the diagonal background preparation of trace `1-s`. -/
theorem isLeast_noisyBasisReadout_unrestricted_replacement [NeZero r] {s : ℝ}
    (hd : 2 ≤ d) (hs : 0 ≤ s) :
    IsLeast
      {C : ℝ | ∃ ζ : Mat, ∀ X : Joint r, X.PosSemidef → X.trace = 1 →
        traceNorm (tensorMapId (noisyBasisReadout d s) X -
          tensorMapId (tracePrepareMap (α := Fin d) ζ) X) ≤ C} s := by
  let : NeZero d := ⟨by omega⟩
  let b := (1 - s) / (d : ℝ)
  constructor
  · refine ⟨uniformTraceCenter d ((d : ℝ) * b), fun X hX ht => ?_⟩
    have hu := traceNorm_spikeBasis_replacement_uniform_le b s ((d : ℝ) * b) hX ht
    simpa only [b, FiniteSpike.radius_baseline, abs_of_nonneg hs, noisyBasisReadout] using hu
  · rintro C ⟨ζ, hC⟩
    have hr : s ≤ FiniteSpike.radius d b s ζ.trace.re := by
      simpa only [abs_of_nonneg hs] using FiniteSpike.abs_increment_le_radius hd b s ζ.trace.re
    exact hr.trans (spikeBasis_replacement_lower_of_real_trace b s _ rfl hC)

end Matrix
