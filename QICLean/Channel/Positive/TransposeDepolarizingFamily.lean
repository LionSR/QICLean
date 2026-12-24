/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.AntisymmetricTransposeDepolarizing
public import QICLean.Channel.Positive.TransposeDepolarizing
import QICLean.Channel.Positive.DepolarizingProjective
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Channel.Choi.Jamiolkowski
import QICLean.Channel.Choi.JamiolkowskiSpectrum
import QICLean.Channel.TraceNormContractivity

/-!
# The transpose-depolarizing line

The symmetric and antisymmetric channels are the endpoints of the family
of Datta, Holevo and Suhov, equations (1)–(6). On this line the trace-memory
coefficient and the best minorants in state order and completely positive
order have exact, piecewise-linear formulas.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Kronecker BigOperators

noncomputable section

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
local notation "a " t:max => ((1 - (t : ℝ)) / (d : ℝ))

/-- The transpose-depolarizing map with transpose weight `t`. -/
def transposeDepolarizing (d : ℕ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  Complex.ofReal ((1 - t) / d) • tracePrepareMap 1 +
    Complex.ofReal t • transposeLinearMapComplex (Fin d)

/-- The map's action is the sum of an isotropic trace term and scaled transposition. -/
theorem transposeDepolarizing_apply (t : ℝ) (X : Mat) :
    transposeDepolarizing d t X = Complex.ofReal (a t) • (X.trace • (1 : Mat)) +
      Complex.ofReal t • Xᵀ := by
  simp [transposeDepolarizing, transposeLinearMapComplex]

/-- Every parameter gives a trace-preserving map in nonzero dimension. -/
theorem trace_transposeDepolarizing [NeZero d] (t : ℝ) (X : Mat) :
    (transposeDepolarizing d t X).trace = X.trace := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [transposeDepolarizing_apply, trace_add, trace_smul, trace_smul, trace_smul,
    trace_one, trace_transpose]
  simp only [Fintype.card_fin, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_natCast]
  field_simp
  ring

/-- The right endpoint is the normalized symmetric Werner–Holevo map. -/
theorem transposeDepolarizing_upperEndpoint (hd : 2 ≤ d) :
    transposeDepolarizing d (((d : ℝ) + 1)⁻¹) = symmetricTransposeDepolarizing d := by
  let q : ℝ := ((d : ℝ) + 1)⁻¹
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : a q = q := by
    dsimp [q]
    field_simp
    ring
  apply LinearMap.ext
  intro X
  rw [transposeDepolarizing_apply, symmetricTransposeDepolarizing_apply, he, smul_add]

/-- The left endpoint is the normalized antisymmetric Werner–Holevo map. -/
theorem transposeDepolarizing_lowerEndpoint (hd : 2 ≤ d) :
    transposeDepolarizing d (-((d : ℝ) - 1)⁻¹) = antisymmetricTransposeDepolarizing d := by
  let q : ℝ := ((d : ℝ) - 1)⁻¹
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith
  have hd₁ : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have he : a (-q) = q := by
    dsimp [q]
    field_simp
    ring
  apply LinearMap.ext
  intro X
  rw [transposeDepolarizing_apply, antisymmetricTransposeDepolarizing_apply, he,
    Complex.ofReal_neg, neg_smul, smul_sub]
  exact (sub_eq_add_neg _ _).symm

/-- With the normalized Choi convention, the residual has the swap term
and the trace-and-prepare subtraction both divided by the input dimension. -/
theorem choiMatrix_transposeDepolarizing_sub_tracePrepare [NeZero d]
    (t : ℝ) (B : Mat) :
    ChoiRectangular.choiMatrix (transposeDepolarizing d t - tracePrepareMap B) =
      (1 / (d : ℂ)) •
        (Complex.ofReal (a t) • (1 : Joint) + Complex.ofReal t • swapMatrix d -
          B ⊗ₖ (1 : Mat)) := by
  change ChoiRectangular.choiMatrixLinearMap
    (transposeDepolarizing d t - tracePrepareMap B) = _
  rw [map_sub]
  change ChoiRectangular.choiMatrix (transposeDepolarizing d t) -
    ChoiRectangular.choiMatrix (tracePrepareMap (α := Fin d) B) = _
  rw [transposeDepolarizing, ChoiRectangular.choiMatrix_add,
    ChoiRectangular.choiMatrix_smul, ChoiRectangular.choiMatrix_smul,
    choiMatrix_tracePrepareMap, choiMatrix_tracePrepareMap,
    one_kronecker_one]
  have h := ChoiJamiolkowski.choiMatrix_transposeLinearMapComplex_eq_swap
    (Nat.pos_of_ne_zero (NeZero.ne d))
  change ChoiRectangular.choiMatrix (transposeLinearMapComplex (Fin d)) = _ at h
  rw [h, smul_sub, smul_add]
  module

private theorem transposeDepolarizing_choi_order [NeZero d] (t : ℝ) (B : Mat) :
    IsCPMap (transposeDepolarizing d t - tracePrepareMap B) ↔
      (Complex.ofReal (a t) • (1 : Joint) + Complex.ofReal t • swapMatrix d -
        B ⊗ₖ (1 : Mat)).PosSemidef := by
  rw [ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef,
    choiMatrix_transposeDepolarizing_sub_tracePrepare]
  set C : Joint := Complex.ofReal (a t) • (1 : Joint) + Complex.ofReal t • swapMatrix d -
      B ⊗ₖ (1 : Mat)
  constructor
  · intro h
    have hc := h.smul (show (0 : ℂ) ≤ (d : ℂ) by positivity)
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
    rwa [smul_smul, mul_one_div_cancel hd, one_smul] at hc
  · intro h
    exact h.smul (by positivity)

private theorem transposeDepolarizing_cp_trace_caps (hDim : 2 ≤ d) (t : ℝ) (B : Mat)
    (h : IsCPMap (transposeDepolarizing d t - tracePrepareMap B)) :
    B.trace.re ≤ (d : ℝ) * (a t + t) ∧ B.trace.re ≤ (d : ℝ) * (a t - t) := by
  let : NeZero d := ⟨by omega⟩
  let F := swapMatrix d
  have hC := (transposeDepolarizing_choi_order t B).1 h
  have hp := (one_add_swapMatrix_posSemidef d).trace_mul_nonneg hC
  have hm := (one_sub_swapMatrix_posSemidef d).trace_mul_nonneg hC
  have hpB : ((1 + F) * (B ⊗ₖ (1 : Mat))).trace = ((d : ℂ) + 1) * B.trace := by
    rw [add_mul, one_mul, trace_add, trace_kronecker, trace_one,
      trace_swapMatrix_mul_kronecker, mul_one, Fintype.card_fin]
    ring
  have hpF : (1 + F) * F = 1 + F := by
    simp [F, add_mul, swapMatrix_mul_self, add_comm]
  have hmF : (1 - F) * F = -(1 - F) := by
    simp [F, sub_mul, swapMatrix_mul_self]
  have hpI : (1 + F).trace = (d : ℂ) * ((d : ℂ) + 1) := by
    rw [trace_add, trace_one, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      trace_swapMatrix]
    ring
  have hmI : (1 - F).trace = (d : ℂ) * ((d : ℂ) - 1) := by
    rw [trace_sub, trace_one, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      trace_swapMatrix]
    ring
  change 0 ≤ ((1 + F) * _).trace at hp
  change 0 ≤ ((1 - F) * _).trace at hm
  rw [mul_sub, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, hpF, trace_sub, trace_add,
    trace_smul, trace_smul, hpI, hpB] at hp
  rw [mul_sub, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, hmF, trace_sub, trace_add,
    trace_smul, trace_smul, trace_neg, hmI,
    trace_one_sub_swapMatrix_mul_kronecker_one] at hm
  have hpR : 0 ≤ a t * ((d : ℝ) * (d + 1)) + t * (d * (d + 1)) -
      (d + 1) * B.trace.re := by
    simpa [smul_eq_mul, Complex.mul_re] using (Complex.nonneg_iff.mp hp).1
  have hmR : 0 ≤ a t * ((d : ℝ) * (d - 1)) - t * (d * (d - 1)) -
      (d - 1) * B.trace.re := by
    simpa [smul_eq_mul, Complex.mul_re, sub_eq_add_neg] using (Complex.nonneg_iff.mp hm).1
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hDim
  constructor
  · apply le_of_mul_le_mul_left _ (show (0 : ℝ) < d + 1 by linarith)
    linarith only [hpR]
  · apply le_of_mul_le_mul_left _ (show (0 : ℝ) < d - 1 by linarith)
    linarith only [hmR]

private theorem transposeDepolarizing_cp_scalar_minorant [NeZero d]
    (t c : ℝ) (hc : c ≤ a t - |t|) :
    IsCPMap (transposeDepolarizing d t -
      tracePrepareMap (Complex.ofReal c • (1 : Mat))) := by
  apply (transposeDepolarizing_choi_order _ _).2
  rw [smul_kronecker, one_kronecker_one]
  have hdiff : 0 ≤ a t - |t| - c := sub_nonneg.mpr hc
  rcases le_or_gt 0 t with ht | ht
  · have h : Complex.ofReal (a t) • (1 : Joint) + Complex.ofReal t • swapMatrix d -
        Complex.ofReal c • 1 =
      Complex.ofReal (a t - |t| - c) • 1 +
        Complex.ofReal t • (1 + swapMatrix d) := by
      rw [abs_of_nonneg ht, Complex.ofReal_sub, Complex.ofReal_sub, smul_add]
      module
    rw [h]
    exact (PosSemidef.one.smul (Complex.zero_le_real.mpr hdiff)).add
      ((one_add_swapMatrix_posSemidef d).smul (Complex.zero_le_real.mpr ht))
  · have h : Complex.ofReal (a t) • (1 : Joint) + Complex.ofReal t • swapMatrix d -
        Complex.ofReal c • 1 =
      Complex.ofReal (a t - |t| - c) • 1 +
        Complex.ofReal (-t) • (1 - swapMatrix d) := by
      rw [abs_of_neg ht, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_neg, smul_sub]
      module
    rw [h]
    exact (PosSemidef.one.smul (Complex.zero_le_real.mpr hdiff)).add
      ((one_sub_swapMatrix_posSemidef d).smul (Complex.zero_le_real.mpr (neg_nonneg.mpr ht.le)))

/-- Complete positivity holds precisely when the isotropic part dominates
the absolute transpose weight. -/
theorem transposeDepolarizing_isChannel_iff (hd : 2 ≤ d) (t : ℝ) :
    IsChannel (transposeDepolarizing d t) ↔ |t| ≤ a t := by
  let : NeZero d := ⟨by omega⟩
  have hzero : tracePrepareMap (α := Fin d) (0 : Mat) = 0 := by
    ext X i j
    simp
  constructor
  · intro h
    have hCP : IsCPMap (transposeDepolarizing d t - tracePrepareMap (0 : Mat)) := by
      simpa [hzero] using h.cp
    obtain ⟨hp, hm⟩ := transposeDepolarizing_cp_trace_caps hd t 0 hCP
    simp only [trace_zero, Complex.zero_re] at hp hm
    have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith only [nonneg_of_mul_nonneg_right hp hdR]
    · linarith only [nonneg_of_mul_nonneg_right hm hdR]
  · intro h
    refine ⟨?_, trace_transposeDepolarizing t⟩
    have hCP := transposeDepolarizing_cp_scalar_minorant (d := d) t 0 (sub_nonneg.mpr h)
    simpa [hzero] using hCP

/-- The allowed parameter interval in the usual affine coordinates. -/
theorem transposeDepolarizing_isChannel_iff_mem_interval (hd : 2 ≤ d) (t : ℝ) :
    IsChannel (transposeDepolarizing d t) ↔
      t ∈ Set.Icc (-(1 / ((d : ℝ) - 1))) (1 / ((d : ℝ) + 1)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℝ) < d := by linarith
  have hm : (0 : ℝ) < d - 1 := by linarith
  have hp : (0 : ℝ) < d + 1 := by linarith
  rw [transposeDepolarizing_isChannel_iff hd, abs_le, Set.mem_Icc,
    ← neg_div ((d : ℝ) - 1) (1 : ℝ), div_le_iff₀ hm, le_div_iff₀ hp]
  constructor
  · rintro ⟨hl, hu⟩
    have hl₀ : -t ≤ a t := by linarith only [hl]
    have hl' := (le_div_iff₀ h0).1 hl₀
    have hu' := (le_div_iff₀ h0).1 hu
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    have hl₀ : -t ≤ a t := (le_div_iff₀ h0).2 (by linarith only [hl])
    exact ⟨by linarith only [hl₀], (le_div_iff₀ h0).2 (by linarith only [hu])⟩

/-- The best trace mass in completely positive order is attained by a
scalar matrix, even though arbitrary positive matrices are allowed. -/
theorem transposeDepolarizing_isGreatest_cp_minorant_trace (hd : 2 ≤ d) (t : ℝ)
    (ht : |t| ≤ a t) :
    IsGreatest {m : ℝ | ∃ B : Mat, B.PosSemidef ∧
        IsCPMap (transposeDepolarizing d t - tracePrepareMap B) ∧ m = B.trace.re}
      ((d : ℝ) * (a t - |t|)) := by
  let : NeZero d := ⟨by omega⟩
  refine ⟨⟨Complex.ofReal (a t - |t|) • 1,
    PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht)),
    transposeDepolarizing_cp_scalar_minorant t _ le_rfl, ?_⟩, ?_⟩
  · rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.natCast_re, mul_comm]
  · rintro m ⟨B, _, hB, rfl⟩
    obtain ⟨hp, hm⟩ := transposeDepolarizing_cp_trace_caps hd t B hB
    rcases le_or_gt 0 t with h | h
    · simpa only [abs_of_nonneg h] using hm
    · simpa only [abs_of_neg h, sub_neg_eq_add] using hp

/-- Trace distances between density matrices are scaled by the absolute
transpose weight. No complete-positivity restriction is needed. -/
theorem traceNorm_sub_transposeDepolarizing (t : ℝ)
    {P Q : Mat} (hP : P ∈ densityMatrices d) (hQ : Q ∈ densityMatrices d) :
    traceNorm (transposeDepolarizing d t P - transposeDepolarizing d t Q) =
      |t| * traceNorm (P - Q) := by
  let T := transposeLinearMapComplex (Fin d)
  have hp : IsPositiveMap T := fun _ h => h.transpose
  have ht (X : Mat) : (T X).trace = X.trace := trace_transpose X
  have h₁ := traceNorm_map_sub_map_le_of_positive_of_tracePreserving hp ht
    hP.1 hQ.1 hP.2 hQ.2
  have h₂ := traceNorm_map_sub_map_le_of_positive_of_tracePreserving hp ht
    hP.1.transpose hQ.1.transpose
    (by simpa only [trace_transpose] using hP.2)
    (by simpa only [trace_transpose] using hQ.2)
  change traceNorm (Pᵀ - Qᵀ) ≤ traceNorm (P - Q) at h₁
  change traceNorm (Pᵀᵀ - Qᵀᵀ) ≤ traceNorm (Pᵀ - Qᵀ) at h₂
  rw [transpose_transpose, transpose_transpose] at h₂
  rw [transposeDepolarizing_apply, transposeDepolarizing_apply, hP.2, hQ.2, one_smul,
    show Complex.ofReal (a t) • (1 : Mat) + Complex.ofReal t • Pᵀ -
        (Complex.ofReal (a t) • 1 + Complex.ofReal t • Qᵀ) =
        Complex.ofReal t • (Pᵀ - Qᵀ) by rw [smul_sub]; abel,
    traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, le_antisymm h₁ h₂]

/-- Every distinct density pair attains the exact trace-memory coefficient. -/
theorem traceMemoryCoefficient_transposeDepolarizing (hd : 2 ≤ d) (t : ℝ) :
    traceMemoryCoefficient (transposeDepolarizing d t) = |t| := by
  refine le_antisymm (traceMemoryCoefficient_le_of_density _ (abs_nonneg t)
    (fun _ hP _ hQ => (traceNorm_sub_transposeDepolarizing t hP hQ).le)) ?_
  obtain ⟨P, hP, Q, hQ, hne⟩ := exists_ne_densityMatrices hd
  have h := traceNorm_map_sub_le_traceMemoryCoefficient (transposeDepolarizing d t) hP hQ
  rw [traceNorm_sub_transposeDepolarizing t hP hQ] at h
  exact le_of_mul_le_mul_right h ((traceNorm_pos_iff _).2 (sub_ne_zero.mpr hne))

/-- The state images lie in a sharp interval between scalar matrices
with coefficients `min a (a+t)` and `max a (a+t)`. -/
theorem transposeDepolarizing_density_order (t : ℝ)
    {X : Mat} (hX : X ∈ densityMatrices d) :
    min (a t) (a t + t) • (1 : Mat) ≤ transposeDepolarizing d t X ∧
      transposeDepolarizing d t X ≤ max (a t) (a t + t) • (1 : Mat) := by
  have hXT : Xᵀ ∈ densityMatrices d := ⟨hX.1.transpose, by simpa using hX.2⟩
  rw [transposeDepolarizing_apply, hX.2, one_smul]
  change min (a t) (a t + t) • (1 : Mat) ≤ a t • (1 : Mat) + t • Xᵀ ∧
      a t • (1 : Mat) + t • Xᵀ ≤ max (a t) (a t + t) • (1 : Mat)
  rcases le_or_gt 0 t with ht | ht
  · have h : a t ≤ a t + t := le_add_of_nonneg_right ht
    rw [min_eq_left h, max_eq_right h]
    exact affine_density_output_order hXT ht
  · have h : a t + t ≤ a t := add_le_of_nonpos_right ht.le
    rw [min_eq_right h, max_eq_left h, add_smul]
    have hlo : t • (1 : Mat) ≤ t • Xᵀ :=
      smul_le_smul_of_nonpos_left (densityMatrix_le_one hXT) ht.le
    have hzero : t • Xᵀ ≤ (0 : Mat) := by
      rw [← smul_zero t]
      exact smul_le_smul_of_nonpos_left (Matrix.nonneg_iff_posSemidef.mpr hXT.1) ht.le
    exact ⟨add_le_add_right hlo _, add_le_of_nonpos_right hzero⟩

private theorem transposeDepolarizing_coordinate_diagonal (t : ℝ) (i j : Fin d) :
    (transposeDepolarizing d t (Matrix.single i i 1) j j).re =
      a t + if i = j then t else 0 := by
  rw [transposeDepolarizing_apply, (single_mem_densityMatrices i).2, one_smul, transpose_single]
  exact affine_single_diagonal (a t) t i j

/-- The optimal state-level minorant is the lower scalar bound, even among
arbitrary positive common minorants. -/
theorem stateMinorizationMass_transposeDepolarizing (hd : 2 ≤ d) (t : ℝ) (ht : |t| ≤ a t) :
    stateMinorizationMass (transposeDepolarizing d t) = (d : ℝ) * min (a t) (a t + t) := by
  let : NeZero d := ⟨by omega⟩
  let L : ℝ := min (a t) (a t + t)
  have hL : 0 ≤ L := by
    obtain ⟨htl, htu⟩ := abs_le.mp ht
    exact le_min ((abs_nonneg t).trans ht) (by linarith)
  have hτ : (maximallyMixedOn : Mat) ∈ densityMatrices d :=
    ⟨maximallyMixedOn_posSemidef, maximallyMixedOn_trace⟩
  let T := transposeDepolarizing d t
  have hT := (transposeDepolarizing_isChannel_iff hd t).2 ht
  have hLT : (Complex.ofReal L • (1 : Mat)) ∈ stateMinorants T :=
    mem_stateMinorants_iff_le_density_outputs.2
      ⟨PosSemidef.one.smul (Complex.zero_le_real.mpr hL),
        fun _ hX => (transposeDepolarizing_density_order t hX).1⟩
  have hlo := trace_le_stateMinorizationMass (trace_transposeDepolarizing t) hτ hLT
  rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.natCast_re, mul_comm] at hlo
  apply le_antisymm _ hlo
  obtain ⟨B, hB, htr⟩ := exists_stateMinorant_trace_eq_mass hT.cp.isPositiveMap
    (trace_transposeDepolarizing t) hτ
  obtain ⟨_, hB⟩ := mem_stateMinorants_iff_le_density_outputs.1 hB
  have hdiag (j : Fin d) : (B j j).re ≤ L := by
    have htest (i : Fin d) := (Complex.nonneg_iff.mp
      ((Matrix.le_iff.mp (hB _ (single_mem_densityMatrices i))).diag_nonneg (i := j))).1
    have htest' (i : Fin d) : (B j j).re ≤ a t + if i = j then t else 0 := by
      have h := htest i
      rw [Matrix.sub_apply, Complex.sub_re, transposeDepolarizing_coordinate_diagonal] at h
      exact sub_nonneg.mp h
    rcases le_or_gt 0 t with ht' | ht'
    · obtain ⟨i, hij⟩ : ∃ i : Fin d, i ≠ j := by
        let z : Fin d := ⟨0, by omega⟩
        let o : Fin d := ⟨1, by omega⟩
        by_cases h : z = j
        · exact ⟨o, by rw [← h]; intro he; have hv := congrArg Fin.val he; simp [o, z] at hv⟩
        · exact ⟨z, h⟩
      simpa only [L, min_eq_left (le_add_of_nonneg_right ht'), ite_eq_right hij, add_zero]
        using htest' i
    · simpa [L, min_eq_right (add_le_of_nonpos_right ht'.le)] using htest' j
  rw [← htr, Matrix.trace, Complex.re_sum]
  calc
    ∑ i : Fin d, (B i i).re ≤ ∑ _ : Fin d, L := Finset.sum_le_sum fun i _ => hdiag i
    _ = (d : ℝ) * L := by simp

/-- State order and CP order agree for nonpositive transpose weight.
For positive weight their optimal masses differ by the dimension times
that weight. -/
theorem transposeDepolarizing_minorant_gap (hd : 2 ≤ d) (t : ℝ) (ht : |t| ≤ a t) :
    stateMinorizationMass (transposeDepolarizing d t) - (d : ℝ) * (a t - |t|) =
      (d : ℝ) * max t 0 := by
  rw [stateMinorizationMass_transposeDepolarizing hd t ht]
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h, min_eq_left (le_add_of_nonneg_right h), max_eq_left h]
    ring
  · rw [abs_of_neg h, min_eq_right (add_le_of_nonpos_right h.le), max_eq_right h.le]
    ring

end Matrix
