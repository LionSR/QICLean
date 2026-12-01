/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Channel.Choi.Rectangular
import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Channel.Positive.TraceMemoryReplacement

/-!
# Replacement error for basis-measure-and-prepare channels

Measure in the input coordinate basis and prepare one output state for each
outcome. For any proposed replacement, the worst trace-norm error, even with
a finite untouched reference, is attained by a basis input. The key identity
writes the joint output as a sum over the positive diagonal reference blocks.

See Watrous, *The Theory of Quantum Information*, Section 2.3, for the
measurement and preparation channel conventions.
-/

open scoped BigOperators ComplexOrder Kronecker Matrix
open Finset

noncomputable section

namespace Matrix

variable {a b r : ℕ}

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "BiMat" n:max k:max => Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ

/-- Measure the input in the coordinate basis and prepare the indicated
output matrix. The definition is linear even for nonpositive preparations. -/
def basisMeasurePrepare (σ : Fin a → Mat b) : Mat a →ₗ[ℂ] Mat b where
  toFun X := ∑ i, X i i • σ i
  map_add' X Y := by simp only [Matrix.add_apply, add_smul, sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_sum]

/-- Entrywise diagonal-weights formula for basis measurement. -/
@[simp] theorem basisMeasurePrepare_apply (σ : Fin a → Mat b) (X : Mat a) :
    basisMeasurePrepare σ X = ∑ i, X i i • σ i := rfl

/-- A basis input selects its preparation exactly. -/
@[simp] theorem basisMeasurePrepare_single (σ : Fin a → Mat b) (i : Fin a) :
    basisMeasurePrepare σ (single i i 1) = σ i := by
  rw [basisMeasurePrepare_apply, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The diagonal block at system basis index `i` is a matrix on the reference. -/
def basisReferenceBlock (X : BiMat a r) (i : Fin a) : Mat r :=
  X.submatrix (fun j => (i, j)) (fun j => (i, j))

/-- The reference blocks of a positive input are positive. -/
theorem basisReferenceBlock_posSemidef {X : BiMat a r} (hX : X.PosSemidef) (i : Fin a) :
    (basisReferenceBlock X i).PosSemidef :=
  hX.submatrix (fun j => (i, j))

/-- The sum of the reference-block traces is the trace of the joint input. -/
theorem sum_trace_basisReferenceBlock (X : BiMat a r) :
    (∑ i, (basisReferenceBlock X i).trace) = X.trace := by
  simp only [basisReferenceBlock, Matrix.trace, Matrix.diag, Matrix.submatrix_apply,
    Fintype.sum_prod_type]

/-- Applying the channel to one factor retains the diagonal blocks on the
other factor, paired with the corresponding preparations. -/
theorem tensorMapId_basisMeasurePrepare (σ : Fin a → Mat b) (X : BiMat a r) :
    tensorMapId (basisMeasurePrepare σ) X = ∑ i, σ i ⊗ₖ basisReferenceBlock X i := by
  ext ⟨j, k⟩ ⟨j', k'⟩
  simp only [tensorMapId_apply, basisMeasurePrepare_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, bipartiteSlice_apply, kroneckerMap_apply, basisReferenceBlock,
    Matrix.submatrix_apply, mul_comm]

/-- With density preparations the map is a trace-preserving Kraus channel. -/
theorem basisMeasurePrepare_isKrausCPTP [NeZero a] (σ : Fin a → Mat b)
    (hσ : ∀ i, σ i ∈ densityMatrices b) : IsKrausCPTP (basisMeasurePrepare σ) := by
  apply isKrausCPTP_of_isKrausCP_trace_preserving
  · apply (ChoiRectangular.isKrausCP_iff_choiMatrix_posSemidef _).2
    rw [ChoiRectangular.choiMatrix, tensorMapId_basisMeasurePrepare]
    exact posSemidef_sum _ fun i _ =>
      (hσ i).1.kronecker (basisReferenceBlock_posSemidef
        (posSemidef_vecMulVec_self_star (omegaVec a)) i)
  · intro X
    rw [basisMeasurePrepare_apply, trace_sum]
    change (∑ i, (X i i • σ i).trace) = ∑ i, X i i
    exact sum_congr rfl fun i _ => by rw [trace_smul, (hσ i).2, smul_eq_mul, mul_one]

private theorem tracePrepareMap_eq_basisMeasurePrepare (ζ : Mat b) :
    tracePrepareMap (α := Fin a) ζ = basisMeasurePrepare (fun _ => ζ) := by
  ext X
  rw [tracePrepareMap_apply, basisMeasurePrepare_apply, ← sum_smul]
  rfl

/-- The joint difference from a replacement map is the same block sum
with each preparation translated by the replacement center. -/
theorem tensorMapId_basisMeasurePrepare_sub_replacement
    (σ : Fin a → Mat b) (ζ : Mat b) (X : BiMat a r) :
    tensorMapId (basisMeasurePrepare σ) X -
        tensorMapId (tracePrepareMap (α := Fin a) ζ) X =
      ∑ i, (σ i - ζ) ⊗ₖ basisReferenceBlock X i := by
  rw [tracePrepareMap_eq_basisMeasurePrepare, tensorMapId_basisMeasurePrepare,
    tensorMapId_basisMeasurePrepare, ← sum_sub_distrib]
  congr 1
  funext i
  ext x y
  simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]

/-- A bound for the individual preparations remains valid with any
finite untouched reference. No positivity assumption on the center or
preparations is needed for this comparison of linear maps. -/
theorem rectangularTraceNorm_basisMeasurePrepare_replacement_le
    (σ : Fin a → Mat b) (ζ : Mat b) {C : ℝ} (hC : ∀ i, traceNorm (σ i - ζ) ≤ C)
    (X : BiMat a r) (hX : X.PosSemidef) (htr : X.trace = 1) :
    rectangularTraceNorm (tensorMapId (basisMeasurePrepare σ) X -
      tensorMapId (tracePrepareMap (α := Fin a) ζ) X) ≤ C := by
  rw [tensorMapId_basisMeasurePrepare_sub_replacement]
  have hw (i : Fin a) : 0 ≤ (basisReferenceBlock X i).trace.re := by
    rw [← rectangularTraceNorm_eq_re_trace_of_posSemidef (basisReferenceBlock_posSemidef hX i)]
    exact rectangularTraceNorm_nonneg _
  have hs : (∑ i, (basisReferenceBlock X i).trace.re) = 1 := by
    rw [← Complex.re_sum, sum_trace_basisReferenceBlock, htr, Complex.one_re]
  calc
    _ ≤ ∑ i, rectangularTraceNorm ((σ i - ζ) ⊗ₖ basisReferenceBlock X i) :=
      rectangularTraceNorm_sum_le _ _
    _ = ∑ i, traceNorm (σ i - ζ) * (basisReferenceBlock X i).trace.re := by
      exact sum_congr rfl fun i _ => by
        rw [rectangularTraceNorm_kronecker, rectangularTraceNorm_square,
          rectangularTraceNorm_eq_re_trace_of_posSemidef (basisReferenceBlock_posSemidef hX i)]
    _ ≤ ∑ i, C * (basisReferenceBlock X i).trace.re :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hC i) (hw i)
    _ = C := by rw [← mul_sum, hs, mul_one]

private theorem basis_single_posSemidef {n : ℕ} (i : Fin n) :
    (single i i (1 : ℂ) : Mat n).PosSemidef := by
  rw [← diagonal_single]
  exact PosSemidef.diagonal fun j => by
    simp [Pi.single_apply]
    split_ifs <;> simp

/-- A product of coordinate basis inputs has replacement error equal to
the selected preparation's distance to the center. -/
theorem basisMeasurePrepare_replacement_on_basis_input
    (σ : Fin a → Mat b) (ζ : Mat b) (i : Fin a) (j : Fin r) :
    let X : BiMat a r := single i i 1 ⊗ₖ single j j 1
    X.PosSemidef ∧ X.trace = 1 ∧
      rectangularTraceNorm (tensorMapId (basisMeasurePrepare σ) X -
        tensorMapId (tracePrepareMap (α := Fin a) ζ) X) = traceNorm (σ i - ζ) := by
  dsimp only
  refine ⟨(basis_single_posSemidef i).kronecker (basis_single_posSemidef j), ?_, ?_⟩
  · rw [trace_kronecker]
    simp
  · rw [tensorMapId_kronecker, tensorMapId_kronecker, basisMeasurePrepare_single,
      tracePrepareMap_apply, trace_single_eq_same, one_smul]
    rw [show σ i ⊗ₖ single j j 1 - ζ ⊗ₖ single j j 1 =
      (σ i - ζ) ⊗ₖ single j j 1 by
        ext x y
        simp only [Matrix.sub_apply, kroneckerMap_apply, sub_mul]]
    rw [rectangularTraceNorm_kronecker, rectangularTraceNorm_square,
      rectangularTraceNorm_eq_re_trace_of_posSemidef (basis_single_posSemidef j)]
    simp

/-- For any nonempty reference, the set of uniform error bounds is
exactly that for the individual preparations. Equivalently, the worst
error is their maximum and is attained by a product basis input. -/
theorem basisMeasurePrepare_reference_replacement_le_iff [NeZero r]
    (σ : Fin a → Mat b) (ζ : Mat b) (C : ℝ) :
    (∀ X : BiMat a r, X.PosSemidef → X.trace = 1 →
      rectangularTraceNorm (tensorMapId (basisMeasurePrepare σ) X -
        tensorMapId (tracePrepareMap (α := Fin a) ζ) X) ≤ C) ↔
      ∀ i, traceNorm (σ i - ζ) ≤ C := by
  refine ⟨?_, fun h X hX htr =>
    rectangularTraceNorm_basisMeasurePrepare_replacement_le σ ζ h X hX htr⟩
  intro h i
  obtain ⟨hpos, htr, he⟩ := basisMeasurePrepare_replacement_on_basis_input σ ζ i (0 : Fin r)
  exact he ▸ h _ hpos htr

/-- The worst reference-extended error is attained at a basis input,
at the largest preparation distance from the prescribed center. -/
theorem basisMeasurePrepare_reference_replacement_isGreatest [NeZero a] [NeZero r]
    (σ : Fin a → Mat b) (ζ : Mat b) :
    IsGreatest
      {e : ℝ | ∃ X : BiMat a r, X.PosSemidef ∧ X.trace = 1 ∧
        e = rectangularTraceNorm (tensorMapId (basisMeasurePrepare σ) X -
          tensorMapId (tracePrepareMap (α := Fin a) ζ) X)}
      (univ.sup' ⟨(0 : Fin a), mem_univ _⟩ (fun i => traceNorm (σ i - ζ))) := by
  let h : (univ : Finset (Fin a)).Nonempty := ⟨0, mem_univ _⟩
  let f (i : Fin a) := traceNorm (σ i - ζ)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' h f
  refine ⟨?_, ?_⟩
  · obtain ⟨hp, ht, he⟩ := basisMeasurePrepare_replacement_on_basis_input σ ζ i (0 : Fin r)
    exact ⟨_, hp, ht, hi.trans he.symm⟩
  · rintro e ⟨X, hp, ht, rfl⟩
    exact rectangularTraceNorm_basisMeasurePrepare_replacement_le σ ζ
      (fun i => Finset.le_sup' f (mem_univ i)) X hp ht

/-- The uniform mean of the preparations, used as a single replacement
center for all inputs and reference dimensions. -/
def basisPreparationMean (σ : Fin a → Mat b) : Mat b :=
  ((a : ℂ)⁻¹) • ∑ i, σ i

/-- The uniform preparation mean is itself a density matrix for a
nonempty input basis. -/
theorem basisPreparationMean_mem_densityMatrices [NeZero a]
    (σ : Fin a → Mat b) (hσ : ∀ i, σ i ∈ densityMatrices b) :
    basisPreparationMean σ ∈ densityMatrices b := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne a
  refine ⟨?_, ?_⟩
  · apply (posSemidef_sum _ fun i _ => (hσ i).1).smul
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    positivity
  · rw [basisPreparationMean, trace_smul, trace_sum]
    simp only [fun i => (hσ i).2, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, smul_eq_mul, mul_one, inv_mul_cancel₀ ha]

private theorem sub_basisPreparationMean_eq_erase_sum [NeZero a]
    (σ : Fin a → Mat b) (i : Fin a) :
    σ i - basisPreparationMean σ =
      (a : ℂ)⁻¹ • ∑ j ∈ univ.erase i, (σ i - σ j) := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne a
  have hconst : (∑ _j : Fin a, σ i) = (a : ℂ) • σ i := by
    rw [sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hall : (∑ j ∈ univ.erase i, (σ i - σ j)) = ∑ j, (σ i - σ j) := by
    rw [← sum_erase_add univ (fun j => σ i - σ j) (mem_univ i), sub_self, add_zero]
  rw [hall, sum_sub_distrib, hconst, smul_sub, smul_smul, inv_mul_cancel₀ ha,
    one_smul, basisPreparationMean]

/-- Every preparation is within `2(1 - 1/a) κ` of the uniform mean.
The cardinality improvement comes from dropping the diagonal term in the sum. -/
theorem traceNorm_sub_basisPreparationMean_le [NeZero a]
    (σ : Fin a → Mat b) (i : Fin a) :
    traceNorm (σ i - basisPreparationMean σ) ≤
      2 * (1 - 1 / (a : ℝ)) * traceMemoryCoefficient (basisMeasurePrepare σ) := by
  let T := basisMeasurePrepare σ
  have ha : 0 < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  have hdist (j : Fin a) : traceNorm (σ i - σ j) ≤ 2 * traceMemoryCoefficient T := by
    have hi : (single i i 1 : Mat a) ∈ densityMatrices a :=
      ⟨basis_single_posSemidef i, trace_single_eq_same _ _⟩
    have hj : (single j j 1 : Mat a) ∈ densityMatrices a :=
      ⟨basis_single_posSemidef j, trace_single_eq_same _ _⟩
    simpa only [T, basisMeasurePrepare_single] using
      traceNorm_map_sub_le_two_mul_traceMemoryCoefficient T hi hj
  rw [sub_basisPreparationMean_eq_erase_sum, traceNorm_smul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha.le)]
  calc
    _ ≤ (a : ℝ)⁻¹ * ∑ j ∈ univ.erase i, traceNorm (σ i - σ j) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
      rw [← rectangularTraceNorm_square]
      simpa only [rectangularTraceNorm_square] using
        rectangularTraceNorm_sum_le (univ.erase i) (fun j => σ i - σ j)
    _ ≤ (a : ℝ)⁻¹ * ∑ _j ∈ univ.erase i, 2 * traceMemoryCoefficient T :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hdist j) (inv_nonneg.mpr ha.le)
    _ = _ := by
      rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Nat.one_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne a))),
        Nat.cast_one, inv_eq_one_div]
      field_simp [ha.ne']
      ring

/-- The same improved bound holds for every finite untouched reference
when the replacement center is the uniform preparation mean. -/
theorem rectangularTraceNorm_basisMeasurePrepare_mean_replacement_le [NeZero a]
    (σ : Fin a → Mat b) (X : BiMat a r) (hX : X.PosSemidef) (htr : X.trace = 1) :
    rectangularTraceNorm (tensorMapId (basisMeasurePrepare σ) X -
      tensorMapId (tracePrepareMap (α := Fin a) (basisPreparationMean σ)) X) ≤
        2 * (1 - 1 / (a : ℝ)) * traceMemoryCoefficient (basisMeasurePrepare σ) :=
  rectangularTraceNorm_basisMeasurePrepare_replacement_le σ _
    (traceNorm_sub_basisPreparationMean_le σ) X hX htr

private theorem two_mul_one_sub_re_diag_le_traceNorm_sub_single
    (ζ : Mat a) (hζ : ζ ∈ densityMatrices a) (i : Fin a) :
    2 * (1 - (ζ i i).re) ≤ traceNorm (single i i 1 - ζ) := by
  let v (k : Fin a) : ℂ := if k = i then 1 else -1
  let U : Mat a := diagonal v
  let H : Mat a := single i i 1 - ζ
  have hU : U ∈ unitaryGroup (Fin a) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, show U = diagonal v from rfl,
      diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases h : k = i <;> simp [v, h]
  have h_repr : U = (2 : ℂ) • single i i 1 - (1 : Mat a) := by
    ext x y
    by_cases h : x = y
    · subst y
      by_cases hxi : x = i
      · subst x
        norm_num [U, v, Matrix.sub_apply, Matrix.smul_apply]
      · simp [U, v, Matrix.sub_apply, Ne.symm hxi, hxi]
    · have hxy : ¬(i = x ∧ i = y) := fun hp => h (hp.1.symm.trans hp.2)
      simp [U, Matrix.sub_apply, h, hxy]
  have hH : H.IsHermitian := (basis_single_posSemidef i).isHermitian.sub hζ.1.isHermitian
  have hHtr : H.trace = 0 := by
    simp [H, trace_sub, hζ.2, trace_single_eq_same]
  have htr : (Hᴴ * U).trace = 2 * (1 - ζ i i) := by
    rw [hH.eq, trace_mul_comm, h_repr, Matrix.sub_mul, Matrix.smul_mul, one_mul,
      trace_sub, trace_smul, trace_single_mul, hHtr, sub_zero, one_smul, smul_eq_mul]
    simp [H, Matrix.sub_apply]
  have hre : (2 * (1 - ζ i i) : ℂ).re = 2 * (1 - (ζ i i).re) := by
    norm_num [Complex.mul_re, Complex.sub_re]
  have hnorm := (Complex.abs_re_le_norm (Hᴴ * U).trace).trans
    (norm_trace_conjTranspose_mul_unitary_le H hU)
  rw [htr, hre] at hnorm
  exact (le_abs_self _).trans hnorm

/-- For mutually orthogonal coordinate preparations, no density replacement
can have a uniform reference-extended error smaller than `2(1 - 1/a)`. -/
theorem basisMeasurePrepare_orthogonal_replacement_lower [NeZero a] [NeZero r]
    (ζ : Mat a) (hζ : ζ ∈ densityMatrices a) {C : ℝ}
    (hC : ∀ X : BiMat a r, X.PosSemidef → X.trace = 1 →
      rectangularTraceNorm (tensorMapId (basisMeasurePrepare (fun i => single i i 1)) X -
        tensorMapId (tracePrepareMap (α := Fin a) ζ) X) ≤ C) :
    2 * (1 - 1 / (a : ℝ)) ≤ C := by
  let σ : Fin a → Mat a := fun i => single i i 1
  have hσ := (basisMeasurePrepare_reference_replacement_le_iff (r := r) σ ζ C).mp hC
  have hsum : (∑ i, (ζ i i).re) = 1 := by
    rw [← Complex.re_sum, ← show ζ.trace = ∑ i, ζ i i from rfl, hζ.2, Complex.one_re]
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin a))) fun i _ =>
    (two_mul_one_sub_re_diag_le_traceNorm_sub_single ζ hζ i).trans (hσ i)
  rw [← mul_sum, sum_sub_distrib, hsum, sum_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  have ha : 0 < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  calc
    2 * (1 - 1 / (a : ℝ)) = (2 * ((a : ℝ) - 1)) / (a : ℝ) := by
      field_simp [ha.ne']
    _ ≤ C := (div_le_iff₀ ha).mpr (by simpa only [mul_comm C (a : ℝ)] using h)

/-- Orthogonal coordinate preparations attain the dimension-dependent
constant, with the mean center, and their memory coefficient equals one
whenever there are at least two outcomes. -/
theorem traceMemoryCoefficient_basisMeasurePrepare_orthogonal (ha : 2 ≤ a) :
    traceMemoryCoefficient (basisMeasurePrepare (fun i : Fin a => single i i 1)) = 1 := by
  let : NeZero a := ⟨by omega⟩
  let σ : Fin a → Mat a := fun i => single i i 1
  have hσ (i : Fin a) : σ i ∈ densityMatrices a :=
    ⟨basis_single_posSemidef i, trace_single_eq_same _ _⟩
  have hK := basisMeasurePrepare_isKrausCPTP σ hσ
  refine le_antisymm (traceMemoryCoefficient_le_one (fun _ hP => hK.map_posSemidef hP)
    hK.trace_map) ?_
  let i : Fin a := ⟨0, by omega⟩
  let j : Fin a := ⟨1, by omega⟩
  have hne : j ≠ i := by
    intro h
    have := congrArg Fin.val h
    contradiction
  have hlo := two_mul_one_sub_re_diag_le_traceNorm_sub_single (σ j) (hσ j) i
  have hup := traceNorm_map_sub_le_two_mul_traceMemoryCoefficient
    (basisMeasurePrepare σ) (hσ i) (hσ j)
  simp only [σ, basisMeasurePrepare_single] at hup
  have hd : (σ j) i i = 0 := by simp [σ, hne]
  rw [hd, Complex.zero_re, sub_zero, mul_one] at hlo
  linarith only [hlo, hup]

/-- The orthogonal preparation example has exact optimal uniform
replacement error `2(1 - 1/a)` over all finite reference dimensions. -/
theorem isLeast_basisMeasurePrepare_orthogonal_replacement (ha : 2 ≤ a) :
    IsLeast
      {C : ℝ | ∃ ζ ∈ densityMatrices a, ∀ (r : ℕ) (X : BiMat a r), X.PosSemidef → X.trace = 1 →
        rectangularTraceNorm (tensorMapId (basisMeasurePrepare (fun i => single i i 1)) X -
          tensorMapId (tracePrepareMap (α := Fin a) ζ) X) ≤ C}
      (2 * (1 - 1 / (a : ℝ))) := by
  let : NeZero a := ⟨by omega⟩
  let σ : Fin a → Mat a := fun i => single i i 1
  have hσ (i : Fin a) : σ i ∈ densityMatrices a :=
    ⟨basis_single_posSemidef i, trace_single_eq_same _ _⟩
  refine ⟨⟨basisPreparationMean σ, basisPreparationMean_mem_densityMatrices σ hσ, ?_⟩, ?_⟩
  · intro r X hp ht
    simpa only [σ, traceMemoryCoefficient_basisMeasurePrepare_orthogonal ha, mul_one] using
      rectangularTraceNorm_basisMeasurePrepare_mean_replacement_le σ X hp ht
  · rintro C ⟨ζ, hζ, hC⟩
    exact basisMeasurePrepare_orthogonal_replacement_lower (r := 1) ζ hζ (hC 1)

end Matrix
