/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.QubitFilters
public import QICLean.Channel.Entanglement.BellBasis
public import QICLean.Analysis.Majorization.VectorMajorization

/-!
# Two-qubit Bell mixtures below a filtered fraction

A state with two Bell weights f, 1−f can be rotated to any ordered
pair of distinct Bell labels using local unitaries. Consequently it
prepares any Bell mixture whose individual weights are bounded by f.
The converse for general two-qubit targets is proved in QubitCost.
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension.Qubit

open Finset QuantumInfo Majorization
open scoped Matrix Kronecker
open scoped ComplexOrder

/-- Order corresponding to I, X, Y, Z. -/
def label : Fin 4 → BellBit := ![(false, false), (false, true), (true, true), (true, false)]

/-- Bell state specified by four weights in Pauli order. -/
def mixture (w : Fin 4 → ℝ) : Pair 2 :=
  ∑ i, (w i : ℂ) • bellProj (label i)

theorem bell_entry (b : BellBit) (i j k l : Fin 2) :
    bellProj b (i, j) (k, l) = (2 : ℂ)⁻¹ * (bellPauli b i j * star (bellPauli b k l)) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [bellProj, vecMulVec_apply, Pi.star_apply, bellVec, bellPauli, of_apply]
  split_ifs <;> simp [← hs]
  ring

theorem twinned_bell (f : ℝ) :
    twinned 2 f = (f : ℂ) • bellProj (false, false) +
      ((1 - f : ℝ) : ℂ) • bellProj (true, false) := by
  rw [twinned_eq, bellProj_zero]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, bell_entry, correlated,
    of_apply, omegaProj_two_apply, Matrix.one_apply, tailWeight]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bellPauli] <;> ring

private theorem pauli_shift (b c : BellBit) :
    filtered (bellProj b) (bellPauli c) 1 = bellProj (bellBitAdd b c) := by
  rw [filtered, bellProj, mul_vecMulVec_mul_conjTranspose, bellPauli_mulVec_bellVec,
    star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
  have hh (a : Bool) : zSign a * star (zSign a) = 1 := by cases a <;> simp
  rw [hh, one_smul]
  rfl

private theorem clifford (b c : BellBit) :
    filtered (bellProj b) (extractClifford c) ((extractClifford c).map star) =
    bellProj (cliffordAction c b) := by
  rw [filtered, bellProj, mul_vecMulVec_mul_conjTranspose, extractClifford_mulVec_bellVec,
    star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, cliffordPhase_mul_star, one_smul]
  rfl

private theorem filtered_pair (a b : BellBit) (L R : Matrix (Fin 2) (Fin 2) ℂ) (f : ℝ) :
    filtered ((f : ℂ) • bellProj a + ((1 - f : ℝ) : ℂ) • bellProj b) L R =
      (f : ℂ) • filtered (bellProj a) L R + ((1 - f : ℝ) : ℂ) • filtered (bellProj b) L R := by
  simp only [filtered, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul]

private theorem shift_pair (a b : BellBit) (h : a ≠ b) (f : ℝ) :
    Produces (twinned 2 f) ((f : ℂ) • bellProj a + ((1 - f : ℝ) : ℂ) • bellProj b) := by
  have hr : ∀ a b : BellBit, a ≠ b → ∃ u v : BellBit,
      bellBitAdd (cliffordAction v (cliffordAction u (true, false))) a = b := by decide
  obtain ⟨u, v, he⟩ := hr a b h
  have h0 : ∀ c : BellBit, cliffordAction c (false, false) = (false, false) := by decide
  have h1 : ∀ c : BellBit, bellBitAdd (false, false) c = c := by decide
  let C := extractClifford
  have hh := (((Produces.refl (twinned 2 f)).filter (C u) ((C u).map star)).filter
    (C v) ((C v).map star)).filter (bellPauli a) 1
  unfold C at hh
  simp only [twinned_bell, filtered_pair, clifford, pauli_shift, h0, h1, he] at hh
  rw [twinned_bell]
  exact hh

private def binary (f : ℝ) : Fin 4 → ℝ := ![f, 1 - f, 0, 0]

variable {f : ℝ} {w : Fin 4 → ℝ}

private theorem cap_majorization (hf : f ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hb : ∀ i, w i ≤ f) :
    VectorMajorized w (binary f) := by
  have hsort : Antitone (binary f) := by
    intro i j hij
    obtain ⟨hl, hu⟩ := hf
    fin_cases i <;> fin_cases j <;> norm_num [binary] at * <;> linarith
  have htot : ∑ i, binary f i = 1 := by simp [Fin.sum_univ_four, binary]
  refine ⟨fun k hk ↦ ?_, hs.trans htot.symm⟩
  rw [decreasingSort_eq_self hsort]
  match k with
  | 0 => simp
  | 1 =>
    have he (u : Fin 4 → ℝ) : vectorPrefix u 1 = u 0 := by
      simp [vectorPrefix, sum_filter]
    rw [he, he]
    exact hb _
  | k + 2 =>
    have hm : vectorPrefix (binary f) (k + 2) = 1 := by
      simp [vectorPrefix, sum_filter, Fin.sum_univ_four, binary]
    rw [hm, ← hs, ← sum_decreasingSort w]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ hw _

private theorem binary_permute (σ : Equiv.Perm (Fin 4)) (f : ℝ) :
    Produces (twinned 2 f) (mixture (binary f ∘ σ)) := by
  have hi : ∀ i j, label i = label j → i = j := by decide
  have he : label (σ.symm 0) ≠ label (σ.symm 1) := fun h ↦
    (by decide : (0 : Fin 4) ≠ 1) (σ.symm.injective (hi _ _ h))
  rw [mixture, ← Equiv.sum_comp σ.symm]
  simpa [Fin.sum_univ_four, binary, -Complex.coe_smul] using shift_pair _ _ he f

theorem produces_mixture (hf : f ∈ Set.Icc (1 / 2 : ℝ) 1) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hb : ∀ i, w i ≤ f) :
    Produces (twinned 2 f) (mixture w) := by
  refine convexHull_min (t := {v | Produces (twinned 2 f) (mixture v)}) ?_ ?_
    (cap_majorization hf hw hs hb).mem_convexHull_permutations
  · rintro _ ⟨σ, rfl⟩
    exact binary_permute σ f
  intro x hx y hy a b ha hb' _
  change Produces _ (mixture _) at hx hy ⊢
  have he : mixture (a • x + b • y) = (a : ℂ) • mixture x + (b : ℂ) • mixture y := by
    simp only [mixture, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, add_smul, mul_smul, sum_add_distrib, Finset.smul_sum]
  rw [he]
  exact (hx.smul ha).add (hy.smul hb')

/-- The individual cap on Bell weights is necessary after filtering. -/
theorem Bound.cap (h : Bound (mixture w) f) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (j : Fin 4) : w j ≤ f := by
  have he : filtered (mixture w) (bellPauli (label j)) 1 =
      ∑ i, (w i : ℂ) • bellProj (bellBitAdd (label i) (label j)) := by
    unfold filtered mixture
    rw [Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun i _ ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg ((w i : ℂ) • ·) (pauli_shift _ _)
  have hb := h.2 (bellPauli (label j)) 1
  rw [he, trace_sum, maxEntangledOverlap_sum] at hb
  simp only [trace_smul, trace_bellProj, smul_eq_mul, mul_one, ← Complex.ofReal_sum, hs,
    Complex.ofReal_one, Complex.one_re] at hb
  simp only [Complex.coe_smul, maxEntangledOverlap_smul_real] at hb
  have hz : ∀ c : BellBit, bellBitAdd c c = (false, false) := by decide
  refine le_trans ?_ hb
  have hh := single_le_sum (f := fun i ↦ w i * maxEntangledOverlap 2
    (bellProj (bellBitAdd (label i) (label j)))) (fun i _ ↦ mul_nonneg (hw i)
      (maxEntangledOverlap_nonneg_of_posSemidef (posSemidef_vecMulVec_self_star _)))
    (mem_univ j)
  simpa only [hz, bellProj_zero, maxEntangledOverlap_omegaProj (by decide : 0 < 2), mul_one]
    using hh

/-- Decreasing the singlet weight towards one half only needs a mixture
of local unitaries. -/
theorem produces_twinned (hf : f ∈ Set.Icc (1 / 2 : ℝ) 1) {g : ℝ}
    (hg : g ∈ Set.Icc (1 / 2 : ℝ) f) : Produces (twinned 2 f) (twinned 2 g) := by
  let w : Fin 4 → ℝ := ![g, 0, 0, 1 - g]
  have he : mixture w = twinned 2 g := by
    rw [twinned_bell]
    simp [mixture, Fin.sum_univ_four, w, label, -Complex.coe_smul]
  rw [← he]
  obtain ⟨hl, hu⟩ := hg
  obtain ⟨h0, h1⟩ := hf
  apply produces_mixture ⟨h0, h1⟩
  · intro i
    fin_cases i <;> norm_num [w] <;> linarith
  · simp [w, Fin.sum_univ_four]
  intro i
  fin_cases i <;> norm_num [w] <;> linarith

end Matrix.FullDimension.Qubit
