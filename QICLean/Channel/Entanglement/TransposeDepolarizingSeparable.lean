/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.EntanglementBreaking
public import QICLean.Channel.Positive.TransposeDepolarizingReference
public import Mathlib.Logic.Equiv.Fin.Rotate
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Finite separability certificate for the symmetric Werner–Holevo channel

An average over four independent phases in each coordinate, together with a
coordinate diagonal correction, expresses the identity plus the swap as a
finite sum of positive product matrices. This proves the separable Choi
assertion at the symmetric endpoint in Pandey, Paulsen, Prakash and Rahaman,
Theorem II.9, and preserves the reference-replacement obstruction even among
entanglement-breaking channels.
-/

@[expose] public section

open Filter
open scoped BigOperators ComplexOrder Kronecker Topology

noncomputable section

namespace Matrix

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "Joint" => Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
local notation "Phase" => Fin d → Fin 4

/-- The four fourth roots of unity `1, i, -1, -i`. -/
def fourthPhase (u : Fin 4) : ℂ := ![1, Complex.I, -1, -Complex.I] u

private theorem fourthPhase_add_one (u : Fin 4) :
    fourthPhase (u + 1) = Complex.I * fourthPhase u := by
  fin_cases u
  · change fourthPhase 1 = Complex.I * fourthPhase 0
    simp [fourthPhase]
  · change fourthPhase 2 = Complex.I * fourthPhase 1
    simp [fourthPhase, Complex.I_mul_I]
  · change fourthPhase 3 = Complex.I * fourthPhase 2
    simp [fourthPhase]
  · change fourthPhase 0 = Complex.I * fourthPhase 3
    simp [fourthPhase, Complex.I_mul_I]

private theorem fourthPhase_mul_star (u : Fin 4) :
    fourthPhase u * star (fourthPhase u) = 1 := by
  fin_cases u <;> simp [fourthPhase, Complex.I_mul_I]

private def rotatePhaseAt (x : Fin d) : Equiv.Perm Phase :=
  Equiv.piCongrRight fun y => if y = x then finRotate 4 else Equiv.refl _

private theorem fourthPhase_rotatePhaseAt (x y : Fin d) (z : Phase) :
    fourthPhase (rotatePhaseAt x z y) =
      (if y = x then Complex.I else 1) * fourthPhase (z y) := by
  by_cases h : y = x
  · simp [rotatePhaseAt, Equiv.piCongrRight_apply, Pi.map_apply, h, fourthPhase_add_one]
  · simp [rotatePhaseAt, Equiv.piCongrRight_apply, Pi.map_apply, h]

private def phaseCount (x i k : Fin d) : ℕ := (if i = x then 1 else 0) + if k = x then 1 else 0

private theorem phaseCount_le_two (x i k : Fin d) : phaseCount x i k ≤ 2 := by
  simp only [phaseCount]
  split_ifs <;> decide

private theorem pair_matches_of_phaseCount_eq {i k j l : Fin d}
    (h : ∀ x, phaseCount x i k = phaseCount x j l) :
    (i = j ∧ k = l) ∨ (i = l ∧ k = j) := by
  by_cases hij : i = j
  · subst j
    left
    refine ⟨rfl, ?_⟩
    by_contra hkl
    have he := h k
    simp [phaseCount, Ne.symm hkl] at he
  · by_cases hil : i = l
    · subst l
      right
      refine ⟨rfl, ?_⟩
      by_contra hkj
      have he := h k
      simp [phaseCount, Ne.symm hkj, Nat.add_comm] at he
    · have he := h i
      simp [phaseCount, Ne.symm hij, Ne.symm hil] at he

private def fourthPhaseMonomial (i k j l : Fin d) (z : Phase) : ℂ :=
  fourthPhase (z i) * fourthPhase (z k) * (star (fourthPhase (z j)) * star (fourthPhase (z l)))

private theorem fourthPhaseMonomial_matched {i k j l : Fin d}
    (h : (i = j ∧ k = l) ∨ (i = l ∧ k = j)) (z : Phase) :
    fourthPhaseMonomial i k j l z = 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold fourthPhaseMonomial
    rw [show fourthPhase (z i) * fourthPhase (z k) *
        (star (fourthPhase (z i)) * star (fourthPhase (z k))) =
        (fourthPhase (z i) * star (fourthPhase (z i))) *
          (fourthPhase (z k) * star (fourthPhase (z k))) by ring,
      fourthPhase_mul_star, fourthPhase_mul_star, mul_one]
  · unfold fourthPhaseMonomial
    rw [show fourthPhase (z i) * fourthPhase (z k) *
        (star (fourthPhase (z k)) * star (fourthPhase (z i))) =
        (fourthPhase (z i) * star (fourthPhase (z i))) *
          (fourthPhase (z k) * star (fourthPhase (z k))) by ring,
      fourthPhase_mul_star, fourthPhase_mul_star, mul_one]

private theorem fourthPhaseMonomial_rotate (x i k j l : Fin d) (z : Phase) :
    fourthPhaseMonomial i k j l (rotatePhaseAt x z) =
      (Complex.I ^ phaseCount x i k * (-Complex.I) ^ phaseCount x j l) *
        fourthPhaseMonomial i k j l z := by
  have hc (y : Fin d) : star (if y = x then Complex.I else 1) =
      if y = x then -Complex.I else 1 := by split_ifs <;> simp
  have hp (y : Fin d) :
      Complex.I ^ (if y = x then (1 : ℕ) else 0) = if y = x then Complex.I else 1 := by
    split_ifs <;> simp
  have hm (y : Fin d) :
      (-Complex.I) ^ (if y = x then (1 : ℕ) else 0) = if y = x then -Complex.I else 1 := by
    split_ifs <;> simp
  simp only [fourthPhaseMonomial, phaseCount, pow_add, fourthPhase_rotatePhaseAt, star_mul,
    hc, hp, hm]
  ring

private theorem phase_multiplier_ne_one {p q : ℕ} (hp : p ≤ 2) (hq : q ≤ 2)
    (hne : p ≠ q) : Complex.I ^ p * (-Complex.I) ^ q ≠ 1 := by
  intro h
  have hr := congrArg Complex.re h
  interval_cases p <;> interval_cases q <;>
    first
    | exact hne rfl
    | norm_num [pow_succ, Complex.mul_re, Complex.mul_im] at hr

private theorem sum_fourthPhaseMonomial (i k j l : Fin d) :
    ∑ z : Phase, fourthPhaseMonomial i k j l z =
      if (i = j ∧ k = l) ∨ (i = l ∧ k = j) then (Fintype.card Phase : ℂ) else 0 := by
  split_ifs with h
  · simp [fourthPhaseMonomial_matched h]
  · have hex : ∃ x, phaseCount x i k ≠ phaseCount x j l := by
      by_contra hn
      push Not at hn
      exact h (pair_matches_of_phaseCount_eq hn)
    obtain ⟨x, hx⟩ := hex
    let c := Complex.I ^ phaseCount x i k * (-Complex.I) ^ phaseCount x j l
    let f := fourthPhaseMonomial i k j l
    have hc : c ≠ 1 := phase_multiplier_ne_one (phaseCount_le_two _ _ _)
      (phaseCount_le_two _ _ _) hx
    have hs : ∑ z : Phase, f z = c * ∑ z : Phase, f z := by
      calc
        ∑ z : Phase, f z = ∑ z : Phase, f (rotatePhaseAt x z) :=
          (Equiv.sum_comp (rotatePhaseAt x) f).symm
        _ = ∑ z : Phase, c * f z :=
          Finset.sum_congr rfl fun z _ => fourthPhaseMonomial_rotate x i k j l z
        _ = c * ∑ z : Phase, f z := (Finset.mul_sum _ _ _).symm
    have hz : (1 - c) * ∑ z : Phase, f z = 0 := by
      rw [sub_mul, one_mul, ← hs, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc.symm)

/-- Unnormalized rank-one Gram matrix of an assignment of coordinate phases. -/
def fourthPhaseGram (z : Phase) : Mat :=
  vecMulVec (fun i => fourthPhase (z i)) (fun j => star (fourthPhase (z j)))

/-- The diagonal correction uses just the computational-basis projectors. -/
def phaseDiagonalCorrection (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ∑ v : Fin d, (single v v (1 : ℂ)) ⊗ₖ (single v v (1 : ℂ))

private theorem phaseDiagonalCorrection_apply (i k j l : Fin d) :
    phaseDiagonalCorrection d (i, k) (j, l) = if i = j ∧ i = k ∧ i = l then 1 else 0 := by
  rw [phaseDiagonalCorrection, Matrix.sum_apply]
  rw [Finset.sum_eq_single i]
  · change (if i = i ∧ i = j then (1 : ℂ) else 0) *
        (if i = k ∧ i = l then 1 else 0) = _
    by_cases hij : i = j <;> simp [hij]
  · intro v _ hvi
    simp [kroneckerMap_apply, single_apply, hvi]
  · simp

/-- The fourth phase moment plus its duplicate-diagonal correction is the
identity plus the swap, in every finite coordinate dimension. -/
theorem one_add_swapMatrix_eq_fourthPhaseGram_average :
    (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapMatrix d =
      (Fintype.card (Fin d → Fin 4) : ℂ)⁻¹ •
        (∑ z : Fin d → Fin 4, fourthPhaseGram z ⊗ₖ fourthPhaseGram z) +
          phaseDiagonalCorrection d := by
  have hcard : (Fintype.card Phase : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Phase ≠ 0)
  ext ⟨i, k⟩ ⟨j, l⟩
  have hm :
      (∑ z : Phase, fourthPhaseGram z ⊗ₖ fourthPhaseGram z : Joint) (i,k) (j,l) =
        ∑ z : Phase, fourthPhaseMonomial i k j l z := by
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro z _
    simp only [kroneckerMap_apply, fourthPhaseGram, vecMulVec_apply, fourthPhaseMonomial]
    ring
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hm,
    sum_fourthPhaseMonomial, phaseDiagonalCorrection_apply, Matrix.one_apply, swapMatrix_apply]
  simp only [Prod.mk.injEq]
  by_cases hd : i = j ∧ k = l <;> by_cases hs : i = l ∧ k = j
  · have hh : i = j ∧ i = k ∧ i = l := ⟨hd.1, hd.1.trans hs.2.symm, hs.1⟩
    rw [ite_eq_left hd, ite_eq_left hs, ite_eq_left (Or.inl hd), ite_eq_left hh,
      inv_mul_cancel₀ hcard]
  · have hh : ¬ (i = j ∧ i = k ∧ i = l) := by
      rintro ⟨hij, hik, hil⟩
      exact hs ⟨hil, hik.symm.trans hij⟩
    rw [ite_eq_left hd, ite_eq_right hs, ite_eq_left (Or.inl hd), ite_eq_right hh,
      inv_mul_cancel₀ hcard]
  · have hh : ¬ (i = j ∧ i = k ∧ i = l) := by
      rintro ⟨hij, hik, hil⟩
      exact hd ⟨hij, hik.symm.trans hil⟩
    rw [ite_eq_right hd, ite_eq_left hs, ite_eq_left (Or.inr hs), ite_eq_right hh,
      inv_mul_cancel₀ hcard, zero_add, add_zero]
  · have hh : ¬ (i = j ∧ i = k ∧ i = l) := by
      rintro ⟨hij, hik, hil⟩
      exact hd ⟨hij, hik.symm.trans hil⟩
    rw [ite_eq_right hd, ite_eq_right hs, ite_eq_right (not_or.mpr ⟨hd, hs⟩),
      ite_eq_right hh, mul_zero]

/-- The positive swap sector is a finite sum of positive product matrices. -/
theorem isSeparable_one_add_swapMatrix :
    IsSeparable ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapMatrix d) := by
  rw [one_add_swapMatrix_eq_fourthPhaseGram_average]
  have hphase : IsSeparable (∑ z : Phase, fourthPhaseGram z ⊗ₖ fourthPhaseGram z) := by
    apply isSeparable_sum Finset.univ
    intro z _
    have hz := posSemidef_vecMulVec_self_star (fun i : Fin d => fourthPhase (z i))
    exact isSeparable_kronecker hz hz
  have hc : IsSeparable (phaseDiagonalCorrection d) := by
    apply isSeparable_sum Finset.univ
    intro i _
    exact isSeparable_kronecker (single_mem_densityMatrices i).1 (single_mem_densityMatrices i).1
  exact (by
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
      hphase.smul (c := (Fintype.card Phase : ℝ)⁻¹) (by positivity) : IsSeparable _).add hc

/-- The normalized Choi state of the symmetric Werner–Holevo channel is separable. -/
theorem isSeparable_choiMatrix_symmetricTransposeDepolarizing :
    IsSeparable (ChoiRectangular.choiMatrix (symmetricTransposeDepolarizing d)) := by
  rw [choiMatrix_symmetricTransposeDepolarizing]
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
    (isSeparable_one_add_swapMatrix (d := d)).smul
      (c := ((d : ℝ) + 1)⁻¹ * (d : ℝ)⁻¹) (by positivity)

/-- The swap has nonnegative trace pairing with every separable matrix.
This follows termwise by taking the trace of the product of two positive factors. -/
theorem IsSeparable.trace_swapMatrix_mul_nonneg {X : Joint} (hX : IsSeparable X) :
    0 ≤ (swapMatrix d * X).trace := by
  obtain ⟨ι, _, A, B, hAB, rfl⟩ := hX
  rw [Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [trace_swapMatrix_mul_kronecker]
    exact (hAB i).1.trace_mul_nonneg (hAB i).2

/-- The symmetric Werner–Holevo channel breaks entanglement for every reference. -/
theorem symmetricTransposeDepolarizing_isEntanglementBreaking :
    IsEntanglementBreaking (symmetricTransposeDepolarizing d) :=
  isEntanglementBreaking_of_isSeparable_choiMatrix
    isSeparable_choiMatrix_symmetricTransposeDepolarizing

/-- Even on entanglement-breaking channels there is no dimension-uniform
reference-extended replacement modulus tending to zero with trace memory, already in the
dimensions `d ≥ 2`. -/
theorem not_exists_referenceReplacementBound_modulus_entanglementBreaking :
    ¬ ∃ f : ℝ → ℝ, Tendsto f (𝓝 0) (𝓝 0) ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ),
        IsChannel T → IsEntanglementBreaking T →
          IsReferenceReplacementBound T (f (traceMemoryCoefficient T)) := by
  rintro ⟨f, hf, hbound⟩
  apply not_exists_referenceReplacementBound_modulus
  refine ⟨f, hf, fun n hn => ?_⟩
  let : NeZero n := ⟨by omega⟩
  exact hbound n hn _ symmetricTransposeDepolarizing_isChannel
    symmetricTransposeDepolarizing_isEntanglementBreaking

end Matrix
