/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.TraceInequality.NormalizedTrace
public import QICLean.ManyBody.Thermal.Chain.Cut
import QICLean.Entropy.Relative.LiebTraceExponential
import QICLean.ManyBody.Thermal.Chain.RegionTrace

/-!
# Masses of operators on a half-line

For the one-dimensional setting of `QICLean/ManyBody/Thermal/Chain/Cut.lean`, the mass of an
operator `G` on the positions from `k` on is `τ(e^{-H_{[k,∞)}/2} G e^{-H_{[k,∞)}/2})`, with the
normalized trace `τ`. Cutting the Hamiltonian at a later position changes the mass of a positive
operator by a bounded factor.

## Main definitions

* `ManyBody.Interaction.mass`: the mass of an operator.

## Main results

* `ManyBody.Interaction.mass_cut_le`: the mass of a positive operator before a cut is comparable to
  the product of the masses on the two sides of the cut.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Finset Matrix

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}

/-- The operator `e^{-H/2}` is supported where `H` is. -/
theorem halfExp_mem {D : Finset V} {H : Matrix (Config X) (Config X) ℂ}
    (hH : H ∈ supportedOperators X D) : halfExp H ∈ supportedOperators X D :=
  exp_mem_supportedOperators
    (neg_mem (Subalgebra.smul_mem (supportedOperators X D).toSubalgebra hH _))

namespace Interaction

/-- The mass `τ(e^{-H_{[k,∞)}/2} G e^{-H_{[k,∞)}/2})` of an operator on the positions from `k`
on. -/
noncomputable def mass (Φ : Interaction X S) (pos : V → ℕ) (k : ℕ)
    (G : Matrix (Config X) (Config X) ℂ) : ℝ :=
  normTr (halfExp (Φ.fromHam pos k) * G * halfExp (Φ.fromHam pos k))

variable {Φ : Interaction X S} {pos : V → ℕ} {J : ℝ} {k m : ℕ}

theorem mass_add (G G' : Matrix (Config X) (Config X) ℂ) :
    Φ.mass pos k (G + G') = Φ.mass pos k G + Φ.mass pos k G' := by
  rw [mass, mul_add, add_mul, normTr_add, mass, mass]

theorem mass_sub (G G' : Matrix (Config X) (Config X) ℂ) :
    Φ.mass pos k (G - G') = Φ.mass pos k G - Φ.mass pos k G' := by
  rw [mass, mul_sub, sub_mul, normTr_sub, mass, mass]

theorem mass_smul (c : ℝ) (G : Matrix (Config X) (Config X) ℂ) :
    Φ.mass pos k (c • G) = c * Φ.mass pos k G := by
  rw [mass, mul_smul_comm, smul_mul_assoc, normTr_smul, mass]

section Hermitian

variable (hΦ : ∀ i, (Φ.term i).IsHermitian)
include hΦ

theorem mass_nonneg {G : Matrix (Config X) (Config X) ℂ} (hG : 0 ≤ G) : 0 ≤ Φ.mass pos k G := by
  have h := star_right_conjugate_nonneg hG (halfExp (Φ.fromHam pos k))
  rw [star_eq_conjTranspose, conjTranspose_halfExp (isHermitian_fromHam hΦ k)] at h
  exact normTr_nonneg h

theorem abs_mass_le (G : Matrix (Config X) (Config X) ℂ) :
    |Φ.mass pos k G| ≤ ‖G‖ * Φ.mass pos k 1 := by
  have h := abs_normTr_conj_le (halfExp (Φ.fromHam pos k)) G
  rwa [conjTranspose_halfExp (isHermitian_fromHam hΦ k),
    ← mul_one (halfExp (Φ.fromHam pos k) * halfExp _), mul_assoc _ _ 1, mul_one, ← mass,
    show normTr (halfExp (Φ.fromHam pos k) * halfExp (Φ.fromHam pos k)) = Φ.mass pos k 1 by
      rw [mass, mul_one]] at h

theorem mass_one_pos [Nonempty (Config X)] : 0 < Φ.mass pos k 1 := by
  rw [mass, mul_one, halfExp_mul_halfExp, normTr]
  have h := ((isHermitian_fromHam (pos := pos) hΦ k).neg.posDef_exp).trace_pos
  exact div_pos (Complex.lt_def.1 h).1 (Nat.cast_pos.2 Fintype.card_pos)

omit hΦ in
theorem commute_halfExp_between_from :
    Commute (halfExp (Φ.betweenHam pos k m)) (halfExp (Φ.fromHam pos m)) :=
  commute_of_mem_supportedOperators_of_disjoint (halfExp_mem (betweenHam_mem k m))
    (halfExp_mem (fromHam_mem m)) (disjoint_betweenRegion_fromRegion _ _ _)

/-- Cutting changes the mass of a positive operator by at most a constant factor. -/
theorem mass_cut_le [Nonempty (Config X)] (hS : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, pos x ≤ pos y + 1)
    (hJ : ∀ j, ∑ i with ∃ x ∈ S i, pos x = j, ‖Φ.term i‖ ≤ J) (hkm : k ≤ m)
    {P : Matrix (Config X) (Config X) ℂ} (hP : 0 ≤ P)
    (hPm : P ∈ supportedOperators X (betweenRegion pos k m)) :
    normTr (halfExp (Φ.betweenHam pos k m) * P * halfExp (Φ.betweenHam pos k m)) *
        Φ.mass pos m 1 ≤ cutBound J ^ 2 * Φ.mass pos k P ∧
      Φ.mass pos k P ≤ cutBound J ^ 2 *
        (normTr (halfExp (Φ.betweenHam pos k m) * P * halfExp (Φ.betweenHam pos k m)) *
          Φ.mass pos m 1) := by
  obtain ⟨U, U', hE, hU, hUn, hUn', -, -⟩ := exists_cut (Φ := Φ) hS hJ hkm
  have hB := conjTranspose_halfExp (isHermitian_betweenHam (pos := pos) hΦ k m)
  have hEm := conjTranspose_halfExp (isHermitian_fromHam (pos := pos) hΦ m)
  have hEk := conjTranspose_halfExp (isHermitian_fromHam (pos := pos) hΦ k)
  have hc := commute_halfExp_between_from (Φ := Φ) (pos := pos) (k := k) (m := m)
  set B := halfExp (Φ.betweenHam pos k m) with hBdef
  set E := halfExp (Φ.fromHam pos m) with hEdef
  set F := halfExp (Φ.fromHam pos k) with hFdef
  have hd : Disjoint (betweenRegion pos k m) (fromRegion pos m) :=
    disjoint_betweenRegion_fromRegion _ _ _
  have hBm : B ∈ supportedOperators X (betweenRegion pos k m) := halfExp_mem (betweenHam_mem k m)
  have hEmem : E ∈ supportedOperators X (fromRegion pos m) := halfExp_mem (fromHam_mem m)
  have hPE : Commute P E := commute_of_mem_supportedOperators_of_disjoint hPm hEmem hd
  -- the product of the two factors
  have hprod : normTr ((B * E) * P * (B * E)ᴴ) = normTr (B * P * B) * Φ.mass pos m 1 := by
    have h1 : (B * E) * P * (B * E)ᴴ = (B * P * B) * (E * E) := by
      rw [conjTranspose_mul, hB, hEm, mul_assoc B E, ← hPE.eq]
      simp only [mul_assoc]
      rw [← mul_assoc E E B, ← (hc.mul_right hc).eq]
    have hPB : (B * P * B).IsHermitian := by
      have h := isHermitian_mul_mul_conjTranspose B (nonneg_iff_posSemidef.1 hP).isHermitian
      rwa [hB] at h
    rw [h1, normTr_mul_of_disjoint hd (mul_mem (mul_mem hBm hPm) hBm) (mul_mem hEmem hEmem) hPB,
      mass, mul_one]
  have hF1 : F = Uᴴ * (B * E)ᴴ := by rw [← conjTranspose_mul, ← hE, hEk]
  have hF2 : (B * E)ᴴ = U'ᴴ * F := by
    rw [hF1, ← mul_assoc, ← conjTranspose_mul, hU, conjTranspose_one, one_mul]
  have hF2' : B * E = F * U' := by
    rw [← conjTranspose_conjTranspose (B * E), hF2, conjTranspose_mul, hEk,
      conjTranspose_conjTranspose]
  have hcE : (B * E)ᴴ = B * E := by rw [conjTranspose_mul, hB, hEm, hc.eq]
  have hcomm0 : 0 ≤ F * P * F := by
    have h := star_right_conjugate_nonneg hP F
    rwa [star_eq_conjTranspose, hEk] at h
  have hcomm1 : 0 ≤ (B * E) * P * (B * E)ᴴ := star_right_conjugate_nonneg hP (B * E)
  constructor
  · rw [← hprod]
    have h : (B * E) * P * (B * E)ᴴ = U'ᴴ * (F * P * F) * U' := by
      rw [hcE]
      nth_rewrite 1 [← hcE]
      rw [hF2, hF2']
      simp only [mul_assoc]
    rw [h]
    refine (normTr_conj_le' U' hcomm0).trans ?_
    rw [← mass]
    gcongr
    exact mass_nonneg hΦ hP
  · rw [← hprod, mass, ← hFdef]
    have h : F * P * F = Uᴴ * ((B * E) * P * (B * E)ᴴ) * U := by
      nth_rewrite 1 [hF1]
      rw [hE, hcE]
      simp only [mul_assoc]
    rw [h]
    refine (normTr_conj_le' U hcomm1).trans ?_
    gcongr
    exact normTr_nonneg hcomm1

end Hermitian

end Interaction

end ManyBody
