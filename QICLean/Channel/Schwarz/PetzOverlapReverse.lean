/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import QICLean.Channel.Schwarz.PetzOverlapDataProcessing
import QICLean.Analysis.FunctionalCalculus.CfcKronecker
import QICLean.Analysis.FunctionalCalculus.MatrixPowers
import QICLean.Analysis.Isometry.IsometricCompression
import QICLean.Channel.Convexity.ConvexFunctionalMonotonicity
import QICLean.Channel.Convexity.LiebConvexity
import Mathlib.RingTheory.RootsOfUnity.Complex
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Channel.Dilation.Stinespring
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.KrausMap.KrausCPTP

/-!
# Reverse data processing for the Petz overlap and Wolf Equation (8.55)

This module proves the negative-exponent half of Wolf, Equation (8.35)
(`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 480–486), and the
second positive-operator trace inequality, Wolf Equation (8.55) (lines 660–679).

For `α ∈ [-1, 0]`, a rectangular CPTP map `T : M_m(ℂ) → M_n(ℂ)`, and positive
semidefinite `ρ, σ` satisfying the support inclusion `ker ρ ⊆ ker σ`,
`petzOverlap α (T ρ) (T σ) ≤ petzOverlap α ρ σ`,
equivalently `Re tr[T(A)^(1 + s) T(B)^(-s)] ≤ Re tr[A^(1 + s) B^(-s)]` for
`s ∈ [0, 1]` and `ker B ⊆ ker A`. Applying this reverse data-processing
inequality to the measurement in the eigenbasis of `A - B` reduces Wolf
Equation (8.55), `Re tr[(A - B)₊] ≤ Re tr[A^(1 + s) B^(-s)]`, to the scalar
inequality `max (a - b) 0 ≤ a^(1 + s) b^(-s)`.

## Scope and support conventions

Real powers use the continuous functional calculus with `0 ^ r = 0` for `r ≠ 0`
and `X ^ (0 : ℝ) = 1`. Outside `ker ρ ⊆ ker σ` (equivalently `ker B ⊆ ker A`),
the negative-exponent quantity in Wolf's footnote (lines 473–475) is assigned
`+∞`, whereas the totalized functional calculus evaluates `0 ^ (-s) = 0`, under
which Equation (8.55) fails (e.g. `A = 1`, `B = 0`, `s = 1`).

**Scope restriction (finite support domain):** The reverse data-processing
inequalities (`Matrix.petzOverlap_map_le_of_ker_le`,
`Matrix.petzOverlap_data_processing_nonpos`,
`Matrix.re_trace_rpow_one_add_mul_rpow_neg_map_le`) and Equation (8.55)
(`Matrix.re_trace_posPart_le_rpow_mul_rpow_neg`) assume `ker ρ ⊆ ker σ`
(respectively `ker B ⊆ ker A`), the exact domain where the source quantities
are finite. See `docs/paper-gaps/wolf_ch8_petz_reverse_and_stein_domain.tex`.

## Main results

* `Matrix.petzOverlap_tensor_posDef` — ancilla invariance of `petzOverlap` for
  arbitrary real exponents against a positive definite density matrix.
* `Matrix.tendsto_petzOverlap_add_smul_one` — continuity of `petzOverlap α`
  under `ρ ↦ ρ + ε • 1` as `ε → 0⁺` on `ker ρ ⊆ ker σ`.
* `Matrix.petzOverlap_partialTraceRight_le_of_ker_le` — reverse data processing
  under the partial trace for `α ∈ [-1, 0]` on `ker ρ ⊆ ker σ`.
* `Matrix.petzOverlap_conj_isometry` — isometric invariance of `petzOverlap α`
  for `α < 0`.
* `Matrix.petzOverlap_map_le_of_ker_le` — Wolf Equation (8.35) reverse
  inequality for rectangular CPTP maps on PSD pairs with `ker ρ ⊆ ker σ`.
* `Matrix.petzOverlap_data_processing_nonpos` — Wolf Equation (8.35) reverse
  inequality for density matrices with `ker ρ ⊆ ker σ`.
* `Matrix.re_trace_rpow_one_add_mul_rpow_neg_map_le` — swapped-exponent form
  `Re tr[T(A)^(1 + s) T(B)^(-s)] ≤ Re tr[A^(1 + s) B^(-s)]` for `s ∈ [0, 1]`.
* `Matrix.re_trace_posPart_le_rpow_mul_rpow_neg` — Wolf Equation (8.55):
  `Re tr[(A - B)₊] ≤ Re tr[A^(1 + s) B^(-s)]` for `s ∈ [0, 1]` and
  `ker B ⊆ ker A`.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 8,
  Equations (8.35) and (8.55),
  `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 480–486 and
  660–679.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder MatrixOrder Topology Matrix.Norms.L2Operator
open Filter Matrix

noncomputable section

namespace Matrix

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ### Ancilla invariance and partial-trace helpers -/

/-- Tensoring with a positive definite density matrix preserves `petzOverlap α`
for every real exponent `α`. -/
theorem petzOverlap_tensor_posDef (α : ℝ) {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    {τ : Matrix n n ℂ} (hτ : τ.PosDef) (htr : τ.trace = 1) :
    petzOverlap α (ρ ⊗ₖ τ) (σ ⊗ₖ τ) = petzOverlap α ρ σ := by
  unfold petzOverlap
  rw [hρ.rpow_kronecker hτ.posSemidef, hσ.rpow_kronecker hτ.posSemidef,
    ← mul_kronecker_mul, hτ.rpow_mul_rpow, add_sub_cancel, hτ.rpow_one,
    trace_kronecker, htr, mul_one]

private def liftRightVec {S C : Type} [DecidableEq C] (w : S → ℂ) (c : C) : S × C → ℂ :=
  fun p ↦ if p.2 = c then w p.1 else 0

private lemma mulVec_liftRightVec_apply {S C : Type} [Fintype S] [Fintype C] [DecidableEq C]
    (A : Matrix (S × C) (S × C) ℂ) (w : S → ℂ) (s : S) (c : C) :
    (A *ᵥ liftRightVec w c) (s, c) = ∑ s' : S, A (s, c) (s', c) * w s' := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, liftRightVec]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hbc
    simp [hbc]
  · intro hc
    exact absurd (Finset.mem_univ c) hc

private lemma dotProduct_mulVec_partialTraceRight {S C : Type} [Fintype S] [Fintype C]
    [DecidableEq C] (A : Matrix (S × C) (S × C) ℂ) (w : S → ℂ) :
    star w ⬝ᵥ (partialTraceRight A *ᵥ w) =
      ∑ c : C, star (liftRightVec w c) ⬝ᵥ (A *ᵥ liftRightVec w c) := by
  have hterm : ∀ c : C,
      star (liftRightVec w c) ⬝ᵥ (A *ᵥ liftRightVec w c) =
        ∑ s : S, star (w s) * ∑ s' : S, A (s, c) (s', c) * w s' := by
    intro c
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, liftRightVec]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte]
      rw [mulVec_liftRightVec_apply]
    · intro b _ hbc
      simp [hbc]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, partialTraceRight_apply, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]

private lemma partialTraceRight_ker_le {S C : Type} [Fintype S] [Fintype C]
    {ρ σ : Matrix (S × C) (S × C) ℂ} (hρ : ρ.PosSemidef)
    (hsupp : ∀ v : S × C → ℂ, ρ *ᵥ v = 0 → σ *ᵥ v = 0)
    {w : S → ℂ} (hw : partialTraceRight ρ *ᵥ w = 0) :
    partialTraceRight σ *ᵥ w = 0 := by
  classical
  have hlift : ∀ c : C, ρ *ᵥ liftRightVec w c = 0 := by
    have hq : star w ⬝ᵥ (partialTraceRight ρ *ᵥ w) = 0 := by rw [hw, dotProduct_zero]
    rw [dotProduct_mulVec_partialTraceRight] at hq
    intro c
    refine (hρ.dotProduct_mulVec_zero_iff (x := liftRightVec w c)).mp ?_
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      hρ.dotProduct_mulVec_nonneg _).mp hq c (Finset.mem_univ c)
  have hσlift : ∀ c : C, σ *ᵥ liftRightVec w c = 0 := fun c ↦ hsupp _ (hlift c)
  funext s
  have hval : (partialTraceRight σ *ᵥ w) s = ∑ c : C, (σ *ᵥ liftRightVec w c) (s, c) := by
    simp only [Matrix.mulVec, dotProduct, partialTraceRight_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ (mulVec_liftRightVec_apply σ w s c).symm
  rw [hval, Pi.zero_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [hσlift c]
  rfl

/-! ### Reverse partial-trace monotonicity via Ando–Lieb convexity -/

private lemma petzOverlap_convex_nonpos {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0)
    {ρ₁ ρ₂ σ₁ σ₂ : Matrix m m ℂ} (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef)
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    petzOverlap α (t • ρ₁ + (1 - t) • ρ₂) (t • σ₁ + (1 - t) • σ₂) ≤
      t * petzOverlap α ρ₁ σ₁ + (1 - t) * petzOverlap α ρ₂ σ₂ := by
  let e := Fintype.equivFin m
  have hx : 1 - α ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hy : α ∈ Set.Icc (1 - (1 - α)) 0 := ⟨by linarith, hα.2⟩
  have h := lieb_convexity_posSemidef_posDef hx hy
    (hσ₁.submatrix e.symm) (hσ₂.submatrix e.symm)
    (hρ₁.submatrix e.symm.injective) (hρ₂.submatrix e.symm.injective) (K := 1) ht
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
  have hswap : ∀ {A B : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) ℂ},
      (A ^ (1 - α) * B ^ α).trace.re = petzOverlap α B A := fun {A B} ↦ by
    unfold petzOverlap
    rw [trace_mul_comm]
  rw [hswap, hswap, hswap] at h
  have hsmul_sub : ∀ (X Y : Matrix m m ℂ),
      t • X.submatrix e.symm e.symm + (1 - t) • Y.submatrix e.symm e.symm =
        reindex e e (t • X + (1 - t) • Y) := fun X Y ↦ by
    ext i j
    simp [reindex_apply]
  rw [hsmul_sub, hsmul_sub] at h
  change petzOverlap α (reindex e e (t • ρ₁ + (1 - t) • ρ₂))
      (reindex e e (t • σ₁ + (1 - t) • σ₂)) ≤
    t * petzOverlap α (reindex e e ρ₁) (reindex e e σ₁) +
      (1 - t) * petzOverlap α (reindex e e ρ₂) (reindex e e σ₂) at h
  have hρt : (t • ρ₁ + (1 - t) • ρ₂).PosSemidef :=
    (hρ₁.posSemidef.smul ht.1).add (hρ₂.posSemidef.smul (sub_nonneg.mpr ht.2))
  have hσt : (t • σ₁ + (1 - t) • σ₂).PosSemidef :=
    (hσ₁.smul ht.1).add (hσ₂.smul (sub_nonneg.mpr ht.2))
  rw [petzOverlap_reindex α hρt hσt e, petzOverlap_reindex α hρ₁.posSemidef hσ₁ e,
    petzOverlap_reindex α hρ₂.posSemidef hσ₂ e] at h
  exact h

private lemma convexOn_petzOverlap_nonpos {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0) :
    ConvexOn ℝ {p : Matrix m m ℂ × Matrix m m ℂ | p.1.PosDef ∧ p.2.PosSemidef}
      (fun p ↦ petzOverlap α p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    have h1 : (a • p.1 + b • q.1).PosDef := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        simp only [zero_smul, zero_add, hb1, one_smul]
        exact hq.1
      · exact (hp.1.smul ha').add_posSemidef (hq.1.posSemidef.smul hb)
    have h2 : (a • p.2 + b • q.2).PosSemidef := (hp.2.smul ha).add (hq.2.smul hb)
    exact ⟨h1, h2⟩
  · intro p hp q hq a b ha hb hab
    have ht : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    have hb' : b = 1 - a := by linarith
    simpa only [hb', Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using
      petzOverlap_convex_nonpos hα hp.1 hq.1 hp.2 hq.2 ht

private lemma petzOverlap_partialTraceRight_le_posDef [Nonempty n]
    {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0) {ρ σ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosSemidef) :
    petzOverlap α (partialTraceRight ρ) (partialTraceRight σ) ≤ petzOverlap α ρ σ := by
  let d := Fintype.card n
  let : NeZero d := ⟨Fintype.card_ne_zero⟩
  let e : n ≃ ZMod d := (Fintype.equivFin n).trans (ZMod.finEquiv d).toEquiv
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d (NeZero.ne d)
  let U (p : ZMod d × ZMod d) : unitaryGroup (m × n) ℂ :=
    ⟨(1 : Matrix m m ℂ) ⊗ₖ reindexedWeyl e ζ p.1 p.2,
      kronecker_mem_unitary (Submonoid.one_mem _)
        (reindex_mem_unitaryGroup e.symm _ (weyl_mem_unitary hζ p.1 p.2))⟩
  let w : ZMod d × ZMod d → ℝ := fun _ ↦ ((d : ℝ) ^ 2)⁻¹
  let P (p : ZMod d × ZMod d) : Matrix (m × n) (m × n) ℂ × Matrix (m × n) (m × n) ℂ :=
    ((U p : Matrix (m × n) (m × n) ℂ) * ρ * (U p)ᴴ,
      (U p : Matrix (m × n) (m × n) ℂ) * σ * (U p)ᴴ)
  have hw : ∑ p, w p = 1 := by
    simp [w, Fintype.card_prod, ZMod.card, ← sq, d, Fintype.card_ne_zero]
  have hmem : ∀ p ∈ (Finset.univ : Finset (ZMod d × ZMod d)),
      P p ∈ {q : Matrix (m × n) (m × n) ℂ × Matrix (m × n) (m × n) ℂ |
        q.1.PosDef ∧ q.2.PosSemidef} := fun p _ ↦
    ⟨hρ.mul_mul_conjTranspose_same
        (Matrix.vecMul_injective_iff_isUnit.mpr ⟨Unitary.toUnits (U p), rfl⟩),
      hσ.mul_mul_conjTranspose_same (U p : Matrix (m × n) (m × n) ℂ)⟩
  have hJ := (convexOn_petzOverlap_nonpos (m := m × n) hα).map_sum_le
    (fun _ _ ↦ by positivity) hw hmem
  let τ : Matrix n n ℂ := ((d : ℝ)⁻¹ : ℝ) • (1 : Matrix n n ℂ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
  have hτ_pd : τ.PosDef := PosDef.one.smul (inv_pos.mpr hd_pos)
  have hτ_tr : τ.trace = 1 := by
    rw [trace_smul, trace_one]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  have havg1 : (∑ p, w p • P p).1 = partialTraceRight ρ ⊗ₖ τ := by
    rw [Prod.fst_sum]
    simp only [Prod.smul_fst, w, P, ← Finset.smul_sum]
    exact ConvexMatrixFunctional.weyl_average_eq_partialTraceRight e hζ ρ
  have havg2 : (∑ p, w p • P p).2 = partialTraceRight σ ⊗ₖ τ := by
    rw [Prod.snd_sum]
    simp only [Prod.smul_snd, w, P, ← Finset.smul_sum]
    exact ConvexMatrixFunctional.weyl_average_eq_partialTraceRight e hζ σ
  have hJ' : petzOverlap α (∑ p, w p • P p).1 (∑ p, w p • P p).2 ≤
      ∑ p, w p * petzOverlap α (P p).1 (P p).2 := by
    simpa only [smul_eq_mul] using hJ
  have hσ_marg : (partialTraceRight σ).PosSemidef :=
    partialTraceRightLM_isChannel.map_posSemidef hσ
  rw [havg1, havg2,
    petzOverlap_tensor_posDef α hρ.partialTraceRight.posSemidef
    hσ_marg hτ_pd hτ_tr] at hJ'
  have hrhs : ∀ p, petzOverlap α (P p).1 (P p).2 = petzOverlap α ρ σ := fun p ↦
    petzOverlap_conj_unitary α hρ.posSemidef hσ (U p)
  simpa only [hrhs, ← Finset.sum_mul, hw, one_mul] using hJ'

/-! ### Extension to the singular support domain `ker ρ ⊆ ker σ` -/

private lemma re_trace_rpow_add_smul_one_eq_sum {ρ σ : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (α ε : ℝ) (hε : 0 ≤ ε) :
    petzOverlap α (ρ + ε • (1 : Matrix m m ℂ)) σ =
      ∑ j : m, (hρ.isHermitian.eigenvalues j + ε) ^ α *
        (((hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ * σ ^ (1 - α) *
          (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)) j j).re := by
  let U : Matrix m m ℂ := hρ.isHermitian.eigenvectorUnitary
  let d : m → ℝ := fun j ↦ hρ.isHermitian.eigenvalues j + ε
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hρ.isHermitian.eigenvectorUnitary.property
  have hdiag_const : diagonal (fun _ : m ↦ (ε : ℂ)) = (ε : ℂ) • (1 : Matrix m m ℂ) := by
    ext i j
    simp [diagonal_apply, Matrix.one_apply]
  have hdecomp :
      ρ + ε • (1 : Matrix m m ℂ) = U * diagonal (fun j ↦ (d j : ℂ)) * Uᴴ := by
    have hspec : ρ = U * diagonal (fun j ↦ (hρ.isHermitian.eigenvalues j : ℂ)) * Uᴴ := by
      conv_lhs => rw [hρ.isHermitian.spectral_theorem]
      rfl
    have hε_eq : ε • (1 : Matrix m m ℂ) = U * diagonal (fun _ ↦ (ε : ℂ)) * Uᴴ := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1, Complex.coe_smul]
    rw [hspec, hε_eq, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    congr 2
    ext j
    simp [d]
  have hd_psd : (diagonal (fun j ↦ (d j : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun j ↦ by
      exact_mod_cast add_nonneg (hρ.eigenvalues_nonneg j) hε
  have hrpow : (ρ + ε • (1 : Matrix m m ℂ)) ^ α =
      U * diagonal (fun j ↦ ((d j ^ α : ℝ) : ℂ)) * Uᴴ := by
    rw [hdecomp, ← star_eq_conjTranspose,
      rpow_conj_unitary hd_psd α hρ.isHermitian.eigenvectorUnitary,
      star_eq_conjTranspose, CFC.rpow_eq_cfc_real hd_psd.nonneg,
      cfc_diagonal d (fun x : ℝ ↦ x ^ α) ((Set.finite_range d).continuousOn _)]
  unfold petzOverlap
  rw [hrpow]
  have hcyc : (U * diagonal (fun j ↦ ((d j ^ α : ℝ) : ℂ)) * Uᴴ * σ ^ (1 - α)).trace =
      (diagonal (fun j ↦ ((d j ^ α : ℝ) : ℂ)) * (Uᴴ * σ ^ (1 - α) * U)).trace := by
    calc (U * diagonal (fun j ↦ ((d j ^ α : ℝ) : ℂ)) * Uᴴ * σ ^ (1 - α)).trace
        = (U * (diagonal (fun j ↦ ((d j ^ α : ℝ) : ℂ)) * Uᴴ * σ ^ (1 - α))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (diagonal (fun j ↦ ((d j ^ α : ℝ) : ℂ)) * Uᴴ * σ ^ (1 - α) * U).trace :=
          Matrix.trace_mul_comm ..
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Regularizing the inverted positive semidefinite argument by `ρ + ε • 1`
converges to `petzOverlap α ρ σ` as `ε → 0⁺` whenever `ker ρ ⊆ ker σ` and
`α ∈ [-1, 0]`. -/
theorem tendsto_petzOverlap_add_smul_one {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : m → ℂ, ρ *ᵥ v = 0 → σ *ᵥ v = 0) :
    Tendsto (fun ε : ℝ ↦ petzOverlap α (ρ + ε • (1 : Matrix m m ℂ)) σ)
      (𝓝[>] 0) (𝓝 (petzOverlap α ρ σ)) := by
  rcases hα.2.eq_or_lt with rfl | hαlt
  · have hcongr : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        petzOverlap 0 (ρ + ε • (1 : Matrix m m ℂ)) σ = petzOverlap 0 ρ σ := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [petzOverlap_zero (hρ.add (PosSemidef.one.smul hε.le)) hσ, petzOverlap_zero hρ hσ]
    exact tendsto_const_nhds.congr' (hcongr.mono fun _ h ↦ h.symm)
  let U : Matrix m m ℂ := hρ.isHermitian.eigenvectorUnitary
  let c : m → ℝ := fun j ↦ ((Uᴴ * σ ^ (1 - α) * U) j j).re
  have h0 : petzOverlap α ρ σ = ∑ j : m, hρ.isHermitian.eigenvalues j ^ α * c j := by
    simpa [c, U] using re_trace_rpow_add_smul_one_eq_sum (σ := σ) hρ α 0 le_rfl
  rw [h0]
  have hcongr :
      (fun ε : ℝ ↦ petzOverlap α (ρ + ε • (1 : Matrix m m ℂ)) σ) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ ∑ j : m, (hρ.isHermitian.eigenvalues j + ε) ^ α * c j) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact re_trace_rpow_add_smul_one_eq_sum (σ := σ) hρ α ε hε.le
  refine Filter.Tendsto.congr' (hcongr.mono fun _ h ↦ h.symm) ?_
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  rcases (hρ.eigenvalues_nonneg j).eq_or_lt with hj0 | hjpos
  · have hcj : c j = 0 := by
      have hρv : ρ *ᵥ (⇑(hρ.isHermitian.eigenvectorBasis j)) = 0 := by
        rw [hρ.isHermitian.mulVec_eigenvectorBasis j, ← hj0, zero_smul]
      have hσv : (σ ^ (1 - α)) *ᵥ (⇑(hρ.isHermitian.eigenvectorBasis j)) = 0 :=
        hσ.rpow_mulVec_zero (by linarith [hα.2]) (hsupp _ hρv)
      have hcol : ∀ k, U k j = hρ.isHermitian.eigenvectorBasis j k := fun _ ↦ rfl
      have hdiag : (Uᴴ * σ ^ (1 - α) * U) j j = 0 := by
        have hmul : (σ ^ (1 - α) * U) *ᵥ Pi.single j 1 = 0 := by
          rw [← mulVec_mulVec]
          convert hσv using 2
          ext k
          simp [Matrix.mulVec, dotProduct, Pi.single_apply, hcol]
        have h1 : (Uᴴ * (σ ^ (1 - α) * U)) *ᵥ Pi.single j 1 = 0 := by
          rw [← mulVec_mulVec, hmul, mulVec_zero]
        have h2 := congrFun h1 j
        simpa [Matrix.mul_assoc, Matrix.mulVec, dotProduct, Pi.single_apply] using h2
      simp [c, hdiag]
    simp [hcj]
  · have hlim : Tendsto (fun ε : ℝ ↦ (hρ.isHermitian.eigenvalues j + ε) ^ α)
        (𝓝[>] 0) (𝓝 (hρ.isHermitian.eigenvalues j ^ α)) := by
      have hcont : ContinuousAt (fun ε : ℝ ↦ (hρ.isHermitian.eigenvalues j + ε) ^ α) 0 := by
        refine (ContinuousAt.rpow_const ?_ (Or.inl (by simpa using hjpos.ne')))
        exact continuousAt_const.add continuousAt_id
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.mul_const (c j)

/-- Reverse data processing under the right partial trace for `α ∈ [-1, 0]` on
the singular support domain `ker ρ ⊆ ker σ`. -/
theorem petzOverlap_partialTraceRight_le_of_ker_le [Nonempty n]
    {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0) {ρ σ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : m × n → ℂ, ρ *ᵥ v = 0 → σ *ᵥ v = 0) :
    petzOverlap α (partialTraceRight ρ) (partialTraceRight σ) ≤ petzOverlap α ρ σ := by
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hbase : ∀ ε : ℝ, 0 < ε →
      petzOverlap α (partialTraceRight (ρ + ε • (1 : Matrix (m × n) (m × n) ℂ)))
        (partialTraceRight σ) ≤
        petzOverlap α (ρ + ε • (1 : Matrix (m × n) (m × n) ℂ)) σ := fun ε hε ↦
    petzOverlap_partialTraceRight_le_posDef hα
      ((PosDef.one.smul hε).add_posSemidef hρ |> fun h ↦ by rwa [add_comm] at h) hσ
  have hrhs := tendsto_petzOverlap_add_smul_one hα hρ hσ hsupp
  have hmarg_supp :
      ∀ w : m → ℂ, partialTraceRight ρ *ᵥ w = 0 → partialTraceRight σ *ᵥ w = 0 :=
    fun _ hw ↦ partialTraceRight_ker_le hρ hsupp hw
  have hlhs_raw := tendsto_petzOverlap_add_smul_one hα
    (partialTraceRightLM_isChannel.map_posSemidef hρ)
    (partialTraceRightLM_isChannel.map_posSemidef hσ) hmarg_supp
  have hscale : Tendsto (fun ε : ℝ ↦ (Fintype.card n : ℝ) * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun ε : ℝ ↦ (Fintype.card n : ℝ) * ε) (𝓝 (0 : ℝ))
          (𝓝 ((Fintype.card n : ℝ) * 0)) := tendsto_id.const_mul _
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_pos hd_pos hε
  have hlhs : Tendsto (fun ε : ℝ ↦
      petzOverlap α (partialTraceRight (ρ + ε • (1 : Matrix (m × n) (m × n) ℂ)))
        (partialTraceRight σ))
      (𝓝[>] 0) (𝓝 (petzOverlap α (partialTraceRight ρ) (partialTraceRight σ))) := by
    have heq : (fun ε : ℝ ↦
        petzOverlap α (partialTraceRight (ρ + ε • (1 : Matrix (m × n) (m × n) ℂ)))
          (partialTraceRight σ)) =
        (fun ε : ℝ ↦ petzOverlap α
          (partialTraceRight ρ + ((Fintype.card n : ℝ) * ε) • (1 : Matrix m m ℂ))
          (partialTraceRight σ)) := by
      funext ε
      rw [partialTraceRight_add, partialTraceRight_real_smul, partialTraceRight_one]
      congr 2
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, Complex.real_smul, Complex.ofReal_mul]
        push_cast
        ring
      · simp [hij]
    rw [heq]
    exact hlhs_raw.comp hscale
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hbase ε hε

/-! ### Isometric invariance and Wolf Equation (8.35) reverse inequality -/

/-- Isometric conjugation preserves `petzOverlap α` for every negative exponent
`α < 0`, because both `x ↦ x ^ α` and `x ↦ x ^ (1 - α)` vanish at `0`. -/
theorem petzOverlap_conj_isometry {α : ℝ} (hα : α < 0)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (V : Matrix n m ℂ) (hV : Vᴴ * V = 1) :
    petzOverlap α (V * ρ * Vᴴ) (V * σ * Vᴴ) = petzOverlap α ρ σ := by
  have h1 : (V * ρ * Vᴴ) ^ α = V * ρ ^ α * Vᴴ := by
    rw [CFC.rpow_eq_cfc_real (hρ.mul_mul_conjTranspose_same V).nonneg,
      CFC.rpow_eq_cfc_real hρ.nonneg]
    exact cfc_conj_isometry_of_zero hρ.isHermitian (· ^ α) (Real.zero_rpow hα.ne) V hV
  have h2 : (V * σ * Vᴴ) ^ (1 - α) = V * σ ^ (1 - α) * Vᴴ := by
    rw [CFC.rpow_eq_cfc_real (hσ.mul_mul_conjTranspose_same V).nonneg,
      CFC.rpow_eq_cfc_real hσ.nonneg]
    exact cfc_conj_isometry_of_zero hσ.isHermitian (· ^ (1 - α))
      (Real.zero_rpow (by linarith)) V hV
  unfold petzOverlap
  rw [h1, h2]
  congr 1
  calc (V * ρ ^ α * Vᴴ * (V * σ ^ (1 - α) * Vᴴ)).trace
      = (V * (ρ ^ α * (Vᴴ * V) * σ ^ (1 - α)) * Vᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (ρ ^ α * σ ^ (1 - α)).trace := by
        rw [trace_mul_cycle, hV, Matrix.one_mul, Matrix.mul_one]

/-- **Wolf, Equation (8.35) reverse inequality (PSD form).** For `α ∈ [-1, 0]`,
a rectangular CPTP map `T : M_m(ℂ) → M_n(ℂ)` with nonempty input space, and
positive semidefinite `ρ, σ` with `ker ρ ⊆ ker σ`,
`petzOverlap α (T ρ) (T σ) ≤ petzOverlap α ρ σ`.

Wolf, Theorem "Monotonicity of quasi-relative entropies", Equation (8.35),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 480–486. -/
theorem petzOverlap_map_le_of_ker_le [Nonempty m] {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0)
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsChannel T)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : ∀ v : m → ℂ, ρ *ᵥ v = 0 → σ *ᵥ v = 0) :
    petzOverlap α (T ρ) (T σ) ≤ petzOverlap α ρ σ := by
  rcases hα.2.eq_or_lt with rfl | hαlt
  · rw [petzOverlap_zero (hT.map_posSemidef hρ) (hT.map_posSemidef hσ),
      petzOverlap_zero hρ hσ, hT.tp]
  obtain ⟨r, K, hK, hnorm⟩ := hT.exists_kraus_normalized
  let V := stinespringV K
  have hV : Vᴴ * V = 1 := by rw [stinespringV_conjTranspose_mul, hnorm]
  have hr : Nonempty (Fin r) := by
    by_contra h
    have : IsEmpty (Fin r) := not_nonempty_iff.mp h
    have he := congrArg (fun M : Matrix m m ℂ ↦ M (Classical.choice ‹Nonempty m›)
      (Classical.choice ‹Nonempty m›)) hV
    simp [Matrix.mul_apply] at he
  have hT_eq : ∀ X : Matrix m m ℂ, T X = partialTraceRight (V * X * Vᴴ) := fun X ↦ by
    rw [hK X]
    ext i j
    exact stinespring_schrodinger_representation K X i j
  have hsuppV :
      ∀ v : n × Fin r → ℂ, (V * ρ * Vᴴ) *ᵥ v = 0 → (V * σ * Vᴴ) *ᵥ v = 0 := by
    intro v hv
    have h1 : ρ *ᵥ (Vᴴ *ᵥ v) = 0 := by
      have := congrArg (Vᴴ *ᵥ ·) hv
      simpa [mulVec_mulVec, ← Matrix.mul_assoc, hV] using this
    have h2 := hsupp _ h1
    simp [← mulVec_mulVec, h2]
  rw [hT_eq ρ, hT_eq σ]
  calc petzOverlap α (partialTraceRight (V * ρ * Vᴴ)) (partialTraceRight (V * σ * Vᴴ))
      ≤ petzOverlap α (V * ρ * Vᴴ) (V * σ * Vᴴ) :=
        petzOverlap_partialTraceRight_le_of_ker_le hα
          (hρ.mul_mul_conjTranspose_same V) (hσ.mul_mul_conjTranspose_same V) hsuppV
    _ = petzOverlap α ρ σ := petzOverlap_conj_isometry hαlt hρ hσ V hV

/-- **Wolf, Equation (8.35) reverse inequality (density matrices).** For density
matrices `ρ, σ` with `ker ρ ⊆ ker σ`, a rectangular CPTP map `T`, and
`α ∈ [-1, 0]`, `petzOverlap α (T ρ) (T σ) ≤ petzOverlap α ρ σ`.

Wolf, Theorem "Monotonicity of quasi-relative entropies", Equation (8.35),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 480–486. -/
theorem petzOverlap_data_processing_nonpos {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0)
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsChannel T)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hσ : σ.PosSemidef)
    (hsupp : ∀ v : m → ℂ, ρ *ᵥ v = 0 → σ *ᵥ v = 0) :
    petzOverlap α (T ρ) (T σ) ≤ petzOverlap α ρ σ := by
  let := nonempty_of_trace_eq_one ρ hρtr
  exact petzOverlap_map_le_of_ker_le hα hT hρ hσ hsupp

/-- Swapped-exponent form of Wolf Equation (8.35) reverse data processing: for
`s ∈ [0, 1]` and positive semidefinite `A, B` with `ker B ⊆ ker A`,
`Re tr[T(A)^(1 + s) T(B)^(-s)] ≤ Re tr[A^(1 + s) B^(-s)]`. -/
theorem re_trace_rpow_one_add_mul_rpow_neg_map_le
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {T : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : IsChannel T)
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsupp : ∀ v : m → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) :
    (T A ^ (1 + s) * T B ^ (-s)).trace.re ≤ (A ^ (1 + s) * B ^ (-s)).trace.re := by
  by_cases hm : IsEmpty m
  · have hA0 : A = 0 := by ext i; exact hm.elim i
    have hs1 : (1 : ℝ) + s ≠ 0 := by linarith [hs.1]
    have h0 : (0 : Matrix n n ℂ) ^ (1 + s) = 0 := CFC.zero_rpow hs1
    rw [hA0, map_zero, h0, Matrix.zero_mul, trace_zero, Complex.zero_re]
    simp [Matrix.trace, Finset.univ_eq_empty]
  have : Nonempty m := not_isEmpty_iff.mp hm
  have h := petzOverlap_map_le_of_ker_le (α := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    hT hB hA hsupp
  unfold petzOverlap at h
  rw [show (1 : ℝ) - -s = 1 + s by ring, trace_mul_comm (T B ^ (-s)),
    trace_mul_comm (B ^ (-s))] at h
  exact h

/-! ### Wolf Equation (8.55): positive-part bound via an eigenbasis measurement -/

private lemma max_sub_zero_le_rpow_mul_rpow_neg {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b = 0 → a = 0) (hs : 0 ≤ s) :
    max (a - b) 0 ≤ a ^ (1 + s) * b ^ (-s) := by
  by_cases hab : a ≤ b
  · rw [max_eq_right (sub_nonpos.mpr hab)]
    exact mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
  · push Not at hab
    rw [max_eq_left (sub_nonneg.mpr hab.le)]
    have ha_pos : 0 < a := lt_of_le_of_lt hb hab
    have hb_pos : 0 < b := lt_of_le_of_ne hb (fun hb0 ↦ ha_pos.ne' (hba hb0.symm))
    have h1 : (1 : ℝ) ≤ (a / b) ^ s :=
      Real.one_le_rpow ((one_le_div hb_pos).mpr hab.le) hs
    have hmul : a * (a / b) ^ s = a ^ (1 + s) * b ^ (-s) := by
      rw [Real.div_rpow ha hb, div_eq_mul_inv, ← Real.rpow_neg hb,
        ← mul_assoc, Real.rpow_add ha_pos, Real.rpow_one]
    calc a - b ≤ a := by linarith
      _ = a * 1 := (mul_one a).symm
      _ ≤ a * (a / b) ^ s := mul_le_mul_of_nonneg_left h1 ha
      _ = a ^ (1 + s) * b ^ (-s) := hmul

/-- **Wolf, Equation (8.55).** For positive semidefinite `A, B` with
`ker B ⊆ ker A` and `s ∈ [0, 1]`,
`Re tr[(A - B)₊] ≤ Re tr[A^(1 + s) B^(-s)]`.

Wolf, Lemma in Section 8.5, Equation (8.55),
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 660–679. -/
theorem re_trace_posPart_le_rpow_mul_rpow_neg {A B : Matrix m m ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsupp : ∀ v : m → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((A - B)⁺).trace.re ≤ (A ^ (1 + s) * B ^ (-s)).trace.re := by
  have hH : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
  have hposPart : ((A - B)⁺).trace.re = ∑ i, max (hH.eigenvalues i) 0 := by
    rw [CFC.posPart_def, cfcₙ_eq_cfc, hH.cfc_eq]
    exact hH.trace_cfc_eq_sum_re (fun x : ℝ ↦ x⁺)
  let U : Matrix m m ℂ := hH.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.property
  -- The channel that measures in the eigenbasis of `A - B`: `T X = diag((Uᴴ X U) i i)`.
  let T := Kraus.mapLM fun i : m ↦ single i i (1 : ℂ) * Uᴴ
  have hT (X : Matrix m m ℂ) : T X = diagonal fun i ↦ (Uᴴ * X * U) i i := by
    rw [← sum_single_eq_diagonal, Kraus.mapLM_apply, Kraus.map_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_single, star_one,
      show single i i (1 : ℂ) * Uᴴ * X * (U * single i i 1) =
        single i i 1 * (Uᴴ * X * U) * single i i 1 by simp only [Matrix.mul_assoc]]
    simp
  have hTchannel : IsChannel T := by
    refine ⟨isCPMap_of_krausMapLM _, fun X ↦ ?_⟩
    rw [hT, trace_diagonal]
    change (Uᴴ * X * U).trace = _
    rw [trace_mul_cycle, hU, Matrix.one_mul]
  -- For `M ≥ 0` the output is the diagonal matrix of the expectations `d M i ≥ 0`.
  let d : Matrix m m ℂ → m → ℝ := fun M i ↦ ((Uᴴ * M * U) i i).re
  have hTd {M : Matrix m m ℂ} (hM : M.PosSemidef) : T M = diagonal fun i ↦ (d M i : ℂ) := by
    rw [hT]
    exact congrArg diagonal (funext fun i ↦
      ((hM.conjTranspose_mul_mul_same U).isHermitian.coe_re_apply_self i).symm)
  have hd0 {M : Matrix m m ℂ} (hM : M.PosSemidef) (i : m) : 0 ≤ d M i :=
    (Complex.le_def.mp (hM.conjTranspose_mul_mul_same U).diag_nonneg).1
  have hTpow {M : Matrix m m ℂ} (hM : M.PosSemidef) (r : ℝ) :
      T M ^ r = diagonal fun i ↦ ((d M i ^ r : ℝ) : ℂ) := by
    rw [CFC.rpow_eq_cfc_real (hTchannel.map_posSemidef hM).nonneg, hTd hM,
      cfc_diagonal (d M) (· ^ r) ((Set.finite_range _).continuousOn _)]
  have hentry (M : Matrix m m ℂ) (i : m) : (Uᴴ * M * U) i i =
      star (hH.eigenvectorBasis i : m → ℂ) ⬝ᵥ (M *ᵥ hH.eigenvectorBasis i) := by
    rw [Matrix.mul_assoc]
    rfl
  have hBA (i : m) (h : d B i = 0) : d A i = 0 := by
    have hzero : B *ᵥ hH.eigenvectorBasis i = 0 := by
      refine hB.dotProduct_mulVec_zero_iff.mp ?_
      rw [← hentry]
      exact ((hB.conjTranspose_mul_mul_same U).isHermitian.coe_re_apply_self i).symm.trans
        (congrArg Complex.ofReal h)
    simp only [d]
    rw [hentry, hsupp _ hzero, dotProduct_zero, Complex.zero_re]
  have heig (i : m) : hH.eigenvalues i = d A i - d B i := by
    rw [hH.eigenvalues_eq, ← hentry]
    simp [d, Matrix.mul_sub, Matrix.sub_mul]
  calc ((A - B)⁺).trace.re
      = ∑ i, max (d A i - d B i) 0 := by
        simp only [hposPart, heig]
    _ ≤ ∑ i, d A i ^ (1 + s) * d B i ^ (-s) := Finset.sum_le_sum fun i _ ↦
        max_sub_zero_le_rpow_mul_rpow_neg (hd0 hA i) (hd0 hB i) (hBA i) hs.1
    _ = (T A ^ (1 + s) * T B ^ (-s)).trace.re := by
        rw [hTpow hA, hTpow hB, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]
    _ ≤ (A ^ (1 + s) * B ^ (-s)).trace.re :=
        re_trace_rpow_one_add_mul_rpow_neg_map_le hs hTchannel hA hB hsupp

end Matrix
