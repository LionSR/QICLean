/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.ComplexPower
public import QICLean.ManyBody.Sites.OrderedNorm
import QICLean.Analysis.Exponential.ProductFormula
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Entropy.VonNeumann.EntropySubadditivity

/-!
# Hirschman strip functional for the Markov entropy decomposition

This module formalizes all matrix-analytic ingredients of Proposition 1 (`prop:free-energy`) in
Section 3 of Isaac H. Kim (`hexagon:2612.03328v1`), ready to plug into the Poisson strip derivative
bound:

* The linear functional `medStripLinear` and holomorphic strip function `medStripFun`, with
  differentiability, strip boundedness, `medStripFun 0 = 1`, exact derivative
  `F⋆ - F_{A:C|B}(ω_AB, ω_BC)` at `0`, right-edge bound `|f(1/2 + i t)| ≤ 1`, and left-edge bound
  `|f(i t)| ≤ ‖e^{-i β t H}‖_{A:C|B}`.
* Properties of `g(t) = log ‖e^{-i β t H}‖_{A:C|B}`: nonnegativity, continuity, uniform upper
  boundedness, and quadratic vanishing `O(t^2)` near `t = 0`.
* Regularization of arbitrary (possibly singular) consistent marginal pairs by maximally mixed
  perturbation, showing continuity of `medFreeEnergy` as `ε → 0⁺` and extending bounds from
  full-rank pairs to `optimalMedFreeEnergy`.
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology

namespace ManyBody.GlobalMarkov

/-! ### The Hirschman strip functional `medStripLinear` and `medStripFun` -/

section StripFunctional

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- The strip linear functional
`ℓ_z(Y) = Tr(ω_B^{z - 1} ω_{AB}^{1 - z} Y ω_{BC}^{1 - z})` from Kim, Section 3, Eq. (185). -/
noncomputable def medStripLinear {A B C : Finset V} (hAB : Disjoint A B)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (z : ℂ) (Y : Matrix (Config X) (Config X) ℂ) : ℂ :=
  let ω_B := Matrix.partialTraceLeft
    (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm
      (regionUnionEquiv (β := X) hAB).symm)
  (place B (posDefPow ω_B (z - 1)) * place (A ∪ B) (posDefPow ω_AB (1 - z)) *
    Y * place (B ∪ C) (posDefPow ω_BC (1 - z))).trace

/-- The holomorphic strip function `f(z) = ℓ_z(σ^z)` from Kim, Section 3, Eq. (186). -/
noncomputable def medStripFun {A B C : Finset V} (hAB : Disjoint A B)
    (β : ℝ) (H : Matrix (Config X) (Config X) ℂ)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (z : ℂ) : ℂ :=
  medStripLinear (C := C) hAB ω_AB ω_BC z (posDefPow (gibbsState β H) z)

private noncomputable def traceCLM (α : Type*) [Fintype α] [DecidableEq α] :
    Matrix α α ℂ →L[ℂ] ℂ :=
  (Matrix.traceLinearMap α ℂ ℂ).toContinuousLinearMap

private noncomputable def placeCLM (R : Finset V) :
    Matrix (RegionConfig X R) (RegionConfig X R) ℂ →L[ℂ] Matrix (Config X) (Config X) ℂ :=
  (placeHom (X := X) R).toLinearMap.toContinuousLinearMap

/-- The strip function `medStripFun` is entire (complex differentiable on all of `ℂ`). -/
theorem differentiable_medStripFun {A B C : Finset V} (hAB : Disjoint A B)
    (β : ℝ) (H : Matrix (Config X) (Config X) ℂ)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) :
    Differentiable ℂ (medStripFun (C := C) hAB β H ω_AB ω_BC) := fun z ↦ by
  let ω_B := Matrix.partialTraceLeft
    (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm (regionUnionEquiv (β := X) hAB).symm)
  have hA := (placeCLM (X := X) B).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_posDefPow ω_B (z - 1)).scomp z ((hasDerivAt_id z).sub_const 1))
  have hB := (placeCLM (X := X) (A ∪ B)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_posDefPow ω_AB (1 - z)).scomp z ((hasDerivAt_const z 1).sub (hasDerivAt_id z)))
  have hC := hasDerivAt_posDefPow (gibbsState β H) z
  have hD := (placeCLM (X := X) (B ∪ C)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_posDefPow ω_BC (1 - z)).scomp z ((hasDerivAt_const z 1).sub (hasDerivAt_id z)))
  exact ((traceCLM (Config X)).hasFDerivAt.comp_hasDerivAt z
    (((hA.mul hB).mul hC).mul hD)).differentiableAt

/-- The strip function `medStripFun` is uniformly bounded on the closed strip `0 ≤ Re z ≤ 1/2`. -/
theorem medStripFun_bounded_on_strip {A B C : Finset V} (hAB : Disjoint A B)
    (β : ℝ) (H : Matrix (Config X) (Config X) ℂ)
    (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ) :
    ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 / 2 →
      ‖medStripFun (C := C) hAB β H ω_AB ω_BC z‖ ≤ K := by
  let ω_B := Matrix.partialTraceLeft
    (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm (regionUnionEquiv (β := X) hAB).symm)
  obtain ⟨CB, hCB⟩ := norm_posDefPow_le_on_strip ω_B (-1) (-1 / 2)
  obtain ⟨CAB, hCAB⟩ := norm_posDefPow_le_on_strip ω_AB (1 / 2) 1
  obtain ⟨CBC, hCBC⟩ := norm_posDefPow_le_on_strip ω_BC (1 / 2) 1
  obtain ⟨Cσ, hCσ⟩ := norm_posDefPow_le_on_strip (gibbsState β H) 0 (1 / 2)
  refine ⟨(Fintype.card (Config X) : ℝ) *
    (max CB 0 * max CAB 0 * max Cσ 0 * max CBC 0), fun z hz0 hz1 ↦ ?_⟩
  unfold medStripFun medStripLinear; dsimp only
  have hb1 : ‖place B (posDefPow ω_B (z - 1))‖ ≤ max CB 0 :=
    (norm_place_le _).trans
      ((hCB (z - 1) (by simp; linarith) (by simp; linarith)).trans (le_max_left _ _))
  have hb2 : ‖place (A ∪ B) (posDefPow ω_AB (1 - z))‖ ≤ max CAB 0 :=
    (norm_place_le _).trans
      ((hCAB (1 - z) (by simp; linarith) (by simp; linarith)).trans (le_max_left _ _))
  have hb3 : ‖posDefPow (gibbsState β H) z‖ ≤ max Cσ 0 :=
    (hCσ z hz0 hz1).trans (le_max_left _ _)
  have hb4 : ‖place (B ∪ C) (posDefPow ω_BC (1 - z))‖ ≤ max CBC 0 :=
    (norm_place_le _).trans
      ((hCBC (1 - z) (by simp; linarith) (by simp; linarith)).trans (le_max_left _ _))
  refine (Matrix.norm_trace_le_card_mul_norm _).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc ‖place B (posDefPow ω_B (z - 1)) * place (A ∪ B) (posDefPow ω_AB (1 - z)) *
          posDefPow (gibbsState β H) z * place (B ∪ C) (posDefPow ω_BC (1 - z))‖
      ≤ ‖place B (posDefPow ω_B (z - 1))‖ * ‖place (A ∪ B) (posDefPow ω_AB (1 - z))‖ *
          ‖posDefPow (gibbsState β H) z‖ * ‖place (B ∪ C) (posDefPow ω_BC (1 - z))‖ :=
        (norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
          (norm_nonneg _)
    _ ≤ max CB 0 * max CAB 0 * max Cσ 0 * max CBC 0 := by
        have := le_max_right CAB 0
        have := le_max_right Cσ 0; have := le_max_right CBC 0; gcongr

/-- At `z = 0`, `medStripFun` evaluates to `1` for any consistent full-rank pair. -/
theorem medStripFun_zero [∀ v, Nonempty (X v)] {A B C : Finset V} (hpart : IsTripartition A B C)
    (β : ℝ) (H : Matrix (Config X) (Config X) ℂ)
    {ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (hcons : IsConsistentMarginals hpart.disjoint_AB hpart.disjoint_BC ω_AB ω_BC)
    (hω_AB : ω_AB.PosDef) (hω_BC : ω_BC.PosDef) :
    medStripFun (C := C) hpart.disjoint_AB β H ω_AB ω_BC 0 = 1 := by
  unfold medStripFun medStripLinear; dsimp only
  set ω_B := Matrix.partialTraceLeft (ω_AB.submatrix
    (regionUnionEquiv (β := X) hpart.disjoint_AB).symm
    (regionUnionEquiv (β := X) hpart.disjoint_AB).symm)
  have hcons_eq : ω_B = Matrix.partialTraceRight (ω_BC.submatrix
    (regionUnionEquiv (β := X) hpart.disjoint_BC).symm
    (regionUnionEquiv (β := X) hpart.disjoint_BC).symm) := hcons.2.2
  have hω_B : ω_B.PosDef :=
    (hω_AB.submatrix (regionUnionEquiv (β := X) hpart.disjoint_AB).symm.injective).partialTraceLeft
  rw [zero_sub, sub_zero, posDefPow_zero, posDefPow_one hω_AB, posDefPow_one hω_BC, Matrix.mul_one,
    place_B_eq_place_AB hpart.disjoint_AB, ← place_mul, trace_place_AB_mul_place_BC hpart,
    ← Matrix.submatrix_mul_equiv _ _ _ (regionUnionEquiv (β := X) hpart.disjoint_AB).symm,
    submatrix_liftRight, Matrix.partialTraceLeft_one_kronecker_mul, ← hcons_eq,
    posDefPow_neg_one_mul hω_B, Matrix.one_mul, Matrix.trace_partialTraceLeft,
    Matrix.trace_submatrix_equiv, hcons.1.2]

private theorem medStripFun_deriv_terms [∀ v, Nonempty (X v)] {A B C : Finset V}
    (hpart : IsTripartition A B C) (β : ℝ)
    {H_L H_R : Matrix (Config X) (Config X) ℂ}
    (hHL : H_L ∈ supportedOperators X (A ∪ B)) (hHR : H_R ∈ supportedOperators X (B ∪ C))
    (hHL_herm : H_L.IsHermitian) (hHR_herm : H_R.IsHermitian)
    {ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (hcons : IsConsistentMarginals hpart.disjoint_AB hpart.disjoint_BC ω_AB ω_BC)
    (hω_AB : ω_AB.PosDef) (hω_BC : ω_BC.PosDef) :
    let ω_B := Matrix.partialTraceLeft (ω_AB.submatrix
      (regionUnionEquiv (β := X) hpart.disjoint_AB).symm
      (regionUnionEquiv (β := X) hpart.disjoint_AB).symm)
    (place B (CFC.log ω_B * posDefPow ω_B (-1)) * place (A ∪ B) ω_AB *
      place (B ∪ C) ω_BC).trace +
    (place B (posDefPow ω_B (-1)) * place (A ∪ B) (-(CFC.log ω_AB * ω_AB)) *
      place (B ∪ C) ω_BC).trace +
    (place B (posDefPow ω_B (-1)) * place (A ∪ B) ω_AB *
      CFC.log (gibbsState β (H_L + H_R)) * place (B ∪ C) ω_BC).trace +
    (place B (posDefPow ω_B (-1)) * place (A ∪ B) ω_AB *
      place (B ∪ C) (-(CFC.log ω_BC * ω_BC))).trace =
      ((optimalFreeEnergy β (H_L + H_R) -
        medFreeEnergy β H_L H_R hpart.disjoint_AB ω_AB ω_BC
          hω_AB.isHermitian hω_BC.isHermitian : ℝ) : ℂ) := by
  dsimp only
  set ω_B := Matrix.partialTraceLeft (ω_AB.submatrix
    (regionUnionEquiv (β := X) hpart.disjoint_AB).symm
    (regionUnionEquiv (β := X) hpart.disjoint_AB).symm)
  have hcons_eq : ω_B = Matrix.partialTraceRight (ω_BC.submatrix
    (regionUnionEquiv (β := X) hpart.disjoint_BC).symm
    (regionUnionEquiv (β := X) hpart.disjoint_BC).symm) := hcons.2.2
  have hω_B : ω_B.PosDef :=
    (hω_AB.submatrix (regionUnionEquiv (β := X) hpart.disjoint_AB).symm.injective).partialTraceLeft
  have hH_herm : (H_L + H_R).IsHermitian := hHL_herm.add hHR_herm
  have hT1 : (place B (CFC.log ω_B * posDefPow ω_B (-1)) * place (A ∪ B) ω_AB *
      place (B ∪ C) ω_BC).trace = -(vonNeumannEntropy ω_B hω_B.isHermitian : ℂ) := by
    rw [place_B_eq_place_AB hpart.disjoint_AB, ← place_mul, trace_place_AB_mul_place_BC hpart,
      ← Matrix.submatrix_mul_equiv _ _ _ (regionUnionEquiv (β := X) hpart.disjoint_AB).symm,
      submatrix_liftRight, Matrix.partialTraceLeft_one_kronecker_mul, ← hcons_eq,
      Matrix.mul_assoc (CFC.log ω_B), posDefPow_neg_one_mul hω_B, Matrix.mul_one,
      Matrix.trace_mul_comm, trace_mul_cfc_log_eq_neg_vonNeumannEntropy hω_B.isHermitian]
  have hT2 : (place B (posDefPow ω_B (-1)) * place (A ∪ B) (-(CFC.log ω_AB * ω_AB)) *
      place (B ∪ C) ω_BC).trace = (vonNeumannEntropy ω_AB hω_AB.isHermitian : ℂ) := by
    rw [place_B_eq_place_AB hpart.disjoint_AB, ← place_mul, trace_place_AB_mul_place_BC hpart,
      ← Matrix.submatrix_mul_equiv _ _ _ (regionUnionEquiv (β := X) hpart.disjoint_AB).symm,
      submatrix_liftRight, ← hcons_eq, Matrix.trace_partialTraceLeft_mul,
      Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      mul_posDefPow_neg_one hω_B, Matrix.one_kronecker_one, Matrix.one_mul,
      Matrix.trace_submatrix_equiv, Matrix.trace_neg, Matrix.trace_mul_comm,
      trace_mul_cfc_log_eq_neg_vonNeumannEntropy hω_AB.isHermitian, neg_neg]
  have hT4 : (place B (posDefPow ω_B (-1)) * place (A ∪ B) ω_AB *
      place (B ∪ C) (-(CFC.log ω_BC * ω_BC))).trace =
      (vonNeumannEntropy ω_BC hω_BC.isHermitian : ℂ) := by
    rw [place_B_eq_place_AB hpart.disjoint_AB, ← place_mul, trace_place_AB_mul_place_BC hpart,
      ← Matrix.submatrix_mul_equiv _ _ _ (regionUnionEquiv (β := X) hpart.disjoint_AB).symm,
      submatrix_liftRight, Matrix.partialTraceLeft_one_kronecker_mul, posDefPow_neg_one_mul hω_B,
      Matrix.one_mul, Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv,
      Matrix.trace_neg, Matrix.trace_mul_comm,
      trace_mul_cfc_log_eq_neg_vonNeumannEntropy hω_BC.isHermitian, neg_neg]
  obtain ⟨K_L, hKL_eq⟩ := exists_eq_place_of_mem_supportedOperators hHL
  obtain ⟨K_R, hKR_eq⟩ := exists_eq_place_of_mem_supportedOperators hHR
  have hKL_herm : K_L.IsHermitian :=
    place_injective (X := X) (A ∪ B) (by rw [place_conjTranspose, ← hKL_eq, hHL_herm.eq])
  have hKR_herm : K_R.IsHermitian :=
    place_injective (X := X) (B ∪ C) (by rw [place_conjTranspose, ← hKR_eq, hHR_herm.eq])
  have hT3L : (place B (posDefPow ω_B (-1)) * place (A ∪ B) ω_AB * H_L *
      place (B ∪ C) ω_BC).trace =
      (((Fintype.card (ComplConfig X (A ∪ B)) : ℂ)⁻¹ *
        (place (A ∪ B) ω_AB * H_L).trace).re : ℂ) := by
    rw [hKL_eq, place_B_eq_place_AB hpart.disjoint_AB, ← place_mul, ← place_mul,
      trace_place_AB_mul_place_BC hpart,
      ← Matrix.submatrix_mul_equiv _ _ _ (regionUnionEquiv (β := X) hpart.disjoint_AB).symm,
      ← Matrix.submatrix_mul_equiv _ _ _ (regionUnionEquiv (β := X) hpart.disjoint_AB).symm,
      submatrix_liftRight, ← hcons_eq, Matrix.trace_partialTraceLeft_mul,
      Matrix.trace_mul_comm _ ((1 : Matrix (RegionConfig X A) (RegionConfig X A) ℂ) ⊗ₖ ω_B),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      mul_posDefPow_neg_one hω_B, Matrix.one_kronecker_one, Matrix.one_mul,
      Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv, trace_place_mul_place,
      ← hω_AB.isHermitian.trace_mul_eq_ofReal_re hKL_herm]
  have hT3R : (place B (posDefPow ω_B (-1)) * place (A ∪ B) ω_AB * H_R *
      place (B ∪ C) ω_BC).trace =
      (((Fintype.card (ComplConfig X (B ∪ C)) : ℂ)⁻¹ *
        (place (B ∪ C) ω_BC * H_R).trace).re : ℂ) := by
    rw [hKR_eq, Matrix.mul_assoc _ (place (B ∪ C) K_R), ← place_mul,
      place_B_eq_place_AB hpart.disjoint_AB, ← place_mul, trace_place_AB_mul_place_BC hpart,
      ← Matrix.submatrix_mul_equiv _ _ _ (regionUnionEquiv (β := X) hpart.disjoint_AB).symm,
      submatrix_liftRight, Matrix.partialTraceLeft_one_kronecker_mul, posDefPow_neg_one_mul hω_B,
      Matrix.one_mul, Matrix.trace_partialTraceRight, Matrix.trace_submatrix_equiv,
      Matrix.trace_mul_comm, trace_place_mul_place,
      ← hω_BC.isHermitian.trace_mul_eq_ofReal_re hKR_herm]
  have hT3_one : (place B (posDefPow ω_B (-1)) * place (A ∪ B) ω_AB *
      place (B ∪ C) ω_BC).trace = 1 := by
    simpa [medStripFun, medStripLinear, posDefPow_zero, posDefPow_one hω_AB, posDefPow_one hω_BC]
      using medStripFun_zero hpart β (H_L + H_R) hcons hω_AB hω_BC
  set P_L := place B (posDefPow ω_B (-1)) * place (A ∪ B) ω_AB
  set P_R := place (B ∪ C) ω_BC
  have hT3 : (P_L * CFC.log (gibbsState β (H_L + H_R)) * P_R).trace =
      (optimalFreeEnergy β (H_L + H_R) : ℂ) -
        (β : ℂ) * ((((Fintype.card (ComplConfig X (A ∪ B)) : ℂ)⁻¹ *
            (place (A ∪ B) ω_AB * H_L).trace).re : ℂ) +
          (((Fintype.card (ComplConfig X (B ∪ C)) : ℂ)⁻¹ *
            (place (B ∪ C) ω_BC * H_R).trace).re : ℂ)) := by
    set Z := (NormedSpace.exp (-(β : ℝ) • (H_L + H_R))).trace.re
    have hlog : CFC.log (gibbsState β (H_L + H_R)) =
        (-(Real.log Z) : ℂ) • (1 : Matrix (Config X) (Config X) ℂ) +
          (-(β : ℂ)) • H_L + (-(β : ℂ)) • H_R := by
      rw [cfc_log_gibbsState β hH_herm, add_assoc]; congr 1
      rw [smul_add, show (-(β : ℝ)) • H_L = (-(β : ℂ)) • H_L by rw [← Complex.coe_smul]; simp,
        show (-(β : ℝ)) • H_R = (-(β : ℂ)) • H_R by rw [← Complex.coe_smul]; simp]
    rw [hlog, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.trace_add, Matrix.trace_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_one, hT3_one, hT3L, hT3R,
      optimalFreeEnergy_eq_neg_log_trace_exp β hH_herm]
    simp only [smul_eq_mul, mul_one, Complex.ofReal_neg]; ring
  rw [hT1, hT2, hT3, hT4]
  unfold medFreeEnergy regionExpect restrictRight; push_cast; ring

/-- Exact derivative of `medStripFun` at `z = 0`:
`f'(0) = F⋆ - F_{A:C|B}(ω_AB, ω_BC)` (Kim, Section 3, Eq. 191). -/
theorem hasDerivAt_medStripFun_zero [∀ v, Nonempty (X v)] {A B C : Finset V}
    (hpart : IsTripartition A B C) (β : ℝ)
    {H_L H_R : Matrix (Config X) (Config X) ℂ}
    (hHL : H_L ∈ supportedOperators X (A ∪ B)) (hHR : H_R ∈ supportedOperators X (B ∪ C))
    (hHL_herm : H_L.IsHermitian) (hHR_herm : H_R.IsHermitian)
    {ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (hcons : IsConsistentMarginals hpart.disjoint_AB hpart.disjoint_BC ω_AB ω_BC)
    (hω_AB : ω_AB.PosDef) (hω_BC : ω_BC.PosDef) :
    HasDerivAt (medStripFun (C := C) hpart.disjoint_AB β (H_L + H_R) ω_AB ω_BC)
      ((optimalFreeEnergy β (H_L + H_R) -
        medFreeEnergy β H_L H_R hpart.disjoint_AB ω_AB ω_BC
          hω_AB.isHermitian hω_BC.isHermitian : ℝ) : ℂ)
      0 := by
  set ω_B := Matrix.partialTraceLeft (ω_AB.submatrix
    (regionUnionEquiv (β := X) hpart.disjoint_AB).symm
    (regionUnionEquiv (β := X) hpart.disjoint_AB).symm)
  have hω_B : ω_B.PosDef :=
    (hω_AB.submatrix (regionUnionEquiv (β := X) hpart.disjoint_AB).symm.injective).partialTraceLeft
  have hraw := hasDerivAt_trace_posDefPow_strip (place B ω_B) (place (A ∪ B) ω_AB)
    (gibbsState β (H_L + H_R)) (place (B ∪ C) ω_BC)
  have hfun : (fun w : ℂ ↦ (posDefPow (place B ω_B) (w - 1) *
        posDefPow (place (A ∪ B) ω_AB) (1 - w) * posDefPow (gibbsState β (H_L + H_R)) w *
        posDefPow (place (B ∪ C) ω_BC) (1 - w)).trace) =
      medStripFun (C := C) hpart.disjoint_AB β (H_L + H_R) ω_AB ω_BC := by
    funext w
    simp only [medStripFun, medStripLinear,
      ← place_posDefPow B hω_B.isHermitian, ← place_posDefPow (A ∪ B) hω_AB.isHermitian,
      ← place_posDefPow (B ∪ C) hω_BC.isHermitian]; rfl
  rw [hfun] at hraw
  refine hraw.congr_deriv ?_
  simp only [← place_posDefPow B hω_B.isHermitian, ← place_posDefPow (A ∪ B) hω_AB.isHermitian,
    ← place_posDefPow (B ∪ C) hω_BC.isHermitian,
    ← place_cfc_log B hω_B.isHermitian, ← place_cfc_log (A ∪ B) hω_AB.isHermitian,
    ← place_cfc_log (B ∪ C) hω_BC.isHermitian,
    posDefPow_one hω_AB, posDefPow_one hω_BC, ← place_mul, ← place_neg]
  exact medStripFun_deriv_terms hpart β hHL hHR hHL_herm hHR_herm hcons hω_AB hω_BC

/-- **Right-edge bound (`Re z = 1/2`)**: `‖f(1/2 + i t)‖ ≤ 1` (Kim, Section 3, Eq. 217–221). -/
theorem norm_medStripFun_half_add_im_le [∀ v, Nonempty (X v)] {A B C : Finset V}
    (hpart : IsTripartition A B C) (β : ℝ) {H : Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian)
    {ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (hcons : IsConsistentMarginals hpart.disjoint_AB hpart.disjoint_BC ω_AB ω_BC)
    (hω_AB : ω_AB.PosDef) (hω_BC : ω_BC.PosDef) (t : ℝ) :
    ‖medStripFun (C := C) hpart.disjoint_AB β H ω_AB ω_BC (1 / 2 + t * Complex.I)‖ ≤ 1 := by
  set z : ℂ := 1 / 2 + t * Complex.I
  have hzz : z + star z = 1 := by
    simp only [z, map_add, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      map_div₀, map_one, map_ofNat]
    ring
  have hzz' : (1 - star z) + (1 - z) = 1 := by linear_combination -hzz
  have hzz'' : (1 - z) + (1 - star z) = 1 := by linear_combination -hzz
  set ω_B := Matrix.partialTraceLeft (ω_AB.submatrix
    (regionUnionEquiv (β := X) hpart.disjoint_AB).symm
    (regionUnionEquiv (β := X) hpart.disjoint_AB).symm)
  have hcons_eq : ω_B = Matrix.partialTraceRight (ω_BC.submatrix
    (regionUnionEquiv (β := X) hpart.disjoint_BC).symm
    (regionUnionEquiv (β := X) hpart.disjoint_BC).symm) := hcons.2.2
  have hω_B : ω_B.PosDef :=
    (hω_AB.submatrix (regionUnionEquiv (β := X) hpart.disjoint_AB).symm.injective).partialTraceLeft
  set M := place (B ∪ C) (posDefPow ω_BC (1 - z)) * place B (posDefPow ω_B (z - 1)) *
    place (A ∪ B) (posDefPow ω_AB (1 - z))
  set N := posDefPow (gibbsState β H) z
  have htrace_eq : medStripFun (C := C) hpart.disjoint_AB β H ω_AB ω_BC z = (M * N).trace := by
    unfold medStripFun medStripLinear; dsimp only
    rw [Matrix.trace_mul_comm _ (place (B ∪ C) (posDefPow ω_BC (1 - z)))]
    simp only [M, N, Matrix.mul_assoc]; rfl
  have hN_frob : Matrix.frobeniusNormSq N = 1 := by
    rw [Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose, posDefPow_conjTranspose,
      ← posDefPow_add, hzz, posDefPow_one (gibbsState_posDef β hH), gibbsState_trace β hH,
      Complex.one_re]
  have hM_frob : Matrix.frobeniusNormSq M = 1 := by
    rw [Matrix.frobeniusNormSq_eq_re_trace_mul_conjTranspose, Matrix.trace_mul_comm]
    have hMH : Mᴴ = place (A ∪ B) (posDefPow ω_AB (1 - star z)) *
        place B (posDefPow ω_B (star z - 1)) * place (B ∪ C) (posDefPow ω_BC (1 - star z)) := by
      simp only [M, Matrix.conjTranspose_mul, ← place_conjTranspose, posDefPow_conjTranspose,
        star_sub, star_one, Matrix.mul_assoc]
    have hprod_tr : (Mᴴ * M).trace = 1 := by
      calc (Mᴴ * M).trace
          = (place (A ∪ B) (posDefPow ω_AB (1 - z)) *
              (place (A ∪ B) (posDefPow ω_AB (1 - star z)) *
              place B (posDefPow ω_B (star z - 1)) *
              place (B ∪ C) (posDefPow ω_BC (1 - star z)) *
              place (B ∪ C) (posDefPow ω_BC (1 - z)) *
              place B (posDefPow ω_B (z - 1)))).trace := by
            rw [hMH]; simp only [M, ← Matrix.mul_assoc]
            rw [Matrix.trace_mul_comm _ (place (A ∪ B) (posDefPow ω_AB (1 - z)))]
            simp only [Matrix.mul_assoc]
        _ = (place (A ∪ B) (ω_AB * liftRight hpart.disjoint_AB (posDefPow ω_B (star z - 1))) *
              place (B ∪ C) (ω_BC * liftLeft hpart.disjoint_BC (posDefPow ω_B (z - 1)))).trace := by
            congr 1
            rw [place_mul, place_mul, ← place_B_eq_place_AB hpart.disjoint_AB,
              ← place_B_eq_place_BC hpart.disjoint_BC]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (place (A ∪ B) (posDefPow ω_AB (1 - z))),
              ← place_mul, ← posDefPow_add, hzz'', posDefPow_one hω_AB]
            congr 2
            rw [← Matrix.mul_assoc (place (B ∪ C) (posDefPow ω_BC (1 - star z))),
              ← place_mul, ← posDefPow_add, hzz', posDefPow_one hω_BC]
        _ = ((ω_B * posDefPow ω_B (star z - 1)) * (ω_B * posDefPow ω_B (z - 1))).trace := by
            rw [trace_place_AB_mul_place_BC hpart,
              ← Matrix.submatrix_mul_equiv _ _ _ (regionUnionEquiv (β := X) hpart.disjoint_AB).symm,
              ← Matrix.submatrix_mul_equiv _ _ _ (regionUnionEquiv (β := X) hpart.disjoint_BC).symm,
              submatrix_liftRight, submatrix_liftLeft, Matrix.partialTraceLeft_mul_one_kronecker,
              Matrix.partialTraceRight_mul_kronecker_one, ← hcons_eq]
        _ = (posDefPow ω_B (star z + z)).trace := by
            nth_rw 1 [← posDefPow_one hω_B]
            nth_rw 3 [← posDefPow_one hω_B]
            rw [← posDefPow_add, ← posDefPow_add, ← posDefPow_add]; congr 2; ring
        _ = 1 := by
            rw [add_comm, hzz, posDefPow_one hω_B, Matrix.trace_partialTraceLeft,
              Matrix.trace_submatrix_equiv, hcons.1.2]
    rw [hprod_tr, Complex.one_re]
  rw [htrace_eq]
  calc ‖(M * N).trace‖
      ≤ Real.sqrt (Matrix.frobeniusNormSq M) * Real.sqrt (Matrix.frobeniusNormSq N) :=
        norm_trace_mul_le_sqrt_frobenius M N
    _ = 1 := by rw [hM_frob, hN_frob]; simp

/-- **Left-edge ordered-product bound (`Re z = 0`)**:
`‖ℓ_{i t}(L * R)‖ ≤ ‖L‖ * ‖R‖` for `L ∈ Alg_{AB}`, `R ∈ Alg_{BC}` (Kim, Section 3, Eq. 196–208). -/
theorem norm_medStripLinear_im_mul_le [∀ v, Nonempty (X v)] {A B C : Finset V}
    (hpart : IsTripartition A B C)
    {ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (hcons : IsConsistentMarginals hpart.disjoint_AB hpart.disjoint_BC ω_AB ω_BC)
    (hω_AB : ω_AB.PosDef) (hω_BC : ω_BC.PosDef) (t : ℝ)
    {L R : Matrix (Config X) (Config X) ℂ}
    (hL : L ∈ supportedOperators X (A ∪ B)) (hR : R ∈ supportedOperators X (B ∪ C)) :
    ‖medStripLinear (C := C) hpart.disjoint_AB ω_AB ω_BC (t * Complex.I) (L * R)‖ ≤ ‖L‖ * ‖R‖ := by
  obtain ⟨L_loc, rfl⟩ := exists_eq_place_of_mem_supportedOperators hL
  obtain ⟨R_loc, rfl⟩ := exists_eq_place_of_mem_supportedOperators hR
  rw [norm_place, norm_place]
  set z : ℂ := (t : ℂ) * Complex.I
  set eAB := (regionUnionEquiv (β := X) hpart.disjoint_AB).symm
  set eBC := (regionUnionEquiv (β := X) hpart.disjoint_BC).symm
  set ω_AB' := ω_AB.submatrix eAB eAB
  set ω_BC' := ω_BC.submatrix eBC eBC
  set L' := L_loc.submatrix eAB eAB
  set R' := R_loc.submatrix eBC eBC
  set ω_B := Matrix.partialTraceLeft ω_AB'
  have hω_AB' : ω_AB'.PosDef := hω_AB.submatrix eAB.injective
  have hω_BC' : ω_BC'.PosDef := hω_BC.submatrix eBC.injective
  have hω_AB'_tr : ω_AB'.trace = 1 := by rw [Matrix.trace_submatrix_equiv, hcons.1.2]
  have hω_BC'_tr : ω_BC'.trace = 1 := by rw [Matrix.trace_submatrix_equiv, hcons.2.1.2]
  set P := posDefPow ω_B (-1 / 2) * Matrix.partialTraceLeft (posDefPow ω_AB' (1 - z) * L')
  set Q := Matrix.partialTraceRight (R' * posDefPow ω_BC' (1 - z)) * posDefPow ω_B (-1 / 2)
  have htrace : medStripLinear (C := C) hpart.disjoint_AB ω_AB ω_BC z
      (place (A ∪ B) L_loc * place (B ∪ C) R_loc) = (posDefPow ω_B z * P * Q).trace := by
    unfold medStripLinear; dsimp only
    have hpowB : posDefPow ω_B (z - 1) =
        posDefPow ω_B (-1 / 2) * posDefPow ω_B z * posDefPow ω_B (-1 / 2) := by
      rw [← posDefPow_add, ← posDefPow_add]; congr 1; ring
    have hsubL : (posDefPow ω_AB (1 - z) * L_loc).submatrix eAB eAB =
        posDefPow ω_AB' (1 - z) * L' := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ eAB, posDefPow_submatrix_equiv eAB hω_AB.isHermitian]
    have hsubR : (R_loc * posDefPow ω_BC (1 - z)).submatrix eBC eBC =
        R' * posDefPow ω_BC' (1 - z) := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ eBC, posDefPow_submatrix_equiv eBC hω_BC.isHermitian]
    calc (place B (posDefPow ω_B (z - 1)) * place (A ∪ B) (posDefPow ω_AB (1 - z)) *
            (place (A ∪ B) L_loc * place (B ∪ C) R_loc) *
            place (B ∪ C) (posDefPow ω_BC (1 - z))).trace
        = (place (A ∪ B) (liftRight hpart.disjoint_AB (posDefPow ω_B (z - 1)) *
            (posDefPow ω_AB (1 - z) * L_loc)) *
            place (B ∪ C) (R_loc * posDefPow ω_BC (1 - z))).trace := by
          rw [place_B_eq_place_AB hpart.disjoint_AB]; simp only [place_mul, Matrix.mul_assoc]
      _ = (posDefPow ω_B (z - 1) * Matrix.partialTraceLeft (posDefPow ω_AB' (1 - z) * L') *
            Matrix.partialTraceRight (R' * posDefPow ω_BC' (1 - z))).trace := by
          rw [trace_place_AB_mul_place_BC hpart,
            ← Matrix.submatrix_mul_equiv _ _ _ (regionUnionEquiv (β := X) hpart.disjoint_AB).symm,
            submatrix_liftRight, Matrix.partialTraceLeft_one_kronecker_mul]
          exact congrArg Matrix.trace (congrArg₂ (· * ·)
            (congrArg₂ (· * ·) rfl (congrArg Matrix.partialTraceLeft hsubL))
            (congrArg Matrix.partialTraceRight hsubR))
      _ = (posDefPow ω_B z * P * Q).trace := by
          rw [hpowB]; simp only [P, Q, Matrix.mul_assoc]
          rw [Matrix.trace_mul_comm (posDefPow ω_B (-1 / 2))]; simp only [Matrix.mul_assoc]
  have hP_le : Matrix.frobeniusNormSq P ≤ ‖L_loc‖ ^ 2 := by
    rw [← norm_submatrix_equiv eAB L_loc]
    exact frobeniusNormSq_partialTraceLeft_posDefPow_le hω_AB' hω_AB'_tr L' t
  have hQ_le : Matrix.frobeniusNormSq Q ≤ ‖R_loc‖ ^ 2 := by
    rw [← norm_submatrix_equiv eBC R_loc]
    have hcons' : ω_B = Matrix.partialTraceRight ω_BC' := hcons.2.2
    simpa only [Q, hcons'] using
      frobeniusNormSq_partialTraceRight_posDefPow_le hω_BC' hω_BC'_tr R' t
  rw [htrace]
  have hUP : Matrix.frobeniusNormSq (posDefPow ω_B z * P) = Matrix.frobeniusNormSq P :=
    Matrix.frobeniusNormSq_unitary_mul (posDefPow ω_B z) P (posDefPow_im_mem_unitaryGroup ω_B t)
  calc ‖(posDefPow ω_B z * P * Q).trace‖
      ≤ Real.sqrt (Matrix.frobeniusNormSq (posDefPow ω_B z * P)) *
          Real.sqrt (Matrix.frobeniusNormSq Q) := norm_trace_mul_le_sqrt_frobenius _ _
    _ = Real.sqrt (Matrix.frobeniusNormSq P) * Real.sqrt (Matrix.frobeniusNormSq Q) := by rw [hUP]
    _ ≤ Real.sqrt (‖L_loc‖ ^ 2) * Real.sqrt (‖R_loc‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hP_le) (Real.sqrt_le_sqrt hQ_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ‖L_loc‖ * ‖R_loc‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem tripartition_cover {A B C : Finset V} (hpart : IsTripartition A B C) :
    (A ∪ B) ∪ (B ∪ C) = Finset.univ := by
  rw [← Finset.union_assoc, Finset.union_assoc A B B, Finset.union_self, hpart.union_eq_univ]

/-- **Left-edge bound (`Re z = 0`)**:
`‖f(i t)‖ ≤ ‖e^{-i β t H}‖_{A:C|B}` (Kim, Section 3, Eq. 191–208). -/
theorem norm_medStripFun_im_le [∀ v, Nonempty (X v)] {A B C : Finset V}
    (hpart : IsTripartition A B C) (β : ℝ) {H : Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian)
    {ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (hcons : IsConsistentMarginals hpart.disjoint_AB hpart.disjoint_BC ω_AB ω_BC)
    (hω_AB : ω_AB.PosDef) (hω_BC : ω_BC.PosDef) (t : ℝ) :
    ‖medStripFun (C := C) hpart.disjoint_AB β H ω_AB ω_BC (t * Complex.I)‖ ≤
      orderedNorm A B C (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)) := by
  let ℓ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] ℂ :=
    { toFun := medStripLinear (C := C) hpart.disjoint_AB ω_AB ω_BC (t * Complex.I)
      map_add' := fun Y₁ Y₂ ↦ by
        simp [medStripLinear, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c Y ↦ by
        simp [medStripLinear, Matrix.trace_smul] }
  have hℓ : ∀ L ∈ supportedOperators X (A ∪ B), ∀ R ∈ supportedOperators X (B ∪ C),
      ‖ℓ (L * R)‖ ≤ ‖L‖ * ‖R‖ :=
    fun L hL R hR ↦ norm_medStripLinear_im_mul_le hpart hcons hω_AB hω_BC t hL hR
  have hphase : ‖Complex.exp (-(t * Complex.I *
      (Real.log (NormedSpace.exp (-(β : ℝ) • H)).trace.re : ℂ)))‖ = 1 := by
    rw [show -((t : ℂ) * Complex.I *
        (Real.log (NormedSpace.exp (-(β : ℝ) • H)).trace.re : ℂ)) =
        ((-(t * Real.log (NormedSpace.exp (-(β : ℝ) • H)).trace.re) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  change ‖ℓ (posDefPow (gibbsState β H) (t * Complex.I))‖ ≤ _
  rw [posDefPow_gibbsState_im β hH t, map_smul, norm_smul, hphase, one_mul]
  exact norm_apply_le_orderedProductNorm (tripartition_cover hpart) ℓ hℓ _

end StripFunctional

/-! ### Properties of the real-time ordered-norm integrand `g(t)` -/

section IntegrandProperties

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

theorem one_le_orderedNorm_exp [∀ v, Nonempty (X v)] {A B C : Finset V}
    (hpart : IsTripartition A B C) (β : ℝ) {H : Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    1 ≤ orderedNorm A B C (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)) := by
  have hnorm : ‖NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)‖ = 1 :=
    CStarRing.norm_of_mem_unitary (exp_neg_I_smul_mem_unitaryGroup hH (β * t))
  rw [← hnorm]
  exact norm_le_orderedProductNorm (tripartition_cover hpart) _

theorem log_orderedNorm_exp_nonneg [∀ v, Nonempty (X v)] {A B C : Finset V}
    (hpart : IsTripartition A B C) (β : ℝ) {H : Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    0 ≤ Real.log (orderedNorm A B C (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H))) :=
  Real.log_nonneg (one_le_orderedNorm_exp hpart β hH t)

theorem continuous_log_orderedNorm_exp [∀ v, Nonempty (X v)] {A B C : Finset V}
    (hpart : IsTripartition A B C) (β : ℝ) {H : Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian) :
    Continuous (fun t : ℝ ↦
      Real.log (orderedNorm A B C (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)))) := by
  have hexp : Continuous (fun t : ℝ ↦ NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)) := by
    have hpath : (fun t : ℝ ↦ NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)) =
        fun t : ℝ ↦ Matrix.hermitianUnitaryPath H (-(β * t)) := funext fun t ↦ by
      simp only [Matrix.hermitianUnitaryPath, ← Complex.coe_smul, smul_smul]
      congr 2; push_cast; ring
    rw [hpath]
    exact (Matrix.continuous_hermitianUnitaryPath H).comp (continuous_const.mul continuous_id).neg
  have hord : Continuous (fun t : ℝ ↦
      orderedNorm A B C (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H))) :=
    (continuous_orderedProductNorm (tripartition_cover hpart)).comp hexp
  exact hord.log fun t ↦ (lt_of_lt_of_le zero_lt_one (one_le_orderedNorm_exp hpart β hH t)).ne'

theorem log_orderedNorm_exp_bddAbove [∀ v, Nonempty (X v)] {A B C : Finset V}
    (hpart : IsTripartition A B C) (β : ℝ) {H : Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian) :
    ∃ G : ℝ, ∀ t : ℝ,
      Real.log (orderedNorm A B C
        (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H))) ≤ G := by
  refine ⟨Real.log ((Fintype.card (Config X) : ℝ) ^ 2), fun t ↦ ?_⟩
  have hU := exp_neg_I_smul_mem_unitaryGroup hH (β * t)
  have hle : orderedNorm A B C (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)) ≤
      (Fintype.card (Config X) : ℝ) ^ 2 := by
    calc orderedNorm A B C (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H))
        ≤ (Fintype.card (Config X) : ℝ) ^ 2 *
            ‖NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • H)‖ :=
          orderedProductNorm_le_card_sq_mul_norm (tripartition_cover hpart) _
      _ = (Fintype.card (Config X) : ℝ) ^ 2 := by
          rw [CStarRing.norm_of_mem_unitary hU, mul_one]
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_orderedNorm_exp hpart β hH t)) hle

/-- Quadratic vanishing of `g(t) = log ‖e^{-i β t (H_L + H_R)}‖_{A:C|B}` near `t = 0`
(Kim, Section 3, line 229). -/
theorem log_orderedNorm_exp_quadratic_near_zero [∀ v, Nonempty (X v)] {A B C : Finset V}
    (hpart : IsTripartition A B C) (β : ℝ)
    {H_L H_R : Matrix (Config X) (Config X) ℂ}
    (hHL : H_L ∈ supportedOperators X (A ∪ B)) (hHR : H_R ∈ supportedOperators X (B ∪ C))
    (hHL_herm : H_L.IsHermitian) (hHR_herm : H_R.IsHermitian) :
    ∃ K > 0, ∀ t : ℝ, |t| ≤ 1 →
      Real.log (orderedNorm A B C
        (NormedSpace.exp (-(Complex.I * ((β * t : ℝ) : ℂ)) • (H_L + H_R)))) ≤ K * t ^ 2 := by
  let _ : NormedAlgebra ℚ (Matrix (Config X) (Config X) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  set K₀ : ℝ := (Fintype.card (Config X) : ℝ) ^ 2 * (1 / 2 * β ^ 2 * ‖H_L * H_R - H_R * H_L‖)
  refine ⟨K₀ + 1, by positivity, fun t _ ↦ ?_⟩
  set c : ℂ := -(Complex.I * ((β * t : ℝ) : ℂ))
  set x := c • H_L
  set y := c • H_R
  have hxy : x + y = c • (H_L + H_R) := (smul_add c H_L H_R).symm
  have hbound (K : Matrix (Config X) (Config X) ℂ) (hK : K.IsHermitian) (s : ℝ) :
      ‖NormedSpace.exp (s • (c • K))‖ ≤ 1 := by
    have heq : s • (c • K) = -(Complex.I * ((s * (β * t) : ℝ) : ℂ)) • K := by
      rw [← Complex.coe_smul, smul_smul]; congr 1; simp only [c]; push_cast; ring
    rw [heq]
    exact CStarRing.norm_le_one_of_mem_unitary (exp_neg_I_smul_mem_unitaryGroup hK (s * (β * t)))
  have htrot : ‖NormedSpace.exp x * NormedSpace.exp y - NormedSpace.exp (x + y)‖ ≤
      1 / 2 * β ^ 2 * ‖H_L * H_R - H_R * H_L‖ * t ^ 2 := by
    have h1 := ProductFormula.norm_exp_mul_exp_sub_exp_add_le (x := x) (y := y) (M := 1)
      (fun s _ ↦ hbound H_L hHL_herm s)
      (fun s _ ↦ hbound H_R hHR_herm s)
      (fun s _ ↦ by rw [hxy]; exact hbound (H_L + H_R) (hHL_herm.add hHR_herm) s)
    have hcomm : x * y - y * x = (c ^ 2) • (H_L * H_R - H_R * H_L) := by
      simp only [x, y, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, ← smul_sub]
    have hc_norm : ‖c ^ 2‖ = β ^ 2 * t ^ 2 := by
      rw [norm_pow, show ‖c‖ = |β * t| by
        simp [c, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs], sq_abs, mul_pow]
    rw [one_pow, hcomm, norm_smul, hc_norm] at h1; linarith
  have hV_ord : orderedNorm A B C (NormedSpace.exp x * NormedSpace.exp y) ≤ 1 := by
    have hx_supp := exp_mem_supportedOperators (SMulMemClass.smul_mem c hHL)
    have hy_supp := exp_mem_supportedOperators (SMulMemClass.smul_mem c hHR)
    have hnx : ‖NormedSpace.exp x‖ ≤ 1 := by simpa using hbound H_L hHL_herm 1
    have hny : ‖NormedSpace.exp y‖ ≤ 1 := by simpa using hbound H_R hHR_herm 1
    exact (orderedProductNorm_mul_le_of_mem hx_supp hy_supp).trans
      ((mul_le_mul hnx hny (norm_nonneg _) zero_le_one).trans_eq (mul_one _))
  have hU_ord : orderedNorm A B C (NormedSpace.exp (x + y)) ≤ 1 + K₀ * t ^ 2 := by
    have hsplit : NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y +
        (NormedSpace.exp (x + y) - NormedSpace.exp x * NormedSpace.exp y) := by abel
    calc orderedNorm A B C (NormedSpace.exp (x + y))
        ≤ orderedNorm A B C (NormedSpace.exp x * NormedSpace.exp y) +
            orderedNorm A B C
              (NormedSpace.exp (x + y) - NormedSpace.exp x * NormedSpace.exp y) := by
          conv_lhs => rw [hsplit]
          exact orderedProductNorm_add_le (tripartition_cover hpart) _ _
      _ ≤ 1 + (Fintype.card (Config X) : ℝ) ^ 2 *
            ‖NormedSpace.exp x * NormedSpace.exp y - NormedSpace.exp (x + y)‖ := by
          rw [← norm_sub_rev]
          exact add_le_add hV_ord
            (orderedProductNorm_le_card_sq_mul_norm (tripartition_cover hpart) _)
      _ ≤ 1 + K₀ * t ^ 2 := by
          have := mul_le_mul_of_nonneg_left htrot (sq_nonneg (Fintype.card (Config X) : ℝ))
          have hmul : (Fintype.card (Config X) : ℝ) ^ 2 *
              (1 / 2 * β ^ 2 * ‖H_L * H_R - H_R * H_L‖ * t ^ 2) = K₀ * t ^ 2 := by
            simp only [K₀]; ring
          linarith
  have hpos : 0 < orderedNorm A B C (NormedSpace.exp (c • (H_L + H_R))) :=
    lt_of_lt_of_le zero_lt_one (one_le_orderedNorm_exp hpart β (hHL_herm.add hHR_herm) t)
  rw [← hxy] at hpos ⊢
  calc Real.log (orderedNorm A B C (NormedSpace.exp (x + y)))
      ≤ Real.log (1 + K₀ * t ^ 2) := Real.log_le_log hpos hU_ord
    _ ≤ (1 + K₀ * t ^ 2) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = K₀ * t ^ 2 := by ring
    _ ≤ (K₀ + 1) * t ^ 2 := by linarith [sq_nonneg t]

end IntegrandProperties

/-! ### Singular-pair approximation by maximally mixed perturbation -/

section SingularRegularization

/-- Convex perturbation of a density matrix `ω` toward the maximally mixed state:
`ω_ε = (1 - ε) ω + (ε / d) 1`. -/
noncomputable def regularizedState {n : Type*} [Fintype n] [DecidableEq n]
    (ω : Matrix n n ℂ) (ε : ℝ) : Matrix n n ℂ :=
  (1 - ε) • ω + (ε / (Fintype.card n : ℝ)) • (1 : Matrix n n ℂ)

theorem regularizedState_zero {n : Type*} [Fintype n] [DecidableEq n] (ω : Matrix n n ℂ) :
    regularizedState ω 0 = ω := by
  simp [regularizedState]

theorem regularizedState_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {ω : Matrix n n ℂ} (hω : ω.PosSemidef) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (regularizedState ω ε).PosSemidef :=
  (hω.smul (sub_nonneg.mpr hε1)).add
    (Matrix.PosSemidef.one.smul (div_nonneg hε0 (Nat.cast_nonneg _)))

theorem regularizedState_posDef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ω : Matrix n n ℂ} (hω : ω.PosSemidef) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (regularizedState ω ε).PosDef := by
  have h1 : ((ε / (Fintype.card n : ℝ)) • (1 : Matrix n n ℂ)).PosDef :=
    Matrix.PosDef.one.smul (div_pos hε0 (Nat.cast_pos.mpr Fintype.card_pos))
  rw [regularizedState, add_comm]
  exact h1.add_posSemidef (hω.smul (sub_nonneg.mpr hε1.le))

theorem regularizedState_trace {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ω : Matrix n n ℂ} (hω1 : ω.trace = 1) (ε : ℝ) :
    (regularizedState ω ε).trace = 1 := by
  rw [regularizedState, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hω1,
    Matrix.trace_one, Complex.real_smul, Complex.real_smul, mul_one, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one]

theorem regularizedState_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {ω : Matrix n n ℂ} (hω : ω.IsHermitian) (ε : ℝ) :
    (regularizedState ω ε).IsHermitian :=
  (hω.smul (IsSelfAdjoint.all (1 - ε))).add
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (ε / (Fintype.card n : ℝ))))

private theorem eigenvalues_mem_Icc_of_posSemidef_trace_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (i : n) :
    hρ.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hρ.eigenvalues_nonneg i, ?_⟩
  have hsum : ∑ j : n, hρ.isHermitian.eigenvalues j = 1 := by
    have h := hρ.isHermitian.trace_cfc_eq_sum_re id
    rw [hρ.isHermitian.cfc_id, RCLike.re_eq_complex_re, hρ1, Complex.one_re] at h
    exact h.symm
  calc hρ.isHermitian.eigenvalues i ≤ ∑ j : n, hρ.isHermitian.eigenvalues j :=
        Finset.single_le_sum (fun j _ ↦ hρ.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = 1 := hsum

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

omit [Fintype V] in
private theorem partialTraceLeft_regularizedState [∀ v, Nonempty (X v)] {A B : Finset V}
    (hAB : Disjoint A B) (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
    (ε : ℝ) :
    Matrix.partialTraceLeft
        ((regularizedState ω_AB ε).submatrix (regionUnionEquiv (β := X) hAB).symm
          (regionUnionEquiv (β := X) hAB).symm) =
      regularizedState
        (Matrix.partialTraceLeft (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm
          (regionUnionEquiv (β := X) hAB).symm)) ε := by
  set e := (regionUnionEquiv (β := X) hAB).symm
  have hcard : (Fintype.card (RegionConfig X (A ∪ B)) : ℝ) =
      (Fintype.card (RegionConfig X A) : ℝ) * (Fintype.card (RegionConfig X B) : ℝ) := by
    exact_mod_cast (Fintype.card_congr (regionUnionEquiv (β := X) hAB)).trans
      (Fintype.card_prod _ _)
  have hsub : (regularizedState ω_AB ε).submatrix e e =
      (1 - ε) • (ω_AB.submatrix e e) +
      (ε / (Fintype.card (RegionConfig X (A ∪ B)) : ℝ)) •
        (1 : Matrix (RegionConfig X A × RegionConfig X B) _ ℂ) := by
    ext p q; simp [regularizedState, Matrix.one_apply]
  rw [hsub, Matrix.partialTraceLeft_add, Matrix.partialTraceLeft_real_smul,
    Matrix.partialTraceLeft_real_smul, Matrix.partialTraceLeft_one, regularizedState]
  congr 1
  rw [← Complex.coe_smul (ε / _), smul_smul, ← Complex.coe_smul (ε / _)]
  congr 1; rw [hcard, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]; congr 1
  have hA : (Fintype.card (RegionConfig X A) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

omit [Fintype V] in
private theorem partialTraceRight_regularizedState [∀ v, Nonempty (X v)] {B C : Finset V}
    (hBC : Disjoint B C) (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
    (ε : ℝ) :
    Matrix.partialTraceRight
        ((regularizedState ω_BC ε).submatrix (regionUnionEquiv (β := X) hBC).symm
          (regionUnionEquiv (β := X) hBC).symm) =
      regularizedState
        (Matrix.partialTraceRight (ω_BC.submatrix (regionUnionEquiv (β := X) hBC).symm
          (regionUnionEquiv (β := X) hBC).symm)) ε := by
  set e := (regionUnionEquiv (β := X) hBC).symm
  have hcard : (Fintype.card (RegionConfig X (B ∪ C)) : ℝ) =
      (Fintype.card (RegionConfig X B) : ℝ) * (Fintype.card (RegionConfig X C) : ℝ) := by
    exact_mod_cast (Fintype.card_congr (regionUnionEquiv (β := X) hBC)).trans
      (Fintype.card_prod _ _)
  have hsub : (regularizedState ω_BC ε).submatrix e e =
      (1 - ε) • (ω_BC.submatrix e e) +
      (ε / (Fintype.card (RegionConfig X (B ∪ C)) : ℝ)) •
        (1 : Matrix (RegionConfig X B × RegionConfig X C) _ ℂ) := by
    ext p q; simp [regularizedState, Matrix.one_apply]
  rw [hsub, Matrix.partialTraceRight_add, Matrix.partialTraceRight_real_smul,
    Matrix.partialTraceRight_real_smul, Matrix.partialTraceRight_one, regularizedState]
  congr 1
  rw [← Complex.coe_smul (ε / _), smul_smul, ← Complex.coe_smul (ε / _)]
  congr 1; rw [hcard, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]; congr 1
  have hC : (Fintype.card (RegionConfig X C) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Regularization preserves marginal consistency for all `ε ∈ [0, 1]`. -/
theorem isConsistentMarginals_regularized [∀ v, Nonempty (X v)] {A B C : Finset V}
    {hAB : Disjoint A B} {hBC : Disjoint B C}
    {ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (hcons : IsConsistentMarginals hAB hBC ω_AB ω_BC) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsConsistentMarginals hAB hBC (regularizedState ω_AB ε) (regularizedState ω_BC ε) :=
  ⟨⟨regularizedState_posSemidef hcons.1.1 hε0 hε1, regularizedState_trace hcons.1.2 ε⟩,
    ⟨regularizedState_posSemidef hcons.2.1.1 hε0 hε1, regularizedState_trace hcons.2.1.2 ε⟩, by
      unfold restrictRight restrictLeft
      rw [partialTraceLeft_regularizedState hAB, partialTraceRight_regularizedState hBC]
      exact congrArg (fun M ↦ regularizedState M ε) hcons.2.2⟩

/-- Continuity of `medFreeEnergy` under maximally-mixed regularization as `ε → 0⁺`. -/
theorem tendsto_medFreeEnergy_regularized [∀ v, Nonempty (X v)] {A B C : Finset V}
    (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    {hAB : Disjoint A B} {hBC : Disjoint B C}
    {ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ}
    {ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ}
    (hcons : IsConsistentMarginals hAB hBC ω_AB ω_BC) :
    Filter.Tendsto
      (fun ε : ℝ ↦ medFreeEnergy β H_L H_R hAB
        (regularizedState ω_AB ε) (regularizedState ω_BC ε)
        (regularizedState_isHermitian hcons.1.1.isHermitian ε)
        (regularizedState_isHermitian hcons.2.1.1.isHermitian ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (medFreeEnergy β H_L H_R hAB ω_AB ω_BC
        hcons.1.1.isHermitian hcons.2.1.1.isHermitian)) := by
  have hcont_reg : ∀ {n : Type _} [Fintype n] [DecidableEq n] (ω : Matrix n n ℂ),
      Continuous (regularizedState ω) := fun ω ↦
    ((continuous_const.sub continuous_id).smul continuous_const).add
      ((continuous_id.div_const _).smul continuous_const)
  have hcont_S : ∀ {n : Type _} [Fintype n] [DecidableEq n] [Nonempty n] {ω : Matrix n n ℂ}
      (hω : ω.PosSemidef) (_ : ω.trace = 1),
      ContinuousOn (fun ε : ℝ ↦ vonNeumannEntropy (regularizedState ω ε)
        (regularizedState_isHermitian hω.isHermitian ε)) (Set.Icc 0 1) := fun hω hω1 ↦
    Matrix.continuousOn_vonNeumannEntropy _ (hcont_reg _).continuousOn fun ε hε i ↦
      eigenvalues_mem_Icc_of_posSemidef_trace_one
        (regularizedState_posSemidef hω hε.1 hε.2) (regularizedState_trace hω1 ε) i
  have hcont_E : ∀ (R : Finset V) (ω : Matrix (RegionConfig X R) (RegionConfig X R) ℂ)
      (M : Matrix (Config X) (Config X) ℂ),
      Continuous (fun ε : ℝ ↦ ((Fintype.card (ComplConfig X R) : ℂ)⁻¹ *
        (place R (regularizedState ω ε) * M).trace).re) := fun R ω M ↦
    Complex.continuous_re.comp <| continuous_const.mul <| (traceCLM (Config X)).continuous.comp <|
      ((placeCLM (X := X) R).continuous.comp (hcont_reg ω)).mul continuous_const
  set ω_B := Matrix.partialTraceLeft
    (ω_AB.submatrix (regionUnionEquiv (β := X) hAB).symm (regionUnionEquiv (β := X) hAB).symm)
  have hS_B : ContinuousOn (fun ε : ℝ ↦ vonNeumannEntropy
      (Matrix.partialTraceLeft ((regularizedState ω_AB ε).submatrix
        (regionUnionEquiv (β := X) hAB).symm (regionUnionEquiv (β := X) hAB).symm))
      (Matrix.partialTraceLeft_isHermitian
        ((regularizedState_isHermitian hcons.1.1.isHermitian ε).submatrix _))) (Set.Icc 0 1) :=
    (hcont_S ((hcons.1.1.submatrix _).partialTraceLeft)
      (by rw [Matrix.trace_partialTraceLeft, Matrix.trace_submatrix_equiv, hcons.1.2])).congr
      fun ε _ ↦ vonNeumannEntropy_congr (partialTraceLeft_regularizedState hAB ω_AB ε) _ _
  have hcont : ContinuousOn
      (fun ε : ℝ ↦ medFreeEnergy β H_L H_R hAB
        (regularizedState ω_AB ε) (regularizedState ω_BC ε)
        (regularizedState_isHermitian hcons.1.1.isHermitian ε)
        (regularizedState_isHermitian hcons.2.1.1.isHermitian ε))
      (Set.Icc 0 1) := by
    unfold medFreeEnergy regionExpect restrictRight
    exact ((continuous_const.mul
      ((hcont_E (A ∪ B) ω_AB H_L).add (hcont_E (B ∪ C) ω_BC H_R))).continuousOn).sub
      (((hcont_S hcons.1.1 hcons.1.2).add (hcont_S hcons.2.1.1 hcons.2.1.2)).sub hS_B)
  have hval : medFreeEnergy β H_L H_R hAB (regularizedState ω_AB 0) (regularizedState ω_BC 0)
      (regularizedState_isHermitian hcons.1.1.isHermitian 0)
      (regularizedState_isHermitian hcons.2.1.1.isHermitian 0) =
      medFreeEnergy β H_L H_R hAB ω_AB ω_BC hcons.1.1.isHermitian hcons.2.1.1.isHermitian := by
    simp only [medFreeEnergy, regionExpect, restrictRight, regularizedState_zero]
  rw [← hval]
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1] 0 :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      Set.Ioo_subset_Icc_self)
  exact (hcont 0 ⟨le_rfl, zero_le_one⟩).mono_left hsub

/-- Any upper bound on `F⋆ - F_{A:C|B}(ω_AB, ω_BC)` over full-rank consistent pairs automatically
extends to the full MED gap `F⋆ - F⋆_{A:C|B}`. -/
theorem optimalFreeEnergy_sub_optimalMedFreeEnergy_le_of_posDef [∀ v, Nonempty (X v)]
    {A B C : Finset V} (β : ℝ) (H_L H_R : Matrix (Config X) (Config X) ℂ)
    (hAB : Disjoint A B) (hBC : Disjoint B C) (Bnd : ℝ)
    (hpd : ∀ (ω_AB : Matrix (RegionConfig X (A ∪ B)) (RegionConfig X (A ∪ B)) ℂ)
      (ω_BC : Matrix (RegionConfig X (B ∪ C)) (RegionConfig X (B ∪ C)) ℂ)
      (hcons : IsConsistentMarginals hAB hBC ω_AB ω_BC),
      ω_AB.PosDef → ω_BC.PosDef →
      optimalFreeEnergy β (H_L + H_R) -
        medFreeEnergy β H_L H_R hAB ω_AB ω_BC
          hcons.1.1.isHermitian hcons.2.1.1.isHermitian ≤ Bnd) :
    optimalFreeEnergy β (H_L + H_R) - optimalMedFreeEnergy β H_L H_R hAB hBC ≤ Bnd := by
  rw [optimalFreeEnergy_sub_optimalMedFreeEnergy_le_iff]
  intro ω_AB ω_BC hcons
  have htend : Filter.Tendsto
      (fun ε : ℝ ↦ optimalFreeEnergy β (H_L + H_R) - medFreeEnergy β H_L H_R hAB
        (regularizedState ω_AB ε) (regularizedState ω_BC ε)
        (regularizedState_isHermitian hcons.1.1.isHermitian ε)
        (regularizedState_isHermitian hcons.2.1.1.isHermitian ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (optimalFreeEnergy β (H_L + H_R) - medFreeEnergy β H_L H_R hAB ω_AB ω_BC
        hcons.1.1.isHermitian hcons.2.1.1.isHermitian)) :=
    tendsto_const_nhds.sub (tendsto_medFreeEnergy_regularized β H_L H_R hcons)
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
  exact hpd (regularizedState ω_AB ε) (regularizedState ω_BC ε)
    (isConsistentMarginals_regularized hcons hε.1.le hε.2.le)
    (regularizedState_posDef hcons.1.1 hε.1 hε.2)
    (regularizedState_posDef hcons.2.1.1 hε.1 hε.2)

end SingularRegularization

end ManyBody.GlobalMarkov
