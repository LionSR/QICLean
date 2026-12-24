/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.OperatorMonotoneJensen
public import QICLean.Circuit.Gate.ExactSubspaceAmplification
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Analysis.FunctionalCalculus.CfcConjugation

/-!
# Unitary dilation of a word of contractions with one register

Let `f a b` be matrix units commuting with contractions `C₁, …, C_k`. The Halmos dilation of `C_i`
in the slots `0` and `i` of the register is unitary, and the corner at the slot `0` of the product
of the dilations is `C₁ ⋯ C_k`: a component that leaves the slot `0` at step `i` stays in the slot
`i`. So `k` contractions need one register with `k + 1` slots.

If the corner of a unitary `W` at a projection `Π` is `Y / 2`, with `Y` close to a unitary `U`,
then `S = -W R W* R W`, `R = 1 - 2 Π`, is close to `U` on the range of `Π`: this is one round of
amplification, exact when `Y = U`.

## Main definitions

* `QuantumCircuit.IsMatrixUnits` — matrix units, for the indices in a set.
* `QuantumCircuit.dilate`, `QuantumCircuit.dilationWord`, `QuantumCircuit.amplify`.

## Main results

* `QuantumCircuit.dilate_mem_unitaryGroup`, `QuantumCircuit.corner_dilationWord`.
* `QuantumCircuit.norm_amplify_mul_sub_le`.

## References

* D. W. Berry, A. M. Childs, R. Cleve, R. Kothari, R. D. Somma, *Exponential improvement in
  precision for simulating sparse Hamiltonians*, STOC 2014 (the amplification of a segment). This
  is the simulation algorithm cited by arXiv:1508.00570v2.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QuantumCircuit

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- The matrices `f a b` multiply as matrix units for inner indices in `I`, and distinct inner
indices give `0`. -/
structure IsMatrixUnits (I : Set ι) (f : ι → ι → Matrix n n ℂ) : Prop where
  /-- Units with equal inner indices compose. -/
  mul_same : ∀ a b c, b ∈ I → f a b * f b c = f a c
  /-- Units with distinct inner indices multiply to zero. -/
  mul_ne : ∀ a b c d, b ≠ c → f a b * f c d = 0
  /-- The adjoint exchanges the indices. -/
  conjTranspose : ∀ a b, (f a b)ᴴ = f b a

namespace IsMatrixUnits

variable {I : Set ι} {f : ι → ι → Matrix n n ℂ} (hf : IsMatrixUnits I f)

include hf

omit [DecidableEq n] in
theorem isStarProjection {a : ι} (ha : a ∈ I) : IsStarProjection (f a a) :=
  ⟨hf.mul_same a a a ha, hf.conjTranspose a a⟩

theorem norm_le_one {a b : ι} (ha : a ∈ I) (hb : b ∈ I) : ‖f a b‖ ≤ 1 := by
  have h1 : ‖f a b‖ * ‖f a b‖ = ‖f b b‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, hf.conjTranspose, hf.mul_same b a b ha]
  have h2 := IsStarProjection.norm_le _ (hf.isStarProjection hb)
  nlinarith [norm_nonneg (f a b)]

end IsMatrixUnits

/-! ### Halmos dilations -/

/-- The Halmos dilation of the contraction `C` in the slots `a`, `b` of the register. -/
noncomputable def dilate (f : ι → ι → Matrix n n ℂ) (a b : ι) (C : Matrix n n ℂ) :
    Matrix n n ℂ :=
  1 - f a a - f b b + f a a * C + f a b * CFC.sqrt (1 - C * Cᴴ) + f b a * CFC.sqrt (1 - Cᴴ * C) -
    f b b * Cᴴ

/-- An operator given by a `2 × 2` block in the slots `a`, `b`, and the identity elsewhere. -/
private noncomputable def slotBlock (f : ι → ι → Matrix n n ℂ) (a b : ι)
    (x₁ x₂ x₃ x₄ : Matrix n n ℂ) : Matrix n n ℂ :=
  1 - f a a - f b b + f a a * x₁ + f a b * x₂ + f b a * x₃ + f b b * x₄

private theorem slotBlock_mul {f : ι → ι → Matrix n n ℂ} {I : Set ι}
    (hf : IsMatrixUnits I f) {a b : ι} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    {x₁ x₂ x₃ x₄ : Matrix n n ℂ} (y₁ y₂ y₃ y₄ : Matrix n n ℂ) (h₁ : ∀ i j, Commute (f i j) x₁)
    (h₂ : ∀ i j, Commute (f i j) x₂) (h₃ : ∀ i j, Commute (f i j) x₃)
    (h₄ : ∀ i j, Commute (f i j) x₄) :
    slotBlock f a b x₁ x₂ x₃ x₄ * slotBlock f a b y₁ y₂ y₃ y₄ =
      slotBlock f a b (x₁ * y₁ + x₂ * y₃) (x₁ * y₂ + x₂ * y₄) (x₃ * y₁ + x₄ * y₃)
        (x₃ * y₂ + x₄ * y₄) := by
  have key : ∀ {x : Matrix n n ℂ} (y : Matrix n n ℂ), (∀ i j, Commute (f i j) x) →
      ∀ i j k l, f i j * x * (f k l * y) = f i j * f k l * (x * y) := fun {x} y h i j k l ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc x, ← (h k l).eq, Matrix.mul_assoc (f k l),
      Matrix.mul_assoc]
  have key' : ∀ {x : Matrix n n ℂ}, (∀ i j, Commute (f i j) x) →
      ∀ i j k l, f i j * x * f k l = f i j * f k l * x := fun {x} h i j k l ↦ by
    rw [Matrix.mul_assoc, ← (h k l).eq, Matrix.mul_assoc]
  have eaa : ∀ i j, f i a * f a j = f i j := fun i j ↦ hf.mul_same i a j ha
  have ebb : ∀ i j, f i b * f b j = f i j := fun i j ↦ hf.mul_same i b j hb
  have eab : ∀ i j, f i a * f b j = 0 := fun i j ↦ hf.mul_ne i a b j hab
  have eba : ∀ i j, f i b * f a j = 0 := fun i j ↦ hf.mul_ne i b a j hab.symm
  simp only [slotBlock, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_one, key _ h₁, key _ h₂, key _ h₃, key _ h₄, key' h₁, key' h₂,
    key' h₃, key' h₄, ← Matrix.mul_assoc (f _ _) (f _ _), eaa, ebb, eab, eba, Matrix.zero_mul]
  abel

private theorem dilate_eq_slotBlock (f : ι → ι → Matrix n n ℂ) (a b : ι) (C : Matrix n n ℂ) :
    dilate f a b C = slotBlock f a b C (CFC.sqrt (1 - C * Cᴴ)) (CFC.sqrt (1 - Cᴴ * C)) (-Cᴴ) := by
  rw [dilate, slotBlock, Matrix.mul_neg, sub_eq_add_neg]

private theorem slotBlock_one (f : ι → ι → Matrix n n ℂ) (a b : ι) :
    slotBlock f a b 1 0 0 1 = 1 := by
  simp only [slotBlock, Matrix.mul_one, Matrix.mul_zero]; abel

/-- The dilation of a contraction commuting with the register is unitary. -/
theorem dilate_mem_unitaryGroup {f : ι → ι → Matrix n n ℂ} {I : Set ι}
    (hf : IsMatrixUnits I f) {a b : ι} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    {C : Matrix n n ℂ} (hC1 : ‖C‖ ≤ 1) (hC : ∀ i j, Commute (f i j) C) :
    dilate f a b C ∈ unitaryGroup n ℂ := by
  have hC' : ∀ i j, Commute (f i j) Cᴴ := fun i j ↦ by
    have := (hC j i).star_star
    rwa [star_eq_conjTranspose, star_eq_conjTranspose, hf.conjTranspose] at this
  have hle : Cᴴ * C ≤ 1 := by
    have h := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := C)
    rw [Algebra.algebraMap_eq_smul_one] at h
    refine h.trans (Matrix.le_iff.mpr ?_)
    have : (1 : Matrix n n ℂ) - ‖C‖ ^ 2 • 1 = (1 - ‖C‖ ^ 2) • (1 : Matrix n n ℂ) := by
      rw [sub_smul, one_smul]
    rw [this]
    exact PosSemidef.one.smul (by nlinarith [norm_nonneg C])
  have hle' : C * Cᴴ ≤ 1 := contraction_mul_conjTranspose_le_one C hle
  have h1 : (1 - Cᴴ * C).PosSemidef := Matrix.le_iff.mp hle
  have h2 : (1 - C * Cᴴ).PosSemidef := Matrix.le_iff.mp hle'
  have hS : (CFC.sqrt (1 - Cᴴ * C))ᴴ = CFC.sqrt (1 - Cᴴ * C) :=
    (CFC.sqrt_nonneg _).isSelfAdjoint
  have hS' : (CFC.sqrt (1 - C * Cᴴ))ᴴ = CFC.sqrt (1 - C * Cᴴ) :=
    (CFC.sqrt_nonneg _).isSelfAdjoint
  have hsq := CFC.sqrt_mul_sqrt_self _ h1.nonneg
  have hsq' := CFC.sqrt_mul_sqrt_self _ h2.nonneg
  have h3 : CFC.sqrt (1 - C * Cᴴ) * C = C * CFC.sqrt (1 - Cᴴ * C) := by
    have hint : (1 - C * Cᴴ) * C = C * (1 - Cᴴ * C) := by
      simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    have hcfc := ConditionalMovement.QuantumSSA.cfc_intertwine h2.isHermitian h1.isHermitian C
      hint Real.sqrt
    rw [CFC.sqrt_eq_real_sqrt _ h1.nonneg, CFC.sqrt_eq_real_sqrt _ h2.nonneg,
      cfcₙ_eq_cfc (hf0 := Real.sqrt_zero), cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
    exact hcfc
  have hcS : ∀ i j, Commute (f i j) (CFC.sqrt (1 - Cᴴ * C)) := fun i j ↦ by
    rw [CFC.sqrt_eq_cfc]
    exact (((Commute.one_right _).sub_right ((hC' i j).mul_right (hC i j))).symm.cfc_nnreal _).symm
  have hcS' : ∀ i j, Commute (f i j) (CFC.sqrt (1 - C * Cᴴ)) := fun i j ↦ by
    rw [CFC.sqrt_eq_cfc]
    exact (((Commute.one_right _).sub_right ((hC i j).mul_right (hC' i j))).symm.cfc_nnreal _).symm
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hadj : (dilate f a b C)ᴴ = slotBlock f a b Cᴴ (CFC.sqrt (1 - Cᴴ * C))
      (CFC.sqrt (1 - C * Cᴴ)) (-C) := by
    simp only [dilate, slotBlock, conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
      conjTranspose_one, hf.conjTranspose, hS, hS', conjTranspose_conjTranspose]
    rw [(hC' a a).eq, (hcS' b a).eq, (hcS a b).eq, Matrix.mul_neg, (hC b b).eq]
    abel
  rw [hadj, dilate_eq_slotBlock, slotBlock_mul hf ha hb hab _ _ _ _ hC hcS' hcS
    (fun i j ↦ (hC' i j).neg_right), hsq, hsq']
  have h4 : CFC.sqrt (1 - Cᴴ * C) * Cᴴ = Cᴴ * CFC.sqrt (1 - C * Cᴴ) := by
    have := congrArg Matrix.conjTranspose h3
    simpa only [conjTranspose_mul, hS, hS'] using this.symm
  rw [show C * Cᴴ + (1 - C * Cᴴ) = 1 by abel, Matrix.mul_neg, h3, add_neg_cancel, Matrix.neg_mul,
    h4, add_neg_cancel, neg_mul_neg, show 1 - Cᴴ * C + Cᴴ * C = 1 by abel, slotBlock_one]

/-- The dilation leaves the slots other than `a` and `b` alone. -/
theorem unit_mul_dilate {f : ι → ι → Matrix n n ℂ} {I : Set ι} (hf : IsMatrixUnits I f)
    {a b c : ι} (d : ι) (ha : c ≠ a) (hb : c ≠ b) (C : Matrix n n ℂ) :
    f d c * dilate f a b C = f d c := by
  simp only [dilate, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_one,
    hf.mul_ne d c a _ ha, hf.mul_ne d c b _ hb, Matrix.zero_mul, sub_zero, add_zero]

/-- The product of the dilations of the contractions `C` in the slots `i`, for `(i, C)` in `l`. -/
noncomputable def dilationWord (f : ι → ι → Matrix n n ℂ) (a : ι)
    (l : List (ι × Matrix n n ℂ)) : Matrix n n ℂ :=
  (l.map fun p ↦ dilate f a p.1 p.2).prod

theorem unit_mul_dilationWord {f : ι → ι → Matrix n n ℂ} {I : Set ι} (hf : IsMatrixUnits I f)
    {a c : ι} (d : ι) (ha : c ≠ a) (l : List (ι × Matrix n n ℂ)) (hl : ∀ p ∈ l, c ≠ p.1) :
    f d c * dilationWord f a l = f d c := by
  induction l with
  | nil => simp [dilationWord]
  | cons p l ih =>
    rw [dilationWord, List.map_cons, List.prod_cons, ← Matrix.mul_assoc,
      unit_mul_dilate hf d ha (hl p List.mem_cons_self)]
    exact ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)

/-- **The corner of the dilated word is the product of the contractions.** -/
theorem corner_dilationWord {f : ι → ι → Matrix n n ℂ} {I : Set ι} (hf : IsMatrixUnits I f)
    {a : ι} (ha : a ∈ I) (l : List (ι × Matrix n n ℂ)) (hl : ∀ p ∈ l, p.1 ≠ a)
    (hnd : (l.map Prod.fst).Nodup) (hC : ∀ p ∈ l, ∀ i j, Commute (f i j) p.2) :
    f a a * dilationWord f a l * f a a = f a a * (l.map Prod.snd).prod := by
  induction l with
  | nil => simp [dilationWord, hf.mul_same a a a ha]
  | cons p l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have hpa := hl p List.mem_cons_self
    have hrest := ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) hnd.2
      (fun q hq ↦ hC q (List.mem_cons_of_mem _ hq))
    have hcomm : Commute (f a p.1) (CFC.sqrt (1 - p.2 * p.2ᴴ)) := by
      have h1 := hC p List.mem_cons_self
      have h2 : Commute (f a p.1) p.2ᴴ := by
        have := (h1 p.1 a).star_star
        rwa [star_eq_conjTranspose, star_eq_conjTranspose, hf.conjTranspose] at this
      rw [CFC.sqrt_eq_cfc]
      exact (((Commute.one_right _).sub_right ((h1 a p.1).mul_right h2)).symm.cfc_nnreal _).symm
    have h1 : f a a * dilate f a p.1 p.2 =
        p.2 * f a a + CFC.sqrt (1 - p.2 * p.2ᴴ) * f a p.1 := by
      rw [← (hC p List.mem_cons_self a a).eq, ← hcomm.eq]
      simp only [dilate, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_one,
        hf.mul_same a a _ ha, hf.mul_ne a a p.1 _ hpa.symm, Matrix.zero_mul, sub_zero, add_zero,
        sub_self, zero_add]
    have h2 : f a p.1 * dilationWord f a l = f a p.1 := by
      refine unit_mul_dilationWord hf a hpa l fun q hq h ↦ hnd.1 ?_
      exact List.mem_map.mpr ⟨q, hq, h.symm⟩
    rw [dilationWord, List.map_cons, List.prod_cons, ← dilationWord, List.map_cons,
      List.prod_cons, ← Matrix.mul_assoc, h1, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_assoc _ (f a p.1), h2, Matrix.mul_assoc _ (f a p.1), hf.mul_ne a p.1 a a hpa,
      Matrix.mul_zero, add_zero, Matrix.mul_assoc p.2, Matrix.mul_assoc p.2, hrest,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hC p List.mem_cons_self a a).eq]

theorem dilationWord_mem_unitaryGroup {f : ι → ι → Matrix n n ℂ} {I : Set ι}
    (hf : IsMatrixUnits I f) {a : ι} (ha : a ∈ I) (l : List (ι × Matrix n n ℂ))
    (hl : ∀ p ∈ l, p.1 ∈ I ∧ p.1 ≠ a) (hC1 : ∀ p ∈ l, ‖p.2‖ ≤ 1)
    (hC : ∀ p ∈ l, ∀ i j, Commute (f i j) p.2) : dilationWord f a l ∈ unitaryGroup n ℂ := by
  refine Submonoid.list_prod_mem _ fun U hU ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hU
  exact dilate_mem_unitaryGroup hf ha (hl p hp).1 (hl p hp).2.symm (hC1 p hp) (hC p hp)

/-! ### One round of amplification -/

/-- One round of amplification of the unitary `W` for the projection `Π`. -/
def amplify (Q W : Matrix n n ℂ) : Matrix n n ℂ :=
  -(W * subspaceReflection Q * Wᴴ * subspaceReflection Q * W)

theorem amplify_mem_unitaryGroup {Q W : Matrix n n ℂ} (hQ : IsStarProjection Q)
    (hW : W ∈ unitaryGroup n ℂ) : amplify Q W ∈ unitaryGroup n ℂ := by
  have h1 := subspaceReflection_mem_unitaryGroup Q hQ
  have h2 := mul_mem (mul_mem (mul_mem (mul_mem hW h1) (Unitary.star_mem hW)) h1) hW
  rw [amplify, mem_unitaryGroup_iff, star_neg, neg_mul_neg]
  exact mem_unitaryGroup_iff.mp h2

/-- **Amplification.** If the corner of the unitary `W` at the projection `Q` is `Y / 2`, with `Y`
commuting with `Q`, then the amplified unitary agrees with `U` on the range of `Q` up to
`‖Y - U‖ + ‖1 - Y* Y‖`. -/
theorem norm_amplify_mul_sub_le {Q W Y : Matrix n n ℂ} (U : Matrix n n ℂ)
    (hQ : IsStarProjection Q) (hW : W ∈ unitaryGroup n ℂ) (hY : Commute Q Y)
    (h : Q * W * Q = (1 / 2 : ℂ) • (Q * Y)) :
    ‖amplify Q W * Q - U * Q‖ ≤ ‖Y - U‖ + ‖1 - Yᴴ * Y‖ := by
  have h1 : Q * Q = Q := hQ.isIdempotentElem
  have h2 : Qᴴ = Q := hQ.isSelfAdjoint
  have hW' : Wᴴ * W = 1 := mem_unitaryGroup_iff'.mp hW
  have hadj : Q * Wᴴ * Q = (1 / 2 : ℂ) • (Yᴴ * Q) := by
    have := congrArg Matrix.conjTranspose h
    simpa only [conjTranspose_mul, conjTranspose_smul, h2, Matrix.mul_assoc, Complex.star_def,
      map_div₀, map_one, map_ofNat] using this
  have hkey : (Q * Wᴴ * Q) * (Q * W * Q) = (1 / 4 : ℂ) • (Yᴴ * Y * Q) := by
    rw [h, hadj, smul_mul_smul_comm]
    congr 1
    · norm_num
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q Q, h1, hY.eq, ← Matrix.mul_assoc]
  have hexp : amplify Q W * Q = Y * Q + W * (1 - Yᴴ * Y) * Q := by
    have e1 : amplify Q W * Q = -(W * (Wᴴ * W) * Q) + 2 • (W * Q * (Wᴴ * W) * Q) +
        2 • (W * Wᴴ * (Q * W * Q)) - 4 • (W * ((Q * Wᴴ * Q) * (Q * W * Q))) := by
      have e2 : (Q * Wᴴ * Q) * (Q * W * Q) = Q * Wᴴ * Q * W * Q := by
        rw [show Q * Wᴴ * Q * (Q * W * Q) = Q * Wᴴ * (Q * Q) * W * Q by noncomm_ring, h1]
      rw [e2, amplify, subspaceReflection, show (2 : ℂ) • Q = 2 • Q by module]; noncomm_ring
    have hW'' : W * Wᴴ = 1 := mem_unitaryGroup_iff.mp hW
    rw [e1, hkey, h, hW', hW'', Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc W Q, h1,
      Matrix.one_mul, hY.eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc]
    module
  have hWn : ‖W‖ ≤ 1 := by
    cases isEmpty_or_nonempty n
    · rw [Subsingleton.elim W 0, norm_zero]; exact zero_le_one
    · exact (CStarRing.norm_of_mem_unitary hW).le
  have hQn : ‖Q‖ ≤ 1 := IsStarProjection.norm_le _ hQ
  rw [hexp, show Y * Q + W * (1 - Yᴴ * Y) * Q - U * Q = (Y - U) * Q + W * (1 - Yᴴ * Y) * Q by
    noncomm_ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hQn)
  · calc _ ≤ ‖W‖ * ‖1 - Yᴴ * Y‖ * ‖Q‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 * ‖1 - Yᴴ * Y‖ * 1 := by gcongr
      _ = _ := by ring

/-- If the corner of `W` is half of a `Y` that is within `η` of a unitary `U` and has norm at most
`2`, the amplified unitary agrees with `U` on the range of `Q` up to `4 η`. -/
theorem norm_amplify_mul_sub_le_four_mul {Q W Y U : Matrix n n ℂ} {η : ℝ}
    (hQ : IsStarProjection Q) (hW : W ∈ unitaryGroup n ℂ) (hU : U ∈ unitaryGroup n ℂ)
    (hY : Commute Q Y) (h : Q * W * Q = (1 / 2 : ℂ) • (Q * Y)) (hY2 : ‖Y‖ ≤ 2)
    (hYU : ‖Y - U‖ ≤ η) : ‖amplify Q W * Q - U * Q‖ ≤ 4 * η := by
  refine (norm_amplify_mul_sub_le U hQ hW hY h).trans ?_
  have hU1 : ‖Uᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    cases isEmpty_or_nonempty n
    · rw [Subsingleton.elim U 0, norm_zero]; exact zero_le_one
    · exact (CStarRing.norm_of_mem_unitary hU).le
  have e : 1 - Yᴴ * Y = Uᴴ * (U - Y) + (U - Y)ᴴ * Y := by
    rw [conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, ← star_eq_conjTranspose U,
      mem_unitaryGroup_iff'.mp hU]
    abel
  have hη : 0 ≤ η := (norm_nonneg _).trans hYU
  rw [norm_sub_rev] at hYU
  have h1 : ‖1 - Yᴴ * Y‖ ≤ 1 * η + η * 2 := by
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
      ((norm_mul_le _ _).trans ?_))
    · gcongr
    · rw [l2_opNorm_conjTranspose]; gcongr
  rw [norm_sub_rev Y U]
  linarith

end QuantumCircuit
