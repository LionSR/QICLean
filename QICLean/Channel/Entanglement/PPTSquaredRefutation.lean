/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.SingularTransitions
public import QICLean.Channel.KrausMap.PencilGramMap
public import QICLean.Analysis.Real.PencilDirections
public import QICLean.Channel.Entanglement.PPTSameDimension

/-!
# The PPT squared conjectures are false

The four integer matrices are from the dimension-ten construction in
OpenAI, *Entanglement with zero distillable secret key in local dimension ten*
(27 September 2026), github.com/openai/math, commit
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`, Apache 2.0.
We combine the two-sided arithmetic certificate with a determinant
identity in integral coordinates and the product-kernel criterion. A
trace-preserving pair exists with dimensions 10, 6, 10. The general
two-sector construction already gives strictly positivity-improving
single-channel witnesses from dimension sixteen.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace MatrixPencil

open ChoiRectangular

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ

/-- Twenty real quadratic lifts in the kernel. Their minimum detection
count is two, so any single probe can be erased. -/
theorem pencil_product_certificate :
    ∃ x : Fin 20 → Fin 4 → ℂ, GeneralPosition x ∧ (∀ i, star (x i) = x i) ∧
      productDistance (quadratic ∘ x) (quadratic ∘ x) = 2 ∧
      ∀ i, (pencilMap (vecMulVec (x i) (star (x i)))).det = 0 := by
  obtain ⟨x, y, hx, hy, he⟩ := exists_real_singular_directions
  have hq : FullSpark (quadratic ∘ x) := hx.2
  exact ⟨x, hx, fun i => (he i).1, by rw [hq.productDistance_eq hq]; simp,
    fun i => pencilMap_det_eq_zero (hy.1.ne_zero (by decide) i) (he i).2.2⟩

/-- The explicit rectangular counterexample. -/
theorem pencilComposition_not_entanglementBreaking :
    ¬ IsEntanglementBreaking (exteriorComposition pencilMap) := by
  obtain ⟨x, hx, _, _, hz⟩ := pencil_product_certificate
  exact exteriorComposition_not_eb (x := x) hx.2 (by simp) hz pencilMap_det_ne_zero

/-- The Choi range excludes all nonzero product vectors. -/
theorem pencilComposition_no_product {u v : Fin 10 → ℂ}
    (hm : vecKronecker u v ∈ Set.range (choiMatrix (exteriorComposition pencilMap)).mulVec) :
    u = 0 ∨ v = 0 := by
  obtain ⟨x, hx, _, _, hz⟩ := pencil_product_certificate
  exact exteriorComposition_no_product (x := x) pencilMap_cp pencilMap_copositive
    hx.2 (by simp) hz hm

end MatrixPencil

namespace QuantumInfo

open MatrixPencil

local notation "Mat " n:max => Matrix (Fin n) (Fin n) ℂ

/-- The two maps can both be trace preserving in the original rectangular
dimensions. No enlargement of the input, output or intermediate space. -/
theorem exists_pptChannels_ten_six_ten :
    ∃ (E : Mat 10 →ₗ[ℂ] Mat 6) (F : Mat 6 →ₗ[ℂ] Mat 10),
      IsChannel E ∧ IsCompletelyCopositiveMap E ∧ IsChannel F ∧
      IsCompletelyCopositiveMap F ∧ ¬ IsEntanglementBreaking (F.comp E) := by
  obtain ⟨⟨he, he'⟩, hf, hf'⟩ := exteriorLegs_ppt pencilMap_cp pencilMap_copositive
  obtain ⟨E, F, hE, hE', hF, hF', h⟩ := exists_pptChannels_filter_comp
    (by decide) (by decide) he he' hf hf'
  refine ⟨E, F, hE, hE', hF, hF', fun hb => pencilComposition_not_entanglementBreaking ?_⟩
  rw [exteriorComposition, ← h]
  exact hb.comp_isCPMap (singleKrausMap_isCPMap _)

/-- Refutation of Christandl--Müller-Hermes--Wolf, Conjecture 4.1. -/
theorem not_pptSquaredCompositionConjecture : ¬ PPTSquaredCompositionConjecture := by
  obtain ⟨E, F, hE, hE', hF, hF', hn⟩ := exists_pptChannels_ten_six_ten
  exact fun h => hn (h 10 6 10 E F hE.cp hE' hF.cp hF')

/-- Refutation of Christandl--Müller-Hermes--Wolf, Conjecture 1.1. -/
theorem not_pptSquaredConjecture : ¬ PPTSquaredConjecture :=
  fun h => not_pptSquaredCompositionConjecture
    (pptSquaredCompositionConjecture_of_pptSquaredConjecture h)

/-- The two-sector bound gives a single PPT channel on dimension sixteen
or larger. The channel can be chosen strictly positivity improving. -/
theorem exists_strict_pptChannel_square_of_sixteen_le {d : ℕ} (hd : 16 ≤ d) :
    ∃ S : Mat d →ₗ[ℂ] Mat d, IsChannel S ∧ IsCompletelyCopositiveMap S ∧
      (∀ X, X.PosSemidef → X ≠ 0 → (S X).PosDef) ∧ ¬ IsEntanglementBreaking (S.comp S) := by
  obtain ⟨E, F, hE, hE', hF, hF', hn⟩ := exists_pptChannels_ten_six_ten
  obtain ⟨T, hT, hT', hb⟩ := exists_pptChannel_not_entanglementBreaking_square
    (show pptSquareDim 10 6 10 ≤ 16 by decide) hE.cp hE' hF.cp hF' hn
  have hb' : ¬ IsEntanglementBreaking (T ^ 2) := by rw [pow_two]; exact hb
  obtain ⟨S, hs, hs', hp, hbad⟩ := exists_strict_pptChannel_pow_of_le hd hT.cp hT' hb'
  rw [pow_two] at hbad
  exact ⟨S, hs, hs', hp, hbad⟩

end QuantumInfo
