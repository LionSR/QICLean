/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Subspace.Sampling.CanonicalHalfSamplingParent
public import QICLean.ManyBody.Subspace.Sampling.StoppedHalfSamplingProbability
import QICLean.ManyBody.Subspace.ReferenceFilterTrimming
import QICLean.ManyBody.Subspace.Sampling.CanonicalHalfSamplingDimension
import QICLean.Probability.Measurable.FiniteFamilyImageProjection

/-!
# Dimensions and terminal improvement for the same native parent

The actual last untrimmed family image and the actual native parent output
are retained. Dimension statements hold for every seed, independently of
viability. The terminal improvement will use the original target and its
same reference; the stopped-loop success event is a separate input to the
later probability application.

This supports ALVV, arXiv:1602.08828v2, the resampling description at
lines 749–755 and the reference argument at lines 1801–1813.
This module treats a repeated-resampling variant of the merge procedure
sketched at arXiv:1602.08828v2, lines 711–755; Figure `fig:merge-prime` and
Theorem `t:alg1` are not formalized here. See
`docs/paper-gaps/alvv16_bootstrap_constants.tex`.

It also contains the following results.

* `Entropy.canonicalHalfSamplingParent_joint_probability_of_threshold`: true probability for the
  complete stopped-resampling native parent.
-/

@[expose] public section

section CanonicalHalfSamplingParentProperties

open Module
open scoped Matrix.Norms.L2Operator

namespace Entropy

variable {V β X ι : Type*} [Fintype V] [DecidableEq V]
  [Fintype β] [Fintype ι] {n : V → ℕ} {d : ℕ}

/-- The last full image and its same actual native trim have unconditional
cardinality-times-rank bounds for an arbitrary coordinate matrix. Supporting
ALVV, arXiv:1602.08828v2, Lemma `l:er`, lines 597–622. -/
theorem finrank_nativeFamily_image_trim_le
    (e : Fin d ≃ (∀ v, Fin (n v))) (cuts : ℕ → Finset V) (xi : ℝ) (k : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ] EuclideanSpace ℂ (∀ v, Fin (n v)))
    (Q : Matrix (Fin d) (Fin d) ℂ) :
    let Y := (Matrix.toEuclideanLin (Matrix.familySupportProj
      (fun i ↦ nativeFamilyMatrix e A i * Q))).range
    finrank ℂ Y ≤ Fintype.card ι * Q.rank ∧
      finrank ℂ (nativeFamilyTrimSpace e cuts xi k A Q) ≤ Fintype.card ι * Q.rank := by
  intro Y
  let I := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let W := (Matrix.toEuclideanLin Q).range.map I.toLinearMap
  have hWrank : finrank ℂ W = Q.rank := by
    rw [I.toLinearEquiv.finrank_map_eq]
    simpa only [Fintype.card_fin] using
      Module.finrank_eq_card_basis (Matrix.rangeOrthonormalBasis ⟨Q, rfl⟩).toBasis
  have hRange : Y = ⨆ i, W.map (A i).toLinearMap :=
    Matrix.range_familySupportProj_comp_linearIsometryEquiv I A Q
  obtain ⟨hImage, hOutput⟩ := finrank_family_image_trim_le cuts xi k A W
  constructor
  · rw [hRange]
    simpa only [hWrank] using hImage
  · rw [nativeFamilyTrimSpace_eq_trimSubspace]
    simpa only [hWrank] using hOutput

/-- A predetermined stopping count bounds both the last untrimmed image
and the actual complete parent for every seed sequence. No successful-sample
or viability hypothesis is used. Supporting ALVV,
arXiv:1602.08828v2, the resampling description, lines 749–755. -/
theorem finrank_canonicalHalfSamplingParent_le_threshold
    (e : Fin d ≃ (∀ v, Fin (n v))) (cuts : ℕ → Finset V) (xi : ℝ)
    (k D threshold rounds : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ] EuclideanSpace ℂ (∀ v, Fin (n v)))
    (hcard : Fintype.card ι ≤ D ^ 2) (hthreshold : 2 ≤ threshold)
    (P : Matrix (Fin d) (Fin d) ℂ) (hP : P.rank ≤ 2 ^ rounds)
    (U : ℕ → Matrix.rankUnitaryProduct d) :
    let Q := canonicalHalfSampleTrimIterate e cuts xi k D threshold (nativeFamilyMatrix e A)
      P U rounds
    let Y := (Matrix.toEuclideanLin (Matrix.familySupportProj
      (fun i ↦ nativeFamilyMatrix e A i * Q))).range
    Q.rank < threshold ∧ finrank ℂ Y ≤ Fintype.card ι * threshold ∧
      finrank ℂ (canonicalHalfSamplingParent e cuts xi k D threshold rounds A P U) ≤
        Fintype.card ι * threshold := by
  intro Q Y
  have hsmall : Q.rank < threshold :=
    rank_canonicalHalfSampleTrimIterate_lt e cuts xi k D threshold (nativeFamilyMatrix e A)
      hcard P U rounds hthreshold hP
  have hdim := finrank_nativeFamily_image_trim_le e cuts xi k A Q
  have hmul := Nat.mul_le_mul_left (Fintype.card ι) hsmall.le
  exact ⟨hsmall, hdim.1.trans hmul, hdim.2.trans hmul⟩

/-- The initial-rank ceiling bounds the last full image and complete native
parent on every seed sequence, without a stopping or viability premise.
Supporting ALVV, arXiv:1602.08828v2, lines 749–755. -/
theorem finrank_canonicalHalfSamplingParent_le_initial
    (e : Fin d ≃ (∀ v, Fin (n v))) (cuts : ℕ → Finset V) (xi : ℝ)
    (k D threshold rounds : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ] EuclideanSpace ℂ (∀ v, Fin (n v)))
    (hcard : Fintype.card ι ≤ D ^ 2)
    (P : Matrix (Fin d) (Fin d) ℂ) (U : ℕ → Matrix.rankUnitaryProduct d) :
    let Q := canonicalHalfSampleTrimIterate e cuts xi k D threshold (nativeFamilyMatrix e A)
      P U rounds
    let Y := (Matrix.toEuclideanLin (Matrix.familySupportProj
      (fun i ↦ nativeFamilyMatrix e A i * Q))).range
    finrank ℂ Y ≤ Fintype.card ι * P.rank ∧
      finrank ℂ (canonicalHalfSamplingParent e cuts xi k D threshold rounds A P U) ≤
        Fintype.card ι * P.rank := by
  intro Q Y
  have hdim := finrank_nativeFamily_image_trim_le e cuts xi k A Q
  have hsmall : Q.rank ≤ P.rank :=
    rank_canonicalHalfSampleTrimIterate_le e cuts xi k D threshold (nativeFamilyMatrix e A)
      hcard P U rounds
  have hmul := Nat.mul_le_mul_left (Fintype.card ι) hsmall
  exact ⟨hdim.1.trans hmul, hdim.2.trans hmul⟩

/-- The actual terminal native trim restores original-target error while
retaining the last untrimmed image's exact improving-target error. The
current matrix need not be a projection. All family and reference data
precede that matrix. This is a deterministic auxiliary for ALVV,
arXiv:1602.08828v2, lines 749–755 and 1801–1813; the stopped-loop success
event is discharged separately in the probability application. -/
theorem isCloseTo_nativeFamilyTrimSpace
    {D m bRef : ℕ} {Delta epsilonRef xi : ℝ}
    {Graw R : Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β))}
    (x0 : X) (T : X → Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β)))
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ] EuclideanSpace ℂ (∀ v, Fin (n v)))
    (hcard : Fintype.card ι ≤ D ^ 2)
    (hRawSoft : ∀ x, Submodule.IsCloseTo (1 / 200) Graw (T x))
    (hSoftRaw : ∀ x, Submodule.IsCloseTo (1 / 200) (T x) Graw)
    (hA : ∀ x delta, delta < 1 →
      ∀ S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))),
      Submodule.IsCloseTo delta (Submodule.prodExt S β) (T x) →
      Submodule.IsCloseTo (Delta / (1 - delta) ^ 2)
        (Submodule.prodExt (⨆ i, S.map (A i : _ →ₗ[ℂ] _)) β) (T x))
    (hD : 2 ≤ D) (hDelta : (D : ℝ) ^ 12 * Delta ≤ 1 / 100000)
    (C : ℕ → Finset V) (hC : Monotone C) (hxi : 0 < xi)
    (hepsilonRef0 : 0 ≤ epsilonRef) (hepsilonRef : epsilonRef ≤ 1 / 100000)
    (hRawRef : Submodule.IsCloseTo epsilonRef Graw R)
    (hRefRaw : Submodule.IsCloseTo epsilonRef R Graw)
    (hRank : ∀ t ∈ R, ∀ j < m,
      Matrix.schmidtRank (WithLp.ofLp (cutEnvVector (C j) t)) ≤ bRef)
    (hbudget : xi * Real.sqrt ((m : ℝ) * (bRef : ℝ)) ≤ 1 / 1000)
    (e : Fin d ≃ (∀ v, Fin (n v))) (Q : Matrix (Fin d) (Fin d) ℂ)
    (hQ : Submodule.IsCloseTo 0.04
      (Submodule.prodExt ((Matrix.toEuclideanLin Q).range.map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap) β) Graw) :
    let Y := (Matrix.toEuclideanLin (Matrix.familySupportProj
      (fun i ↦ nativeFamilyMatrix e A i * Q))).range
    (∀ x, Submodule.IsCloseTo (Delta / (91 / 100 : ℝ) ^ 2)
      (Submodule.prodExt Y β) (T x)) ∧
    Submodule.IsCloseTo (27 / 2500) (Submodule.prodExt Y β) Graw ∧
    Submodule.IsCloseTo (3 / 200)
      (Submodule.prodExt (nativeFamilyTrimSpace e C xi m A Q) β) Graw := by
  intro Y
  let I := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let W := (Matrix.toEuclideanLin Q).range.map I.toLinearMap
  obtain ⟨hTarget, hRawImage, hRawOutput, _, _⟩ :=
    isCloseTo_terminal_family_reference_trim x0 T A hcard hRawSoft hSoftRaw hA hD hDelta
      C hC hxi hepsilonRef0 hepsilonRef hRawRef hRefRaw hRank hbudget W hQ
  have hRange : Y = ⨆ i, W.map (A i).toLinearMap :=
    Matrix.range_familySupportProj_comp_linearIsometryEquiv I A Q
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hRange]
    exact hTarget x
  · rw [hRange]
    exact hRawImage
  · rw [nativeFamilyTrimSpace_eq_trimSubspace]
    exact hRawOutput

end Entropy

end CanonicalHalfSamplingParentProperties

section CanonicalHalfSamplingParentProbability

/-!
## True probability for the complete stopped-resampling native parent

The same finite product Haar law drives the existing stopped iteration.
Its true original-target event supplies terminal viability for the same
complete native parent. The last untrimmed full-family image retains its
quantitative error for every improving target on that one event.

Supporting ALVV, arXiv:1602.08828v2, the resampling description at
lines 749–755 and reference trimming at lines 1801–1813.
This module treats a repeated-resampling variant of the merge procedure
sketched at arXiv:1602.08828v2, lines 711–755; Figure `fig:merge-prime` and
Theorem `t:alg1` are not formalized here. See
`docs/paper-gaps/alvv16_bootstrap_constants.tex`.
No runtime estimate is
asserted. The stopping coefficient is supplied with its explicit numerical
threshold bound; the scalar choice can therefore precede chain-carrier types.
-/

open MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace Entropy

variable {V ι β : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  [Fintype β] {n : V → ℕ} {d : ℕ}

/-- The actual complete parent has the stated true original-target failure
bound. One fixed original-target event also certifies every improving target
for its same last untrimmed image. The numerical threshold premise is
independent of the carrier and supplied by the scalar sampling theorem;
there is no section or successful-sampling premise. This is a repeated-resampling
auxiliary for ALVV, arXiv:1602.08828v2, lines 749–755. -/
theorem canonicalHalfSamplingParent_joint_probability_of_threshold
    {X : Type*} (D a K : ℕ) (hD : 2 ≤ D) (eta : ℝ) (hK : 1 ≤ K)
    (hThreshold : ∀ r N Q : ℕ, K * (r + 1) * (N + 2) ^ 2 ≤ Q →
      4 * D ^ 2 ≤ Q ∧
      Submodule.bootstrapFailure D Q r ≤ eta / ((N : ℝ) + 2) ^ a) :
    ∀ (N r d rounds : ℕ) (e : Fin d ≃ (∀ v, Fin (n v)))
      (k bRef : ℕ) (Delta epsilon epsilonRef xi : ℝ)
      (Graw Rref : Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β)))
      (_x0 : X) (T : X → Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β)))
      (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ] EuclideanSpace ℂ (∀ v, Fin (n v)))
      (P : Matrix (Fin d) (Fin d) ℂ),
      Fintype.card ι ≤ D ^ 2 →
      (∀ x, Submodule.IsCloseTo epsilon Graw (T x)) →
      (∀ x, Submodule.IsCloseTo (1 / 200) (T x) Graw) →
      (∀ x delta, delta < 1 → ∀ S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))),
        Submodule.IsCloseTo delta (Submodule.prodExt S β) (T x) →
        Submodule.IsCloseTo (Delta / (1 - delta) ^ 2)
          (Submodule.prodExt (⨆ i, S.map (A i).toLinearMap) β) (T x)) →
      (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 →
      epsilon ≤ ((3 / 100 : ℝ) / (D : ℝ) ^ 2) ^ 2 / 100 →
      ∀ cuts : ℕ → Finset V, Monotone cuts → 0 < xi →
      0 ≤ epsilonRef → epsilonRef ≤ 1 / 100000 →
      Submodule.IsCloseTo epsilonRef Graw Rref →
      Submodule.IsCloseTo epsilonRef Rref Graw →
      (∀ t ∈ Rref, ∀ j < k,
        Matrix.schmidtRank (WithLp.ofLp (cutEnvVector (cuts j) t)) ≤ bRef) →
      xi * Real.sqrt ((k : ℝ) * (bRef : ℝ)) ≤ 1 / 1000 →
      Module.finrank ℂ Graw ≤ r → d ≤ 2 ^ rounds →
      Submodule.IsCloseTo 0.04
        (Submodule.prodExt ((Matrix.toEuclideanLin P).range.map
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap) β) Graw →
      let threshold := K * (r + 1) * (N + 2) ^ 2
      let F := nativeFamilyMatrix e A
      let good := canonicalHalfSamplingRawGood (R := rounds) e cuts xi k D threshold F P Graw
      let state := fun U j ↦ canonicalHalfSampleTrimIterate e cuts xi k D threshold F P
        (halfSamplingSeedSequence (R := rounds) U) j
      let parent := fun U : Fin rounds → Matrix.rankUnitaryProduct d ↦
        canonicalHalfSamplingParent e cuts xi k D threshold rounds A P (halfSamplingSeedSequence U)
      let image := fun U : Fin rounds → Matrix.rankUnitaryProduct d ↦
        (Matrix.toEuclideanLin (Matrix.familySupportProj
          (fun i ↦ F i * state U rounds))).range
      MeasurableSet good ∧
      Measure.pi (fun _ : Fin rounds ↦ Matrix.rankUnitaryHaar d) goodᶜ ≤
        (rounds : ℝ≥0∞) * ENNReal.ofReal (eta / ((N : ℝ) + 2) ^ a) ∧
      MeasurableSet {U | Submodule.IsCloseTo (3 / 200) (Submodule.prodExt (parent U) β) Graw} ∧
      Measure.pi (fun _ : Fin rounds ↦ Matrix.rankUnitaryHaar d)
        {U | ¬ Submodule.IsCloseTo (3 / 200) (Submodule.prodExt (parent U) β) Graw} ≤
        (rounds : ℝ≥0∞) * ENNReal.ofReal (eta / ((N : ℝ) + 2) ^ a) ∧
      (∀ U ∈ good,
        (∀ x, Submodule.IsCloseTo (Delta / (91 / 100 : ℝ) ^ 2)
          (Submodule.prodExt (image U) β) (T x)) ∧
        Submodule.IsCloseTo (27 / 2500) (Submodule.prodExt (image U) β) Graw ∧
        Submodule.IsCloseTo (3 / 200) (Submodule.prodExt (parent U) β) Graw) ∧
      (∀ U j, (state U j).rank ≤ P.rank) ∧
      ∀ U, (state U rounds).rank < threshold ∧
        Module.finrank ℂ (image U) ≤ Fintype.card ι * (state U rounds).rank ∧
        Module.finrank ℂ (parent U) ≤ Fintype.card ι * (state U rounds).rank := by
  intro N r d rounds e k bRef Delta epsilon epsilonRef xi Graw Rref x0 T A P
    hcard hRawSoft hSoftRaw hA hDelta hepsilon cuts hcuts hxi hepsilonRef0 hepsilonRef
    hRawRef hRefRaw hRank hbudget hdim hrounds hInitial threshold F good state parent image
  obtain ⟨hGood, hFailure, hRankInitial, hStop⟩ :=
    canonicalHalfSampleTrimIterate_joint_probability_of_threshold
      (X := X) D a K hD eta hK hThreshold N r d rounds e k bRef
      Delta epsilon epsilonRef xi Graw Rref x0 T A P hcard hRawSoft hSoftRaw hA hDelta
      hepsilon cuts hcuts hxi hepsilonRef0 hepsilonRef hRawRef hRefRaw hRank hbudget
      hdim hrounds hInitial
  have hDreal : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hDsq : (4 : ℝ) ≤ (D : ℝ) ^ 2 := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (D : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hDreal 2
  have hfrac0 : (0 : ℝ) ≤ (3 / 100) / (D : ℝ) ^ 2 := by positivity
  have hfrac : (3 / 100 : ℝ) / (D : ℝ) ^ 2 ≤ 1 / 2 :=
    (div_le_iff₀ (by linarith only [hDsq] : (0 : ℝ) < (D : ℝ) ^ 2)).mpr
      (by linarith only [hDsq])
  have hepsilonSmall : epsilon ≤ 1 / 200 := by
    calc
      epsilon ≤ ((3 / 100 : ℝ) / (D : ℝ) ^ 2) ^ 2 / 100 := hepsilon
      _ ≤ (1 / 2 : ℝ) ^ 2 / 100 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hfrac0 hfrac 2) (by norm_num)
      _ ≤ 1 / 200 := by norm_num
  have hRawSoftSmall (x) : Submodule.IsCloseTo (1 / 200) Graw (T x) :=
    (hRawSoft x).of_le hepsilonSmall
  have hOnGood (U) (hU : U ∈ good) :
      (∀ x, Submodule.IsCloseTo (Delta / (91 / 100 : ℝ) ^ 2)
        (Submodule.prodExt (image U) β) (T x)) ∧
      Submodule.IsCloseTo (27 / 2500) (Submodule.prodExt (image U) β) Graw ∧
      Submodule.IsCloseTo (3 / 200) (Submodule.prodExt (parent U) β) Graw := by
    have hQ : Submodule.IsCloseTo 0.04
        (Submodule.prodExt ((Matrix.toEuclideanLin (state U rounds)).range.map
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap) β) Graw :=
      hU.1 ⟨rounds, Nat.lt_succ_self rounds⟩
    exact isCloseTo_nativeFamilyTrimSpace x0 T A hcard hRawSoftSmall hSoftRaw hA hD hDelta
      cuts hcuts hxi hepsilonRef0 hepsilonRef hRawRef hRefRaw hRank hbudget e (state U rounds) hQ
  have hParentMeas : MeasurableSet
      {U | Submodule.IsCloseTo (3 / 200) (Submodule.prodExt (parent U) β) Graw} := by
    let input := fun U : Fin rounds → Matrix.rankUnitaryProduct d ↦
      (P, halfSamplingSeedSequence U)
    have hInput : Measurable input :=
      measurable_const.prodMk (measurable_halfSamplingSeedSequence d rounds)
    exact (measurableSet_isCloseTo_prodExt_canonicalHalfSamplingParent
      (V := V) (β := β) (ι := ι) (n := n) (d := d)
      e cuts xi k D threshold rounds A (3 / 200) Graw).preimage (f := input) hInput
  have hBad : Measure.pi (fun _ : Fin rounds ↦ Matrix.rankUnitaryHaar d)
      {U | ¬ Submodule.IsCloseTo (3 / 200) (Submodule.prodExt (parent U) β) Graw} ≤
      (rounds : ℝ≥0∞) * ENNReal.ofReal (eta / ((N : ℝ) + 2) ^ a) :=
    (measure_mono (μ := Measure.pi (fun _ : Fin rounds ↦ Matrix.rankUnitaryHaar d))
      (show {U | ¬ Submodule.IsCloseTo (3 / 200) (Submodule.prodExt (parent U) β) Graw}
          ⊆ goodᶜ from fun U hU hUGood ↦ hU (hOnGood U hUGood).2.2)).trans hFailure
  refine ⟨hGood, hFailure, hParentMeas, hBad, hOnGood, hRankInitial, ?_⟩
  intro U
  have hdim := finrank_nativeFamily_image_trim_le e cuts xi k A (state U rounds)
  exact ⟨hStop U, hdim.1, hdim.2⟩

end Entropy

end

end CanonicalHalfSamplingParentProbability
