/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Probability.Sampling.ViableSubspaceBootstrap
public import QICLean.Probability.Haar.Projection
import QICLean.Analysis.Parameter.ViableHalfSamplingParameters
import QICLean.Analysis.Subspace.FamilyImage
import QICLean.Probability.Sampling.ViableSubspaceRandomSampling

/-!
# Sampling a viable space or retaining its whole dimension

The actual Haar-subspace construction is used with sample dimension equal
to the minimum of the prescribed size and the input dimension. When the
whole input fits within the prescribed size, its full coordinate sample is
exactly the input space and no probability estimate is needed. These facts
support ALVV, arXiv:1602.08828v2, Lemma `l:rs`, lines 530–558, and the
merge construction, lines 1662–1677.

**Local fix (complex sphere net count):** The conditional existence estimate
retains the corrected real dimension `2 * dim(T)` and the associated net
scale. See `docs/paper-gaps/alvv16_random_sampling_net_count.tex`.

It also contains the following results.

* `Submodule.finrank_half_sample_image_le`,
  `Submodule.exists_measurable_half_sample_uniform_image_event`: one half-dimensional Haar sample
  for a uniform improving family.
* `Submodule.exists_measurable_randomSubspace_min_event`: a measurable success event for one actual
  Haar sample.
-/

@[expose] public section

section ViableSubspaceSampleOrFull

open scoped TensorProduct
open Module

namespace Submodule

variable {M F : Type*}
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The first `min s q` coordinate indices of `Fin q`: the coordinates retained
when a prescribed sample size `s` is truncated to the input dimension `q`.
Supporting ALVV, arXiv:1602.08828v2, Lemma `l:rs`, lines 530–558. -/
def sampleIndices (s q : ℕ) : Finset (Fin q) :=
  Finset.univ.map (Fin.castLEEmb (Nat.min_le_right s q))

@[simp]
lemma card_sampleIndices (s q : ℕ) : (sampleIndices s q).card = min s q := by
  simp [sampleIndices]

/-- A full-dimensional coordinate sample is the actual input subspace.
Supporting ALVV, arXiv:1602.08828v2, Lemma `l:rs`, lines 530–558. -/
lemma randomSubspace_eq_of_card_eq {W : Submodule ℂ M} {q : ℕ}
    (b : OrthonormalBasis (Fin q) ℂ W) (A : Finset (Fin q))
    (hA : A.card = q) (U : Matrix.unitaryGroup (Fin q) ℂ) :
    randomSubspace b A U = W := by
  apply Submodule.eq_of_le_of_finrank_eq (randomSubspace_le b A U)
  rw [finrank_randomSubspace, hA, finrank_eq_card_basis b.toBasis, Fintype.card_fin]

/-- Retaining the whole actual input satisfies the weakened sampling
viability bound for every unitary. Supporting ALVV,
arXiv:1602.08828v2, Lemma `l:rs`, lines 530–558. -/
lemma IsViable.randomSubspace_min_of_le {W : Submodule ℂ M} {q : ℕ}
    (b : OrthonormalBasis (Fin q) ℂ W) (s : ℕ) {delta : ℝ}
    {T : Submodule ℂ (M ⊗[ℂ] F)} (hT : IsViable delta W T) (hdelta : delta ≤ 1)
    (hfull : q ≤ s) (U : Matrix.unitaryGroup (Fin q) ℂ) :
    let A := sampleIndices s q
    IsViable (1 - (1 - delta) * (min s q : ℕ) / (8 * q)) (randomSubspace b A U) T := by
  intro A
  have hA : A.card = q := by simp [A, Nat.min_eq_right hfull]
  rw [randomSubspace_eq_of_card_eq b A hA U]
  apply hT.of_le
  rw [Nat.min_eq_right hfull]
  by_cases hq : q = 0
  · simpa only [hq, Nat.cast_zero, mul_zero, div_zero, sub_zero] using hdelta
  · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    field_simp
    linarith

/-- A prescribed sample size is truncated to the actual input dimension.
The full-dimensional branch retains the original space and does not assume
an unnecessary failure-probability estimate. The other branch is the actual
Haar sample of ALVV, arXiv:1602.08828v2, Lemma `l:rs`, lines 530–558. -/
lemma exists_isViable_randomSubspace_min {W : Submodule ℂ M} {q : ℕ}
    (b : OrthonormalBasis (Fin q) ℂ W) (s : ℕ) {delta : ℝ}
    {T : Submodule ℂ (M ⊗[ℂ] F)} (hT : IsViable delta W T) (hdelta : delta ≤ 1)
    (hfailure : s < q →
      (1 + 2 / Real.sqrt ((1 - delta) * (s : ℝ) / (8 * q))) ^
        (2 * Module.finrank ℂ T) * q * Real.exp (-(s / 16 : ℝ)) < 1) :
    let A := sampleIndices s q
    ∃ U : Matrix.unitaryGroup (Fin q) ℂ,
      IsViable (1 - (1 - delta) * (min s q : ℕ) / (8 * q))
        (randomSubspace b A U) T := by
  intro A
  have hcard : A.card = min s q := by simp [A]
  by_cases hfull : q ≤ s
  · exact ⟨1, hT.randomSubspace_min_of_le b s hdelta hfull 1⟩
  · have hsq : s < q := lt_of_not_ge hfull
    have hfailure' :
        (1 + 2 / Real.sqrt ((1 - delta) * (A.card : ℝ) / (8 * Fintype.card (Fin q)))) ^
          (2 * Module.finrank ℂ T) * Fintype.card (Fin q) *
            Real.exp (-(A.card / 16 : ℝ)) < 1 := by
      simpa only [hcard, Nat.min_eq_left hsq.le, Fintype.card_fin] using hfailure hsq
    simpa only [hcard, Fintype.card_fin] using
      exists_isViable_randomSubspace b A hT hfailure'

end Submodule

end ViableSubspaceSampleOrFull

section ViableSubspaceSamplingEvent

/-!
## A measurable success event for one actual Haar sample

For each fixed viable input space, a measurable event of Haar unitaries
satisfies the sampling conclusion. Its complement has the certified
failure measure. Retaining the whole input has failure measure zero.
This supports ALVV, arXiv:1602.08828v2, Lemma `l:rs`, lines 530–558,
and the merge analysis, lines 1777–1817.

The event is constructed for a fixed input. No measurability of its choice
as the input space varies, or of an adaptive randomized tree, is asserted.

**Local fix (complex sphere net count):** The failure estimate retains the
corrected exponent `2 * dim(T)` and net scale, as documented in
`docs/paper-gaps/alvv16_random_sampling_net_count.tex`.
-/

open scoped TensorProduct
open MeasureTheory

namespace Submodule

variable {M F : Type*}
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- There is a genuine measurable Haar-success event for the actual
sample-or-full construction at a fixed input. Its failure measure obeys
the corrected sampling estimate, and every unitary in the event produces
the stated viable space. Supporting ALVV, arXiv:1602.08828v2,
Lemma `l:rs`, lines 530–558. This is not an adaptive measurability assertion. -/
lemma exists_measurable_randomSubspace_min_event {W : Submodule ℂ M} {q : ℕ}
    (b : OrthonormalBasis (Fin q) ℂ W) (s : ℕ) {delta : ℝ}
    {T : Submodule ℂ (M ⊗[ℂ] F)} (hT : IsViable delta W T) (hdelta : delta ≤ 1) :
    let A := sampleIndices s q
    let eta : ℝ := if q ≤ s then 0 else
      (1 + 2 / Real.sqrt ((1 - delta) * (s : ℝ) / (8 * q))) ^
        (2 * Module.finrank ℂ T) * q * Real.exp (-(s / 16 : ℝ))
    ∃ Good : Set (Matrix.unitaryGroup (Fin q) ℂ),
      MeasurableSet Good ∧
      Matrix.unitaryHaar (Fin q) Goodᶜ ≤ ENNReal.ofReal eta ∧
      1 - ENNReal.ofReal eta ≤ Matrix.unitaryHaar (Fin q) Good ∧
      ∀ U ∈ Good, IsViable (1 - (1 - delta) * (min s q : ℕ) / (8 * q))
        (randomSubspace b A U) T := by
  intro A eta
  have hcard : A.card = min s q := by simp [A]
  by_cases hfull : q ≤ s
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, ?_, ?_⟩
    · simp [eta, hfull]
    · simp [eta, hfull]
    · intro U _
      exact hT.randomSubspace_min_of_le b s hdelta hfull U
  · let Bad : Set (Matrix.unitaryGroup (Fin q) ℂ) :=
      {U | ¬ IsViable (1 - (1 - delta) * (min s q : ℕ) / (8 * q))
        (randomSubspace b A U) T}
    let Good := (toMeasurable (Matrix.unitaryHaar (Fin q)) Bad)ᶜ
    have hGood : MeasurableSet Good := (measurableSet_toMeasurable _ _).compl
    have hBad : Matrix.unitaryHaar (Fin q) Bad ≤ ENNReal.ofReal eta := by
      have hbound := unitaryHaar_not_isViable_randomSubspace_le b A hT
      simpa only [Bad, eta, ite_eq_right hfull, hcard,
        Nat.min_eq_left (by omega : s ≤ q), Fintype.card_fin] using hbound
    have hcompl : Matrix.unitaryHaar (Fin q) Goodᶜ ≤ ENNReal.ofReal eta := by
      simpa only [Good, compl_compl, measure_toMeasurable] using hBad
    refine ⟨Good, hGood, hcompl, ?_, ?_⟩
    · have hmeasure : Matrix.unitaryHaar (Fin q) Good =
          1 - Matrix.unitaryHaar (Fin q) Goodᶜ := by
        simpa only [compl_compl, measure_univ] using
          measure_compl (μ := Matrix.unitaryHaar (Fin q)) hGood.compl (measure_ne_top _ _)
      rw [hmeasure]
      exact tsub_le_tsub_left hcompl 1
    · intro U hU
      change U ∉ toMeasurable (Matrix.unitaryHaar (Fin q)) Bad at hU
      by_contra hbad
      exact hU (subset_toMeasurable _ _ hbad)

end Submodule

end ViableSubspaceSamplingEvent

section ViableHalfSampling

/-!
## One half-dimensional Haar sample for a uniform improving family

A fixed original target determines one measurable sampling-success event.
On that event the same actual sample can be transferred to every nearby
improving target. One common finite family has the same literal image for
all these targets. This image has at most half the original dimension and
retains a fixed viability margin for collective trimming.

This supports ALVV, arXiv:1602.08828v2, Proposition `prop:albootstrap-dg`,
lines 1065–1074, and the resampling description of modified merge,
lines 749–755.
**Local fix (bootstrap and sampling constants):** The overlap and failure
bound use the corrected constants recorded in
`docs/paper-gaps/alvv16_bootstrap_constants.tex` and
`docs/paper-gaps/alvv16_random_sampling_net_count.tex`.
**Scope restriction (one fixed-input sampling step):** one
half-dimensional sample is drawn from a fixed input space and the success
event is chosen for that input, as in the proof of `prop:albootstrap-dg`,
lines 1065–1074; see `docs/paper-gaps/alvv16_bootstrap_constants.tex`.
-/

open MeasureTheory Module
open scoped TensorProduct InnerProductSpace

namespace Submodule

variable {M F X ι : Type*} [Fintype ι]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The actual half-dimensional sample and its common-family image have
unconditional dimension bounds, including zero input dimension and zero
family count. No target or viability premise is needed. Supporting ALVV,
arXiv:1602.08828v2, Proposition `prop:albootstrap-dg`, lines 1065–1074. -/
theorem finrank_half_sample_image_le {D q : ℕ} {W : Submodule ℂ M}
    (b : OrthonormalBasis (Fin q) ℂ W) (A : ι → M →L[ℂ] M)
    (hcard : Fintype.card ι ≤ D ^ 2) (U : Matrix.unitaryGroup (Fin q) ℂ) :
    let s : ℕ := q / (2 * D ^ 2)
    let Coord := Finset.univ.map (Fin.castLEEmb (Nat.min_le_right s q))
    let sample := randomSubspace b Coord U
    let image := ⨆ i, sample.map (A i : M →ₗ[ℂ] M)
    sample ≤ W ∧ finrank ℂ sample = s ∧ finrank ℂ image ≤ q / 2 := by
  intro s Coord sample image
  have hs : s ≤ q := Nat.div_le_self q (2 * D ^ 2)
  have hSampleDim : finrank ℂ sample = s := by
    change finrank ℂ (randomSubspace b Coord U) = s
    rw [finrank_randomSubspace]
    simp only [Coord, Finset.card_map, Finset.card_univ, Fintype.card_fin,
      Nat.min_eq_left hs]
  refine ⟨randomSubspace_le b Coord U, hSampleDim, ?_⟩
  calc
    _ ≤ Fintype.card ι * finrank ℂ sample :=
      finrank_iSup_map_le_card_mul sample (fun i ↦ (A i).toLinearMap)
    _ = Fintype.card ι * s := by rw [hSampleDim]
    _ ≤ D ^ 2 * s := Nat.mul_le_mul_right s hcard
    _ ≤ q / 2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      have hh := Nat.div_mul_le_self q (2 * D ^ 2)
      change s * (2 * D ^ 2) ≤ q at hh
      linarith only [hh]

/-- One fixed-original-target Haar event certifies the same actual sampled
image for every member of a uniformly nearby target family. The sample
and its image are retained literally, with their unconditional dimension
bounds. This is a conditional auxiliary to ALVV, arXiv:1602.08828v2,
Proposition `prop:albootstrap-dg`, lines 1065–1074. The target-family and
operator estimates are genuine intermediate data, not physical conclusions. -/
theorem exists_measurable_half_sample_uniform_image_event
    {D q : ℕ} {Delta epsilon : ℝ} {Graw : Submodule ℂ (M ⊗[ℂ] F)}
    (x0 : X) (T : X → Submodule ℂ (M ⊗[ℂ] F))
    (A : ι → M →L[ℂ] M) (hcard : Fintype.card ι ≤ D ^ 2)
    (hRawSoft : ∀ x, IsCloseTo epsilon Graw (T x))
    (hSoftRaw : ∀ x, IsCloseTo (1 / 200) (T x) Graw)
    (hA : ∀ x delta, delta < 1 → ∀ S : Submodule ℂ M,
      IsViable delta S (T x) →
      IsViable (Delta / (1 - delta) ^ 2) (⨆ i, S.map (A i : M →ₗ[ℂ] M)) (T x))
    (hD : 2 ≤ D) (hDelta : (D : ℝ) ^ 12 * Delta ≤ 1 / 100000)
    (hepsilon : epsilon ≤ ((3 / 100 : ℝ) / (D : ℝ) ^ 2) ^ 2 / 100)
    {W : Submodule ℂ M} (b : OrthonormalBasis (Fin q) ℂ W)
    (hW : IsViable 0.04 W Graw) (hq : 4 * D ^ 2 ≤ q) :
    let s : ℕ := q / (2 * D ^ 2)
    let alpha : ℝ := (1 - 0.04) * (s : ℝ) / (8 * q)
    let Coord := Finset.univ.map (Fin.castLEEmb (Nat.min_le_right s q))
    let sample := fun U : Matrix.unitaryGroup (Fin q) ℂ ↦ randomSubspace b Coord U
    let image := fun U : Matrix.unitaryGroup (Fin q) ℂ ↦
      ⨆ i, (sample U).map (A i : M →ₗ[ℂ] M)
    1 ≤ s ∧ 0 < alpha ∧ alpha ≤ 1 ∧
    (∀ U, sample U ≤ W ∧ finrank ℂ (sample U) = s ∧
      finrank ℂ (image U) ≤ q / 2) ∧
    ∃ Good : Set (Matrix.unitaryGroup (Fin q) ℂ),
      MeasurableSet Good ∧
      Matrix.unitaryHaar (Fin q) Goodᶜ ≤ ENNReal.ofReal (bootstrapFailure D q (finrank ℂ Graw)) ∧
      1 - ENNReal.ofReal (bootstrapFailure D q (finrank ℂ Graw)) ≤
        Matrix.unitaryHaar (Fin q) Good ∧
      (∀ U ∈ Good,
        IsViable (1 - alpha) (sample U) Graw ∧
        (∀ x, IsViable (1 - alpha / 2) (sample U) (T x) ∧
          IsViable (4 * Delta / alpha ^ 2) (image U) (T x)) ∧
        IsViable (27 / 2500) (image U) Graw) ∧
      Matrix.unitaryHaar (Fin q) {U | ¬ IsViable (27 / 2500) (image U) Graw} ≤
        ENNReal.ofReal (bootstrapFailure D q (finrank ℂ Graw)) := by
  intro s alpha Coord sample image
  have hq0 : 0 < q := lt_of_lt_of_le
    (by positivity : 0 < 4 * D ^ 2) hq
  have hs1 : 1 ≤ s :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * D ^ 2)).mpr (by linarith only [hq])
  have hslt : s < q := Nat.div_lt_self hq0 (by
    have : 0 < D ^ 2 := pow_pos (by omega) 2
    omega)
  have hfloor := bootstrap_sample_floor_lower_bound D q hD hq
  have halphaLower : (3 / 100 : ℝ) / (D : ℝ) ^ 2 ≤ alpha := by
    have hqs : (q : ℝ) ≤ (s : ℝ) * (4 * (D : ℝ) ^ 2) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (D : ℝ) ^ 2)).mp hfloor
    dsimp only [alpha]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hqs]
  have halpha0 : 0 < alpha :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (3 / 100) / (D : ℝ) ^ 2) halphaLower
  have halpha1 : alpha ≤ 1 := by
    have hsR : (s : ℝ) ≤ q := by exact_mod_cast hslt.le
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
    dsimp only [alpha]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hsR, hqR.le]
  have hepsilonAlpha : epsilon ≤ alpha ^ 2 / 100 :=
    hepsilon.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) halphaLower 2) (by norm_num))
  have hfilter : Delta / alpha ^ 2 ≤ 1 / 10000 :=
    Real.half_sampling_filter_error_le (by exact_mod_cast hD) hDelta halphaLower
  obtain ⟨Good, hGood, hBad, hSuccess, hSample⟩ :=
    exists_measurable_randomSubspace_min_event b s hW (by norm_num)
  have hBadRaw : Matrix.unitaryHaar (Fin q) Goodᶜ ≤
      ENNReal.ofReal (bootstrapFailure D q (finrank ℂ Graw)) := by
    simpa only [bootstrapFailure, ite_eq_right (not_le.mpr hslt), s] using hBad
  have hSuccessRaw : 1 - ENNReal.ofReal (bootstrapFailure D q (finrank ℂ Graw)) ≤
      Matrix.unitaryHaar (Fin q) Good := by
    simpa only [bootstrapFailure, ite_eq_right (not_le.mpr hslt), s] using hSuccess
  have hSampleRaw (U) (hU : U ∈ Good) : IsViable (1 - alpha) (sample U) Graw := by
    have hh := hSample U hU
    change IsViable (1 - (1 - 0.04) * (min s q : ℕ) / (8 * q)) (sample U) Graw at hh
    simpa only [Nat.min_eq_left hslt.le, alpha] using hh
  have hSampleSoft (U) (hU : U ∈ Good) (x : X) :
      IsViable (1 - alpha / 2) (sample U) (T x) :=
    (IsCloseTo.trans_weighted (hSampleRaw U hU) (hRawSoft x)
      (sub_nonneg.mpr halpha1) (by positivity : 0 < alpha / 4)).of_le
        (Real.half_sampling_transfer_error_le halpha0 hepsilonAlpha)
  have hImageSoft (U) (hU : U ∈ Good) (x : X) :
      IsViable (4 * Delta / alpha ^ 2) (image U) (T x) := by
    have hh := hA x (1 - alpha / 2) (by linarith) (sample U) (hSampleSoft U hU x)
    have heq : Delta / (alpha / 2) ^ 2 = 4 * Delta / alpha ^ 2 := by
      field_simp [ne_of_gt halpha0]
      ring
    simpa only [sub_sub_cancel, heq] using hh
  have hImageRaw (U) (hU : U ∈ Good) : IsViable (27 / 2500) (image U) Graw := by
    have hh : IsViable (1 / 2500) (image U) (T x0) :=
      (hImageSoft U hU x0).of_le (by
        calc
          4 * Delta / alpha ^ 2 = 4 * (Delta / alpha ^ 2) := by ring
          _ ≤ 4 * (1 / 10000 : ℝ) := mul_le_mul_of_nonneg_left hfilter (by norm_num)
          _ = 1 / 2500 := by norm_num)
    exact (IsCloseTo.trans hh (hSoftRaw x0) (by norm_num)).of_le (by norm_num)
  refine ⟨hs1, halpha0, halpha1,
    (fun U ↦ finrank_half_sample_image_le b A hcard U),
    Good, hGood, hBadRaw, hSuccessRaw,
    (fun U hU ↦ ⟨hSampleRaw U hU,
      (fun x ↦ ⟨hSampleSoft U hU x, hImageSoft U hU x⟩), hImageRaw U hU⟩), ?_⟩
  exact (measure_mono (μ := Matrix.unitaryHaar (Fin q))
    (show {U | ¬ IsViable (27 / 2500) (image U) Graw} ⊆ Goodᶜ from
      fun U hU hUGood ↦ hU (hImageRaw U hUGood))).trans hBadRaw

end Submodule

end ViableHalfSampling
