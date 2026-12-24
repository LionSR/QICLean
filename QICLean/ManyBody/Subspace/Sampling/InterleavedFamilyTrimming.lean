/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Subspace.Trimming
public import QICLean.ManyBody.Subspace.Sampling.CanonicalSamplingTrimmingMeasurable
import QICLean.Analysis.Parameter.InterleavedTrimmingIteration
import QICLean.Analysis.Subspace.ViableSubspaceErrorReduction
import QICLean.ManyBody.Subspace.ReferenceFilterTrimming
import QICLean.Probability.Measurable.FiniteFamilyImageProjection
import QICLean.Analysis.Subspace.FamilyImage

/-!
# Interleaved operator-family application and collective trimming

One deterministic round applies a fixed finite operator family to a regional subspace
and collectively trims the resulting span cut by cut. Iterating this round recursively
(\(V_0 = U\), \(V_{j+1} = \operatorname{Trim}_\xi(\operatorname{span}_i A_i V_j)\))
supplies the deterministic loop of ALVV, arXiv:1602.08828v2, Figure fig:merge-prime,
lines 1664–1673, and the interleaved analysis, lines 1797–1813.

**Local fix (ALVV16 Fig. fig:merge-prime):** The formalized abstract sample-once
procedure incorporates six local fixes documented in
`docs/paper-gaps/alvv16_bootstrap_constants.tex`: (1) recursive update
\(V_{j+1} = \operatorname{Trim}_\xi(\operatorname{span}_i A_i V_j)\) in place of the
source's literal repeated \(W'\) assignment; (2) sharp normalized error reduction
\(\Delta \delta / (1 - \delta + \Delta \delta)\) (already available on line 617 of the
source proof of Lemma l:er) in place of the relaxed step
\(\Delta / (1 - \delta)^2\), which exceeds \(1\) at round \(0\) when interleaved trimming
prevents collapsing \(k\) rounds to \(K^k\);
(3) quadratic reference closeness \(\varepsilon_R \le a^2 / 16384\) to the improving
target `Ttilde`; (4) exit tolerance \(1 / 400\) so that transfer to `Graw` via Lemma l:close
yields \(3 / 200 = 0.015\); (5) the corrected complex sphere-net exponent \(2 \dim \tilde T\)
in random sampling (`docs/paper-gaps/alvv16_random_sampling_net_count.tex`); and
(6) integer rounded round counts \(k = \lceil \log_B s \rceil\) or
\(k = \lceil (\lceil \log_D s \rceil) / 2 \rceil\). The collective trimming constant
\(2 \xi \sqrt{m b}\) from `docs/paper-gaps/alvv16_trimming_constant.tex` is also retained.

## Main definitions

* `Entropy.familyTrimStep`: one round of finite-family application and collective trimming.
* `Entropy.familyTrimIterate`: \(k\)-round recursive interleaved family-and-trim iteration.

## Main results

* `Entropy.finrank_familyTrimStep_le`, `Entropy.finrank_familyTrimIterate_le`:
  unconditional dimension bounds for every input subspace.
* `Entropy.exists_spanning_schmidtRank_familyTrimIterate_succ`: unconditional
  recorded-generator cutwise Schmidt-rank bounds for every \(k \ge 1\).
* `Entropy.familyTrimStep_eq_trimMatrixRange`,
  `Entropy.measurable_projectionMatrix_familyTrimStep`,
  `Entropy.measurable_projectionMatrix_familyTrimIterate`: canonical range identity and
  Borel measurability of the ambient orthogonal projection.
* `Entropy.isCloseTo_prodExt_familyTrimStep_of_reference`,
  `Entropy.isCloseTo_prodExt_familyTrimIterate_of_single_base`,
  `Entropy.isCloseTo_prodExt_familyTrimIterate_of_tensor_decomposition_sharp`:
  deterministic viability contraction to \(1 / 400\) for `Ttilde` and \(3 / 200\) for `Graw`.
-/

@[expose] public section

open MeasureTheory Module
open scoped TensorProduct InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace Entropy

section DefinitionsAndUnconditionalBounds

variable {V ι : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

/-- One round of operator-family application followed by collective trimming across
the first \(m\) cuts \(C(0), \dots, C(m - 1)\) at threshold \(\xi\). Supporting ALVV,
arXiv:1602.08828v2, Figure fig:merge-prime, lines 1668–1670. -/
def familyTrimStep (C : ℕ → Finset V) (xi : ℝ) (m : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (U : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))) :
    Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))) :=
  let image : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))) :=
    ⨆ i, U.map (A i).toLinearMap
  trimSubspace C xi
    (fun i ↦ (stdOrthonormalBasis ℂ image i : EuclideanSpace ℂ (∀ v, Fin (n v)))) m

/-- The \(k\)-round recursive interleaved family-and-trim iteration starting from \(U\):
\(V_0 = U\) and \(V_{j+1}\) applies `familyTrimStep` to \(V_j\). This implements the
recursive update fixing the literal \(W'\) typo in ALVV, arXiv:1602.08828v2,
Figure fig:merge-prime, lines 1668–1670. -/
def familyTrimIterate (C : ℕ → Finset V) (xi : ℝ) (m : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (U : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))) :
    ℕ → Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))
  | 0 => U
  | k + 1 => familyTrimStep C xi m A (familyTrimIterate C xi m A U k)

/-- One family-and-trim round multiplies dimension by at most \(|\iota|\), unconditionally
for every input subspace. Supporting ALVV, arXiv:1602.08828v2,
Figure fig:merge-prime, lines 1668–1670. -/
theorem finrank_familyTrimStep_le [Fintype ι]
    (C : ℕ → Finset V) (xi : ℝ) (m : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (U : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))) :
    Module.finrank ℂ (familyTrimStep C xi m A U) ≤
      Fintype.card ι * Module.finrank ℂ U :=
  (finrank_family_image_trim_le C xi m A U).2

/-- \(k\) rounds of interleaved family application and collective trimming multiply
dimension by at most \(|\iota|^k\), unconditionally for every input subspace. Supporting
ALVV, arXiv:1602.08828v2, Figure fig:merge-prime, lines 1668–1670. -/
theorem finrank_familyTrimIterate_le [Fintype ι]
    (C : ℕ → Finset V) (xi : ℝ) (m : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (U : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))) (k : ℕ) :
    Module.finrank ℂ (familyTrimIterate C xi m A U k) ≤
      Fintype.card ι ^ k * Module.finrank ℂ U := by
  induction k with
  | zero =>
    simp only [familyTrimIterate, pow_zero, one_mul]
    exact le_rfl
  | succ k ih =>
    calc
      Module.finrank ℂ (familyTrimIterate C xi m A U (k + 1))
          ≤ Fintype.card ι * Module.finrank ℂ (familyTrimIterate C xi m A U k) :=
        finrank_familyTrimStep_le C xi m A _
      _ ≤ Fintype.card ι * (Fintype.card ι ^ k * Module.finrank ℂ U) :=
        Nat.mul_le_mul_left _ ih
      _ = Fintype.card ι ^ (k + 1) * Module.finrank ℂ U := by ring

/-- After \(k \ge 1\) rounds of interleaved family application and collective trimming,
the output subspace is spanned by \(t \le |\iota|^k \dim U\) recorded generators each
having Schmidt rank at most \(|\iota|^k \dim U / \xi^2\) across every cut \(C(c)\)
(\(c < m\)). Holds unconditionally for every input subspace. Supporting ALVV,
arXiv:1602.08828v2, Lemma lem:trimming, lines 660–697, and Figure fig:merge-prime,
lines 1668–1670. -/
theorem exists_spanning_schmidtRank_familyTrimIterate_succ [Fintype ι]
    (C : ℕ → Finset V) (hC : Monotone C) {xi : ℝ} (hxi : 0 < xi) (m : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (U : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ (t : ℕ) (v : Fin t → EuclideanSpace ℂ (∀ v, Fin (n v))),
      t ≤ Fintype.card ι ^ k * Module.finrank ℂ U ∧
      Submodule.span ℂ (Set.range v) = familyTrimIterate C xi m A U k ∧
      ∀ i c, c < m →
        (Matrix.schmidtRank (WithLp.ofLp (ManyBody.cutVector (C c) (v i))) : ℝ) ≤
          ((Fintype.card ι ^ k * Module.finrank ℂ U : ℕ) : ℝ) / xi ^ 2 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let W := familyTrimIterate C xi m A U k'
  let image : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))) :=
    ⨆ i, W.map (A i).toLinearMap
  let t := Module.finrank ℂ image
  let b := stdOrthonormalBasis ℂ image
  let u : Fin t → EuclideanSpace ℂ (∀ v, Fin (n v)) :=
    fun i ↦ (b i : EuclideanSpace ℂ (∀ v, Fin (n v)))
  let v : Fin t → EuclideanSpace ℂ (∀ v, Fin (n v)) :=
    fun i ↦ Matrix.toEuclideanLin (trimProj C xi u m) (u i)
  have ht : t ≤ Fintype.card ι ^ (k' + 1) * Module.finrank ℂ U := by
    calc
      t ≤ Fintype.card ι * Module.finrank ℂ W :=
        Submodule.finrank_iSup_map_le_card_mul W (fun i ↦ (A i).toLinearMap)
      _ ≤ Fintype.card ι * (Fintype.card ι ^ k' * Module.finrank ℂ U) :=
        Nat.mul_le_mul_left _ (finrank_familyTrimIterate_le C xi m A U k')
      _ = Fintype.card ι ^ (k' + 1) * Module.finrank ℂ U := by ring
  refine ⟨t, v, ht, rfl, ?_⟩
  intro i c hc
  have hrank := schmidtRank_cutVector_trimmed_le hC hxi b hc i
  have hxi2 : 0 < xi ^ 2 := pow_pos hxi 2
  have htR : (t : ℝ) ≤ ((Fintype.card ι ^ (k' + 1) * Module.finrank ℂ U : ℕ) : ℝ) := by
    exact_mod_cast ht
  apply (le_div_iff₀' hxi2).mpr
  exact hrank.trans htR

end DefinitionsAndUnconditionalBounds

section Measurability

variable {V ι : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}

/-- One family-and-trim round coincides with the canonical coordinate-range trim of
the joint column support of the operator family applied to the input projection.
Supporting ALVV, arXiv:1602.08828v2, Definition def:trimming, lines 648–655,
and Figure fig:merge-prime, lines 1668–1670. -/
theorem familyTrimStep_eq_trimMatrixRange [Fintype ι] {d : ℕ}
    (e : Fin d ≃ (∀ v, Fin (n v))) (C : ℕ → Finset V) (xi : ℝ) (m : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (U : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))) :
    familyTrimStep C xi m A U =
      trimMatrixRange e C xi m (Matrix.familySupportProj (fun i ↦
        (Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm (A i) *
        (Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm
          U.starProjection)) := by
  let image : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))) :=
    ⨆ i, U.map (A i).toLinearMap
  let Y := Matrix.familySupportProj (fun i ↦
    (Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm (A i) *
    (Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm U.starProjection)
  have hY : Y = (Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm
      image.starProjection :=
    (Matrix.projectionMatrix_iSup_map_eq_familySupportProj A U).symm
  have hRange : (Matrix.toEuclideanLin Y).range = image := by
    rw [hY]
    change ((Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ))
      ((Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm
        image.starProjection)).toLinearMap.range = image
    rw [StarAlgEquiv.apply_symm_apply, Submodule.range_starProjection]
  have hAny (S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))))
      (hS : (Matrix.toEuclideanLin Y).range = S)
      (bS : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S) :
      trimMatrixRange e C xi m Y =
        trimSubspace C xi (fun i ↦ (bS i : EuclideanSpace ℂ (∀ v, Fin (n v)))) m := by
    subst S
    exact trimMatrixRange_eq_of_orthonormalBasis e C xi m Y bS
  exact (hAny image hRange (stdOrthonormalBasis ℂ image)).symm

/-- One family-and-trim round preserves Borel measurability of the ambient orthogonal
projection matrix. Auxiliary to ALVV, arXiv:1602.08828v2, Figure fig:merge-prime,
lines 1668–1670. -/
theorem measurable_projectionMatrix_familyTrimStep
    {X : Type*} [MeasurableSpace X] [Finite ι]
    (C : ℕ → Finset V) (xi : ℝ) (m : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (S : X → Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))))
    (hS : Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm
      (S x).starProjection)) :
    Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm
      (familyTrimStep C xi m A (S x)).starProjection) := by
  let : Fintype ι := Fintype.ofFinite ι
  let e := (Fintype.equivFin (∀ v, Fin (n v))).symm
  let F := fun i ↦ (Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm (A i)
  have htrim := (measurable_projectionMatrix_trim_family_image e C xi m F).comp hS
  convert htrim using 1
  funext x
  rw [familyTrimStep_eq_trimMatrixRange e C xi m A (S x)]
  rfl

/-- \(k\) rounds of interleaved family application and collective trimming preserve
Borel measurability of the ambient orthogonal projection matrix. Auxiliary to ALVV,
arXiv:1602.08828v2, Figure fig:merge-prime, lines 1668–1670. -/
theorem measurable_projectionMatrix_familyTrimIterate
    {X : Type*} [MeasurableSpace X] [Finite ι]
    (C : ℕ → Finset V) (xi : ℝ) (m : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (S : X → Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))))
    (hS : Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm
      (S x).starProjection)) (k : ℕ) :
    Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm
      (familyTrimIterate C xi m A (S x) k).starProjection) := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    exact measurable_projectionMatrix_familyTrimStep C xi m A
      (fun x ↦ familyTrimIterate C xi m A (S x) k) ih

end Measurability

section DeterministicViability

variable {V β ι : Type*} [Fintype V] [DecidableEq V] [Fintype β] {n : V → ℕ}

/-- One round of sharp error reduction followed by collective trimming relative to a
low-Schmidt-rank reference space advances the error by at most \(a / 16\) above the
sharp normalized filter error. Supporting ALVV, arXiv:1602.08828v2,
Figure fig:merge-prime, lines 1668–1670, and lines 1797–1813. -/
theorem isCloseTo_prodExt_familyTrimStep_of_reference
    {m bRef : ℕ} {a delta Delta epsilonRef xi : ℝ}
    {Ttilde R : Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β))}
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (ha : 0 < a) (ha1 : a ≤ 1) (hdelta0 : 0 ≤ delta) (hdelta1 : delta < 1)
    (hDelta0 : 0 ≤ Delta)
    (C : ℕ → Finset V) (hC : Monotone C) (hxi : 0 < xi)
    (hepsilonRef0 : 0 ≤ epsilonRef) (hepsilonRef : epsilonRef ≤ a ^ 2 / 16384)
    (hTtildeRef : Submodule.IsCloseTo epsilonRef Ttilde R)
    (hRefTtilde : Submodule.IsCloseTo epsilonRef R Ttilde)
    (hRank : ∀ t ∈ R, ∀ j < m,
      Matrix.schmidtRank (WithLp.ofLp (cutEnvVector (C j) t)) ≤ bRef)
    (hbudget : xi * Real.sqrt ((m : ℝ) * (bRef : ℝ)) ≤ a / 256)
    (U : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))))
    (hU : Submodule.IsCloseTo delta (Submodule.prodExt U β) Ttilde)
    (hA : Submodule.IsCloseTo delta (Submodule.prodExt U β) Ttilde →
      Submodule.IsCloseTo (Delta * delta / (1 - delta + Delta * delta))
        (Submodule.prodExt (⨆ i, U.map (A i).toLinearMap) β) Ttilde) :
    Submodule.IsCloseTo (Delta * delta / (1 - delta + Delta * delta) + a / 16)
      (Submodule.prodExt (familyTrimStep C xi m A U) β) Ttilde := by
  let f := Delta * delta / (1 - delta + Delta * delta)
  have hden : 0 < 1 - delta + Delta * delta := by linarith [mul_nonneg hDelta0 hdelta0]
  have hf0 : 0 ≤ f := by dsimp only [f]; positivity
  have hf1 : f ≤ 1 := by
    dsimp only [f]
    exact (div_le_one hden).mpr (by linarith)
  let image : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))) :=
    ⨆ i, U.map (A i).toLinearMap
  have himage : Submodule.IsCloseTo f (Submodule.prodExt image β) Ttilde := hA hU
  have htrim := isCloseTo_prodExt_trimSubspace_of_reference_weighted hC hxi
    hf0 hepsilonRef0 (by positivity : 0 < a / 64)
    (stdOrthonormalBasis ℂ image)
    himage hTtildeRef hRefTtilde hRank
  exact htrim.of_le (Real.weighted_reference_trim_error_le_filter_add
    ha ha1 hf0 hf1 hepsilonRef0 hepsilonRef (by positivity) hbudget)

/-- \(k\) rounds of interleaved family application and collective trimming drive an
initial \((1 - a)\)-close subspace to \(1 / 400\)-closeness to `Ttilde` and \(3 / 200\)
(\(0.015\))-closeness to `Graw`, with dimension at most \(B^k \dim U\), under the
sharp single-base contraction condition \(B^6 \Delta \le 1 / 100000\) and quadratic
reference closeness \(\varepsilon_R \le a^2 / 16384\). Supporting ALVV,
arXiv:1602.08828v2, Figure fig:merge-prime, lines 1664–1673, and lines 1797–1813. -/
theorem isCloseTo_prodExt_familyTrimIterate_of_single_base [Fintype ι]
    {B k s m bRef : ℕ} {Delta epsilonRef xi : ℝ}
    {Graw Ttilde R : Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β))}
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (hcard : Fintype.card ι ≤ B)
    (hB : 2 ≤ B) (hk : 1 ≤ k) (hs : 1 ≤ s) (hBk : s ≤ B ^ k)
    (hDelta0 : 0 ≤ Delta) (hDelta : (B : ℝ) ^ 6 * Delta ≤ 1 / 100000)
    (hA : ∀ delta, 0 ≤ delta → delta < 1 →
      ∀ S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))),
      Submodule.IsCloseTo delta (Submodule.prodExt S β) Ttilde →
      Submodule.IsCloseTo (Delta * delta / (1 - delta + Delta * delta))
        (Submodule.prodExt (⨆ i, S.map (A i).toLinearMap) β) Ttilde)
    (C : ℕ → Finset V) (hC : Monotone C) (hxi : 0 < xi)
    (hepsilonRef0 : 0 ≤ epsilonRef)
    (hepsilonRef : epsilonRef ≤ (3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ))) ^ 2 / 16384)
    (hTtildeRef : Submodule.IsCloseTo epsilonRef Ttilde R)
    (hRefTtilde : Submodule.IsCloseTo epsilonRef R Ttilde)
    (hRank : ∀ t ∈ R, ∀ j < m,
      Matrix.schmidtRank (WithLp.ofLp (cutEnvVector (C j) t)) ≤ bRef)
    (hbudget : xi * Real.sqrt ((m : ℝ) * (bRef : ℝ)) ≤
      3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ)) / 256)
    (hTtildeRaw : Submodule.IsCloseTo (1 / 200) Ttilde Graw)
    (U : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))))
    (hU : Submodule.IsCloseTo (1 - 3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ)))
      (Submodule.prodExt U β) Ttilde) :
    Submodule.IsCloseTo (1 / 400)
      (Submodule.prodExt (familyTrimIterate C xi m A U k) β) Ttilde ∧
    Submodule.IsCloseTo (3 / 200)
      (Submodule.prodExt (familyTrimIterate C xi m A U k) β) Graw ∧
    Module.finrank ℂ (familyTrimIterate C xi m A U k) ≤ B ^ k * Module.finrank ℂ U := by
  let a : ℝ := 3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ))
  let u : ℕ → ℝ := Nat.rec (1 - a) (fun _ z ↦ Delta * z / (1 - z + Delta * z) + a / 16)
  obtain ⟨_hR, ha, haSmall, _hbetaSq, _hbeta, _hbudget, _hexit, _hcross⟩ :=
    Real.interleaved_single_base_stopping_bounds B k s Delta hB hk hs hBk hDelta0 hDelta
  have ha1 : a ≤ 1 := haSmall.trans (by norm_num)
  obtain ⟨huRange, huk⟩ := Real.interleaved_single_base_sequence_stops B k s Delta
    hB hk hs hBk hDelta0 hDelta u rfl (fun _ ↦ rfl)
  have hInd : ∀ j, Submodule.IsCloseTo (u j)
      (Submodule.prodExt (familyTrimIterate C xi m A U j) β) Ttilde := by
    intro j
    induction j with
    | zero => exact hU
    | succ j ih =>
      exact isCloseTo_prodExt_familyTrimStep_of_reference A ha ha1
        (huRange j).1 (huRange j).2 hDelta0 C hC hxi hepsilonRef0 hepsilonRef
        hTtildeRef hRefTtilde hRank hbudget (familyTrimIterate C xi m A U j) ih
        (hA (u j) (huRange j).1 (huRange j).2 _)
  have hTtilde : Submodule.IsCloseTo (1 / 400)
      (Submodule.prodExt (familyTrimIterate C xi m A U k) β) Ttilde :=
    (hInd k).of_le huk
  have hGraw : Submodule.IsCloseTo (3 / 200)
      (Submodule.prodExt (familyTrimIterate C xi m A U k) β) Graw := by
    simpa only [show (2 * ((1 / 400 : ℝ) + 1 / 200)) = 3 / 200 by norm_num] using
      hTtilde.trans hTtildeRaw (by norm_num)
  have hDim : Module.finrank ℂ (familyTrimIterate C xi m A U k) ≤
      B ^ k * Module.finrank ℂ U :=
    (finrank_familyTrimIterate_le C xi m A U k).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard k))
  exact ⟨hTtilde, hGraw, hDim⟩

/-- Specialization of `isCloseTo_prodExt_familyTrimIterate_of_single_base` to a
tensor-decomposed approximate ground-state projector \(K = \sum_i A_i \otimes B_i\) acting
on the transported target in \(\mathbb{C}^\sigma \otimes \mathbb{C}^\beta\), discharging
the sharp error-reduction premise through `Submodule.IsViable.map_of_tensor_decomposition_sharp`.
Supporting ALVV, arXiv:1602.08828v2, Lemma l:er, lines 597–622, and Figure fig:merge-prime,
lines 1664–1673. -/
theorem isCloseTo_prodExt_familyTrimIterate_of_tensor_decomposition_sharp
    [DecidableEq β] [Fintype ι]
    {B k s m bRef : ℕ} {Delta epsilonRef xi : ℝ}
    {Graw Ttilde R : Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β))}
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (Bop : ι → EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ β)
    (K : (EuclideanSpace ℂ (∀ v, Fin (n v)) ⊗[ℂ] EuclideanSpace ℂ β) →L[ℂ]
      (EuclideanSpace ℂ (∀ v, Fin (n v)) ⊗[ℂ] EuclideanSpace ℂ β))
    (hdec : K = ∑ i, TensorProduct.mapL (A i) (Bop i))
    (hcard : Fintype.card ι ≤ B)
    (hB : 2 ≤ B) (hk : 1 ≤ k) (hs : 1 ≤ s) (hBk : s ≤ B ^ k)
    (hDelta0 : 0 ≤ Delta) (hDelta : (B : ℝ) ^ 6 * Delta ≤ 1 / 100000)
    (hKT : ∀ t ∈ Ttilde.map
      (Submodule.euclideanTensorEquiv (∀ v, Fin (n v)) β).toLinearEquiv.toLinearMap,
      K t ∈ Ttilde.map
        (Submodule.euclideanTensorEquiv (∀ v, Fin (n v)) β).toLinearEquiv.toLinearMap)
    (hKTo : ∀ q ∈ (Ttilde.map
      (Submodule.euclideanTensorEquiv (∀ v, Fin (n v)) β).toLinearEquiv.toLinearMap)ᗮ,
      K q ∈ (Ttilde.map
        (Submodule.euclideanTensorEquiv (∀ v, Fin (n v)) β).toLinearEquiv.toLinearMap)ᗮ)
    (hlow : ∀ t ∈ Ttilde.map
      (Submodule.euclideanTensorEquiv (∀ v, Fin (n v)) β).toLinearEquiv.toLinearMap,
      ‖t‖ ≤ ‖K t‖)
    (hhigh : ∀ q ∈ (Ttilde.map
      (Submodule.euclideanTensorEquiv (∀ v, Fin (n v)) β).toLinearEquiv.toLinearMap)ᗮ,
      ‖K q‖ ^ 2 ≤ Delta * ‖q‖ ^ 2)
    (C : ℕ → Finset V) (hC : Monotone C) (hxi : 0 < xi)
    (hepsilonRef0 : 0 ≤ epsilonRef)
    (hepsilonRef : epsilonRef ≤ (3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ))) ^ 2 / 16384)
    (hTtildeRef : Submodule.IsCloseTo epsilonRef Ttilde R)
    (hRefTtilde : Submodule.IsCloseTo epsilonRef R Ttilde)
    (hRank : ∀ t ∈ R, ∀ j < m,
      Matrix.schmidtRank (WithLp.ofLp (cutEnvVector (C j) t)) ≤ bRef)
    (hbudget : xi * Real.sqrt ((m : ℝ) * (bRef : ℝ)) ≤
      3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ)) / 256)
    (hTtildeRaw : Submodule.IsCloseTo (1 / 200) Ttilde Graw)
    (U : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))))
    (hU : Submodule.IsCloseTo (1 - 3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ)))
      (Submodule.prodExt U β) Ttilde) :
    Submodule.IsCloseTo (1 / 400)
      (Submodule.prodExt (familyTrimIterate C xi m A U k) β) Ttilde ∧
    Submodule.IsCloseTo (3 / 200)
      (Submodule.prodExt (familyTrimIterate C xi m A U k) β) Graw ∧
    Module.finrank ℂ (familyTrimIterate C xi m A U k) ≤ B ^ k * Module.finrank ℂ U := by
  have hA : ∀ delta, 0 ≤ delta → delta < 1 →
      ∀ S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))),
      Submodule.IsCloseTo delta (Submodule.prodExt S β) Ttilde →
      Submodule.IsCloseTo (Delta * delta / (1 - delta + Delta * delta))
        (Submodule.prodExt (⨆ i, S.map (A i).toLinearMap) β) Ttilde := by
    intro delta hdelta0 hdelta1 S hS
    have hViable := (Submodule.isCloseTo_prodExt_iff_isViable S Ttilde).mp hS
    have hMap := (hViable.map_of_tensor_decomposition_sharp A Bop hdec
      hdelta0 hdelta1 hDelta0 hKT hKTo hlow hhigh).2
    exact (Submodule.isCloseTo_prodExt_iff_isViable _ Ttilde).mpr hMap
  exact isCloseTo_prodExt_familyTrimIterate_of_single_base A hcard hB hk hs hBk
    hDelta0 hDelta hA C hC hxi hepsilonRef0 hepsilonRef hTtildeRef hRefTtilde
    hRank hbudget hTtildeRaw U hU

end DeterministicViability

end Entropy

end
