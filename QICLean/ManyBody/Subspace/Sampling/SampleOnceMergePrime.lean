/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Subspace.Sampling.InterleavedFamilyTrimming
public import QICLean.ManyBody.Subspace.RegionalTensorMerge
public import QICLean.Probability.Sampling.ViableSubspaceSampleOrFull
public import QICLean.Probability.Sampling.RankUnitaryProductHaar
import QICLean.Probability.Measure.AdaptiveSamplingProbability
import QICLean.Analysis.Parameter.ViableNodeSamplingParameters
import QICLean.Analysis.Parameter.InterleavedTrimmingIteration
import QICLean.Probability.Measurable.ViableSubspaceTensorProjectionMeasurable

/-!
# Sample-once interleaved merge procedure (Figure fig:merge-prime)

Formalizes the abstract sample-once merge of ALVV, arXiv:1602.08828v2,
Figure fig:merge-prime, lines 1664–1673, and lines 1777–1817: form the regional
tensor merge \(W\) on disjoint regions \(A, B\), draw one Haar-random
\(\min(s, \dim W)\)-dimensional subspace \(W'\), and run \(k\) deterministic rounds of
`familyTrimIterate`.

**Local fix (ALVV16 Fig. fig:merge-prime):** The formalized abstract sample-once
procedure incorporates six local fixes documented in
`docs/paper-gaps/alvv16_bootstrap_constants.tex`: (1) recursive update
\(V_{j+1} = \operatorname{Trim}_\xi(\operatorname{span}_i F_i V_j)\) in place of the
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
-/

@[expose] public section

open MeasureTheory Module
open scoped TensorProduct InnerProductSpace Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace Entropy

/-- The uniform sample size \(s = \lceil 4096 r (1 + \log r + \log D + \log(1 / \beta)) \rceil\)
chosen before all merge inputs. Supporting ALVV, arXiv:1602.08828v2, merge analysis,
lines 1777–1817, with the corrected complex sphere-net exponent. -/
def uniformMergeSampleSize (D r : ℕ) (beta : ℝ) : ℕ :=
  Nat.ceil (4096 * (r : ℝ) *
    (1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)))

private theorem randomSubspace_map_linearIsometryEquiv
    {M M' ι : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    [NormedAddCommGroup M'] [InnerProductSpace ℂ M'] [FiniteDimensional ℂ M']
    [Fintype ι] [DecidableEq ι] {W : Submodule ℂ M} (b : OrthonormalBasis ι ℂ W)
    (I : M ≃ₗᵢ[ℂ] M') (A : Finset ι) (U : Matrix.unitaryGroup ι ℂ) :
    Submodule.randomSubspace (b.map (LinearIsometryEquiv.submoduleMap W I)) A U =
      (Submodule.randomSubspace b A U).map I.toLinearMap := by
  have hEmb : (Submodule.basisEmbedding (b.map (LinearIsometryEquiv.submoduleMap W I))).toLinearMap
      = I.toLinearMap.comp (Submodule.basisEmbedding b).toLinearMap := by ext x; rfl
  simp only [Submodule.randomSubspace, hEmb, Submodule.map_comp]

private theorem map_range_projectionMatrix_reindex {σ : Type*} [Fintype σ] [DecidableEq σ]
    {d : ℕ} (e : Fin d ≃ σ) (W : Submodule ℂ (EuclideanSpace ℂ σ)) :
    let P := ((Matrix.toEuclideanCLM (n := σ) (𝕜 := ℂ)).symm W.starProjection).reindex
      e.symm e.symm
    P.rank = Module.finrank ℂ W ∧
    (Matrix.toEuclideanLin P).range.map
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap = W := by
  intro P
  let I := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hproj : P = (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm
      (W.map I.symm.toLinearMap).starProjection := by
    simpa only [P, I, LinearIsometryEquiv.piLpCongrLeft_symm] using
      (Submodule.projectionMatrix_map_piLpCongrLeft e.symm W).symm
  have hrange : (Matrix.toEuclideanLin P).range = W.map I.symm.toLinearMap := by
    rw [hproj]
    change ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) ((Matrix.toEuclideanCLM (n := Fin d)
      (𝕜 := ℂ)).symm (W.map I.symm.toLinearMap).starProjection)).toLinearMap.range = _
    rw [StarAlgEquiv.apply_symm_apply, Submodule.range_starProjection]
  have hmap : (Matrix.toEuclideanLin P).range.map I.toLinearMap = W := by
    rw [hrange, ← Submodule.map_comp]
    have hid : I.toLinearMap.comp I.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ I.apply_symm_apply x
    rw [hid, Submodule.map_id]
  have hdim := Module.finrank_eq_card_basis (Matrix.rangeOrthonormalBasis ⟨P, rfl⟩).toBasis
  rw [hrange, I.symm.toLinearEquiv.finrank_map_eq] at hdim
  exact ⟨by simpa only [Fintype.card_fin] using hdim.symm, hmap⟩

private theorem uniformMergeSampleSize_bounds {D r Q rT : ℕ} {beta : ℝ}
    (hD : 2 ≤ D) (hr : 1 ≤ r) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
    (hrT : rT ≤ r) (hQ : Q ≤ D ^ 12 * (uniformMergeSampleSize D r beta) ^ 6) :
    let s := uniformMergeSampleSize D r beta
    let L := 1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
    2 ≤ s ∧ (s : ℝ) ≤ 4097 * (r : ℝ) * L ∧
      (if Q ≤ s then 0 else
        (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * Q))) ^ (2 * rT) * Q *
          Real.exp (-(s / 16 : ℝ))) ≤ beta := by
  intro s L
  obtain ⟨_, hssize, htail, hfail⟩ := Real.viable_node_uniform_sampling_size hD hr hbeta hbeta1
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hL : 1 ≤ L := by
    have h1 := Real.log_nonneg hrR
    have h2 := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D) : (1 : ℝ) ≤ D)
    have h3 := Real.log_nonneg ((le_div_iff₀ hbeta).mpr (by simpa only [one_mul] using hbeta1))
    dsimp only [L]; linarith only [h1, h2, h3]
  have hs2 : 2 ≤ s := by
    have h2 : (2 : ℝ) ≤ 4096 * (r : ℝ) * L := by nlinarith only [hrR, hL]
    dsimp only [s, uniformMergeSampleSize]
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hetaLe :
      (if Q ≤ s then 0 else
        (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * Q))) ^ (2 * rT) * Q *
          Real.exp (-(s / 16 : ℝ))) ≤
      (if Q ≤ s then 0 else
        (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * Q))) ^ (2 * r) * Q *
          Real.exp (-(s / 16 : ℝ))) := by
    by_cases hfull : Q ≤ s
    · simp only [ite_eq_left hfull, le_refl]
    · simp only [ite_eq_right hfull]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
          (Nat.mul_le_mul_left 2 hrT)) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  exact ⟨hs2, hssize, (hetaLe.trans (hfail Q hQ)).trans htail⟩

section FixedInputSampleOnce

variable {V β ι : Type*} [Fintype V] [DecidableEq V] [Fintype β] {n : V → ℕ}

/-- Sample once from a fixed \(q\)-dimensional subspace \(W\) using orthonormal basis \(b\)
and Haar unitary \(U\), keeping \(\min(s, q)\) coordinates, then apply \(k\) rounds of
`familyTrimIterate`. Supporting ALVV, arXiv:1602.08828v2, Figure fig:merge-prime,
lines 1664–1673. -/
def sampleOnceInterleavedTrim {q : ℕ} (C : ℕ → Finset V) (xi : ℝ) (m k s : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    {W : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))}
    (b : OrthonormalBasis (Fin q) ℂ W) (U : Matrix.unitaryGroup (Fin q) ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))) :=
  familyTrimIterate C xi m A (Submodule.randomSubspace b (Submodule.sampleIndices s q) U) k

/-- Fixed-input Borel Haar event for `sampleOnceInterleavedTrim` (including \(q = 0\)):
unconditional dimension at most \(B^k \min(s, q)\) and cutwise Schmidt ranks at most
\(B^k s / \xi^2\), with \(1 / 400\)-closeness to `Ttilde` and \(3 / 200\)-closeness to
`Graw` outside a complement of Haar measure at most the corrected sampling bound.
Supporting ALVV, arXiv:1602.08828v2, Figure fig:merge-prime, lines 1664–1673,
and lines 1777–1813. -/
theorem exists_measurable_sampleOnceInterleavedTrim_event [Fintype ι]
    {B k s q m bRef : ℕ} {Delta epsilonRef xi : ℝ}
    {Graw Ttilde R : Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β))}
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (hcard : Fintype.card ι ≤ B) (hB : 2 ≤ B) (hk : 1 ≤ k) (hs : 1 ≤ s) (hBk : s ≤ B ^ k)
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
    {W : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v)))}
    (b : OrthonormalBasis (Fin q) ℂ W) (hq : q ≤ (B ^ k * s) ^ 2)
    (hW : Submodule.IsCloseTo (1 / 4) (Submodule.prodExt W β) Ttilde) :
    let eta : ℝ := if q ≤ s then 0 else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * q))) ^
        (2 * Module.finrank ℂ Ttilde) * q * Real.exp (-(s / 16 : ℝ))
    (∀ U, Module.finrank ℂ (sampleOnceInterleavedTrim C xi m k s A b U) ≤ B ^ k * min s q ∧
      ∃ (t : ℕ) (v : Fin t → EuclideanSpace ℂ (∀ v, Fin (n v))),
        t ≤ B ^ k * min s q ∧
        Submodule.span ℂ (Set.range v) = sampleOnceInterleavedTrim C xi m k s A b U ∧
        ∀ i c, c < m →
          (Matrix.schmidtRank (WithLp.ofLp (ManyBody.cutVector (C c) (v i))) : ℝ) ≤
            ((B ^ k * s : ℕ) : ℝ) / xi ^ 2) ∧
    ∃ Good : Set (Matrix.unitaryGroup (Fin q) ℂ),
      MeasurableSet Good ∧ Matrix.unitaryHaar (Fin q) Goodᶜ ≤ ENNReal.ofReal eta ∧
      1 - ENNReal.ofReal eta ≤ Matrix.unitaryHaar (Fin q) Good ∧
      ∀ U ∈ Good,
        Submodule.IsCloseTo (1 / 400)
          (Submodule.prodExt (sampleOnceInterleavedTrim C xi m k s A b U) β) Ttilde ∧
        Submodule.IsCloseTo (3 / 200)
          (Submodule.prodExt (sampleOnceInterleavedTrim C xi m k s A b U) β) Graw := by
  classical
  intro eta
  let a : ℝ := 3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ))
  refine ⟨fun U ↦ ?_, ?_⟩
  · let S0 := Submodule.randomSubspace b (Submodule.sampleIndices s q) U
    have hpow : Fintype.card ι ^ k * Module.finrank ℂ S0 ≤ B ^ k * min s q := by
      rw [Submodule.finrank_randomSubspace, Submodule.card_sampleIndices]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard k)
    obtain ⟨t, v, ht, hspan, hrank⟩ :=
      exists_spanning_schmidtRank_familyTrimIterate_succ C hC hxi m A S0 hk
    have hle : Fintype.card ι ^ k * Module.finrank ℂ S0 ≤ B ^ k * s :=
      hpow.trans (Nat.mul_le_mul_left _ (Nat.min_le_left s q))
    exact ⟨(finrank_familyTrimIterate_le C xi m A S0 k).trans hpow,
      t, v, ht.trans hpow, hspan, fun i c hc ↦ (hrank i c hc).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg xi))⟩
  · obtain ⟨_, _, haSmall, _, _, _, _, _⟩ :=
      Real.interleaved_single_base_stopping_bounds B k s Delta hB hk hs hBk hDelta0 hDelta
    have hStep : ∀ U, Submodule.IsCloseTo (1 - a)
        (Submodule.prodExt
          (Submodule.randomSubspace b (Submodule.sampleIndices s q) U) β) Ttilde →
        Submodule.IsCloseTo (1 / 400)
          (Submodule.prodExt (sampleOnceInterleavedTrim C xi m k s A b U) β) Ttilde ∧
        Submodule.IsCloseTo (3 / 200)
          (Submodule.prodExt (sampleOnceInterleavedTrim C xi m k s A b U) β) Graw :=
      fun U hS ↦ by
        obtain ⟨h1, h2, _⟩ := isCloseTo_prodExt_familyTrimIterate_of_single_base A hcard
          hB hk hs hBk hDelta0 hDelta hA C hC hxi hepsilonRef0 hepsilonRef
          hTtildeRef hRefTtilde hRank hbudget hTtildeRaw _ hS
        exact ⟨h1, h2⟩
    by_cases hfull : q ≤ s
    · refine ⟨Set.univ, MeasurableSet.univ, by simp [eta, hfull], by simp [eta, hfull],
        fun U _ ↦ hStep U ?_⟩
      rw [Submodule.randomSubspace_eq_of_card_eq b _ (by simp [Nat.min_eq_right hfull]) U]
      exact hW.of_le (by linarith only [haSmall])
    · have hTdim := (Submodule.euclideanTensorEquiv
        (∀ v, Fin (n v)) β).toLinearEquiv.finrank_map_eq Ttilde
      obtain ⟨Good, hGood, hBad, hSucc, hOnGood⟩ :=
        Submodule.exists_measurable_randomSubspace_min_event
          b s ((Submodule.isCloseTo_prodExt_iff_isViable W Ttilde).mp hW) (by norm_num)
      refine ⟨Good, hGood, by simpa only [eta, ite_eq_right hfull, hTdim] using hBad,
        by simpa only [eta, ite_eq_right hfull, hTdim] using hSucc, fun U hU ↦ ?_⟩
      have hoverlap := Real.single_base_sample_overlap_lower (B := B) (k := k) (by omega) hq
      exact hStep U ((Submodule.isCloseTo_prodExt_iff_isViable _ Ttilde).mpr
        ((hOnGood U hU).of_le (by dsimp only [a]; linarith only [hoverlap])))

end FixedInputSampleOnce

section CanonicalSampleOnce

variable {V β ι : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ} {d : ℕ}

/-- Canonical coordinate-chart version of `sampleOnceInterleavedTrim`. Supporting ALVV,
arXiv:1602.08828v2, Figure fig:merge-prime, lines 1664–1673. -/
def canonicalSampleOnceInterleavedTrim
    (e : Fin d ≃ (∀ v, Fin (n v))) (C : ℕ → Finset V) (xi : ℝ) (m k s : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (P : Matrix (Fin d) (Fin d) ℂ) (U : Matrix.rankUnitaryProduct d) :
    Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))) :=
  familyTrimIterate C xi m A
    ((Matrix.randomRangeSubspace P s U).map
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap) k

/-- Joint Borel measurability of the ambient orthogonal projection of
`canonicalSampleOnceInterleavedTrim`. Auxiliary to ALVV, arXiv:1602.08828v2,
Figure fig:merge-prime, lines 1664–1673. -/
theorem measurable_projectionMatrix_canonicalSampleOnceInterleavedTrim [Finite ι]
    (e : Fin d ≃ (∀ v, Fin (n v))) (C : ℕ → Finset V) (xi : ℝ) (m k s : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v))) :
    Measurable (fun p : Matrix (Fin d) (Fin d) ℂ × Matrix.rankUnitaryProduct d ↦
      (Matrix.toEuclideanCLM (n := (∀ v, Fin (n v))) (𝕜 := ℂ)).symm
        (canonicalSampleOnceInterleavedTrim e C xi m k s A p.1 p.2).starProjection) := by
  unfold canonicalSampleOnceInterleavedTrim
  have hsample := Submodule.measurable_projectionMatrix_map_piLpCongrLeft e
    (fun p : Matrix (Fin d) (Fin d) ℂ × Matrix.rankUnitaryProduct d ↦
      Matrix.randomRangeSubspace p.1 s p.2)
    (Matrix.measurable_randomRangeSubspace_projection s)
  exact measurable_projectionMatrix_familyTrimIterate C xi m A _ hsample k

/-- Joint Borel measurability of the true closeness event of
`canonicalSampleOnceInterleavedTrim`. Auxiliary to ALVV, arXiv:1602.08828v2,
Definition d:vs, lines 433–440, and Figure fig:merge-prime, lines 1664–1673. -/
theorem measurableSet_isCloseTo_prodExt_canonicalSampleOnceInterleavedTrim
    [Fintype β] [Finite ι]
    (e : Fin d ≃ (∀ v, Fin (n v))) (C : ℕ → Finset V) (xi : ℝ) (m k s : ℕ)
    (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ]
      EuclideanSpace ℂ (∀ v, Fin (n v)))
    (delta : ℝ) (T : Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β))) :
    MeasurableSet {p : Matrix (Fin d) (Fin d) ℂ × Matrix.rankUnitaryProduct d |
      Submodule.IsCloseTo delta
        (Submodule.prodExt (canonicalSampleOnceInterleavedTrim e C xi m k s A p.1 p.2) β) T} := by
  classical
  let S := fun p : Matrix (Fin d) (Fin d) ℂ × Matrix.rankUnitaryProduct d ↦
    canonicalSampleOnceInterleavedTrim e C xi m k s A p.1 p.2
  have h := Submodule.measurableSet_isViable_of_measurable_projectionMatrix S
    (measurable_projectionMatrix_canonicalSampleOnceInterleavedTrim e C xi m k s A)
    delta (T.map (Submodule.euclideanTensorEquiv (∀ v, Fin (n v)) β).toLinearEquiv.toLinearMap)
  convert h using 1; ext p; exact Submodule.isCloseTo_prodExt_iff_isViable (S p) T

section CanonicalSampleOnceProbability

variable [Fintype β] [Fintype ι] {B k m bRef : ℕ} {Delta epsilonRef xi : ℝ}
  {Graw Ttilde R : Submodule ℂ (EuclideanSpace ℂ ((∀ v, Fin (n v)) × β))}
  (e : Fin d ≃ (∀ v, Fin (n v)))
  (A : ι → EuclideanSpace ℂ (∀ v, Fin (n v)) →L[ℂ] EuclideanSpace ℂ (∀ v, Fin (n v)))
  (hcard : Fintype.card ι ≤ B) (hB : 2 ≤ B) (hk : 1 ≤ k)
  (hDelta0 : 0 ≤ Delta) (hDelta : (B : ℝ) ^ 6 * Delta ≤ 1 / 100000)
  (hA : ∀ delta, 0 ≤ delta → delta < 1 →
    ∀ S : Submodule ℂ (EuclideanSpace ℂ (∀ v, Fin (n v))),
    Submodule.IsCloseTo delta (Submodule.prodExt S β) Ttilde →
    Submodule.IsCloseTo (Delta * delta / (1 - delta + Delta * delta))
      (Submodule.prodExt (⨆ i, S.map (A i).toLinearMap) β) Ttilde)
  (C : ℕ → Finset V) (hC : Monotone C) (hxi : 0 < xi) (hepsilonRef0 : 0 ≤ epsilonRef)
  (hTtildeRef : Submodule.IsCloseTo epsilonRef Ttilde R)
  (hRefTtilde : Submodule.IsCloseTo epsilonRef R Ttilde)
  (hRank : ∀ t ∈ R, ∀ j < m, Matrix.schmidtRank (WithLp.ofLp (cutEnvVector (C j) t)) ≤ bRef)
  (hTtildeRaw : Submodule.IsCloseTo (1 / 200) Ttilde Graw)
  (P : Matrix (Fin d) (Fin d) ℂ)
  (hW : Submodule.IsCloseTo (1 / 4) (Submodule.prodExt ((Matrix.toEuclideanLin P).range.map
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap) β) Ttilde)

include hcard hB hk hDelta0 hDelta hA hC hxi hepsilonRef0 hTtildeRef hRefTtilde hRank
  hTtildeRaw hW

/-- True Borel failure-event measure for `canonicalSampleOnceInterleavedTrim` under
`Matrix.rankUnitaryHaar d`, with unconditional dimension and cutwise Schmidt-rank
bounds for every seed. Supporting ALVV, arXiv:1602.08828v2, Figure fig:merge-prime,
lines 1664–1673, and lines 1777–1813. -/
theorem rankUnitaryHaar_not_isCloseTo_canonicalSampleOnceInterleavedTrim_le
    {s : ℕ} (hs : 1 ≤ s) (hBk : s ≤ B ^ k)
    (hepsilonRef : epsilonRef ≤ (3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ))) ^ 2 / 16384)
    (hbudget : xi * Real.sqrt ((m : ℝ) * (bRef : ℝ)) ≤
      3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ)) / 256)
    (hP : P.rank ≤ (B ^ k * s) ^ 2) :
    let eta : ℝ := if P.rank ≤ s then 0 else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * P.rank))) ^
        (2 * Module.finrank ℂ Ttilde) * P.rank * Real.exp (-(s / 16 : ℝ))
    (∀ U, Module.finrank ℂ (canonicalSampleOnceInterleavedTrim e C xi m k s A P U) ≤
        B ^ k * min s P.rank ∧
      ∃ (t : ℕ) (v : Fin t → EuclideanSpace ℂ (∀ v, Fin (n v))),
        t ≤ B ^ k * min s P.rank ∧
        Submodule.span ℂ (Set.range v) =
          canonicalSampleOnceInterleavedTrim e C xi m k s A P U ∧
        ∀ i c, c < m →
          (Matrix.schmidtRank (WithLp.ofLp (ManyBody.cutVector (C c) (v i))) : ℝ) ≤
            ((B ^ k * s : ℕ) : ℝ) / xi ^ 2) ∧
    Matrix.rankUnitaryHaar d
      {U | ¬ (Submodule.IsCloseTo (1 / 400)
          (Submodule.prodExt (canonicalSampleOnceInterleavedTrim e C xi m k s A P U) β)
          Ttilde ∧
        Submodule.IsCloseTo (3 / 200)
          (Submodule.prodExt (canonicalSampleOnceInterleavedTrim e C xi m k s A P U) β)
          Graw)} ≤
      ENNReal.ofReal eta := by
  intro eta
  let I := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let b0 := Matrix.rangeOrthonormalBasis ⟨P, rfl⟩
  let b : OrthonormalBasis (Fin P.rank) ℂ ((Matrix.toEuclideanLin P).range.map I.toLinearMap) :=
    b0.map (LinearIsometryEquiv.submoduleMap (Matrix.toEuclideanLin P).range I)
  let eval : Matrix.rankUnitaryProduct d → Matrix.unitaryGroup (Fin P.rank) ℂ :=
    fun U ↦ U ⟨P.rank, Nat.lt_succ_of_le P.rank_le_width⟩
  have hEq (U : Matrix.rankUnitaryProduct d) :
      canonicalSampleOnceInterleavedTrim e C xi m k s A P U =
        sampleOnceInterleavedTrim C xi m k s A b (eval U) := by
    unfold canonicalSampleOnceInterleavedTrim sampleOnceInterleavedTrim
    congr 1
    exact (randomSubspace_map_linearIsometryEquiv b0 I (Submodule.sampleIndices s P.rank)
      (eval U)).symm
  obtain ⟨hUncond0, Good, _, hBad, _, hOnGood⟩ :=
    exists_measurable_sampleOnceInterleavedTrim_event A hcard hB hk hs hBk
      hDelta0 hDelta hA C hC hxi hepsilonRef0 hepsilonRef hTtildeRef hRefTtilde
      hRank hbudget hTtildeRaw b hP hW
  refine ⟨fun U ↦ by rw [hEq U]; exact hUncond0 (eval U), ?_⟩
  have hSub :
      {U : Matrix.rankUnitaryProduct d | ¬ (Submodule.IsCloseTo (1 / 400)
          (Submodule.prodExt (canonicalSampleOnceInterleavedTrim e C xi m k s A P U) β)
          Ttilde ∧
        Submodule.IsCloseTo (3 / 200)
          (Submodule.prodExt (canonicalSampleOnceInterleavedTrim e C xi m k s A P U) β)
          Graw)} ⊆
      eval ⁻¹' Goodᶜ := fun U hU hGoodU ↦ by
    apply hU; rw [hEq U]; exact hOnGood (eval U) hGoodU
  exact (measure_mono hSub).trans (((Matrix.measurePreserving_rankUnitary_eval d
    ⟨P.rank, Nat.lt_succ_of_le P.rank_le_width⟩).measure_preimage_le _).trans hBad)

/-- Uniform-\(s\) specialization via `Real.viable_node_uniform_sampling_size`: setting
\(s\) to `uniformMergeSampleSize D r beta` bounds the true failure measure by \(\beta\) for
every input matrix \(P\) with \(\operatorname{rank} P \le (B^k s)^2\) and
\(\operatorname{rank} P \le D^{12} s^6\). Supporting ALVV, arXiv:1602.08828v2,
Figure fig:merge-prime, lines 1664–1673, and lines 1777–1817. -/
theorem rankUnitaryHaar_not_isCloseTo_canonicalSampleOnceInterleavedTrim_uniform_le
    {D r s : ℕ} {beta : ℝ}
    (hD : 2 ≤ D) (hr : 1 ≤ r) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
    (hsEq : s = uniformMergeSampleSize D r beta) (hBk : s ≤ B ^ k)
    (hepsilonRef : epsilonRef ≤ (3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ))) ^ 2 / 16384)
    (hbudget : xi * Real.sqrt ((m : ℝ) * (bRef : ℝ)) ≤
      3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ)) / 256)
    (hTdim : Module.finrank ℂ Ttilde ≤ r)
    (hP : P.rank ≤ (B ^ k * s) ^ 2) (hPpoly : P.rank ≤ D ^ 12 * s ^ 6) :
    let L := 1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta)
    2 ≤ s ∧ (s : ℝ) ≤ 4097 * (r : ℝ) * L ∧
    Matrix.rankUnitaryHaar d
      {U | ¬ (Submodule.IsCloseTo (1 / 400)
          (Submodule.prodExt (canonicalSampleOnceInterleavedTrim e C xi m k s A P U) β) Ttilde ∧
        Submodule.IsCloseTo (3 / 200)
          (Submodule.prodExt (canonicalSampleOnceInterleavedTrim e C xi m k s A P U) β) Graw)} ≤
      ENNReal.ofReal beta := by
  subst hsEq; intro L
  obtain ⟨hs2, hssize, heta⟩ := uniformMergeSampleSize_bounds hD hr hbeta hbeta1 hTdim hPpoly
  exact ⟨hs2, hssize, (rankUnitaryHaar_not_isCloseTo_canonicalSampleOnceInterleavedTrim_le
    e A hcard hB hk hDelta0 hDelta hA C hC hxi hepsilonRef0 hTtildeRef hRefTtilde hRank
    hTtildeRaw P hW (by omega) hBk hepsilonRef hbudget hP).2.trans
      (ENNReal.ofReal_le_ofReal heta)⟩

end CanonicalSampleOnceProbability

end CanonicalSampleOnce

section RegionalMergePrime

variable {V ι : Type*} [DecidableEq V]

/-- Full abstract Figure fig:merge-prime on disjoint regions \(A, B\): compose
`regionTensorMerge`, one canonical Haar sample in chart \(e\), and \(k\) rounds of
`familyTrimIterate`. Supporting ALVV, arXiv:1602.08828v2, Figure fig:merge-prime,
lines 1664–1673. -/
def canonicalRegionalMergePrime {q d : ℕ}
    (A B : Finset V) (h : Disjoint A B) (e : Fin d ≃ (↥(A ∪ B) → Fin q))
    (C : ℕ → Finset ↥(A ∪ B)) (xi : ℝ) (m k s : ℕ)
    (F : ι → EuclideanSpace ℂ (↥(A ∪ B) → Fin q) →L[ℂ]
      EuclideanSpace ℂ (↥(A ∪ B) → Fin q))
    (V1 : Submodule ℂ (EuclideanSpace ℂ (A → Fin q)))
    (V2 : Submodule ℂ (EuclideanSpace ℂ (B → Fin q)))
    (U : Matrix.rankUnitaryProduct d) :
    Submodule ℂ (EuclideanSpace ℂ (↥(A ∪ B) → Fin q)) :=
  let P := ((Matrix.toEuclideanCLM (n := (↥(A ∪ B) → Fin q)) (𝕜 := ℂ)).symm
    (regionTensorMerge q A B h V1 V2).starProjection).reindex e.symm e.symm
  canonicalSampleOnceInterleavedTrim e C xi m k s F P U

/-- Unconditional dimension at most \(B^k s\) and recorded-generator cutwise Schmidt ranks
at most \(B^k s / \xi^2\) for `canonicalRegionalMergePrime` on every child pair and seed.
Supporting ALVV, arXiv:1602.08828v2, Lemma lem:trimming, lines 660–697, and
Figure fig:merge-prime, lines 1664–1673. -/
theorem finrank_and_schmidtRank_canonicalRegionalMergePrime [Fintype ι] {q d B m k s : ℕ}
    (A B' : Finset V) (h : Disjoint A B') (e : Fin d ≃ (↥(A ∪ B') → Fin q))
    (C : ℕ → Finset ↥(A ∪ B')) (hC : Monotone C) {xi : ℝ} (hxi : 0 < xi)
    (F : ι → EuclideanSpace ℂ (↥(A ∪ B') → Fin q) →L[ℂ]
      EuclideanSpace ℂ (↥(A ∪ B') → Fin q))
    (hcard : Fintype.card ι ≤ B) (hk : 1 ≤ k)
    (V1 : Submodule ℂ (EuclideanSpace ℂ (A → Fin q)))
    (V2 : Submodule ℂ (EuclideanSpace ℂ (B' → Fin q)))
    (U : Matrix.rankUnitaryProduct d) :
    Module.finrank ℂ (canonicalRegionalMergePrime A B' h e C xi m k s F V1 V2 U) ≤ B ^ k * s ∧
      ∃ (t : ℕ) (v : Fin t → EuclideanSpace ℂ (↥(A ∪ B') → Fin q)),
        t ≤ B ^ k * s ∧
        Submodule.span ℂ (Set.range v) =
          canonicalRegionalMergePrime A B' h e C xi m k s F V1 V2 U ∧
        ∀ i c, c < m →
          (Matrix.schmidtRank (WithLp.ofLp (ManyBody.cutVector (C c) (v i))) : ℝ) ≤
            ((B ^ k * s : ℕ) : ℝ) / xi ^ 2 := by
  let P := ((Matrix.toEuclideanCLM (n := (↥(A ∪ B') → Fin q)) (𝕜 := ℂ)).symm
    (regionTensorMerge q A B' h V1 V2).starProjection).reindex e.symm e.symm
  let S0 := (Matrix.randomRangeSubspace P s U).map
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap
  have hpow : Fintype.card ι ^ k * Module.finrank ℂ S0 ≤ B ^ k * s :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hcard k)
      (Matrix.finrank_map_randomRangeSubspace_le P s U _)
  obtain ⟨t, v, ht, hspan, hrank⟩ :=
    exists_spanning_schmidtRank_familyTrimIterate_succ C hC hxi m F S0 hk
  exact ⟨(finrank_familyTrimIterate_le C xi m F S0 k).trans hpow,
    t, v, ht.trans hpow, hspan, fun i c hc ↦ (hrank i c hc).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hpow) (sq_nonneg xi))⟩

/-- Joint Borel measurability of the ambient orthogonal projection of
`canonicalRegionalMergePrime` in Borel child subspaces and a measurable Haar seed.
Auxiliary to ALVV, arXiv:1602.08828v2, Figure fig:merge-prime, lines 1664–1673. -/
theorem measurable_projectionMatrix_canonicalRegionalMergePrime
    {X : Type*} [MeasurableSpace X] [Finite ι] {q d : ℕ}
    (A B : Finset V) (h : Disjoint A B) (e : Fin d ≃ (↥(A ∪ B) → Fin q))
    (C : ℕ → Finset ↥(A ∪ B)) (xi : ℝ) (m k s : ℕ)
    (F : ι → EuclideanSpace ℂ (↥(A ∪ B) → Fin q) →L[ℂ]
      EuclideanSpace ℂ (↥(A ∪ B) → Fin q))
    (V1 : X → Submodule ℂ (EuclideanSpace ℂ (A → Fin q)))
    (V2 : X → Submodule ℂ (EuclideanSpace ℂ (B → Fin q)))
    (U : X → Matrix.rankUnitaryProduct d)
    (hV1 : Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := A → Fin q) (𝕜 := ℂ)).symm
      (V1 x).starProjection))
    (hV2 : Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := B → Fin q) (𝕜 := ℂ)).symm
      (V2 x).starProjection))
    (hU : Measurable U) :
    Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := ↥(A ∪ B) → Fin q) (𝕜 := ℂ)).symm
      (canonicalRegionalMergePrime A B h e C xi m k s F (V1 x) (V2 x) (U x)).starProjection) := by
  have hmerge := measurable_projectionMatrix_regionTensorMerge q A B h V1 V2 hV1 hV2
  have hreindex :
      Continuous (fun M : Matrix (↥(A ∪ B) → Fin q) (↥(A ∪ B) → Fin q) ℂ ↦
        M.reindex e.symm e.symm) := by fun_prop
  let input : X → Matrix (Fin d) (Fin d) ℂ × Matrix.rankUnitaryProduct d := fun x ↦
    (((Matrix.toEuclideanCLM (n := ↥(A ∪ B) → Fin q) (𝕜 := ℂ)).symm
      (regionTensorMerge q A B h (V1 x) (V2 x)).starProjection).reindex e.symm e.symm, U x)
  have hinput : Measurable input := (hreindex.measurable.comp hmerge).prodMk hU
  change Measurable
    ((fun p : Matrix (Fin d) (Fin d) ℂ × Matrix.rankUnitaryProduct d ↦
      (Matrix.toEuclideanCLM (n := ↥(A ∪ B) → Fin q) (𝕜 := ℂ)).symm
        (canonicalSampleOnceInterleavedTrim e C xi m k s F p.1 p.2).starProjection) ∘ input)
  exact (measurable_projectionMatrix_canonicalSampleOnceInterleavedTrim e C xi m k s F).comp
    (f := input) hinput

/-- Joint Borel measurability of the regional viability event of
`canonicalRegionalMergePrime`. Auxiliary to ALVV, arXiv:1602.08828v2,
Definition d:vs, lines 433–440, and Figure fig:merge-prime, lines 1664–1673. -/
theorem measurableSet_isViable_canonicalRegionalMergePrime
    [Fintype V] {X : Type*} [MeasurableSpace X] [Finite ι] {q d : ℕ}
    (A B : Finset V) (h : Disjoint A B) (e : Fin d ≃ (↥(A ∪ B) → Fin q))
    (C : ℕ → Finset ↥(A ∪ B)) (xi : ℝ) (m k s : ℕ)
    (F : ι → EuclideanSpace ℂ (↥(A ∪ B) → Fin q) →L[ℂ]
      EuclideanSpace ℂ (↥(A ∪ B) → Fin q))
    (V1 : X → Submodule ℂ (EuclideanSpace ℂ (A → Fin q)))
    (V2 : X → Submodule ℂ (EuclideanSpace ℂ (B → Fin q)))
    (U : X → Matrix.rankUnitaryProduct d)
    (hV1 : Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := A → Fin q) (𝕜 := ℂ)).symm
      (V1 x).starProjection))
    (hV2 : Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := B → Fin q) (𝕜 := ℂ)).symm
      (V2 x).starProjection))
    (hU : Measurable U) (delta : ℝ)
    (Graw : Submodule ℂ (EuclideanSpace ℂ (V → Fin q))) :
    MeasurableSet {x : X | Submodule.IsViable delta
      (canonicalRegionalMergePrime A B h e C xi m k s F (V1 x) (V2 x) (U x))
      (Graw.map (regionTensorCoordinates q (A ∪ B)).toLinearEquiv.toLinearMap)} :=
  Submodule.measurableSet_isViable_of_measurable_projectionMatrix _
    (measurable_projectionMatrix_canonicalRegionalMergePrime A B h e C xi m k s F
      V1 V2 U hV1 hV2 hU)
    delta (Graw.map (regionTensorCoordinates q (A ∪ B)).toLinearEquiv.toLinearMap)

section RegionalMergePrimeProbability

variable [Fintype V] [Fintype ι] {q d m bRef : ℕ} {Delta epsilonRef xi : ℝ}
  (A B' : Finset V) (h : Disjoint A B') (e : Fin d ≃ (↥(A ∪ B') → Fin q))
  (Graw : Submodule ℂ (EuclideanSpace ℂ (V → Fin q)))
  (Ttilde R : Submodule ℂ
    (EuclideanSpace ℂ ((↥(A ∪ B') → Fin q) × ({v // v ∉ A ∪ B'} → Fin q))))
  (F : ι → EuclideanSpace ℂ (↥(A ∪ B') → Fin q) →L[ℂ]
    EuclideanSpace ℂ (↥(A ∪ B') → Fin q))
  (hDelta0 : 0 ≤ Delta)
  (hF : ∀ delta, 0 ≤ delta → delta < 1 →
    ∀ S : Submodule ℂ (EuclideanSpace ℂ (↥(A ∪ B') → Fin q)),
    Submodule.IsCloseTo delta (Submodule.prodExt S ({v // v ∉ A ∪ B'} → Fin q)) Ttilde →
    Submodule.IsCloseTo (Delta * delta / (1 - delta + Delta * delta))
      (Submodule.prodExt (⨆ i, S.map (F i).toLinearMap) ({v // v ∉ A ∪ B'} → Fin q)) Ttilde)
  (C : ℕ → Finset ↥(A ∪ B')) (hC : Monotone C) (hxi : 0 < xi)
  (hepsilonRef0 : 0 ≤ epsilonRef)
  (hTtildeRef : Submodule.IsCloseTo epsilonRef Ttilde R)
  (hRefTtilde : Submodule.IsCloseTo epsilonRef R Ttilde)
  (hRank : ∀ t ∈ R, ∀ j < m, Matrix.schmidtRank (WithLp.ofLp (cutEnvVector (C j) t)) ≤ bRef)
  (hRawTtilde : Submodule.IsCloseTo (1 / 200)
    (Graw.map (regionConfigurationSplit q (A ∪ B')).toLinearEquiv.toLinearMap) Ttilde)
  (hTtildeRaw : Submodule.IsCloseTo (1 / 200) Ttilde
    (Graw.map (regionConfigurationSplit q (A ∪ B')).toLinearEquiv.toLinearMap))

include hDelta0 hF hC hxi hepsilonRef0 hTtildeRef hRefTtilde hRank hRawTtilde hTtildeRaw

/-- Fixed-child true failure-event measure for `canonicalRegionalMergePrime`: for
\(3 / 200\)-viable child subspaces of dimension at most \(B^k s\), the parent fails to be
\(1 / 400\)-close to `Ttilde` and \(3 / 200\)-viable for `Graw` with product Haar
probability at most \(\eta(\dim(V_1 \otimes V_2), s, \dim \tilde T)\). Supporting ALVV,
arXiv:1602.08828v2, Figure fig:merge-prime, lines 1664–1673, and lines 1777–1817. -/
theorem rankUnitaryHaar_not_isViable_canonicalRegionalMergePrime_le
    {B k s : ℕ} (hcard : Fintype.card ι ≤ B) (hB : 2 ≤ B) (hk : 1 ≤ k)
    (hs : 1 ≤ s) (hBk : s ≤ B ^ k) (hDelta : (B : ℝ) ^ 6 * Delta ≤ 1 / 100000)
    (hepsilonRef : epsilonRef ≤ (3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ))) ^ 2 / 16384)
    (hbudget : xi * Real.sqrt ((m : ℝ) * (bRef : ℝ)) ≤
      3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ)) / 256)
    (V1 : Submodule ℂ (EuclideanSpace ℂ (A → Fin q)))
    (V2 : Submodule ℂ (EuclideanSpace ℂ (B' → Fin q)))
    (hV1 : Submodule.IsViable (3 / 200) V1
      (Graw.map (regionTensorCoordinates q A).toLinearEquiv.toLinearMap))
    (hV2 : Submodule.IsViable (3 / 200) V2
      (Graw.map (regionTensorCoordinates q B').toLinearEquiv.toLinearMap))
    (hdim1 : Module.finrank ℂ V1 ≤ B ^ k * s) (hdim2 : Module.finrank ℂ V2 ≤ B ^ k * s) :
    let Q := Module.finrank ℂ (regionTensorMerge q A B' h V1 V2)
    let eta : ℝ := if Q ≤ s then 0 else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * Q))) ^
        (2 * Module.finrank ℂ Ttilde) * Q * Real.exp (-(s / 16 : ℝ))
    Matrix.rankUnitaryHaar d
      {U | ¬ (Submodule.IsCloseTo (1 / 400)
          (Submodule.prodExt (canonicalRegionalMergePrime A B' h e C xi m k s F V1 V2 U)
            ({v // v ∉ A ∪ B'} → Fin q)) Ttilde ∧
        Submodule.IsViable (3 / 200)
          (canonicalRegionalMergePrime A B' h e C xi m k s F V1 V2 U)
          (Graw.map (regionTensorCoordinates q (A ∪ B')).toLinearEquiv.toLinearMap))} ≤
      ENNReal.ofReal eta := by
  intro Q eta
  let W := regionTensorMerge q A B' h V1 V2
  let P := ((Matrix.toEuclideanCLM (n := (↥(A ∪ B') → Fin q)) (𝕜 := ℂ)).symm
    W.starProjection).reindex e.symm e.symm
  let GrawSplit := Graw.map (regionConfigurationSplit q (A ∪ B')).toLinearEquiv.toLinearMap
  obtain ⟨hPrank, hPrange⟩ := map_range_projectionMatrix_reindex e W
  have hQle : Q ≤ (B ^ k * s) ^ 2 := by
    rw [sq]; exact (finrank_regionTensorMerge_le q A B' h V1 V2).trans (Nat.mul_le_mul hdim1 hdim2)
  have hWCloseGraw : Submodule.IsCloseTo (3 / 200 + 3 / 200)
      (Submodule.prodExt W ({v // v ∉ A ∪ B'} → Fin q)) GrawSplit :=
    (isCloseTo_prodExt_region_iff_isViable (A ∪ B') W Graw).mpr
      (isViable_regionTensorMerge A B' h Graw V1 V2 hV1 hV2)
  have hPCloseTtilde : Submodule.IsCloseTo (1 / 4)
      (Submodule.prodExt ((Matrix.toEuclideanLin P).range.map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearMap)
        ({v // v ∉ A ∪ B'} → Fin q)) Ttilde := by
    rw [hPrange]; exact (hWCloseGraw.trans hRawTtilde (by norm_num)).of_le (by norm_num)
  have hraw := (rankUnitaryHaar_not_isCloseTo_canonicalSampleOnceInterleavedTrim_le
    e F hcard hB hk hDelta0 hDelta hF C hC hxi hepsilonRef0 hTtildeRef hRefTtilde
    hRank hTtildeRaw P hPCloseTtilde hs hBk hepsilonRef hbudget (hPrank.symm ▸ hQle)).2
  have hSetEq :
      {U : Matrix.rankUnitaryProduct d | ¬ (Submodule.IsCloseTo (1 / 400)
          (Submodule.prodExt (canonicalRegionalMergePrime A B' h e C xi m k s F V1 V2 U)
            ({v // v ∉ A ∪ B'} → Fin q)) Ttilde ∧
        Submodule.IsViable (3 / 200)
          (canonicalRegionalMergePrime A B' h e C xi m k s F V1 V2 U)
          (Graw.map (regionTensorCoordinates q (A ∪ B')).toLinearEquiv.toLinearMap))} =
      {U : Matrix.rankUnitaryProduct d | ¬ (Submodule.IsCloseTo (1 / 400)
          (Submodule.prodExt (canonicalSampleOnceInterleavedTrim e C xi m k s F P U)
            ({v // v ∉ A ∪ B'} → Fin q)) Ttilde ∧
        Submodule.IsCloseTo (3 / 200)
          (Submodule.prodExt (canonicalSampleOnceInterleavedTrim e C xi m k s F P U)
            ({v // v ∉ A ∪ B'} → Fin q)) GrawSplit)} := by
    ext U; dsimp only [Set.mem_ofPred_eq, canonicalRegionalMergePrime, GrawSplit, P, W]
    rw [← isCloseTo_prodExt_region_iff_isViable (A ∪ B') _ Graw]
  rw [hSetEq]
  have hEtaEq : (if P.rank ≤ s then 0 else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (s : ℝ) / (8 * P.rank))) ^
        (2 * Module.finrank ℂ Ttilde) * P.rank * Real.exp (-(s / 16 : ℝ))) = eta := by
    dsimp only [eta, Q]; rw [hPrank]
  rwa [hEtaEq] at hraw

/-- Uniform-\(s\) fixed-child failure bound at most \(\beta\) for `canonicalRegionalMergePrime`
under \(B^k \le D^6 s^2\) and \(\dim \tilde T \le r\). Supporting ALVV,
arXiv:1602.08828v2, Figure fig:merge-prime, lines 1664–1673, and lines 1777–1817. -/
theorem rankUnitaryHaar_not_isViable_canonicalRegionalMergePrime_uniform_le
    {D r B k s : ℕ} {beta : ℝ}
    (hD : 2 ≤ D) (hr : 1 ≤ r) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
    (hsEq : s = uniformMergeSampleSize D r beta)
    (hcard : Fintype.card ι ≤ B) (hB : 2 ≤ B) (hk : 1 ≤ k)
    (hBk : s ≤ B ^ k) (hBkPoly : B ^ k ≤ D ^ 6 * s ^ 2)
    (hDelta : (B : ℝ) ^ 6 * Delta ≤ 1 / 100000)
    (hepsilonRef : epsilonRef ≤ (3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ))) ^ 2 / 16384)
    (hbudget : xi * Real.sqrt ((m : ℝ) * (bRef : ℝ)) ≤
      3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ)) / 256)
    (hTdim : Module.finrank ℂ Ttilde ≤ r)
    (V1 : Submodule ℂ (EuclideanSpace ℂ (A → Fin q)))
    (V2 : Submodule ℂ (EuclideanSpace ℂ (B' → Fin q)))
    (hV1 : Submodule.IsViable (3 / 200) V1
      (Graw.map (regionTensorCoordinates q A).toLinearEquiv.toLinearMap))
    (hV2 : Submodule.IsViable (3 / 200) V2
      (Graw.map (regionTensorCoordinates q B').toLinearEquiv.toLinearMap))
    (hdim1 : Module.finrank ℂ V1 ≤ B ^ k * s) (hdim2 : Module.finrank ℂ V2 ≤ B ^ k * s) :
    Matrix.rankUnitaryHaar d
      {U | ¬ (Submodule.IsCloseTo (1 / 400)
          (Submodule.prodExt (canonicalRegionalMergePrime A B' h e C xi m k s F V1 V2 U)
            ({v // v ∉ A ∪ B'} → Fin q)) Ttilde ∧
        Submodule.IsViable (3 / 200)
          (canonicalRegionalMergePrime A B' h e C xi m k s F V1 V2 U)
          (Graw.map (regionTensorCoordinates q (A ∪ B')).toLinearEquiv.toLinearMap))} ≤
      ENNReal.ofReal beta := by
  subst hsEq
  set s0 := uniformMergeSampleSize D r beta
  have hQpoly : Module.finrank ℂ (regionTensorMerge q A B' h V1 V2) ≤ D ^ 12 * s0 ^ 6 := by
    have h12 := (finrank_regionTensorMerge_le q A B' h V1 V2).trans (Nat.mul_le_mul hdim1 hdim2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_right s0 hBkPoly) (Nat.mul_le_mul_right s0 hBkPoly)
    exact (h12.trans hmul).trans_eq (by ring)
  obtain ⟨hs2, _, heta⟩ := uniformMergeSampleSize_bounds hD hr hbeta hbeta1 hTdim hQpoly
  exact (rankUnitaryHaar_not_isViable_canonicalRegionalMergePrime_le
    A B' h e Graw Ttilde R F hDelta0 hF C hC hxi hepsilonRef0 hTtildeRef hRefTtilde
    hRank hRawTtilde hTtildeRaw hcard hB hk (by omega) hBk hDelta hepsilonRef hbudget
    V1 V2 hV1 hV2 hdim1 hdim2).trans (ENNReal.ofReal_le_ofReal heta)

section AdaptiveBinary

variable {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
  (μ : Measure α) (ν : Measure γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {D r : ℕ} {beta : ℝ} {p1 p2 : ℝ≥0∞}
  (hD : 2 ≤ D) (hr : 1 ≤ r) (hbeta : 0 < beta) (hbeta1 : beta ≤ 1)
  (hTdim : Module.finrank ℂ Ttilde ≤ r)
  (V1 : α → Submodule ℂ (EuclideanSpace ℂ (A → Fin q)))
  (V2 : γ → Submodule ℂ (EuclideanSpace ℂ (B' → Fin q)))
  (hV1Meas : Measurable (fun x ↦ (Matrix.toEuclideanCLM (n := A → Fin q) (𝕜 := ℂ)).symm
    (V1 x).starProjection))
  (hV2Meas : Measurable (fun y ↦ (Matrix.toEuclideanCLM (n := B' → Fin q) (𝕜 := ℂ)).symm
    (V2 y).starProjection))
  (hp1 : μ {x | ¬ Submodule.IsViable (3 / 200) (V1 x)
    (Graw.map (regionTensorCoordinates q A).toLinearEquiv.toLinearMap)} ≤ p1)
  (hp2 : ν {y | ¬ Submodule.IsViable (3 / 200) (V2 y)
    (Graw.map (regionTensorCoordinates q B').toLinearEquiv.toLinearMap)} ≤ p2)

include hD hr hbeta hbeta1 hTdim hV1Meas hV2Meas hp1 hp2

/-- Adaptive binary composition for `canonicalRegionalMergePrime` via
`MeasureTheory.Measure.prod_binary_failure_le_of_sections`: independent Borel children
of dimension at most \(B^k s\) with failure probabilities at most \(p_1, p_2\) produce a
Borel parent of dimension at most \(B^k s\), recorded-generator Schmidt ranks at most
\(B^k s / \xi^2\), and failure probability at most \(p_1 + p_2 + \beta\). Supporting ALVV,
arXiv:1602.08828v2, Figure fig:merge-prime, lines 1664–1673, and lines 1777–1817. -/
theorem prod_binary_failure_canonicalRegionalMergePrime_le
    {B k s : ℕ} (hsEq : s = uniformMergeSampleSize D r beta)
    (hcard : Fintype.card ι ≤ B) (hB : 2 ≤ B) (hk : 1 ≤ k)
    (hBk : s ≤ B ^ k) (hBkPoly : B ^ k ≤ D ^ 6 * s ^ 2)
    (hDelta : (B : ℝ) ^ 6 * Delta ≤ 1 / 100000)
    (hepsilonRef : epsilonRef ≤ (3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ))) ^ 2 / 16384)
    (hbudget : xi * Real.sqrt ((m : ℝ) * (bRef : ℝ)) ≤
      3 / (32 * (B : ℝ) ^ (2 * k) * (s : ℝ)) / 256)
    (hdim1 : ∀ x, Module.finrank ℂ (V1 x) ≤ B ^ k * s)
    (hdim2 : ∀ y, Module.finrank ℂ (V2 y) ≤ B ^ k * s) :
    (∀ ω : (α × γ) × Matrix.rankUnitaryProduct d,
      Module.finrank ℂ
          (canonicalRegionalMergePrime A B' h e C xi m k s F (V1 ω.1.1) (V2 ω.1.2) ω.2) ≤
        B ^ k * s ∧
      ∃ (t : ℕ) (v : Fin t → EuclideanSpace ℂ (↥(A ∪ B') → Fin q)),
        t ≤ B ^ k * s ∧
        Submodule.span ℂ (Set.range v) =
          canonicalRegionalMergePrime A B' h e C xi m k s F (V1 ω.1.1) (V2 ω.1.2) ω.2 ∧
        ∀ i c, c < m →
          (Matrix.schmidtRank (WithLp.ofLp (ManyBody.cutVector (C c) (v i))) : ℝ) ≤
            ((B ^ k * s : ℕ) : ℝ) / xi ^ 2) ∧
    Measurable (fun ω : (α × γ) × Matrix.rankUnitaryProduct d ↦
      (Matrix.toEuclideanCLM (n := ↥(A ∪ B') → Fin q) (𝕜 := ℂ)).symm
        (canonicalRegionalMergePrime A B' h e C xi m k s F
          (V1 ω.1.1) (V2 ω.1.2) ω.2).starProjection) ∧
    MeasurableSet {ω : (α × γ) × Matrix.rankUnitaryProduct d |
      Submodule.IsViable (3 / 200)
        (canonicalRegionalMergePrime A B' h e C xi m k s F (V1 ω.1.1) (V2 ω.1.2) ω.2)
        (Graw.map (regionTensorCoordinates q (A ∪ B')).toLinearEquiv.toLinearMap)} ∧
    ((μ.prod ν).prod (Matrix.rankUnitaryHaar d))
      {ω : (α × γ) × Matrix.rankUnitaryProduct d |
        ¬ Submodule.IsViable (3 / 200)
          (canonicalRegionalMergePrime A B' h e C xi m k s F (V1 ω.1.1) (V2 ω.1.2) ω.2)
          (Graw.map (regionTensorCoordinates q (A ∪ B')).toLinearEquiv.toLinearMap)} ≤
      p1 + p2 + ENNReal.ofReal beta := by
  have hUncond := fun ω : (α × γ) × Matrix.rankUnitaryProduct d ↦
    finrank_and_schmidtRank_canonicalRegionalMergePrime (m := m) (s := s)
      A B' h e C hC hxi F hcard hk (V1 ω.1.1) (V2 ω.1.2) ω.2
  have hV1Lift : Measurable (fun ω : (α × γ) × Matrix.rankUnitaryProduct d ↦
      (Matrix.toEuclideanCLM (n := A → Fin q) (𝕜 := ℂ)).symm (V1 ω.1.1).starProjection) :=
    hV1Meas.comp (measurable_fst.comp measurable_fst)
  have hV2Lift : Measurable (fun ω : (α × γ) × Matrix.rankUnitaryProduct d ↦
      (Matrix.toEuclideanCLM (n := B' → Fin q) (𝕜 := ℂ)).symm (V2 ω.1.2).starProjection) :=
    hV2Meas.comp (measurable_snd.comp measurable_fst)
  have hParentMeas := measurable_projectionMatrix_canonicalRegionalMergePrime
    (X := (α × γ) × Matrix.rankUnitaryProduct d) A B' h e C xi m k s F
    (fun ω ↦ V1 ω.1.1) (fun ω ↦ V2 ω.1.2) (fun ω ↦ ω.2) hV1Lift hV2Lift measurable_snd
  have hParentViable := measurableSet_isViable_canonicalRegionalMergePrime
    (X := (α × γ) × Matrix.rankUnitaryProduct d) A B' h e C xi m k s F
    (fun ω ↦ V1 ω.1.1) (fun ω ↦ V2 ω.1.2) (fun ω ↦ ω.2) hV1Lift hV2Lift measurable_snd
    (3 / 200) Graw
  have hGood1 := Submodule.measurableSet_isViable_of_measurable_projectionMatrix V1 hV1Meas
    (3 / 200) (Graw.map (regionTensorCoordinates q A).toLinearEquiv.toLinearMap)
  have hGood2 := Submodule.measurableSet_isViable_of_measurable_projectionMatrix V2 hV2Meas
    (3 / 200) (Graw.map (regionTensorCoordinates q B').toLinearEquiv.toLinearMap)
  have hSection : ∀ xy ∈
      {x | Submodule.IsViable (3 / 200) (V1 x)
        (Graw.map (regionTensorCoordinates q A).toLinearEquiv.toLinearMap)} ×ˢ
      {y | Submodule.IsViable (3 / 200) (V2 y)
        (Graw.map (regionTensorCoordinates q B').toLinearEquiv.toLinearMap)},
      Matrix.rankUnitaryHaar d (Prod.mk xy ⁻¹'
        {ω : (α × γ) × Matrix.rankUnitaryProduct d |
          Submodule.IsViable (3 / 200)
            (canonicalRegionalMergePrime A B' h e C xi m k s F (V1 ω.1.1) (V2 ω.1.2) ω.2)
            (Graw.map (regionTensorCoordinates q (A ∪ B')).toLinearEquiv.toLinearMap)}ᶜ) ≤
        ENNReal.ofReal beta := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine (measure_mono ?_).trans
      (rankUnitaryHaar_not_isViable_canonicalRegionalMergePrime_uniform_le
        A B' h e Graw Ttilde R F hDelta0 hF C hC hxi hepsilonRef0 hTtildeRef hRefTtilde
        hRank hRawTtilde hTtildeRaw hD hr hbeta hbeta1 hsEq hcard hB hk hBk hBkPoly hDelta
        hepsilonRef hbudget hTdim (V1 x) (V2 y) hx hy (hdim1 x) (hdim2 y))
    exact fun U hU hGood ↦ hU hGood.2
  have hBin := Measure.prod_binary_failure_le_of_sections μ ν (Matrix.rankUnitaryHaar d)
    hGood1 hGood2 hParentViable.compl (ENNReal.ofReal beta) hSection
  exact ⟨hUncond, hParentMeas, hParentViable,
    ((measure_mono Set.subset_union_right).trans hBin).trans
      (add_le_add (add_le_add hp1 hp2) le_rfl)⟩

/-- Rounded \(D^2\)-family corollary: for \(|\iota| \le D^2\),
\(D^{12} \Delta \le 1 / 100000\), and \(k = \lfloor (\lceil \log_D s \rceil + 1) / 2 \rfloor\),
the dimension invariant \(M = D^{2k} s\) obeys \(M \le D^2 s^2\) (and \(M \le D s^2\)
when \(\lceil \log_D s \rceil\) is even), with failure probability at most
\(p_1 + p_2 + \beta\). Supporting ALVV, arXiv:1602.08828v2, Figure fig:merge-prime,
lines 1664–1673, and lines 1777–1817. -/
theorem prod_binary_failure_canonicalRegionalMergePrime_rounded_sq
    {s k : ℕ} (hsEq : s = uniformMergeSampleSize D r beta)
    (hkEq : k = (Nat.clog D s + 1) / 2)
    (hcard : Fintype.card ι ≤ D ^ 2) (hDelta : (D : ℝ) ^ 12 * Delta ≤ 1 / 100000)
    (hepsilonRef : epsilonRef ≤ (3 / (32 * (D : ℝ) ^ (4 * k) * (s : ℝ))) ^ 2 / 16384)
    (hbudget : xi * Real.sqrt ((m : ℝ) * (bRef : ℝ)) ≤
      3 / (32 * (D : ℝ) ^ (4 * k) * (s : ℝ)) / 256)
    (hdim1 : ∀ x, Module.finrank ℂ (V1 x) ≤ D ^ (2 * k) * s)
    (hdim2 : ∀ y, Module.finrank ℂ (V2 y) ≤ D ^ (2 * k) * s) :
    let M := D ^ (2 * k) * s
    1 ≤ k ∧ 2 ≤ s ∧ M ≤ D ^ 2 * s ^ 2 ∧ (Even (Nat.clog D s) → M ≤ D * s ^ 2) ∧
    (∀ ω : (α × γ) × Matrix.rankUnitaryProduct d,
      Module.finrank ℂ
          (canonicalRegionalMergePrime A B' h e C xi m k s F (V1 ω.1.1) (V2 ω.1.2) ω.2) ≤ M ∧
      ∃ (t : ℕ) (v : Fin t → EuclideanSpace ℂ (↥(A ∪ B') → Fin q)),
        t ≤ M ∧
        Submodule.span ℂ (Set.range v) =
          canonicalRegionalMergePrime A B' h e C xi m k s F (V1 ω.1.1) (V2 ω.1.2) ω.2 ∧
        ∀ i c, c < m →
          (Matrix.schmidtRank (WithLp.ofLp (ManyBody.cutVector (C c) (v i))) : ℝ) ≤
            (M : ℝ) / xi ^ 2) ∧
    ((μ.prod ν).prod (Matrix.rankUnitaryHaar d))
      {ω : (α × γ) × Matrix.rankUnitaryProduct d |
        ¬ Submodule.IsViable (3 / 200)
          (canonicalRegionalMergePrime A B' h e C xi m k s F (V1 ω.1.1) (V2 ω.1.2) ω.2)
          (Graw.map (regionTensorCoordinates q (A ∪ B')).toLinearEquiv.toLinearMap)} ≤
      p1 + p2 + ENNReal.ofReal beta := by
  intro M
  have hs2 : 2 ≤ s := hsEq ▸ (uniformMergeSampleSize_bounds (Q := 0) (rT := 0)
    hD hr hbeta hbeta1 (Nat.zero_le _) (Nat.zero_le _)).1
  obtain ⟨hk1, hBk', hD2kUpper, hMUpper, hEven⟩ := Nat.merge_rounded_rounds_bounds hD hs2
  rw [← hkEq] at hk1 hBk' hD2kUpper hMUpper hEven
  have hPowEq : (D ^ 2) ^ k = D ^ (2 * k) := by rw [← pow_mul]
  have hBkPoly : (D ^ 2) ^ k ≤ D ^ 6 * s ^ 2 :=
    (hPowEq.trans_le hD2kUpper).trans ((Nat.mul_le_mul
      (Nat.le_mul_of_pos_right (D ^ 2) (pow_pos (by omega : 0 < D) 4))
      (Nat.le_mul_of_pos_right s (by omega : 0 < s))).trans_eq (by ring))
  have hDeltaB : ((D ^ 2 : ℕ) : ℝ) ^ 6 * Delta ≤ 1 / 100000 := by
    push_cast; rw [← pow_mul]; exact hDelta
  have hPowR : ((D ^ 2 : ℕ) : ℝ) ^ (2 * k) = (D : ℝ) ^ (4 * k) := by
    push_cast; rw [← pow_mul]; congr 1; ring
  obtain ⟨hUncond, _, _, hProb⟩ :=
    prod_binary_failure_canonicalRegionalMergePrime_le
      A B' h e Graw Ttilde R F hDelta0 hF C hC hxi hepsilonRef0 hTtildeRef hRefTtilde
      hRank hRawTtilde hTtildeRaw μ ν hD hr hbeta hbeta1 hTdim V1 V2 hV1Meas hV2Meas
      hp1 hp2 hsEq hcard (by nlinarith only [hD]) hk1 (hPowEq.symm ▸ hBk') hBkPoly hDeltaB
      (hPowR.symm ▸ hepsilonRef) (hPowR.symm ▸ hbudget)
      (fun x ↦ hPowEq.symm ▸ hdim1 x) (fun y ↦ hPowEq.symm ▸ hdim2 y)
  refine ⟨hk1, hs2, hMUpper, fun he ↦ (hEven he).2, fun ω ↦ ?_, hProb⟩
  have hω := hUncond ω; dsimp only [M]; rwa [hPowEq] at hω

/-- Half-scale \(D\)-family corollary: for \(|\iota| \le D\),
\(D^6 \Delta \le 1 / 100000\), and \(k = \lceil \log_D s \rceil\), the dimension invariant
\(M = D^k s\) obeys \(M \le D s^2\) for every \(s \ge 2\), with failure probability at most
\(p_1 + p_2 + \beta\). Supporting ALVV, arXiv:1602.08828v2, Figure fig:merge-prime,
lines 1664–1673, and lines 1777–1817. -/
theorem prod_binary_failure_canonicalRegionalMergePrime_half_scale
    {s k : ℕ} (hsEq : s = uniformMergeSampleSize D r beta) (hkEq : k = Nat.clog D s)
    (hcard : Fintype.card ι ≤ D) (hDelta : (D : ℝ) ^ 6 * Delta ≤ 1 / 100000)
    (hepsilonRef : epsilonRef ≤ (3 / (32 * (D : ℝ) ^ (2 * k) * (s : ℝ))) ^ 2 / 16384)
    (hbudget : xi * Real.sqrt ((m : ℝ) * (bRef : ℝ)) ≤
      3 / (32 * (D : ℝ) ^ (2 * k) * (s : ℝ)) / 256)
    (hdim1 : ∀ x, Module.finrank ℂ (V1 x) ≤ D ^ k * s)
    (hdim2 : ∀ y, Module.finrank ℂ (V2 y) ≤ D ^ k * s) :
    let M := D ^ k * s
    1 ≤ k ∧ 2 ≤ s ∧ M ≤ D * s ^ 2 ∧
    (∀ ω : (α × γ) × Matrix.rankUnitaryProduct d,
      Module.finrank ℂ
          (canonicalRegionalMergePrime A B' h e C xi m k s F (V1 ω.1.1) (V2 ω.1.2) ω.2) ≤ M ∧
      ∃ (t : ℕ) (v : Fin t → EuclideanSpace ℂ (↥(A ∪ B') → Fin q)),
        t ≤ M ∧
        Submodule.span ℂ (Set.range v) =
          canonicalRegionalMergePrime A B' h e C xi m k s F (V1 ω.1.1) (V2 ω.1.2) ω.2 ∧
        ∀ i c, c < m →
          (Matrix.schmidtRank (WithLp.ofLp (ManyBody.cutVector (C c) (v i))) : ℝ) ≤
            (M : ℝ) / xi ^ 2) ∧
    ((μ.prod ν).prod (Matrix.rankUnitaryHaar d))
      {ω : (α × γ) × Matrix.rankUnitaryProduct d |
        ¬ Submodule.IsViable (3 / 200)
          (canonicalRegionalMergePrime A B' h e C xi m k s F (V1 ω.1.1) (V2 ω.1.2) ω.2)
          (Graw.map (regionTensorCoordinates q (A ∪ B')).toLinearEquiv.toLinearMap)} ≤
      p1 + p2 + ENNReal.ofReal beta := by
  intro M
  have hs2 : 2 ≤ s := hsEq ▸ (uniformMergeSampleSize_bounds (Q := 0) (rT := 0)
    hD hr hbeta hbeta1 (Nat.zero_le _) (Nat.zero_le _)).1
  obtain ⟨hk1, hBk, hDkUpper, hMUpper⟩ := Nat.merge_single_base_rounds_bounds hD hs2
  rw [← hkEq] at hk1 hBk hDkUpper hMUpper
  have hBkPoly : D ^ k ≤ D ^ 6 * s ^ 2 :=
    hDkUpper.trans ((Nat.mul_le_mul
      (Nat.le_mul_of_pos_right D (pow_pos (by omega : 0 < D) 5))
      (Nat.le_mul_of_pos_right s (by omega : 0 < s))).trans_eq (by ring))
  obtain ⟨hUncond, _, _, hProb⟩ :=
    prod_binary_failure_canonicalRegionalMergePrime_le
      A B' h e Graw Ttilde R F hDelta0 hF C hC hxi hepsilonRef0 hTtildeRef hRefTtilde
      hRank hRawTtilde hTtildeRaw μ ν hD hr hbeta hbeta1 hTdim V1 V2 hV1Meas hV2Meas
      hp1 hp2 hsEq hcard hD hk1 hBk hBkPoly hDelta hepsilonRef hbudget hdim1 hdim2
  exact ⟨hk1, hs2, hMUpper, hUncond, hProb⟩

end AdaptiveBinary

end RegionalMergePrimeProbability

end RegionalMergePrime

end Entropy

end
