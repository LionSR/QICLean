/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Projection.DetectabilityLemma
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.Order.Star.Real
import QICLean.Spectral.Gap.WeightedPositiveKernel

/-!
# Regional replacement and detectability gap comparison for projection families

Given a family of orthogonal projections `h : ℕ → E →L[𝕜] E` grouped into commuting parity
layers, collapsing a subset of indices in each layer into the complement of the product of
their kernel projections preserves the full common kernel and compares the spectral gap above
that kernel via the detectability lemma and its converse.

This is the abstract Hilbert-space core of Arad, Landau, Vazirani and Vidick (ALVV),
arXiv:1602.08828v2, Definition 5.10, Definition 5.11 and Theorem 5.14, stated with squared
norms in the detectability inequalities.

## Main definitions and results

* `ContinuousLinearMap.restrictedTerm`, `ContinuousLinearMap.regionalProjection`,
  `ContinuousLinearMap.regionalReplacement`: masked families, layer projections and the
  regional replacement operator.
* `ContinuousLinearMap.ker_regionalReplacement`,
  `ContinuousLinearMap.isPositive_regionalReplacement`:
  the replacement is positive and preserves the full common kernel.
* `ContinuousLinearMap.collapsedLayer`, `ContinuousLinearMap.collapsedLayer_converse`,
  `ContinuousLinearMap.collapsedLayer_gap`, `ContinuousLinearMap.gap_ratio_le`:
  explicit squared-norm gap comparison for collapsing two commuting parity layers.
* `ContinuousLinearMap.regionalProjection_union`, `ContinuousLinearMap.re_inner_one_sub_mul_le`,
  `ContinuousLinearMap.re_inner_one_sub_mul_mul_le`: disjoint-union factorization and union
  bounds for commuting projections.

Moved from TNLean, `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/{FrustrationFree,
FrustrationFreeGap,FrustrationFreeThreeRegion}.lean` (Apache-2.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-! ## Regional projections and kernel preservation -/

/-- Mask a family of operators by a finite set of indices. Zero factors preserve the
complementary product. ALVV, arXiv:1602.08828v2, Definition 5.10. -/
noncomputable def restrictedTerm (h : ℕ → E →L[𝕜] E) (s : Finset ℕ)
    (i : ℕ) : E →L[𝕜] E := if i ∈ s then h i else 0

/-- A masked orthogonal projection is still an orthogonal projection. -/
theorem isStarProjection_restrictedTerm {h : ℕ → E →L[𝕜] E}
    (hh : ∀ i, IsStarProjection (h i)) (s : Finset ℕ) (i : ℕ) :
    IsStarProjection (restrictedTerm h s i) := by
  classical
  unfold restrictedTerm
  split
  · exact hh i
  · exact IsStarProjection.zero _

omit [CompleteSpace E] in
/-- Commutation is inherited by masking a commuting subfamily. -/
theorem commute_restrictedTerm {h : ℕ → E →L[𝕜] E} (s : Finset ℕ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (h i) (h j)) (i j : ℕ) :
    Commute (restrictedTerm h s i) (restrictedTerm h s j) := by
  classical
  unfold restrictedTerm
  split <;> split
  · exact hc i ‹_› j ‹_›
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

/-- The regional layer kernel projection, with factors in increasing order of action.
ALVV, arXiv:1602.08828v2, Definition 5.10. -/
noncomputable def regionalProjection (h : ℕ → E →L[𝕜] E) (s : Finset ℕ)
    (m : ℕ) : E →L[𝕜] E := complementProd (restrictedTerm h s) m

/-- Each commuting layer of the regional replacement is an orthogonal projection.
ALVV, arXiv:1602.08828v2, Definition 5.10. -/
theorem isStarProjection_regionalProjection {h : ℕ → E →L[𝕜] E}
    (hh : ∀ i, IsStarProjection (h i)) (s : Finset ℕ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (h i) (h j)) (m : ℕ) :
    IsStarProjection (regionalProjection h s m) :=
  isStarProjection_complementProd (isStarProjection_restrictedTerm hh s)
    (commute_restrictedTerm s hc) m

/-- Vanishing of a layer complement means that every term in that layer vanishes.
ALVV, arXiv:1602.08828v2, Theorem 5.14(1). -/
theorem sub_regionalProjection_apply_eq_zero_iff {h : ℕ → E →L[𝕜] E}
    (hh : ∀ i, IsStarProjection (h i)) (s : Finset ℕ) (m : ℕ) (x : E) :
    (1 - regionalProjection h s m) x = 0 ↔ ∀ i < m, i ∈ s → h i x = 0 := by
  classical
  change x - regionalProjection h s m x = 0 ↔ _
  rw [sub_eq_zero, eq_comm]
  rw [regionalProjection, complementProd_apply_eq_self_iff
    (isStarProjection_restrictedTerm hh s)]
  simp only [restrictedTerm]
  constructor
  · intro hx i hi hs
    simpa only [hs, ↓reduceIte] using hx i hi
  · intro hx i hi
    split_ifs with hs
    · exact hx i hi hs
    · rfl

/-- The regional replacement with all exterior terms retained, where `even` and `odd` select
two disjoint commuting layers. ALVV, arXiv:1602.08828v2, Definition 5.10. -/
noncomputable def regionalReplacement (h : ℕ → E →L[𝕜] E)
    (even odd : Finset ℕ) (m : ℕ) : E →L[𝕜] E :=
  (∑ i ∈ Finset.range m, restrictedTerm h (Finset.range m \ (even ∪ odd)) i) +
    (1 - regionalProjection h even m) + (1 - regionalProjection h odd m)

private theorem sum_apply_eq_zero_iff {h : ℕ → E →L[𝕜] E}
    (hh : ∀ i, IsStarProjection (h i)) (m : ℕ) (x : E) :
    (∑ i ∈ Finset.range m, h i) x = 0 ↔ ∀ i < m, h i x = 0 := by
  have hp (i : Fin m) : (h i).toLinearMap.IsPositive :=
    (ContinuousLinearMap.IsPositive.of_isStarProjection (hh i)).toLinearMap
  have ht := WeightedPositiveKernel.apply_sum_eq_zero_iff hp x
  simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe, Fin.forall_iff] at ht
  rw [show (∑ i : Fin m, h i x) = ∑ i ∈ Finset.range m, h i x from
    Fin.sum_univ_eq_sum_range (fun i ↦ h i x) m] at ht
  simpa only [sum_apply] using ht

omit [CompleteSpace E] in
private theorem add_apply_eq_zero_iff {A B : E →L[𝕜] E}
    (hA : A.IsPositive) (hB : B.IsPositive) (x : E) :
    (A + B) x = 0 ↔ A x = 0 ∧ B x = 0 := by
  let P : Fin 2 → E →ₗ[𝕜] E := ![A.toLinearMap, B.toLinearMap]
  have hp : ∀ i, (P i).IsPositive := by
    intro i
    fin_cases i
    · exact hA.toLinearMap
    · exact hB.toLinearMap
  simpa [P, Fin.sum_univ_two, Fin.forall_fin_two] using
    WeightedPositiveKernel.apply_sum_eq_zero_iff hp x

/-- Exact common-kernel characterization of the regional replacement, including exterior
terms. ALVV, arXiv:1602.08828v2, Theorem 5.14(1). -/
theorem regionalReplacement_apply_eq_zero_iff {h : ℕ → E →L[𝕜] E}
    (hh : ∀ i, IsStarProjection (h i)) (even odd : Finset ℕ)
    (he : ∀ i ∈ even, ∀ j ∈ even, Commute (h i) (h j))
    (ho : ∀ i ∈ odd, ∀ j ∈ odd, Commute (h i) (h j)) (m : ℕ) (x : E) :
    regionalReplacement h even odd m x = 0 ↔ ∀ i < m, h i x = 0 := by
  classical
  have heP := (isStarProjection_regionalProjection hh even he m).one_sub
  have hoP := (isStarProjection_regionalProjection hh odd ho m).one_sub
  have hout := isStarProjection_restrictedTerm hh (Finset.range m \ (even ∪ odd))
  have hpos := ContinuousLinearMap.isPositive_sum (Finset.range m)
    (fun i _ ↦ ContinuousLinearMap.IsPositive.of_isStarProjection (hout i))
  unfold regionalReplacement
  rw [add_apply_eq_zero_iff
      (hpos.add (ContinuousLinearMap.IsPositive.of_isStarProjection heP))
      (ContinuousLinearMap.IsPositive.of_isStarProjection hoP),
    add_apply_eq_zero_iff hpos (ContinuousLinearMap.IsPositive.of_isStarProjection heP),
    sum_apply_eq_zero_iff hout,
    sub_regionalProjection_apply_eq_zero_iff hh even,
    sub_regionalProjection_apply_eq_zero_iff hh odd]
  simp only [restrictedTerm]
  constructor
  · rintro ⟨⟨hout, he⟩, ho⟩ i hi
    by_cases hie : i ∈ even
    · exact he i hi hie
    by_cases hio : i ∈ odd
    · exact ho i hi hio
    simpa [hi, hie, hio] using hout i hi
  · intro hx
    refine ⟨⟨?_, fun i hi _ ↦ hx i hi⟩, fun i hi _ ↦ hx i hi⟩
    intro i hi
    split_ifs <;> simp [hx i hi]

/-- The regional replacement preserves the full original common kernel.
ALVV, arXiv:1602.08828v2, Theorem 5.14(1). -/
theorem ker_regionalReplacement {h : ℕ → E →L[𝕜] E}
    (hh : ∀ i, IsStarProjection (h i)) (even odd : Finset ℕ)
    (he : ∀ i ∈ even, ∀ j ∈ even, Commute (h i) (h j))
    (ho : ∀ i ∈ odd, ∀ j ∈ odd, Commute (h i) (h j)) (m : ℕ) :
    LinearMap.ker (regionalReplacement h even odd m).toLinearMap =
      LinearMap.ker (∑ i ∈ Finset.range m, h i).toLinearMap := by
  ext x
  exact (regionalReplacement_apply_eq_zero_iff hh even odd he ho m x).trans
    (sum_apply_eq_zero_iff hh m x).symm

/-- Every vector in the common kernel is annihilated by both regional layer terms and all
retained exterior terms. ALVV, arXiv:1602.08828v2, Theorem 5.14(1). -/
theorem regionalReplacement_frustrationFree {h : ℕ → E →L[𝕜] E}
    (hh : ∀ i, IsStarProjection (h i)) (even odd : Finset ℕ) (m : ℕ) {x : E}
    (hx : ∀ i < m, h i x = 0) :
    (1 - regionalProjection h even m) x = 0 ∧
    (1 - regionalProjection h odd m) x = 0 ∧
    ∀ i < m, i ∉ even ∪ odd → h i x = 0 :=
  ⟨(sub_regionalProjection_apply_eq_zero_iff hh even m x).mpr
    (fun i hi _ ↦ hx i hi),
   (sub_regionalProjection_apply_eq_zero_iff hh odd m x).mpr
    (fun i hi _ ↦ hx i hi), fun i hi _ ↦ hx i hi⟩

/-- The regional replacement operator is positive. ALVV, arXiv:1602.08828v2, Theorem 5.14(1). -/
theorem isPositive_regionalReplacement {h : ℕ → E →L[𝕜] E}
    (hh : ∀ i, IsStarProjection (h i)) (even odd : Finset ℕ)
    (he : ∀ i ∈ even, ∀ j ∈ even, Commute (h i) (h j))
    (ho : ∀ i ∈ odd, ∀ j ∈ odd, Commute (h i) (h j)) (m : ℕ) :
    (regionalReplacement h even odd m).IsPositive :=
  ((ContinuousLinearMap.isPositive_sum (Finset.range m) fun i _ ↦
      ContinuousLinearMap.IsPositive.of_isStarProjection
        (isStarProjection_restrictedTerm hh _ i)).add
    (ContinuousLinearMap.IsPositive.of_isStarProjection
      (isStarProjection_regionalProjection hh even he m).one_sub)).add
    (ContinuousLinearMap.IsPositive.of_isStarProjection
      (isStarProjection_regionalProjection hh odd ho m).one_sub)

omit [CompleteSpace E] in
/-- Collapsing one commuting layer preserves its full complementary product.
ALVV, arXiv:1602.08828v2, Theorem 5.14. -/
theorem regionalProjection_mul_complement {h : ℕ → E →L[𝕜] E}
    (hc : ∀ i j, Commute (h i) (h j)) (s : Finset ℕ) (m : ℕ) :
    regionalProjection h s m * regionalProjection h (Finset.range m \ s) m =
      complementProd h m := by
  classical
  have hmask : ∀ i j, Commute (restrictedTerm h s i)
      (restrictedTerm h (Finset.range m \ s) j) := by
    intro i j
    unfold restrictedTerm
    split <;> split
    · exact hc i j
    · exact Commute.zero_right _
    · exact Commute.zero_left _
    · exact Commute.zero_left _
  have hprod (k : ℕ) (hk : k ≤ m) :
      complementProd (restrictedTerm h s) k *
        complementProd (restrictedTerm h (Finset.range m \ s)) k = complementProd h k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [complementProd_succ, complementProd_succ, mul_assoc]
      have hcomm : Commute (complementProd (restrictedTerm h s) k)
          (1 - restrictedTerm h (Finset.range m \ s) k) :=
        (Commute.one_right _).sub_right
          (commute_complementProd (fun j _ ↦ (hmask j k).symm)).symm
      rw [← mul_assoc _ (1 - restrictedTerm h (Finset.range m \ s) k),
        hcomm.eq, mul_assoc, ← mul_assoc (1 - restrictedTerm h s k), ih (by omega)]
      have hfactor : (1 - restrictedTerm h s k) *
          (1 - restrictedTerm h (Finset.range m \ s) k) = 1 - h k := by
        by_cases hs : k ∈ s <;> simp [restrictedTerm, hs, show k < m by omega]
      rw [hfactor, complementProd_succ]
  exact hprod m le_rfl

/-! ## Gap comparison for collapsed parity layers -/

/-- A commuting parity family after regional collapse: the exterior terms followed by one
regional layer projector. ALVV, arXiv:1602.08828v2, Definition 5.10 and Theorem 5.14. -/
noncomputable def collapsedLayer (h : ℕ → E →L[𝕜] E) (s : Finset ℕ) (m i : ℕ) :
    E →L[𝕜] E :=
  if i < m then restrictedTerm h (Finset.range m \ s) i
  else if i = m then 1 - regionalProjection h s m else 0

/-- Every term in a collapsed parity layer is an orthogonal projection. -/
theorem isStarProjection_collapsedLayer {h : ℕ → E →L[𝕜] E}
    (hh : ∀ i, IsStarProjection (h i)) (hc : ∀ i j, Commute (h i) (h j))
    (s : Finset ℕ) (m i : ℕ) : IsStarProjection (collapsedLayer h s m i) := by
  classical
  unfold collapsedLayer
  split
  · exact isStarProjection_restrictedTerm hh _ i
  split
  · exact (isStarProjection_regionalProjection hh s (fun i _ j _ ↦ hc i j) m).one_sub
  · exact IsStarProjection.zero _

omit [CompleteSpace E] in
private theorem commute_term_regionalProjection {h : ℕ → E →L[𝕜] E}
    (hc : ∀ i j, Commute (h i) (h j)) (s : Finset ℕ) (m i : ℕ) :
    Commute (h i) (regionalProjection h s m) := by
  classical
  apply commute_complementProd
  intro j _
  unfold restrictedTerm
  split
  · exact hc i j
  · exact Commute.zero_right _

omit [CompleteSpace E] in
/-- Collapsed terms of the same parity commute, including the regional projector. -/
theorem commute_collapsedLayer {h : ℕ → E →L[𝕜] E}
    (hc : ∀ i j, Commute (h i) (h j)) (s : Finset ℕ) (m i j : ℕ) :
    Commute (collapsedLayer h s m i) (collapsedLayer h s m j) := by
  classical
  have hterm (k : ℕ) : Commute (restrictedTerm h (Finset.range m \ s) k)
      (1 - regionalProjection h s m) := by
    unfold restrictedTerm
    split
    · exact (Commute.one_right _).sub_right (commute_term_regionalProjection hc s m k)
    · exact Commute.zero_left _
  unfold collapsedLayer
  split_ifs <;> first
    | exact commute_restrictedTerm _ (fun i _ j _ ↦ hc i j) i j
    | exact hterm i
    | exact (hterm j).symm
    | exact Commute.refl _
    | exact Commute.zero_right _
    | exact Commute.zero_left _

omit [CompleteSpace E] in
/-- The complementary product is unchanged by collapsing one parity layer.
ALVV, arXiv:1602.08828v2, Theorem 5.14. -/
theorem complementProd_collapsedLayer {h : ℕ → E →L[𝕜] E}
    (hc : ∀ i j, Commute (h i) (h j)) (s : Finset ℕ) (m : ℕ) :
    complementProd (collapsedLayer h s m) (m + 1) = complementProd h m := by
  classical
  have hprefix (k : ℕ) (hk : k ≤ m) :
      complementProd (collapsedLayer h s m) k =
        complementProd (restrictedTerm h (Finset.range m \ s)) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [complementProd_succ, complementProd_succ, ih (by omega)]
      simp only [collapsedLayer, show k < m by omega, ↓reduceIte]
  rw [complementProd_succ, hprefix m le_rfl]
  simp only [collapsedLayer, lt_self_iff_false, ↓reduceIte, sub_sub_cancel]
  exact regionalProjection_mul_complement hc s m

omit [CompleteSpace E] in
/-- The collapsed parity sum retains each exterior term and adds one regional layer term. -/
theorem sum_collapsedLayer (h : ℕ → E →L[𝕜] E) (s : Finset ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), collapsedLayer h s m i =
      (∑ i ∈ Finset.range m, restrictedTerm h (Finset.range m \ s) i) +
        (1 - regionalProjection h s m) := by
  classical
  rw [Finset.sum_range_succ]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by
      simp only [collapsedLayer, Finset.mem_range.mp hi, ↓reduceIte]
  · simp [collapsedLayer]

/-- The converse detectability inequality for the regional replacement of two commuting parity
families, including all exterior terms. ALVV, arXiv:1602.08828v2, Theorem 5.14. -/
theorem collapsedLayer_converse {e o : ℕ → E →L[𝕜] E}
    (he : ∀ i, IsStarProjection (e i)) (hce : ∀ i j, Commute (e i) (e j))
    (ho : ∀ i, IsStarProjection (o i)) (hco : ∀ i j, Commute (o i) (o j))
    (s t : Finset ℕ) (m : ℕ) {x : E} (hx : ‖x‖ = 1) :
    1 - 3 * RCLike.re ⟪x,
      ((∑ i ∈ Finset.range m, restrictedTerm e (Finset.range m \ s) i) +
        (1 - regionalProjection e s m) +
        ((∑ i ∈ Finset.range m, restrictedTerm o (Finset.range m \ t) i) +
          (1 - regionalProjection o t m))) x⟫_𝕜 ≤
      ‖complementProd e m (complementProd o m x)‖ ^ 2 := by
  have h := one_sub_three_mul_le_norm_sq_complementProd_comp
    (isStarProjection_collapsedLayer he hce s m) (commute_collapsedLayer hce s m)
    (isStarProjection_collapsedLayer ho hco t m) (commute_collapsedLayer hco t m)
    (m + 1) (m + 1) hx
  rwa [sum_collapsedLayer, sum_collapsedLayer,
    complementProd_collapsedLayer hce, complementProd_collapsedLayer hco] at h

/-- Concatenate the odd family and then the even family, so the latter acts last.
ALVV, arXiv:1602.08828v2, Definition 5.11. -/
noncomputable def parityOrderedTerm (e o : ℕ → E →L[𝕜] E) (m i : ℕ) :
    E →L[𝕜] E := if i < m then o i else e (i - m)

/-- The concatenated parity family consists of orthogonal projections. -/
theorem isStarProjection_parityOrderedTerm {e o : ℕ → E →L[𝕜] E}
    (he : ∀ i, IsStarProjection (e i)) (ho : ∀ i, IsStarProjection (o i)) (m i : ℕ) :
    IsStarProjection (parityOrderedTerm e o m i) := by
  unfold parityOrderedTerm
  split
  · exact ho i
  · exact he _

omit [CompleteSpace E] in
/-- The ordered complementary product is the two-layer detectability operator.
ALVV, arXiv:1602.08828v2, Definition 5.11. -/
theorem complementProd_parityOrderedTerm (e o : ℕ → E →L[𝕜] E) (m : ℕ) :
    complementProd (parityOrderedTerm e o m) (m + m) =
      complementProd e m * complementProd o m := by
  have hprefix (k : ℕ) (hk : k ≤ m) :
      complementProd (parityOrderedTerm e o m) k = complementProd o k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [complementProd_succ, complementProd_succ, ih (by omega)]
      simp [parityOrderedTerm, show k < m by omega]
  have hsuffix (k : ℕ) : complementProd (parityOrderedTerm e o m) (m + k) =
      complementProd e k * complementProd o m := by
    induction k with
    | zero => simp [hprefix m le_rfl]
    | succ k ih =>
      rw [Nat.add_succ, complementProd_succ, ih, complementProd_succ, mul_assoc]
      simp [parityOrderedTerm]
  exact hsuffix m

omit [CompleteSpace E] in
/-- The ordered parity family has the sum of the two parity sums as its total operator. -/
theorem sum_parityOrderedTerm (e o : ℕ → E →L[𝕜] E) (m : ℕ) :
    ∑ i ∈ Finset.range (m + m), parityOrderedTerm e o m i =
      (∑ i ∈ Finset.range m, e i) + ∑ i ∈ Finset.range m, o i := by
  classical
  rw [Finset.sum_range_add, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [parityOrderedTerm]
  · exact Finset.sum_congr rfl fun i hi ↦ by
      simp [parityOrderedTerm, Finset.mem_range.mp hi]

/-- A complementary product preserves the orthogonal complement of the common kernel.
ALVV, arXiv:1602.08828v2, Theorem 5.14. -/
theorem complementProd_mem_orthogonal {h : ℕ → E →L[𝕜] E}
    (hh : ∀ i, IsStarProjection (h i)) (m : ℕ) {x : E}
    (hx : x ∈ (⨅ i : Fin m, LinearMap.ker (h i).toLinearMap)ᗮ) :
    complementProd h m x ∈ (⨅ i : Fin m, LinearMap.ker (h i).toLinearMap)ᗮ := by
  have hprod (k : ℕ) (hk : k ≤ m) :
      complementProd h k x ∈ (⨅ i : Fin m, LinearMap.ker (h i).toLinearMap)ᗮ := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      intro z hz
      have hz' : h k z = 0 := by
        simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hz
        exact hz ⟨k, by omega⟩
      rw [complementProd_succ_apply, inner_sub_right,
        ← IsStarProjection.inner_apply_left (hh k), hz', inner_zero_left,
        (ih (by omega)) z hz, sub_zero]
  exact hprod m le_rfl

open Classical in
/-- Explicit squared-norm gap comparison for a regional collapse of two parity families.
ALVV, arXiv:1602.08828v2, Theorem 5.14(3). -/
theorem collapsedLayer_gap {e o : ℕ → E →L[𝕜] E}
    (he : ∀ i, IsStarProjection (e i)) (hce : ∀ i j, Commute (e i) (e j))
    (ho : ∀ i, IsStarProjection (o i)) (hco : ∀ i j, Commute (o i) (o j))
    (s t : Finset ℕ) (m : ℕ) {g : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hg : ∀ i < m + m,
      ((Finset.range (m + m)).filter (fun j ↦ j ≠ i ∧
        ¬Commute (parityOrderedTerm e o m i) (parityOrderedTerm e o m j))).card ≤ g)
    (hgap : ∀ y ∈ (⨅ i : Fin (m + m),
        LinearMap.ker (parityOrderedTerm e o m i).toLinearMap)ᗮ,
      γ * ‖y‖ ^ 2 ≤ RCLike.re ⟪y,
        ((∑ i ∈ Finset.range m, e i) + ∑ i ∈ Finset.range m, o i) y⟫_𝕜)
    {x : E} (hx : ‖x‖ = 1)
    (hxperp : x ∈ (⨅ i : Fin (m + m),
      LinearMap.ker (parityOrderedTerm e o m i).toLinearMap)ᗮ) :
    γ / (3 * (γ + (g : ℝ) ^ 2)) ≤
      RCLike.re ⟪x,
        ((∑ i ∈ Finset.range m, restrictedTerm e (Finset.range m \ s) i) +
          (1 - regionalProjection e s m) +
          ((∑ i ∈ Finset.range m, restrictedTerm o (Finset.range m \ t) i) +
            (1 - regionalProjection o t m))) x⟫_𝕜 := by
  have hh := isStarProjection_parityOrderedTerm he ho m
  have hDL := re_inner_sum_complementProd_le hh hg x
  have hy := hgap _ (complementProd_mem_orthogonal hh (m + m) hxperp)
  rw [sum_parityOrderedTerm, complementProd_parityOrderedTerm] at hDL
  rw [complementProd_parityOrderedTerm] at hy
  have hconv := collapsedLayer_converse he hce ho hco s t m hx
  change 1 - 3 * _ ≤ ‖(complementProd e m * complementProd o m) x‖ ^ 2 at hconv
  rw [hx, one_pow] at hDL
  have hden : 0 < γ + (g : ℝ) ^ 2 := by positivity
  apply (div_le_iff₀ (mul_pos (by norm_num) hden)).mpr
  nlinarith only [hγ, hDL, hy, hconv]

/-- For `0 < γ ≤ 1` and commutation degree two, `γ / 15 ≤ γ / (3 (γ + 4))`.
ALVV, arXiv:1602.08828v2, Theorem 5.14(3). -/
theorem gap_ratio_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    γ / 15 ≤ γ / (3 * (γ + (2 : ℝ) ^ 2)) := by
  apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 15)
    (by positivity : 0 < 3 * (γ + (2 : ℝ) ^ 2))).mpr
  nlinarith

/-! ## Disjoint unions and union bounds for commuting projections -/

omit [CompleteSpace E] in
/-- The regional product over a disjoint union of commuting index sets is the product of the
two regional products. ALVV, arXiv:1602.08828v2, Definition 5.10. -/
theorem regionalProjection_union {h : ℕ → E →L[𝕜] E} {s t : Finset ℕ}
    (hc : ∀ i ∈ s ∪ t, ∀ j ∈ s ∪ t, Commute (h i) (h j)) (hst : Disjoint s t) (m : ℕ) :
    regionalProjection h (s ∪ t) m = regionalProjection h s m * regionalProjection h t m := by
  classical
  induction m with
  | zero => simp [regionalProjection]
  | succ m ih =>
    simp only [regionalProjection, complementProd_succ] at ih ⊢
    rw [ih]
    by_cases hms : m ∈ s
    · have hmt : m ∉ t := Finset.disjoint_left.mp hst hms
      simp [restrictedTerm, hms, hmt, mul_assoc]
    · by_cases hmt : m ∈ t
      · have hcomm : Commute (1 - h m) (complementProd (restrictedTerm h s) m) := by
          apply commute_complementProd
          intro j _
          unfold restrictedTerm
          split
          · exact (Commute.one_left _).sub_left
              (hc m (Finset.mem_union_right s hmt) j (Finset.mem_union_left t ‹_›))
          · exact Commute.zero_right _
        simp only [restrictedTerm, Finset.mem_union, hms, hmt, or_true, ↓reduceIte,
          sub_zero, one_mul]
        rw [← mul_assoc, ← mul_assoc, hcomm.eq]
      · simp [restrictedTerm, hms, hmt]

/-- The union bound for two commuting projections: `1 - PQ ≤ (1 - P) + (1 - Q)`. -/
theorem re_inner_one_sub_mul_le {P Q : E →L[𝕜] E} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : Commute P Q) (x : E) :
    RCLike.re ⟪x, (1 - P * Q) x⟫_𝕜 ≤
      RCLike.re ⟪x, (1 - P) x⟫_𝕜 + RCLike.re ⟪x, (1 - Q) x⟫_𝕜 := by
  have hsplit : (1 - P * Q) = (1 - P) + P * (1 - Q) := by noncomm_ring
  have hR : IsStarProjection (P * (1 - Q)) :=
    hP.mul hQ.one_sub ((Commute.one_right P).sub_right hPQ)
  have key : RCLike.re ⟪x, (P * (1 - Q)) x⟫_𝕜 ≤ RCLike.re ⟪x, (1 - Q) x⟫_𝕜 := by
    rw [IsStarProjection.re_inner_apply_self hR, IsStarProjection.re_inner_apply_self hQ.one_sub]
    change ‖P ((1 - Q) x)‖ ^ 2 ≤ _
    exact pow_le_pow_left₀ (norm_nonneg _) (IsStarProjection.norm_apply_le hP _) 2
  rw [hsplit, _root_.add_apply, inner_add_right, map_add]
  linarith

/-- The union bound for three pairwise commuting projections. -/
theorem re_inner_one_sub_mul_mul_le {P Q R : E →L[𝕜] E} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hR : IsStarProjection R) (hPQ : Commute P Q)
    (hPR : Commute P R) (hQR : Commute Q R) (x : E) :
    RCLike.re ⟪x, (1 - P * Q * R) x⟫_𝕜 ≤
      RCLike.re ⟪x, (1 - P) x⟫_𝕜 + RCLike.re ⟪x, (1 - Q) x⟫_𝕜 +
        RCLike.re ⟪x, (1 - R) x⟫_𝕜 := by
  rw [mul_assoc]
  have h1 := re_inner_one_sub_mul_le hP (hQ.mul hR hQR) (hPQ.mul_right hPR) x
  have h2 := re_inner_one_sub_mul_le hQ hR hQR x
  linarith

end ContinuousLinearMap
