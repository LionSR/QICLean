/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Jung radius bounds with convex constraints

A set of diameter at most D in a real normed space of finite dimension m
has a center at distance at most mD/(m+1) from all its points. We keep
the center inside any prescribed nonempty compact convex set containing the
input set. Translating to that set's affine direction gives the corresponding
bound in its affine dimension.
-/

@[expose] public section

open scoped BigOperators
open Set Metric

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K s : Set E} {D : ℝ}

/-- The average of k points is within (k-1)/k times their diameter bound
of each of them, including the case k = 1. -/
theorem exists_finset_center {ι : Type*} (f : ι → E) (t : Finset ι) (ht : t.Nonempty)
    (hK : Convex ℝ K) (hmem : ∀ i ∈ t, f i ∈ K)
    (hdiam : ∀ i ∈ t, ∀ j ∈ t, dist (f i) (f j) ≤ D) :
    ∃ c ∈ K, ∀ i ∈ t, dist c (f i) ≤ ((t.card : ℝ) - 1) / t.card * D := by
  classical
  let k : ℝ := t.card
  let w : ℝ := k⁻¹
  let c : E := ∑ i ∈ t, w • f i
  have hk : 0 < k := by exact Nat.cast_pos.mpr ht.card_pos
  have hw : 0 ≤ w := inv_nonneg.mpr hk.le
  have hsum : ∑ _i ∈ t, w = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hk.ne'
  refine ⟨c, hK.sum_mem (fun _ _ ↦ hw) hsum hmem, ?_⟩
  intro i hi
  have hdiff : c - f i = ∑ j ∈ t, w • (f j - f i) := by
    simp only [c, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  have hcard : ((t.erase i).card : ℝ) = k - 1 := by
    have hh := Finset.card_erase_add_one hi
    have hr : ((t.erase i).card : ℝ) + 1 = k := by
      change ((t.erase i).card : ℝ) + 1 = (t.card : ℝ)
      exact_mod_cast hh
    linarith
  calc
    dist c (f i) = ‖∑ j ∈ t, w • (f j - f i)‖ := by rw [dist_eq_norm, hdiff]
    _ ≤ ∑ j ∈ t, ‖w • (f j - f i)‖ := norm_sum_le _ _
    _ = ∑ j ∈ t.erase i, ‖w • (f j - f i)‖ := by
      have hh := Finset.sum_erase_add (s := t) (f := fun j ↦ ‖w • (f j - f i)‖) hi
      simpa only [sub_self, smul_zero, norm_zero, add_zero] using hh.symm
    _ ≤ ∑ _j ∈ t.erase i, w * D := Finset.sum_le_sum fun j hj ↦ by
      rw [norm_smul, Real.norm_of_nonneg hw, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hdiam j (Finset.mem_of_mem_erase hj) i hi) hw
    _ = ((t.card : ℝ) - 1) / t.card * D := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc]
      rfl

private theorem radius_factor_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (a - 1) / a ≤ (b - 1) / b := by
  have hb : 0 < b := ha.trans_le hab
  apply (div_le_div_iff₀ ha hb).2
  linarith

variable [FiniteDimensional ℝ E]

/-- A Jung bound with a constrained center. D need only bound the distances
in s, not the diameter of the larger convex constraint set K. -/
theorem exists_mem_jung_center (hK : Convex ℝ K) (hcomp : IsCompact K)
    (hne : K.Nonempty) (hs : s ⊆ K) (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    ∃ c ∈ K, ∀ x ∈ s,
      dist c x ≤ ((Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E + 1 : ℝ)) * D := by
  classical
  by_cases hempty : s.Nonempty
  · let r : ℝ := ((Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E + 1 : ℝ)) * D
    let F : s → Set E := fun x ↦ K ∩ closedBall (x : E) r
    have hF (x : s) : Convex ℝ (F x) := hK.inter (convex_closedBall _ _)
    have hFc (x : s) : IsCompact (F x) := hcomp.inter_right isClosed_closedBall
    have hall (t : Finset s) (ht : t.card ≤ Module.finrank ℝ E + 1) :
        (⋂ i ∈ t, F i).Nonempty := by
      by_cases htn : t.Nonempty
      · obtain ⟨c, hc, hdist⟩ := exists_finset_center (fun i : s ↦ (i : E)) t htn hK
          (fun i _ ↦ hs i.property) (fun i _ j _ ↦ hdiam i i.property j j.property)
        refine ⟨c, mem_iInter.mpr fun i ↦ mem_iInter.mpr fun hi ↦ ⟨hc, ?_⟩⟩
        apply (hdist i hi).trans
        apply mul_le_mul_of_nonneg_right _ hD
        have hreal : (t.card : ℝ) ≤ (Module.finrank ℝ E : ℝ) + 1 := by exact_mod_cast ht
        have hpos : (0 : ℝ) < t.card := Nat.cast_pos.mpr htn.card_pos
        simpa only [add_sub_cancel_right] using radius_factor_mono hpos hreal
      · obtain ⟨c, _⟩ := hne
        exact ⟨c, by simp [Finset.not_nonempty_iff_eq_empty.mp htn]⟩
    obtain ⟨c, hc⟩ := helly_theorem_compact' hF hFc hall
    obtain ⟨x₀, hx₀⟩ := hempty
    exact ⟨c, (mem_iInter.mp hc ⟨x₀, hx₀⟩).1,
      fun x hx ↦ (mem_iInter.mp hc ⟨x, hx⟩).2⟩
  · obtain ⟨c, hc⟩ := hne
    exact ⟨c, hc, fun x hx ↦ False.elim (hempty ⟨x, hx⟩)⟩

/-- If all differences in the constraint set lie in a linear subspace, its
dimension replaces the ambient dimension in the radius bound. -/
theorem exists_mem_jung_center_of_sub_mem (V : Submodule ℝ E)
    (hK : Convex ℝ K) (hcomp : IsCompact K)
    (hne : K.Nonempty) (hV : ∀ x ∈ K, ∀ y ∈ K, x - y ∈ V)
    (hs : s ⊆ K) (hD : 0 ≤ D) (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    ∃ c ∈ K, ∀ x ∈ s,
      dist c x ≤ ((Module.finrank ℝ V : ℝ) / (Module.finrank ℝ V + 1 : ℝ)) * D := by
  obtain ⟨a, ha⟩ := hne
  let f : V →ᵃ[ℝ] E := V.subtype.toAffineMap + AffineMap.const ℝ V a
  have hf (v : V) : f v = (v : E) + a := rfl
  have hiso : Isometry f := Isometry.of_dist_eq fun v w ↦ by
    rw [hf, hf, dist_add_right]
    rfl
  have hK' : Convex ℝ (f ⁻¹' K) := hK.affine_preimage f
  have hc' : IsCompact (f ⁻¹' K) := hiso.isClosedEmbedding.isCompact_preimage hcomp
  have ha' : (0 : V) ∈ f ⁻¹' K := by
    change f 0 ∈ K
    simpa [hf] using ha
  have hdiam' : ∀ x ∈ f ⁻¹' s, ∀ y ∈ f ⁻¹' s, dist x y ≤ D := by
    intro x hx y hy
    rw [← hiso.dist_eq]
    exact hdiam (f x) hx (f y) hy
  obtain ⟨v, hv, hdist⟩ := hK'.exists_mem_jung_center hc' ⟨0, ha'⟩
    (preimage_mono hs) hD hdiam'
  refine ⟨f v, hv, fun x hx ↦ ?_⟩
  let w : V := ⟨x - a, hV x (hs hx) a ha⟩
  have hw : f w = x := by rw [hf]; exact sub_add_cancel x a
  have hws : w ∈ f ⁻¹' s := by change f w ∈ s; rwa [hw]
  rw [← hw, hiso.dist_eq]
  exact hdist w hws

/-- A Jung bound using the affine dimension of the constraint set. -/
theorem exists_mem_jung_center_affine (hK : Convex ℝ K) (hcomp : IsCompact K)
    (hne : K.Nonempty) (hs : s ⊆ K) (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    let m := Module.finrank ℝ (affineSpan ℝ K).direction
    ∃ c ∈ K, ∀ x ∈ s, dist c x ≤ ((m : ℝ) / (m + 1 : ℝ)) * D := by
  apply hK.exists_mem_jung_center_of_sub_mem _ hcomp hne _ hs hD hdiam
  intro x hx y hy
  exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hx) (subset_affineSpan ℝ K hy)

end Convex

namespace ProbabilitySimplex

variable {ι : Type*} [Fintype ι]

/-- The nonnegative real functions with total mass one. -/
def vectors : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- The probability vectors form a convex set. -/
theorem convex_vectors : Convex ℝ (vectors (ι := ι)) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  change (∑ i, (a * p i + b * q i)) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2, mul_one, mul_one]
  exact hab

/-- Probability vectors stay in the coordinate unit cube. -/
theorem le_one_of_mem {p : ι → ℝ} (hp : p ∈ vectors) (i : ι) : p i ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ _)

/-- The probability vectors form a compact set in the ordinary function space. -/
theorem isCompact_vectors : IsCompact (vectors (ι := ι)) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (α := ι → ℝ) (a := 0) (b := 1)) _ _
  · have hh : vectors (ι := ι) = (⋂ i, {p : ι → ℝ | 0 ≤ p i}) ∩
        {p : ι → ℝ | ∑ i, p i = 1} := by
      ext p
      simp only [vectors, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hh]
    exact (isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro p hp
    exact ⟨hp.1, fun i ↦ le_one_of_mem hp i⟩

/-- A coordinate vertex is a probability vector. -/
theorem vertex_mem [DecidableEq ι] (i : ι) : Pi.single i 1 ∈ vectors (ι := ι) := by
  exact ⟨fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩

/-- The unhalved absolute-sum distance on finite probability vectors. -/
def l1Distance (p q : ι → ℝ) : ℝ := ∑ i, |p i - q i|

/-- The absolute-sum distance is symmetric on the full real coordinate space. -/
theorem l1Distance_comm (p q : ι → ℝ) : l1Distance p q = l1Distance q p :=
  Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- The triangle inequality holds also for centers with signed coordinates. -/
theorem l1Distance_triangle (p q r : ι → ℝ) :
    l1Distance p r ≤ l1Distance p q + l1Distance q r := by
  unfold l1Distance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_le _ _ _

private abbrev L1 (ι : Type*) := PiLp 1 fun _ : ι ↦ ℝ

private def totalMass : L1 ι →ₗ[ℝ] ℝ where
  toFun p := ∑ i, p i
  map_add' p q := by
    change (∑ i, (p i + q i)) = _
    exact Finset.sum_add_distrib
  map_smul' a p := by
    change (∑ i, a * p i) = a * ∑ i, p i
    exact (Finset.mul_sum _ _ _).symm

private theorem mass_ker_finrank [Nonempty ι] :
    1 + Module.finrank ℝ (totalMass (ι := ι)).ker = Fintype.card ι := by
  classical
  have hsurj : Function.Surjective (totalMass (ι := ι)) := by
    intro x
    let i : ι := Classical.arbitrary ι
    refine ⟨WithLp.toLp 1 (Pi.single i x), ?_⟩
    change (∑ j, Pi.single i x j) = x
    simp
  have hh := (totalMass (ι := ι)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hh
  calc
    _ = Module.finrank ℝ (L1 ι) := hh
    _ = Module.finrank ℝ (ι → ℝ) := (WithLp.linearEquiv 1 ℝ (ι → ℝ)).finrank_eq
    _ = Fintype.card ι := by rw [Module.finrank_pi_fintype]; simp

private theorem dist_toLp_one (p q : ι → ℝ) :
    dist (WithLp.toLp 1 p) (WithLp.toLp 1 q) = l1Distance p q := by
  rw [PiLp.dist_eq_sum (by simp : 0 < (1 : ENNReal).toReal)]
  simp [l1Distance, Real.dist_eq]

/-- Every subset of the probability simplex has a probability center at
unhalved absolute-sum distance at most (1-1/n) times any diameter bound,
where n is the positive number of outcomes. -/
theorem exists_probability_jung_center [Nonempty ι] {s : Set (ι → ℝ)} {D : ℝ}
    (hs : s ⊆ vectors (ι := ι)) (hD : 0 ≤ D)
    (hdiam : ∀ p ∈ s, ∀ q ∈ s, l1Distance p q ≤ D) :
    ∃ c ∈ vectors (ι := ι), ∀ p ∈ s, l1Distance c p ≤ (1 - 1 / Fintype.card ι) * D := by
  classical
  let e := PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι ↦ ℝ)
  let K := e ⁻¹' vectors (ι := ι)
  let S := e ⁻¹' s
  have hK : Convex ℝ K := (convex_vectors (ι := ι)).linear_preimage e.toLinearMap
  have hcomp : IsCompact K := e.toHomeomorph.isClosedEmbedding.isCompact_preimage
    (isCompact_vectors (ι := ι))
  have hne : K.Nonempty := by
    let i : ι := Classical.arbitrary ι
    exact ⟨e.symm (Pi.single i 1), by
      change e (e.symm _) ∈ vectors (ι := ι)
      simpa only [e.apply_symm_apply] using (vertex_mem i)⟩
  have hsub : S ⊆ K := preimage_mono hs
  have hker : ∀ p ∈ K, ∀ q ∈ K, p - q ∈ (totalMass (ι := ι)).ker := by
    intro p hp q hq
    have hp' : totalMass p = 1 := (show e p ∈ vectors (ι := ι) from hp).2
    have hq' : totalMass q = 1 := (show e q ∈ vectors (ι := ι) from hq).2
    rw [LinearMap.mem_ker, map_sub, hp', hq', sub_self]
  have hmetric (p q : L1 ι) : dist p q = l1Distance (e p) (e q) := dist_toLp_one (e p) (e q)
  have hdiam' : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ D := by
    intro p hp q hq
    rw [hmetric]
    exact hdiam (e p) hp (e q) hq
  obtain ⟨p, hp, hpclose⟩ := hK.exists_mem_jung_center_of_sub_mem _ hcomp hne hker hsub hD hdiam'
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 1 + (Module.finrank ℝ (totalMass (ι := ι)).ker : ℝ) = Fintype.card ι := by
    exact_mod_cast (mass_ker_finrank (ι := ι))
  have hratio : (Module.finrank ℝ (totalMass (ι := ι)).ker : ℝ) /
      (Module.finrank ℝ (totalMass (ι := ι)).ker + 1 : ℝ) = 1 - 1 / Fintype.card ι := by
    rw [add_comm _ (1 : ℝ), hr, sub_div' hn.ne']
    congr 1
    linarith
  refine ⟨e p, hp, fun q hq ↦ ?_⟩
  have hh := hpclose (e.symm q) (show e (e.symm q) ∈ s by rwa [e.apply_symm_apply])
  rwa [hmetric, e.apply_symm_apply, hratio] at hh

/-- The unhalved absolute-sum distance of two probability vectors
is at most two. -/
theorem l1Distance_le_two {p q : ι → ℝ} (hp : p ∈ vectors) (hq : q ∈ vectors) :
    l1Distance p q ≤ 2 := by
  calc
    _ ≤ ∑ i, (p i + q i) := Finset.sum_le_sum fun i _ ↦ by
      exact abs_le.mpr ⟨by linarith [hp.1 i], by linarith [hq.1 i]⟩
    _ = 2 := by rw [Finset.sum_add_distrib, hp.2, hq.2]; norm_num

/-- The distance from p to the coordinate vertex i is twice the mass away
from coordinate i. -/
theorem l1Distance_vertex [DecidableEq ι] {p : ι → ℝ} (hp : p ∈ vectors) (i : ι) :
    l1Distance p (Pi.single i 1) = 2 * (1 - p i) := by
  let e : ι → ℝ := Pi.single i 1
  change l1Distance p e = _
  let t : Finset ι := Finset.univ.erase i
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  have hx : |p i - e i| = 1 - p i := by
    have hval : e i = 1 := by simp [e]
    rw [hval, abs_of_nonpos (sub_nonpos.mpr (le_one_of_mem hp i))]
    ring
  have hsum : (∑ j ∈ t, p j) + p i = 1 := (Finset.sum_erase_add _ p hi).trans hp.2
  have ht : (∑ j ∈ t, |p j - e j|) = ∑ j ∈ t, p j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hval : e j = 0 := by simp [e, Finset.ne_of_mem_erase hj]
    rw [hval, sub_zero, abs_of_nonneg (hp.1 j)]
  calc
    _ = (∑ j ∈ t, |p j - e j|) + |p i - e i| :=
      (Finset.sum_erase_add _ (fun j ↦ |p j - e j|) hi).symm
    _ = _ := by rw [ht, hx]; linarith

/-- At least one coordinate of any probability vector has no more mass
than the uniform probability. -/
theorem exists_coordinate_le_uniform [Nonempty ι] {p : ι → ℝ} (hp : p ∈ vectors) :
    ∃ i, p i ≤ 1 / Fintype.card ι := by
  classical
  by_contra! h
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlt : (∑ _i : ι, (1 / (Fintype.card ι : ℝ))) < ∑ i, p i := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ h i)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hp.2, mul_one_div,
    div_self hc, lt_self_iff_false] at hlt

/-- The probability center radius of all coordinate vertices is exactly
2(1-1/n). For at least two outcomes their diameter is two, so this family
certifies sharpness of the simplex Jung factor. -/
theorem isLeast_vertex_radius [Nonempty ι] [DecidableEq ι] :
    IsLeast {r : ℝ | ∃ c ∈ vectors (ι := ι), ∀ i, l1Distance c (Pi.single i 1) ≤ r}
      (2 * (1 - 1 / Fintype.card ι)) := by
  let c : ι → ℝ := fun _ ↦ 1 / Fintype.card ι
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hc : c ∈ vectors := by
    refine ⟨fun _ ↦ div_nonneg zero_le_one hn.le, ?_⟩
    simp [c, nsmul_eq_mul, hn.ne']
  constructor
  · exact ⟨c, hc, fun i ↦ (l1Distance_vertex hc i).le⟩
  · rintro r ⟨p, hp, hr⟩
    obtain ⟨i, hi⟩ := exists_coordinate_le_uniform hp
    have hh := hr i
    rw [l1Distance_vertex hp i] at hh
    linarith

/-- Two distinct vertices are at unhalved absolute-sum distance two. -/
theorem l1Distance_distinct_vertices [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    l1Distance (Pi.single i 1) (Pi.single j 1) = 2 := by
  rw [l1Distance_vertex (vertex_mem i) j, Pi.single_eq_of_ne hij.symm]
  norm_num

/-- With at least two outcomes, the coordinate vertices have ambient
absolute-sum radius one. Hence their constrained-to-ambient radius ratio
attains 2(1-1/n). -/
theorem isLeast_unrestricted_vertex_radius [Nontrivial ι] [DecidableEq ι] :
    IsLeast {r : ℝ | ∃ c : ι → ℝ, ∀ i, l1Distance c (Pi.single i 1) ≤ r} 1 := by
  constructor
  · refine ⟨0, fun i ↦ ?_⟩
    rw [l1Distance_comm]
    have hp := vertex_mem (ι := ι) i
    unfold l1Distance
    simpa only [Pi.zero_apply, sub_zero, abs_of_nonneg (hp.1 _)] using hp.2.le
  · rintro r ⟨c, hc⟩
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have hab := l1Distance_triangle (Pi.single i 1) c (Pi.single j 1)
    rw [l1Distance_distinct_vertices hij, l1Distance_comm (Pi.single i 1) c] at hab
    linarith [hc i, hc j]

end ProbabilitySimplex
