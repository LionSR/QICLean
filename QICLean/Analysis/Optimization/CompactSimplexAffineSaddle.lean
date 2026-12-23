/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.Order.SaddlePoint
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Sion

/-!
# Attained dual certificates for affine simplex games

The minimizing player picks a probability vector. The maximizing player picks
a point in a nonempty compact convex set of real score vectors with offsets.
A point with scores `s` and offset `b` gives payoff `b - ∑ i, p i * s i`.
The best guaranteed payoff of that point is `b - max i, s i`.

Sion's minimax theorem gives an optimal probability vector and an optimal
test. A feasible pair is a saddle exactly when the test bounds all the
payoffs at the chosen probability vector and that vector is supported on
the test's maximizing scores. The test set need not be a polytope.
-/

@[expose] public section

open Convexity
open scoped BigOperators

noncomputable section

namespace SimplexAffineGame

variable {ι : Type*} [Fintype ι]

/-- Probability vectors in the real coordinate space. -/
def probabilitySimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Choosing one coordinate with probability one gives a feasible vector. -/
theorem single_mem_probabilitySimplex [DecidableEq ι] (i : ι) :
    Pi.single i 1 ∈ probabilitySimplex ι := by
  refine ⟨fun j ↦ ?_, by simp⟩
  simp only [Pi.single_apply]
  split <;> norm_num

/-- The probability simplex is convex in real coordinates. -/
theorem convex_probabilitySimplex : Convex ℝ (probabilitySimplex ι) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

/-- The probability simplex is compact in the coordinate topology. -/
theorem isCompact_probabilitySimplex : IsCompact (probabilitySimplex ι) := by
  have heq : probabilitySimplex ι = Set.range (fun p : StdSimplex ℝ ι ↦ ⇑p.weights) := by
    rw [StdSimplex.range_toFun_comp_weights]
    ext p
    simp [probabilitySimplex]
  rw [heq]
  exact isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

/-- Affine payoff at a probability vector and a test point of scores and offset. -/
def payoff (p : ι → ℝ) (z : (ι → ℝ) × ℝ) : ℝ :=
  z.2 - ∑ i, p i * z.1 i

/-- The highest score of a test point. -/
def peak [Nonempty ι] (z : (ι → ℝ) × ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty z.1

/-- The payoff a test point guarantees against all probability vectors. -/
def dualPayoff [Nonempty ι] (z : (ι → ℝ) × ℝ) : ℝ :=
  z.2 - peak z

variable [Nonempty ι]

/-- Every score is bounded by the peak. -/
theorem score_le_peak (z : (ι → ℝ) × ℝ) (i : ι) : z.1 i ≤ peak z :=
  Finset.le_sup' z.1 (Finset.mem_univ i)

/-- The payoff gap is the mean of the nonnegative score gaps. -/
theorem payoff_sub_dualPayoff_eq {p : ι → ℝ} (hp : p ∈ probabilitySimplex ι)
    (z : (ι → ℝ) × ℝ) :
    payoff p z - dualPayoff z = ∑ i, p i * (peak z - z.1 i) := by
  simp only [payoff, dualPayoff, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hp.2, one_mul]
  ring

/-- A feasible probability vector cannot pay less than the test's guaranteed payoff. -/
theorem dualPayoff_le_payoff {p : ι → ℝ} (hp : p ∈ probabilitySimplex ι)
    (z : (ι → ℝ) × ℝ) : dualPayoff z ≤ payoff p z := by
  rw [← sub_nonneg, payoff_sub_dualPayoff_eq hp]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i) (sub_nonneg.mpr (score_le_peak z i))

/-- The guaranteed payoff is attained precisely by probability vectors
supported on peak scores. Ties are allowed. -/
theorem payoff_eq_dualPayoff_iff {p : ι → ℝ} (hp : p ∈ probabilitySimplex ι)
    (z : (ι → ℝ) × ℝ) :
    payoff p z = dualPayoff z ↔ ∀ i, p i ≠ 0 → z.1 i = peak z := by
  rw [← sub_eq_zero, payoff_sub_dualPayoff_eq hp]
  constructor
  · intro h i hi
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) ↦ mul_nonneg (hp.1 j)
        (sub_nonneg.mpr (score_le_peak z j)))).mp h i (Finset.mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi)).symm
  · intro h
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : p i = 0
    · simp [hi]
    · rw [h i hi, sub_self, mul_zero]

/-- A pure strategy attains the best response to any one test point. -/
theorem exists_single_payoff_eq_dualPayoff [DecidableEq ι] (z : (ι → ℝ) × ℝ) :
    ∃ i, payoff (Pi.single i 1) z = dualPayoff z := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty z.1
  refine ⟨i, (payoff_eq_dualPayoff_iff (single_mem_probabilitySimplex i) z).mpr ?_⟩
  intro j hj
  have hji : j = i := by
    by_contra hji
    exact hj (by simp [hji])
  simpa only [hji, peak] using hi.symm

/-- For a fixed test, its guaranteed payoff is the attained minimum on the simplex. -/
theorem isLeast_payoff_image_probabilitySimplex (z : (ι → ℝ) × ℝ) :
    IsLeast ((fun p ↦ payoff p z) '' probabilitySimplex ι) (dualPayoff z) := by
  classical
  obtain ⟨i, hi⟩ := exists_single_payoff_eq_dualPayoff z
  exact ⟨⟨Pi.single i 1, single_mem_probabilitySimplex i, hi⟩,
    fun _ ⟨p, hp, he⟩ ↦ he ▸ dualPayoff_le_payoff hp z⟩

omit [Nonempty ι] in
private theorem payoff_mix_probability (p q : ι → ℝ) (z : (ι → ℝ) × ℝ)
    (a b : ℝ) (hab : a + b = 1) :
    payoff (a • p + b • q) z = a * payoff p z + b * payoff q z := by
  simp only [payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -(z.2 * hab)

omit [Nonempty ι] in
private theorem payoff_mix_test (p : ι → ℝ) (z w : (ι → ℝ) × ℝ) (a b : ℝ) :
    payoff p (a • z + b • w) = a * payoff p z + b * payoff p w := by
  simp only [payoff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have h (c : ℝ) (u : ι → ℝ) : (∑ i, p i * (c * u i)) = c * ∑ i, p i * u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, h]
  ring

/-- The guaranteed payoff is concave in the offsets and scores. -/
theorem concaveOn_dualPayoff : ConcaveOn ℝ (Set.univ : Set ((ι → ℝ) × ℝ)) dualPayoff := by
  classical
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb _
  obtain ⟨i, hi⟩ := exists_single_payoff_eq_dualPayoff (a • z + b • w)
  rw [← hi, payoff_mix_test]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (dualPayoff_le_payoff (single_mem_probabilitySimplex i) z) ha)
    (mul_le_mul_of_nonneg_left (dualPayoff_le_payoff (single_mem_probabilitySimplex i) w) hb)

omit [Nonempty ι] in
private theorem continuous_payoff_probability (z : (ι → ℝ) × ℝ) :
    Continuous (fun p ↦ payoff p z) := by
  exact continuous_const.sub (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).mul continuous_const)

omit [Nonempty ι] in
private theorem continuous_payoff_test (p : ι → ℝ) : Continuous (payoff p) := by
  exact continuous_snd.sub (continuous_finsetSum _ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp continuous_fst))

/-- The affine game between a simplex and a nonempty compact convex test set
has an attained saddle. Neither a finite vertex representation of the test
set nor an interior point is needed. -/
theorem exists_isSaddlePointOn_payoff {K : Set ((ι → ℝ) × ℝ)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hn : K.Nonempty) :
    ∃ p ∈ probabilitySimplex ι, ∃ z ∈ K,
      IsSaddlePointOn (probabilitySimplex ι) K payoff p z := by
  classical
  have hp : (probabilitySimplex ι).Nonempty :=
    ⟨_, single_mem_probabilitySimplex (Classical.arbitrary ι)⟩
  apply Sion.exists_isSaddlePointOn hp convex_probabilitySimplex isCompact_probabilitySimplex
    ?_ ?_ hconv hn hK ?_ ?_
  · intro z _
    exact (continuous_payoff_probability z).continuousOn.lowerSemicontinuousOn
  · intro z _
    apply ConvexOn.quasiconvexOn
    refine ⟨convex_probabilitySimplex, ?_⟩
    intro p _ q _ a b _ _ hab
    exact (payoff_mix_probability p q z a b hab).le
  · intro p _
    exact (continuous_payoff_test p).continuousOn.upperSemicontinuousOn
  · intro p _
    apply ConcaveOn.quasiconcaveOn
    refine ⟨hconv, ?_⟩
    intro z _ w _ a b _ _ _
    exact (payoff_mix_test p z w a b).ge

/-- A feasible pair is a saddle exactly when the test bounds all payoffs at the
chosen probability vector and that vector is supported on the peak scores. -/
theorem isSaddlePointOn_payoff_iff {K : Set ((ι → ℝ) × ℝ)} {p : ι → ℝ}
    {z : (ι → ℝ) × ℝ} (hp : p ∈ probabilitySimplex ι) (hz : z ∈ K) :
    IsSaddlePointOn (probabilitySimplex ι) K payoff p z ↔
      (∀ w ∈ K, payoff p w ≤ dualPayoff z) ∧ (∀ i, p i ≠ 0 → z.1 i = peak z) := by
  constructor
  · intro h
    have hle : payoff p z ≤ dualPayoff z := by
      obtain ⟨q, hq, heq⟩ := (isLeast_payoff_image_probabilitySimplex z).1
      simpa only [heq] using h q hq z hz
    have he := le_antisymm hle (dualPayoff_le_payoff hp z)
    refine ⟨?_, (payoff_eq_dualPayoff_iff hp z).mp he⟩
    intro w hw
    rw [← he]
    exact h p hp w hw
  · rintro ⟨h, -⟩ q hq w hw
    exact (h w hw).trans (dualPayoff_le_payoff hq z)

/-- Both sides attain the same value: minimizing the worst payoff over the
simplex equals maximizing the guaranteed payoff over the tests. The conclusion
includes weak-duality bounds valid for every feasible strategy. -/
theorem exists_attained_simplex_minimax {K : Set ((ι → ℝ) × ℝ)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hn : K.Nonempty) :
    ∃ p ∈ probabilitySimplex ι, ∃ z ∈ K,
      IsGreatest ((payoff p) '' K) (dualPayoff z) ∧
      IsGreatest (dualPayoff '' K) (dualPayoff z) ∧
      ∀ q ∈ probabilitySimplex ι, dualPayoff z ≤ payoff q z := by
  obtain ⟨p, hp, z, hz, hsaddle⟩ := exists_isSaddlePointOn_payoff hK hconv hn
  obtain ⟨hbound, hsupport⟩ := (isSaddlePointOn_payoff_iff hp hz).mp hsaddle
  have heq := (payoff_eq_dualPayoff_iff hp z).mpr hsupport
  refine ⟨p, hp, z, hz, ⟨⟨z, hz, heq⟩, ?_⟩, ⟨⟨z, hz, rfl⟩, ?_⟩,
    fun q hq ↦ dualPayoff_le_payoff hq z⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hbound w hw
  · rintro _ ⟨w, hw, rfl⟩
    exact (dualPayoff_le_payoff hp w).trans (hbound w hw)

/-- The worst-case optimization and its dual have the same real value. The
suprema are finite because each payoff is continuous on a compact test set. -/
theorem sInf_sSup_payoff_eq_sSup_dualPayoff {K : Set ((ι → ℝ) × ℝ)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hn : K.Nonempty) :
    sInf ((fun p ↦ sSup ((payoff p) '' K)) '' probabilitySimplex ι) =
      sSup (dualPayoff '' K) := by
  obtain ⟨p, hp, z, hz, hprimal, hdual, hweak⟩ := exists_attained_simplex_minimax hK hconv hn
  have hmin : IsLeast ((fun q ↦ sSup ((payoff q) '' K)) '' probabilitySimplex ι)
      (dualPayoff z) := by
    refine ⟨⟨p, hp, hprimal.csSup_eq⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (hweak q hq).trans (le_csSup ((hK.image (continuous_payoff_test q)).bddAbove)
      ⟨z, hz, rfl⟩)
  rw [hmin.csInf_eq, hdual.csSup_eq]

/-- Pull the compact-game certificate back along any continuous affine
parameterization. The optimal test is chosen in the original feasible set,
not only in the image of its scores. -/
theorem exists_attained_simplex_minimax_of_affine
    {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    {K : Set V} (hK : IsCompact K) (hconv : Convex ℝ K) (hn : K.Nonempty)
    (L : V →ᵃ[ℝ] (ι → ℝ) × ℝ) (hL : Continuous L) :
    ∃ p ∈ probabilitySimplex ι, ∃ z ∈ K,
      IsGreatest ((fun w ↦ payoff p (L w)) '' K) (dualPayoff (L z)) ∧
      IsGreatest ((fun w ↦ dualPayoff (L w)) '' K) (dualPayoff (L z)) ∧
      ∀ q ∈ probabilitySimplex ι, dualPayoff (L z) ≤ payoff q (L z) := by
  obtain ⟨p, hp, _, ⟨z, hz, rfl⟩, hprim, hdual, hweak⟩ :=
    exists_attained_simplex_minimax (hK.image hL) (hconv.affine_image L) (hn.image L)
  refine ⟨p, hp, z, hz, ?_, ?_, hweak⟩
  · rw [← Set.image_image]
    exact hprim
  · rw [← Set.image_image]
    exact hdual

end SimplexAffineGame
