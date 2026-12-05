/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Order.Lattice

/-!
# Minimax certificates for finite matrix games

The minimizing player's vectors of expected column payoffs form a compact convex set.
Separating it from the open strict lower box at its minimum worst payoff produces a
nonnegative, nonzero functional. Its normalized coordinates give the maximizing player's
certificate. This is the finite minimax theorem of [von Neumann](https://doi.org/10.1007/BF01448847).
-/

open Convexity
open scoped BigOperators

noncomputable section

namespace FiniteGame

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private def probabilityVectors (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem isCompact_probabilityVectors : IsCompact (probabilityVectors ι) := by
  have heq : probabilityVectors ι = Set.range (fun p : StdSimplex ℝ ι ↦ ⇑p.weights) := by
    rw [StdSimplex.range_toFun_comp_weights]
    ext p
    simp [probabilityVectors]
  rw [heq]
  exact isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

private theorem convex_probabilityVectors : Convex ℝ (probabilityVectors ι) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

private theorem single_mem_probabilityVectors [DecidableEq ι] (i : ι) :
    Pi.single i 1 ∈ probabilityVectors ι := by
  refine ⟨fun j ↦ ?_, by simp⟩
  simp only [Pi.single_apply]
  split <;> norm_num

private def columnPayoff (A : ι → κ → ℝ) : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun p j := ∑ i, p i * A i j
  map_add' p q := by
    funext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a p := by
    funext j
    simp [mul_assoc, Finset.mul_sum]

private def worstColumn [Nonempty κ] (x : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

private theorem continuous_worstColumn [Nonempty κ] : Continuous (worstColumn (κ := κ)) := by
  unfold worstColumn
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ continuous_apply j

private theorem linearValue_eq_sum [DecidableEq κ] (f : (κ → ℝ) →L[ℝ] ℝ) (x : κ → ℝ) :
    f x = ∑ j, f (Pi.single j 1) * x j := by
  have hx : ∑ j, x j • (Pi.single j 1 : κ → ℝ) = x := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hx]
  simp [mul_comm]

omit [Fintype κ] in
private theorem functional_le_of_le_level (f : (κ → ℝ) →L[ℝ] ℝ) (r u : ℝ)
    (h : ∀ x : κ → ℝ, (∀ j, x j < r) → f x < u)
    (x : κ → ℝ) (hx : ∀ j, x j ≤ r) : f x ≤ u := by
  let g : ℝ → κ → ℝ := fun e j ↦ x j - e
  have hg : Continuous g := continuous_pi fun _ ↦ continuous_const.sub continuous_id
  have hc : IsClosed {e : ℝ | f (g e) ≤ u} :=
    isClosed_le (f.continuous.comp hg) continuous_const
  have hsub : Set.Ioi (0 : ℝ) ⊆ {e : ℝ | f (g e) ≤ u} := by
    intro e he
    exact (h (g e) fun j ↦ (sub_lt_self _ (Set.mem_Ioi.mp he)).trans_le (hx j)).le
  have h0 : (0 : ℝ) ∈ closure (Set.Ioi 0) := by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl
  have hh := hc.closure_subset (closure_mono hsub h0)
  have heq : g 0 = x := by ext j; exact sub_zero _
  simpa only [Set.mem_ofPred_eq, heq] using hh

/-- A finite real payoff matrix has probability vectors and a value certified by
all pure strategies. The row player minimizes and the column player maximizes. -/
theorem exists_probability_saddle [Nonempty ι] [Nonempty κ] (A : ι → κ → ℝ) :
    ∃ (p : ι → ℝ) (q : κ → ℝ) (v : ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧
      (∀ j, (∑ i, p i * A i j) ≤ v) ∧
      (∀ i, v ≤ ∑ j, q j * A i j) := by
  classical
  let T := columnPayoff A
  let K := T '' probabilityVectors ι
  have hcK : Convex ℝ K := convex_probabilityVectors.linear_image T
  have hk : IsCompact K :=
    isCompact_probabilityVectors.image T.toContinuousLinearMap.continuous
  have hkne : K.Nonempty :=
    ⟨T (Pi.single (Classical.choice ‹Nonempty ι›) 1),
      _, single_mem_probabilityVectors _, rfl⟩
  obtain ⟨x, ⟨p, hp, rfl⟩, hx⟩ := hk.exists_isMinOn hkne continuous_worstColumn.continuousOn
  let v := worstColumn (T p)
  let U : Set (κ → ℝ) := {y | ∀ j, y j < v}
  have hcU : Convex ℝ U := by
    have hu : U = ⋂ j, (LinearMap.proj j : (κ → ℝ) →ₗ[ℝ] ℝ) ⁻¹' Set.Iio v := by
      ext y
      simp [U]
    rw [hu]
    exact convex_iInter fun _ ↦ (convex_Iio v).linear_preimage _
  have hoU : IsOpen U := by
    have hu : U = ⋂ j, (fun y : κ → ℝ ↦ y j) ⁻¹' Set.Iio v := by
      ext y
      simp [U]
    rw [hu]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Iio.preimage (continuous_apply j)
  have hdis : Disjoint U K := by
    refine Set.disjoint_left.mpr fun y hy hyK ↦ ?_
    have hlt : worstColumn y < v := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ hy j
    exact (not_lt_of_ge (hx hyK)) hlt
  obtain ⟨f, u, hu, hK⟩ := geometric_hahn_banach_open hcU hoU hcK hdis
  let a := fun j ↦ f (Pi.single j 1)
  let c : κ → ℝ := fun _ ↦ v
  have hbound (y : κ → ℝ) (hy : ∀ j, y j ≤ v) : f y ≤ u :=
    functional_le_of_le_level f v u hu y hy
  have hnonneg (j : κ) : 0 ≤ a j := by
    by_contra! h
    let t := (u - f c + 1) / (-a j)
    have hfc := hbound c fun _ ↦ le_rfl
    have ht : 0 ≤ t := div_nonneg (by linarith) (neg_nonneg.mpr h.le)
    have hh := hbound (c - t • Pi.single j 1) (by
      intro k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, sub_le_self_iff]
      exact mul_nonneg ht (single_mem_probabilityVectors (ι := κ) j |>.1 k))
    change f (c - t • Pi.single j 1) ≤ u at hh
    rw [map_sub, map_smul] at hh
    change f c - t * a j ≤ u at hh
    have ht' : t * (-a j) = u - f c + 1 := div_mul_cancel₀ _ (neg_ne_zero.mpr h.ne)
    linarith only [hh, ht']
  have hpos : 0 < ∑ j, a j := by
    apply Finset.sum_pos' (fun j _ ↦ hnonneg j)
    by_contra! hz
    have hzero (j : κ) : a j = 0 := le_antisymm (hz j (Finset.mem_univ _)) (hnonneg j)
    have hfzero (y : κ → ℝ) : f y = 0 := by
      rw [linearValue_eq_sum]
      change (∑ j, a j * y j) = 0
      simp only [hzero, zero_mul, Finset.sum_const_zero]
    obtain ⟨y, hy⟩ := hkne
    have hmin : u ≤ 0 := hfzero y ▸ hK y hy
    have hlt := hu (fun _ ↦ v - 1) (by intro j; exact sub_lt_self _ zero_lt_one)
    rw [hfzero] at hlt
    exact (not_lt_of_ge hmin) hlt
  let q := fun j ↦ a j / ∑ k, a k
  refine ⟨p, q, v, hp.1, hp.2, fun j ↦ div_nonneg (hnonneg j) hpos.le, ?_, ?_, ?_⟩
  · change (∑ j, a j / ∑ k, a k) = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hpos.ne']
  · intro j
    exact Finset.le_sup' (T p) (Finset.mem_univ j)
  · intro i
    have hi := (hbound c fun _ ↦ le_rfl).trans
      (hK (T (Pi.single i 1)) ⟨_, single_mem_probabilityVectors i, rfl⟩)
    have heq : T (Pi.single i 1) = A i := by
      ext j
      simp [T, columnPayoff, Pi.single_apply, Finset.sum_ite_eq']
    rw [heq, linearValue_eq_sum f c, linearValue_eq_sum f (A i)] at hi
    change (∑ j, a j * v) ≤ ∑ j, a j * A i j at hi
    rw [← Finset.sum_mul] at hi
    have hq : (∑ j, q j * A i j) = (∑ j, a j * A i j) / ∑ j, a j := by
      simp only [q, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_right_comm _ _ _
    rw [hq, le_div_iff₀ hpos, mul_comm v]
    exact hi

/-- Weak duality for finite games: a column player's guaranteed payoff cannot
exceed a row player's worst-case bound. Average the pure-strategy inequalities
against the two distributions and interchange the finite sums. -/
theorem le_of_probability_certificates (A : ι → κ → ℝ)
    (p : ι → ℝ) (q : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) {u v : ℝ}
    (hu : ∀ i, u ≤ ∑ j, q j * A i j) (hv : ∀ j, (∑ i, p i * A i j) ≤ v) :
    u ≤ v := by
  calc
    u = ∑ i, p i * u := by rw [← Finset.sum_mul, hp1, one_mul]
    _ ≤ ∑ i, p i * ∑ j, q j * A i j :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu i) (hp i)
    _ = ∑ j, q j * ∑ i, p i * A i j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm]
    _ ≤ ∑ j, q j * v :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (hq j)
    _ = v := by rw [← Finset.sum_mul, hq1, one_mul]

/-- The least achievable upper bound against every column and the greatest
achievable lower bound against every row are the same attained value. -/
theorem exists_isLeast_isGreatest_mixed_bounds [Nonempty ι] [Nonempty κ] (A : ι → κ → ℝ) :
    ∃ v : ℝ,
      IsLeast {x : ℝ | ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
        ∀ j, (∑ i, p i * A i j) ≤ x} v ∧
      IsGreatest {x : ℝ | ∃ q : κ → ℝ, (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧
        ∀ i, x ≤ ∑ j, q j * A i j} v := by
  obtain ⟨p, q, v, hp, hp1, hq, hq1, hcol, hrow⟩ := exists_probability_saddle A
  refine ⟨v, ⟨⟨p, hp, hp1, hcol⟩, ?_⟩, ⟨⟨q, hq, hq1, hrow⟩, ?_⟩⟩
  · rintro x ⟨p', hp', hp1', hx⟩
    exact le_of_probability_certificates A p' q hp' hp1' hq hq1 hrow hx
  · rintro x ⟨q', hq', hq1', hx⟩
    exact le_of_probability_certificates A p q' hp hp1 hq' hq1' hx hcol

end FiniteGame
