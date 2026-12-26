/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.CyclicInequality.CyclicReciprocal
public import QICLean.Channel.ChoiTypeMap.Basic
import QICLean.Analysis.CyclicInequality.SingularBoundary
import QICLean.Analysis.CyclicInequality.ForwardMatrix
import QICLean.Channel.ChoiTypeMap.Positivity
import QICLean.Analysis.Optimization.ProbabilitySimplex

/-!
# Yamagami's cyclic inequality at the cardinal parameter

This file proves the scalar cyclic inequality used in the middle range of
Wolf's Choi-type maps.  The argument follows Yamagami's variational route:
strong induction handles regular boundary points, the simultaneous-singularity
estimate excludes singular limits of a maximizing sequence, and the
Fourier--Hessian package together with the finite-coordinate Nowosad theorem
identifies the remaining positive maximizer.

## References

* S. Yamagami, *Cyclic inequalities*, Proc. Amer. Math. Soc. 118 (1993),
  521--527.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix Topology
open Filter Finset Nowosad

namespace Yamagami

private theorem forwardDenominator_comp_add
    (N m : ℕ) (s : ℝ) (x : ZMod N → ℝ) (a i : ZMod N) :
    forwardDenominator N m s (fun j ↦ x (j + a)) i =
      forwardDenominator N m s x (i + a) := by
  unfold forwardDenominator
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  abel_nf

private theorem functional_comp_add
    (N m : ℕ) [NeZero N] (s : ℝ) (x : ZMod N → ℝ) (a : ZMod N) :
    functional N m s (fun i ↦ x (i + a)) = functional N m s x := by
  unfold functional
  simp_rw [forwardDenominator_comp_add]
  exact Equiv.sum_comp (Equiv.addRight a)
    (fun i : ZMod N ↦ x i / forwardDenominator N m s x i)

private theorem tendsto_functional_of_denominators_ne
    {A : Type*} {l : Filter A} (N m : ℕ) [NeZero N] (s : ℝ)
    (x : A → ZMod N → ℝ) (a : ZMod N → ℝ)
    (hx : Tendsto x l (𝓝 a))
    (hden : ∀ i, forwardDenominator N m s a i ≠ 0) :
    Tendsto (fun t ↦ functional N m s (x t)) l
      (𝓝 (functional N m s a)) := by
  unfold functional
  exact tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_summand_of_denominator_ne m s x a hx i (hden i)

private theorem functional_le_uniformBound_of_positive
    (N m : ℕ) [NeZero N] (hmN : m < N) (x : ZMod N → ℝ)
    (hx : ∀ i, 0 < x i) :
    functional N m (N : ℝ) x ≤
      (N : ℝ) * (1 / ((N : ℝ) - (m : ℝ))) := by
  have hmNR : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
  unfold functional
  calc
    (∑ i : ZMod N, x i / forwardDenominator N m (N : ℝ) x i) ≤
        ∑ _i : ZMod N, 1 / ((N : ℝ) - (m : ℝ)) := by
      exact Finset.sum_le_sum fun i _ ↦
        (summand_nonneg_and_le m (N : ℝ) x hmNR hx i).2
    _ = (N : ℝ) * (1 / ((N : ℝ) - (m : ℝ))) := by
      simp [ZMod.card]

private theorem functional_card_le_one_one
    (N : ℕ) [NeZero N] (hN : 2 ≤ N) (x : ZMod N → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    functional N 1 (N : ℝ) x ≤ 1 := by
  let y : ZMod N → ℝ := fun i ↦ x (-i)
  have hy : ∀ i, 0 ≤ y i := fun i ↦ hx (-i)
  have horientation := functional_comp_neg N 1 (N : ℝ) y
  have hbound := Matrix.choiType_cyclic_reciprocal_one_of_nonneg hN y hy
  rw [show (fun i ↦ y (-i)) = x by
    funext i
    simp [y]] at horientation
  rw [horientation]
  simpa using hbound

private theorem functional_eq_one_of_isScalarVector
    (N m : ℕ) [NeZero N] (x : ZMod N → ℝ)
    (hx : ∀ i, 0 < x i) (hscalar : IsScalarVector x) :
    functional N m (N : ℝ) x = 1 := by
  obtain ⟨c, rfl⟩ := hscalar
  have hc : c ≠ 0 := by
    have hcpos := hx 0
    simpa using hcpos.ne'
  calc
    functional N m (N : ℝ) (c • (1 : ZMod N → ℝ)) =
        functional N m (N : ℝ) (fun i ↦ c * (1 : ZMod N → ℝ) i) := by
      rfl
    _ = functional N m (N : ℝ) (1 : ZMod N → ℝ) :=
      functional_mul N m (N : ℝ) c (1 : ZMod N → ℝ) hc
    _ = 1 := by
      change functional N m (N : ℝ) (fun _ ↦ 1) = 1
      rw [functional_one]
      exact div_self (Nat.cast_ne_zero.mpr (NeZero.ne N))

private theorem functional_card_le_one_of_has_zero
    (N m : ℕ) [NeZero N] (hN : 3 ≤ N) (hm : 2 ≤ m)
    (hmN : m ≤ N - 2) (x : ZMod N → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hzero : ∃ q, x q = 0)
    (hind : ∀ y : ZMod (N - 1) → ℝ, (∀ i, 0 ≤ y i) →
      @functional (N - 1) (m - 1) ⟨by omega⟩ (N - 1 : ℕ) y ≤ 1) :
    functional N m (N : ℝ) x ≤ 1 := by
  obtain ⟨q, hq⟩ := hzero
  let a : ZMod N := q - ((N - 1 : ℕ) : ZMod N)
  let y : ZMod N → ℝ := fun i ↦ x (i + a)
  have hy : ∀ i, 0 ≤ y i := fun i ↦ hx (i + a)
  have hlast : y ((N - 1 : ℕ) : ZMod N) = 0 := by
    simpa [y, a] using hq
  have hrecurrence := functional_le_deleteLastCoordinate
    N m hN hm hmN (N : ℝ) le_rfl y hy hlast
  have hdeleted : ∀ i, 0 ≤ deleteLastCoordinate N y i := fun i ↦ hy _
  have hcast : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    norm_num
  calc
    functional N m (N : ℝ) x = functional N m (N : ℝ) y :=
      (functional_comp_add N m (N : ℝ) x a).symm
    _ ≤ @functional (N - 1) (m - 1) ⟨by omega⟩
        ((N - 1 : ℕ) : ℝ) (deleteLastCoordinate N y) := by
      simpa [hcast] using hrecurrence
    _ ≤ 1 := hind (deleteLastCoordinate N y) hdeleted

private theorem functional_card_le_one_of_positive
    (N m : ℕ) [NeZero N] (hN : 3 ≤ N) (hm₁ : 1 ≤ m)
    (hm₂ : m ≤ N - 2) (x : ZMod N → ℝ) (hx : ∀ i, 0 < x i)
    (hboundary : ∀ a : ZMod N → ℝ, (∀ i, 0 ≤ a i) →
      (∃ i, a i = 0) → functional N m (N : ℝ) a ≤ 1) :
    functional N m (N : ℝ) x ≤ 1 := by
  by_contra hle
  have hxValue : 1 < functional N m (N : ℝ) x := lt_of_not_ge hle
  have hmN : m < N := by omega
  have hmNR : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
  -- A maximizing sequence of positive vectors, normalized to the simplex.
  let A : Set ℝ := functional N m (N : ℝ) '' {y | ∀ i, 0 < y i}
  have hAbdd : BddAbove A := ⟨_, by
    rintro _ ⟨y, hy, rfl⟩
    exact functional_le_uniformBound_of_positive N m hmN y hy⟩
  have hxA : functional N m (N : ℝ) x ∈ A := ⟨x, hx, rfl⟩
  obtain ⟨v, -, hv, hvA⟩ := exists_seq_tendsto_sSup ⟨_, hxA⟩ hAbdd
  choose y hy hyv using hvA
  have hysum (n : ℕ) : 0 < ∑ i, y n i :=
    Finset.sum_pos (fun i _ ↦ hy n i) Finset.univ_nonempty
  obtain ⟨b, hb, φ, hφ, hlim⟩ := isCompact_probabilitySimplex.tendsto_subseq
    (x := fun n ↦ normalize N (y n))
    fun n ↦ normalize_mem_stdSimplex N (y n) (fun i ↦ (hy n i).le) (hysum n)
  have hpos (n : ℕ) (i : ZMod N) : 0 < normalize N (y (φ n)) i := div_pos (hy _ i) (hysum _)
  have hval : Tendsto (fun n ↦ functional N m (N : ℝ) (normalize N (y (φ n)))) atTop
      (𝓝 (sSup A)) := by
    simp only [functional_normalize N m (N : ℝ) _ (hysum _).ne', hyv]
    exact hv.comp hφ.tendsto_atTop
  have hsup : 1 < sSup A := hxValue.trans_le (le_csSup hAbdd hxA)
  have hb0 : b ≠ 0 := by
    rintro rfl
    simpa using hb.2
  -- The limit is a regular point, it attains the supremum, and it is positive.
  have hbRegular : ∀ j, forwardDenominator N m (N : ℝ) b j ≠ 0 := by
    intro j hj
    have hlimsup := limsup_functional_le_card_ratio_of_singularDenominator
      m (N : ℝ) _ b hmN hmNR le_rfl hlim (Eventually.of_forall hpos) hb.1 hb0 ⟨j, hj⟩
    rw [div_self (Nat.cast_ne_zero.mpr (NeZero.ne N))] at hlimsup
    exact hsup.not_ge (hval.limsup_eq ▸ hlimsup)
  have hbValue : functional N m (N : ℝ) b = sSup A :=
    tendsto_nhds_unique
      (tendsto_functional_of_denominators_ne N m (N : ℝ) _ b hlim hbRegular) hval
  have hbPositive : b ∈ positiveInvertibles := by
    rw [mem_positiveInvertibles]
    refine fun i ↦ (hb.1 i).lt_of_ne' fun hi ↦ hsup.not_ge ?_
    exact hbValue ▸ hboundary b hb.1 ⟨i, hi⟩
  have hlocalFunctional :
      IsLocalMaxOn (functional N m (N : ℝ)) positiveInvertibles b :=
    IsMaxOn.isLocalMaxOn <| isMaxOn_iff.mpr fun z hz ↦
      hbValue ▸ le_csSup hAbdd ⟨z, mem_positiveInvertibles.mp hz, rfl⟩
  have hS := forwardMatrix_isUnit_det N m hN hm₁ hm₂ (N : ℝ) le_rfl
  have hlocalLambda : IsLocalMaxOn
      (fun z ↦ lambdaT (inverseOperator (forwardMatrix N m (N : ℝ)))
        (forwardMatrix N m (N : ℝ) *ᵥ z))
      positiveInvertibles b := by
    simpa only [← functional_eq_lambdaT_inverseOperator_mulVec N m
      (N : ℝ) hS] using hlocalFunctional
  have hbScalar : IsScalarVector b :=
    lemma_three_localMax_isScalar
      (forwardMatrix N m (N : ℝ)) (N : ℝ) b hS
      (forwardMatrix_nonnegative_of_sourceRange N m hm₂ (N : ℝ) le_rfl)
      (by exact_mod_cast (show 0 < N by omega))
      (forwardMatrix_mulVec_one N m (N : ℝ))
      (forwardMatrix_transpose_mulVec_one N m (N : ℝ))
      (hessianMatrix_forwardMatrix_posSemidef N m hN hm₁ hm₂ (N : ℝ) le_rfl)
      (fun z hz ↦
        (hessianMatrix_forwardMatrix_mulVec_eq_zero_iff_isScalarVector
          N m hN hm₁ hm₂ (N : ℝ) le_rfl z).mp hz)
      hbPositive hlocalLambda
  rw [← hbValue, functional_eq_one_of_isScalarVector N m b
    (mem_positiveInvertibles.mp hbPositive) hbScalar] at hsup
  exact lt_irrefl 1 hsup

/-- At the stride-one endpoint `m = N - 1` with `s = N`, every forward
denominator is the total mass `∑ j, x j`. -/
private theorem forwardDenominator_card_pred (n : ℕ) (x : ZMod (n + 1) → ℝ)
    (i : ZMod (n + 1)) :
    forwardDenominator (n + 1) n ((n + 1 : ℕ) : ℝ) x i = ∑ j, x j := by
  have hsum : ∑ j, x j =
      ∑ k : Fin (n + 1), x (i + ((k.val : ℕ) : ZMod (n + 1))) := by
    rw [← Equiv.sum_comp (Equiv.addLeft i) x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact congrArg (fun j ↦ x (i + j)) (ZMod.natCast_zmod_val (n := n + 1) k).symm
  rw [hsum, Fin.sum_univ_succ, forwardDenominator]
  push_cast
  simp

/-- The endpoint `m = N - 1` of Yamagami's cardinal inequality: there
`f_{N,N-1,N}(x) = (∑ x_i) / (∑ x_j)`, which is `1` unless `x = 0`.  No
nonnegativity is needed. -/
private theorem functional_card_pred_le_one (n : ℕ) (x : ZMod (n + 1) → ℝ) :
    functional (n + 1) n ((n + 1 : ℕ) : ℝ) x ≤ 1 := by
  simp only [functional, forwardDenominator_card_pred, ← Finset.sum_div]
  exact div_self_le_one _

/-- Yamagami's cyclic reciprocal inequality at the cardinal parameter
(Yamagami 1993, stride `l = 1`, `s = n`, `1 ≤ m ≤ n - 1`): every nonnegative
cyclic vector satisfies `f_{N,m,N}(x) ≤ 1`, with Lean's totalized value for
singular summands.  The middle range `m ≤ N - 2` is the variational argument;
the endpoint `m = N - 1`, where Lemma 6's open-disc condition fails, holds
because every denominator is the total mass.  See
`docs/paper-gaps/yamagami93_lemma6_endpoint.tex`. -/
theorem functional_card_le_one
    (N m : ℕ) [NeZero N] (hm₁ : 1 ≤ m)
    (hm₂ : m ≤ N - 1) (x : ZMod N → ℝ) (hx : ∀ i, 0 ≤ x i) :
    functional N m (N : ℝ) x ≤ 1 := by
  rcases (show m = N - 1 ∨ m ≤ N - 2 by omega) with hm | hm₂
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    obtain rfl : m = n := by omega
    exact functional_card_pred_le_one m x
  have hN : 3 ≤ N := by omega
  suffices hAll :
      ∀ d : ℕ, (hd : 3 ≤ d) →
        let _ : NeZero d := ⟨by omega⟩
        ∀ k : ℕ, 1 ≤ k → k ≤ d - 2 → ∀ y : ZMod d → ℝ,
          (∀ i, 0 ≤ y i) → functional d k (d : ℝ) y ≤ 1 by
    exact hAll N hN m hm₁ hm₂ x hx
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro hd
      dsimp only
      let _ : NeZero d := ⟨by omega⟩
      intro k hk₁ hk₂ y hy
      by_cases hkOne : k = 1
      · subst k
        exact functional_card_le_one_one d (by omega) y hy
      · have hk : 2 ≤ k := by omega
        have hsmaller : ∀ z : ZMod (d - 1) → ℝ, (∀ i, 0 ≤ z i) →
            @functional (d - 1) (k - 1) ⟨by omega⟩
              (d - 1 : ℕ) z ≤ 1 := by
          intro z hz
          exact ih (d - 1) (by omega) (by omega) (k - 1)
            (by omega) (by omega) z hz
        by_cases hzero : ∃ i, y i = 0
        · exact functional_card_le_one_of_has_zero
            d k hd hk hk₂ y hy hzero hsmaller
        · have hyPositive : ∀ i, 0 < y i := by
            intro i
            exact lt_of_le_of_ne (hy i)
              (Ne.symm fun hi ↦ hzero ⟨i, hi⟩)
          apply functional_card_le_one_of_positive
            d k hd hk₁ hk₂ y hyPositive
          intro a ha haZero
          exact functional_card_le_one_of_has_zero
            d k hd hk hk₂ a ha haZero hsmaller

end Yamagami

namespace Matrix

variable {d n : ℕ}

/-- In the middle of Wolf's range, the reciprocal sum of the Choi rank-one
weights is at most one.  Negating the cyclic index converts Yamagami's forward
window into the backward window in `choiTypeRankOneWeight`. -/
theorem choiTypeRankOneWeight_reciprocal_sum_middle [NeZero d]
    (hd : 3 ≤ d) (hn₁ : 2 ≤ n) (hn₂ : n ≤ d - 3) (v : ZMod d → ℂ) :
    ∑ i, ‖v i‖ ^ 2 / choiTypeRankOneWeight d n v i ≤ 1 := by
  let x : ZMod d → ℝ := fun i ↦ ‖v i‖ ^ 2
  have hbound := Yamagami.functional_card_le_one d n (by omega) (by omega)
    (fun i ↦ x (-i)) fun i ↦ sq_nonneg _
  rw [Yamagami.functional_comp_neg d n (d : ℝ) x] at hbound
  simpa only [x, choiTypeRankOneWeight] using hbound

/-- Rank-one positivity for the Choi-type map in the middle range
`2 ≤ n ≤ d - 3`. -/
theorem choiTypeMap_vecMulVec_posSemidef_middle [NeZero d]
    (hd : 3 ≤ d) (hn₁ : 2 ≤ n) (hn₂ : n ≤ d - 3) (v : ZMod d → ℂ) :
    (choiTypeMap d n (vecMulVec v (star v))).PosSemidef := by
  refine choiTypeMap_vecMulVec_posSemidef_of_weight_sum_le_one n v (by omega) ?_
  exact choiTypeRankOneWeight_reciprocal_sum_middle hd hn₁ hn₂ v

/-- Positivity of the Choi-type map throughout Wolf's range
`1 ≤ n ≤ d - 2`.  The two endpoints use their direct proofs; the remaining
case is Yamagami's cyclic inequality followed by the rank-one criterion. -/
theorem choiTypeMap_isPositiveMap [NeZero d]
    (hd : 3 ≤ d) (hn₁ : 1 ≤ n) (hn₂ : n ≤ d - 2) :
    IsPositiveMap (choiTypeMap d n) := by
  by_cases hnBottom : n = 1
  · subst n
    exact choiTypeMap_isPositiveMap_one hd
  by_cases hnTop : n = d - 2
  · subst n
    exact choiTypeMap_isPositiveMap_sub_two hd
  refine isPositiveMap_of_forall_vecMulVec_posSemidef _ fun v ↦ ?_
  exact choiTypeMap_vecMulVec_posSemidef_middle hd (by omega) (by omega) v

end Matrix
