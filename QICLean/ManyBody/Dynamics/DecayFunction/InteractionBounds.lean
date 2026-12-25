/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.GraphBall

/-!
# Sums of the terms of an interaction with a decay bound

Let the weights `β k ≥ 0` of supports `T k` have an `F`-decay bound `b`. The weights of the supports
near a region and far from it, of large diameter, and of the neighbourhoods of the supports are
bounded by sums of `F`. The bounds use only that `b F(d(x, y))` bounds the weight of the supports
containing `x` and `y`, and count each support at least once.

## Main results

* `ManyBody.HasDecayBound.sum_meeting_le`, `ManyBody.HasDecayBound.sum_mul_sum_sum_le`: supports
  that meet given regions.
* `ManyBody.HasDecayBound.sum_norm_commutator_le`: commutators with these terms.
* `ManyBody.HasDecayBound.sum_card_rpow_mul_le`: moments of the terms of large diameter.
* `ManyBody.HasDecayBound.sum_mul_sum_neighborhood_le`: weighted sums over neighbourhoods.

## References

* Nachtergaele, Sims and Young, arXiv:1810.02428, Appendix, Section `app:sec:BasicBounds`.
-/

public section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {κ : Type*} [Fintype κ]
  {T : κ → Finset V} {β : κ → ℝ} {F : ℕ∞ → ℝ} {b : ℝ}

namespace HasDecayBound

omit [Fintype V] in
/-- **One term.** A support containing `x` and `y` has a weight at most `b F(d(x, y))`; for two
sites at the largest distance this is the decay in the diameter. Nachtergaele, Sims and Young,
arXiv:1810.02428, eq. `Fnorm_term_bd`. -/
theorem weight_le (hb : HasDecayBound G T β F b) (hβ : ∀ k, 0 ≤ β k) {k : κ} {x y : V}
    (hx : x ∈ T k) (hy : y ∈ T k) : β k ≤ b * F (G.edist x y) :=
  (Finset.single_le_sum (f := β) (fun j _ ↦ hβ j) (by simp [hx, hy])).trans (hb x y)

omit [Fintype V] in
/-- **Terms that meet two regions.** The supports that meet `X` and `R` have a total weight at most
`b ∑_{x ∈ X} ∑_{y ∈ R} F(d(x, y))`. For the supports at a distance at most `r` from a region, take
for `X` its neighbourhood of radius `r` and for `R` all sites. Nachtergaele, Sims and Young,
arXiv:1810.02428, eq. `RclosetoX`. -/
theorem sum_meeting_le (hb : HasDecayBound G T β F b) (hβ : ∀ k, 0 ≤ β k) (X R : Finset V) :
    ∑ k with ¬ Disjoint X (T k) ∧ ¬ Disjoint R (T k), β k ≤
      b * ∑ x ∈ X, ∑ y ∈ R, F (G.edist x y) := calc
  _ ≤ ∑ k, ∑ x ∈ X, ∑ y ∈ R, if x ∈ T k ∧ y ∈ T k then β k else 0 := by
    have h0 (k : κ) (x y : V) : 0 ≤ if x ∈ T k ∧ y ∈ T k then β k else 0 := by
      split_ifs; exacts [hβ k, le_rfl]
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with h
    · obtain ⟨x, hx, hxk⟩ := Finset.not_disjoint_iff.mp h.1
      obtain ⟨y, hy, hyk⟩ := Finset.not_disjoint_iff.mp h.2
      calc β k = if x ∈ T k ∧ y ∈ T k then β k else 0 := by simp [hxk, hyk]
        _ ≤ _ := Finset.single_le_sum (fun y _ ↦ h0 k x y) hy
        _ ≤ _ := Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ h0 k x y) hx
    · exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ h0 k x y
  _ = ∑ x ∈ X, ∑ y ∈ R, ∑ k with x ∈ T k ∧ y ∈ T k, β k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_filter]
  _ ≤ _ := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hb x y

/-- **Weighted terms that meet a region.** Let `F₁` and `F` be compatible:
`∑_z F₁(d(x, z)) F(d(z, y)) ≤ C₁₂ F₁₂(d(x, y))`. The supports that meet `R`, weighted with
`∑_{x ∈ X} ∑_{z ∈ T k} F₁(d(x, z))`, contribute at most
`C₁₂ b ∑_{x ∈ X} ∑_{y ∈ R} F₁₂(d(x, y))`. A nonempty support at a distance larger than `r` from `X`
meets the complement `R` of the neighbourhood of radius `r`. Nachtergaele, Sims and Young,
arXiv:1810.02428, eqs. `RfarfromX` and `compat_Fs`. -/
theorem sum_mul_sum_sum_le (hb : HasDecayBound G T β F b) (hβ : ∀ k, 0 ≤ β k)
    {F₁ F₁₂ : ℕ∞ → ℝ} {C₁₂ : ℝ} (hF₁ : ∀ d, 0 ≤ F₁ d) (hb0 : 0 ≤ b)
    (hc : ∀ x y, ∑ z, F₁ (G.edist x z) * F (G.edist z y) ≤ C₁₂ * F₁₂ (G.edist x y))
    (X R : Finset V) :
    ∑ k with ¬ Disjoint R (T k), β k * ∑ x ∈ X, ∑ z ∈ T k, F₁ (G.edist x z) ≤
      C₁₂ * b * ∑ x ∈ X, ∑ y ∈ R, F₁₂ (G.edist x y) := calc
  _ ≤ ∑ k, ∑ x ∈ X, ∑ y ∈ R, ∑ z,
        F₁ (G.edist x z) * if z ∈ T k ∧ y ∈ T k then β k else 0 := by
    have h0 (k : κ) (x z y : V) : 0 ≤ F₁ (G.edist x z) * if z ∈ T k ∧ y ∈ T k then β k else 0 :=
      mul_nonneg (hF₁ _) (by split_ifs; exacts [hβ k, le_rfl])
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with h
    · exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun z _ ↦
        h0 k x z y
    · obtain ⟨y, hyR, hy⟩ := Finset.not_disjoint_iff.mp h
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ le_trans (le_of_eq ?_) (Finset.single_le_sum
        (fun y _ ↦ Finset.sum_nonneg fun z _ ↦ h0 k x z y) hyR)
      simp [hy, Finset.sum_mul, mul_comm (β k)]
  _ = ∑ x ∈ X, ∑ y ∈ R, ∑ z, F₁ (G.edist x z) * ∑ k with z ∈ T k ∧ y ∈ T k, β k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.mul_sum, Finset.sum_filter]
  _ ≤ ∑ x ∈ X, ∑ y ∈ R, C₁₂ * b * F₁₂ (G.edist x y) := by
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    calc _ ≤ ∑ z, b * (F₁ (G.edist x z) * F (G.edist z y)) := Finset.sum_le_sum fun z _ ↦
          (mul_le_mul_of_nonneg_left (hb z y) (hF₁ _)).trans_eq (by ring)
      _ ≤ b * (C₁₂ * F₁₂ (G.edist x y)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hc x y) hb0
      _ = _ := by ring
  _ = _ := by simp only [Finset.mul_sum]

/-- **Commutators with the terms that meet a region.** Let `M` satisfy a propagation bound with the
function `F₁`: its commutator with the element `B k` of weight `β k` on `T k`, where `T k` meets
`R`, is at most `a β k ∑_{x ∈ X} ∑_{z ∈ T k} F₁(d(x, z))`. Then these commutators sum to at most
`a C₁₂ b ∑_{x ∈ X} ∑_{y ∈ R} F₁₂(d(x, y))`. Nachtergaele, Sims and Young, arXiv:1810.02428,
Corollary `app:cor:int_bd`, at one time; the source integrates both sides over the time. -/
theorem sum_norm_commutator_le {A : Type*} [NormedRing A] (hb : HasDecayBound G T β F b)
    (hβ : ∀ k, 0 ≤ β k) {F₁ F₁₂ : ℕ∞ → ℝ} {C₁₂ a : ℝ} (hF₁ : ∀ d, 0 ≤ F₁ d) (hb0 : 0 ≤ b)
    (hc : ∀ x y, ∑ z, F₁ (G.edist x z) * F (G.edist z y) ≤ C₁₂ * F₁₂ (G.edist x y))
    (ha : 0 ≤ a) {X R : Finset V} {M : A} {B : κ → A}
    (hM : ∀ k, ¬ Disjoint R (T k) →
      ‖M * B k - B k * M‖ ≤ a * (β k * ∑ x ∈ X, ∑ z ∈ T k, F₁ (G.edist x z))) :
    ∑ k with ¬ Disjoint R (T k), ‖M * B k - B k * M‖ ≤
      a * (C₁₂ * b * ∑ x ∈ X, ∑ y ∈ R, F₁₂ (G.edist x y)) := calc
  _ ≤ ∑ k with ¬ Disjoint R (T k), a * (β k * ∑ x ∈ X, ∑ z ∈ T k, F₁ (G.edist x z)) :=
    Finset.sum_le_sum fun k hk ↦ hM k (Finset.mem_filter.mp hk).2
  _ ≤ _ := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb.sum_mul_sum_sum_le hβ hF₁ hb0 hc X R) ha

/-- **Moments of the terms of large diameter.** Let the balls of radius `n` have at most `v n` sites
and let `δ k` be the diameter of `T k`. The supports that contain `x` and have a diameter at least
`m`, with the weights `|T k|^p β k`, sum to at most `b ∑_{n ≥ m} v(n)^{p + 2} F(n)`. For `p = 0`
this is the bound by the diameter, and for `m = d(x, y)` it bounds the `p`-th moment of the terms
that contain `x` and `y`. Nachtergaele, Sims and Young, arXiv:1810.02428, Proposition
`app:prop:int_bd_diam` and Lemma `lem:pmom`, where `v(n) = κ (n + 1)^ν`. -/
theorem sum_card_rpow_mul_le (hb : HasDecayBound G T β F b) (hβ : ∀ k, 0 ≤ β k)
    (hF : ∀ d, 0 ≤ F d) (hb0 : 0 ≤ b) {δ : κ → ℕ}
    (hδ : ∀ k, ∀ y ∈ T k, ∀ z ∈ T k, G.edist y z ≤ δ k)
    (hδ' : ∀ k, ∃ y ∈ T k, ∃ z ∈ T k, G.edist y z = δ k) {v : ℕ → ℝ}
    (hv : ∀ x n, ((graphBall G x n).card : ℝ) ≤ v n) {p S : ℝ} (hp : 0 ≤ p) {m : ℕ}
    (hS : ∀ M, ∑ n ∈ Finset.Ico m M, v n ^ (p + 2) * F n ≤ S) (x : V) :
    ∑ k with x ∈ T k ∧ m ≤ δ k, ((T k).card : ℝ) ^ p * β k ≤ b * S := by
  have hv0 (n : ℕ) : 0 ≤ v n := (Nat.cast_nonneg _).trans (hv x n)
  obtain ⟨M, hM⟩ : ∃ M, ∀ k, δ k < M :=
    ⟨Finset.univ.sup δ + 1, fun k ↦ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k))⟩
  -- the terms of diameter `n`
  have key (n : ℕ) : ∑ k with x ∈ T k ∧ δ k = n, ((T k).card : ℝ) ^ p * β k ≤
      b * (v n ^ (p + 2) * F n) := by
    have hball {k : κ} (hx : x ∈ T k) (hk : δ k = n) : T k ⊆ graphBall G x n := fun y hy ↦
      mem_graphBall.mpr (hk ▸ hδ k x hx y hy)
    calc _ ≤ ∑ k, ∑ y ∈ graphBall G x n, ∑ z ∈ graphBall G x n,
          if G.edist y z = n then (if y ∈ T k ∧ z ∈ T k then v n ^ p * β k else 0) else 0 := by
          have h0 (k : κ) (y z : V) : 0 ≤ if G.edist y z = n then
              (if y ∈ T k ∧ z ∈ T k then v n ^ p * β k else 0) else 0 := by
            split_ifs
            exacts [mul_nonneg (Real.rpow_nonneg (hv0 n) p) (hβ k), le_rfl, le_rfl]
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          split_ifs with h
          · obtain ⟨y, hy, z, hz, hyz⟩ := hδ' k
            rw [h.2] at hyz
            have hcard : ((T k).card : ℝ) ≤ v n :=
              (Nat.cast_le.mpr (Finset.card_le_card (hball h.1 h.2))).trans (hv x n)
            calc _ ≤ v n ^ p * β k := mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hp) (hβ k)
              _ = _ := by simp only [hyz, hy, hz, and_self, ite_true]
              _ ≤ _ := Finset.single_le_sum (fun z _ ↦ h0 k y z) (hball h.1 h.2 hz)
              _ ≤ _ := Finset.single_le_sum
                    (fun y _ ↦ Finset.sum_nonneg fun z _ ↦ h0 k y z) (hball h.1 h.2 hy)
          · exact Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun z _ ↦ h0 k y z
      _ = ∑ y ∈ graphBall G x n, ∑ z ∈ graphBall G x n,
          if G.edist y z = n then v n ^ p * ∑ k with y ∈ T k ∧ z ∈ T k, β k else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          split_ifs
          · rw [Finset.mul_sum, Finset.sum_filter]
          · simp
      _ ≤ ∑ _y ∈ graphBall G x n, ∑ _z ∈ graphBall G x n, v n ^ p * (b * F n) := by
          refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
          split_ifs with h
          · exact mul_le_mul_of_nonneg_left (h ▸ hb y z) (Real.rpow_nonneg (hv0 n) p)
          · exact mul_nonneg (Real.rpow_nonneg (hv0 n) p) (mul_nonneg hb0 (hF n))
      _ = (graphBall G x n).card * ((graphBall G x n).card * (v n ^ p * (b * F n))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ v n * (v n * (v n ^ p * (b * F n))) := by
          have h1 : 0 ≤ v n ^ p * (b * F n) :=
            mul_nonneg (Real.rpow_nonneg (hv0 n) p) (mul_nonneg hb0 (hF n))
          have h2 := mul_le_mul_of_nonneg_right (hv x n) h1
          exact mul_le_mul (hv x n) h2 (mul_nonneg (Nat.cast_nonneg _) h1) (hv0 n)
      _ = _ := by
          rw [Real.rpow_add_of_nonneg (hv0 n) hp zero_le_two, Real.rpow_two]
          ring
  calc _ = ∑ n ∈ Finset.Ico m M, ∑ k with x ∈ T k ∧ δ k = n, ((T k).card : ℝ) ^ p * β k := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Ico m M) (g := δ)
          fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2.2, hM k⟩]
        refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k
        have := (Finset.mem_Ico.mp hn).1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ this⟩, h.2⟩⟩
    _ ≤ ∑ n ∈ Finset.Ico m M, b * (v n ^ (p + 2) * F n) := Finset.sum_le_sum fun n _ ↦ key n
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hS M) hb0

/-- **Weighted sums over neighbourhoods.** Let the balls of radius `n` have at most `v n` sites. The
weights of the supports whose neighbourhoods of radius `n + 1` contain `x` and `y`, summed over `n`
with the weights `g n`, are at most
`b (F(d(x, y) - 2 l) ∑_{n < l} g(n) v(n + 1)² + N ∑_{n ≥ l} g(n) v(n + 1))` for every `l`. With
`l = ⌊d(x, y) / 3⌋` this is Nachtergaele, Sims and Young, arXiv:1810.02428, Lemma
`lem:weight_int_dec`, with the moments of `g` of the orders `2 ν` and `ν` in place of `2 ν + 1`
and `ν + 1`. -/
theorem sum_mul_sum_neighborhood_le (hb : HasDecayBound G T β F b) {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hβ : ∀ k, 0 ≤ β k) (hb0 : 0 ≤ b) {v g : ℕ → ℝ}
    (hv : ∀ x n, ((graphBall G x n).card : ℝ) ≤ v n) (hg : ∀ n, 0 ≤ g n) (x y : V) {l M : ℕ}
    (hl : l ≤ M) :
    ∑ n ∈ Finset.range M, g n * ∑ k with x ∈ graphNeighborhood G (T k) (n + 1) ∧
        y ∈ graphNeighborhood G (T k) (n + 1), β k ≤
      b * (F (G.edist x y - 2 * l) * ∑ n ∈ Finset.range l, g n * v (n + 1) ^ 2 +
        N * ∑ n ∈ Finset.Ico l M, g n * v (n + 1)) := by
  have hv0 (n : ℕ) : 0 ≤ v n := (Nat.cast_nonneg _).trans (hv x n)
  have hN : 0 ≤ N := (Finset.sum_nonneg fun _ _ ↦ hF.nonneg _).trans (hF.sum_le x)
  -- a support near `x` and `y` contains sites near `x` and near `y`
  have key (n : ℕ) : ∑ k with x ∈ graphNeighborhood G (T k) (n + 1) ∧
      y ∈ graphNeighborhood G (T k) (n + 1), β k ≤
      b * ∑ w ∈ graphBall G x (n + 1), ∑ z ∈ graphBall G y (n + 1), F (G.edist w z) := by
    calc _ ≤ ∑ k, ∑ w ∈ graphBall G x (n + 1), ∑ z ∈ graphBall G y (n + 1),
          if w ∈ T k ∧ z ∈ T k then β k else 0 := by
          have h0 (k : κ) (w z : V) : 0 ≤ if w ∈ T k ∧ z ∈ T k then β k else 0 := by
            split_ifs; exacts [hβ k, le_rfl]
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          split_ifs with h
          · obtain ⟨w, hw, hwx⟩ := mem_graphNeighborhood.mp h.1
            obtain ⟨z, hz, hzy⟩ := mem_graphNeighborhood.mp h.2
            rw [G.edist_comm] at hwx hzy
            calc β k = if w ∈ T k ∧ z ∈ T k then β k else 0 := by simp [hw, hz]
              _ ≤ _ := Finset.single_le_sum (fun z _ ↦ h0 k w z) (mem_graphBall.mpr hzy)
              _ ≤ _ := Finset.single_le_sum (fun w _ ↦ Finset.sum_nonneg fun z _ ↦ h0 k w z)
                  (mem_graphBall.mpr hwx)
          · exact Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun z _ ↦ h0 k w z
      _ = ∑ w ∈ graphBall G x (n + 1), ∑ z ∈ graphBall G y (n + 1),
          ∑ k with w ∈ T k ∧ z ∈ T k, β k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_comm]
          simp only [Finset.sum_filter]
      _ ≤ _ := by
          simp only [Finset.mul_sum]
          exact Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun z _ ↦ hb w z
  rw [mul_add, ← Finset.sum_range_add_sum_Ico _ hl]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hnl : n + 1 ≤ l := Finset.mem_range.mp hn
    have hFw {w z : V} (hw : w ∈ graphBall G x (n + 1)) (hz : z ∈ graphBall G y (n + 1)) :
        F (G.edist w z) ≤ F (G.edist x y - 2 * l) := by
      refine hF.antitone (tsub_le_iff_right.mpr ?_)
      have h1 := mem_graphBall.mp hw
      have h2 := mem_graphBall.mp hz
      have h3 : ((n + 1 : ℕ) : ℕ∞) ≤ l := by exact_mod_cast hnl
      rw [G.edist_comm] at h2
      calc G.edist x y ≤ G.edist x w + (G.edist w z + G.edist z y) :=
            G.edist_triangle.trans (add_le_add le_rfl G.edist_triangle)
        _ ≤ l + (G.edist w z + l) :=
            add_le_add (h1.trans h3) (add_le_add le_rfl (h2.trans h3))
        _ = _ := by ring
    have h1 : ∑ w ∈ graphBall G x (n + 1), ∑ z ∈ graphBall G y (n + 1), F (G.edist w z) ≤
        v (n + 1) * (v (n + 1) * F (G.edist x y - 2 * l)) := by
      refine (Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun z hz ↦ hFw hw hz).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      have h0 := hF.nonneg (G.edist x y - 2 * l)
      have h2 := mul_le_mul_of_nonneg_right (hv y (n + 1)) h0
      exact mul_le_mul (hv x _) h2 (mul_nonneg (Nat.cast_nonneg _) h0) (hv0 _)
    calc _ ≤ g n * (b * (v (n + 1) * (v (n + 1) * F (G.edist x y - 2 * l)))) :=
          mul_le_mul_of_nonneg_left ((key n).trans (mul_le_mul_of_nonneg_left h1 hb0)) (hg n)
      _ = _ := by ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have h1 : ∑ w ∈ graphBall G x (n + 1), ∑ z ∈ graphBall G y (n + 1), F (G.edist w z) ≤
        v (n + 1) * N := by
      refine (Finset.sum_le_sum fun w _ ↦ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ ↦ hF.nonneg _).trans (hF.sum_le w)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hv x _) hN
    calc _ ≤ g n * (b * (v (n + 1) * N)) :=
          mul_le_mul_of_nonneg_left ((key n).trans (mul_le_mul_of_nonneg_left h1 hb0)) (hg n)
      _ = _ := by ring

end HasDecayBound

end ManyBody
