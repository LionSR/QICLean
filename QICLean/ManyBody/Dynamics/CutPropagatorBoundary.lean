/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.Analysis.Real.StretchedExponential

/-!
# The weight of the terms that cross a cut

Let `I` be a region of a finite graph and let `D` contain an endpoint of every edge between `I` and
its complement. A term of an interaction with a stretched-exponential decay bound `b` whose support
meets both `I` and `Iᶜ` contains two sites `x`, `y` on different sides, and a shortest path between
them passes through a site `z ∈ D` with `d(x, z) ≤ d(x, y)`. Hence the weights of the crossing terms
that reach a distance `m` from `D` sum to at most `b |D| M e^{-c' m^α}` for every rate `c' < c`.

## Main results

* `ManyBody.exists_sum_sum_stretchedDecayFunction_le`: the sum of the decay function over the pairs
  `(x, y)` with `d(x, z) ≤ d(x, y)` and `d(x, y) ≥ m`.
* `ManyBody.exists_mem_boundary_edist_le`: the site of `D` near a pair on different sides.
* `ManyBody.HasDecayBound.sum_le_of_boundary`: the weight of the terms with such a pair.
* `ManyBody.exists_boundary_pair_of_not_subset`: a crossing term contained in neither of the
  neighbourhoods of two far parts of the boundary contains such a pair.
-/

@[expose] public section

namespace ManyBody

universe uV

/-- **Pairs beyond a boundary site.** For `c' < c` the sum of the decay function with rate `c` over
the pairs of sites `(x, y)` with `d(x, z) ≤ d(x, y)` and `d(x, y) ≥ m` is at most `M e^{-c' m^α}`,
uniformly in the graph, the site `z` and `m`. The sum over `y` keeps the rate `c`, and the
difference of the rates pays for the sum over `x`. -/
theorem exists_sum_sum_stretchedDecayFunction_le (Kg : ℝ) (kg : ℕ) {c c' α : ℝ} (hc' : 0 ≤ c')
    (hc : c' < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ {V : Type uV} [Fintype V] (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (z : V) (m : ℕ),
        ∑ x, ∑ y, (if G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y then
          stretchedDecayFunction c α (kg + 2) (G.edist x y) else 0) ≤
            M * Real.exp (-(c' * (m : ℝ) ^ α)) := by
  obtain ⟨M, hM, hsum⟩ := Real.exists_sum_range_pow_mul_exp_neg_rpow_le (sub_pos.mpr hc) hα hα1 kg
  have hc0 : 0 ≤ c := hc'.trans hc.le
  refine ⟨2 * |Kg| * (|Kg| * M) + 1, by positivity, fun {V} _ G hG z m ↦ ?_⟩
  classical
  -- the function of the distance to `z` that bounds the inner sum
  set f : ℕ∞ → ℝ := fun d ↦ if d = ⊤ then 0 else Real.exp (-((c - c') * (d.toNat : ℝ) ^ α))
    with hf
  have hf0 (d : ℕ∞) : 0 ≤ f d := by
    simp only [hf]
    split_ifs <;> positivity
  have hinner (x : V) : ∑ y, (if G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y then
      stretchedDecayFunction c α (kg + 2) (G.edist x y) else 0) ≤
        2 * |Kg| * Real.exp (-(c' * (m : ℝ) ^ α)) * f (G.edist z x) := by
    rw [← Finset.sum_filter, G.edist_comm (u := z)]
    rcases eq_or_ne (G.edist x z) ⊤ with h | h
    · refine (Finset.sum_eq_zero fun y hy ↦ ?_).trans_le (by simp [hf, h])
      have hy' := (Finset.mem_filter.mp hy).2.1
      rw [h, top_le_iff] at hy'
      rw [hy', stretchedDecayFunction_top]
    · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp h
      rw [← hr]
      refine (sum_stretchedDecayFunction_le_exp (l := max r m) hc0 hα.le hG x
        fun y hy ↦ ?_).trans ?_
      · have hy' := (Finset.mem_filter.mp hy).2
        rcases le_total r m with hrm | hrm
        · rw [max_eq_right hrm]
          exact hy'.2
        · rw [max_eq_left hrm]
          exact hy'.1
      · simp only [hf, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
        rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
        gcongr
        have h1 : (r : ℝ) ^ α ≤ ((max r m : ℕ) : ℝ) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg r) (by exact_mod_cast le_max_left r m) hα.le
        have h2 : (m : ℝ) ^ α ≤ ((max r m : ℕ) : ℝ) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast le_max_right r m) hα.le
        nlinarith [mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hc).le,
          mul_le_mul_of_nonneg_left h2 hc']
  have houter : ∑ x, f (G.edist z x) ≤ |Kg| * M := by
    refine sum_edist_le_of_card_sphere_le (g := fun d ↦ |Kg| * (((d : ℝ) + 1) ^ kg *
      Real.exp (-((c - c') * (d : ℝ) ^ α)))) z (hG z) hf0 (by simp [hf]) (fun d ↦ ?_) fun n ↦ ?_
    · simp only [hf, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      rw [← mul_assoc]
      gcongr
      exact le_abs_self Kg
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum n) (abs_nonneg _)
  calc _ ≤ ∑ x, 2 * |Kg| * Real.exp (-(c' * (m : ℝ) ^ α)) * f (G.edist z x) :=
        Finset.sum_le_sum fun x _ ↦ hinner x
    _ ≤ 2 * |Kg| * Real.exp (-(c' * (m : ℝ) ^ α)) * (|Kg| * M) := by
        rw [← Finset.mul_sum]
        gcongr
    _ ≤ _ := by nlinarith [Real.exp_pos (-(c' * (m : ℝ) ^ α))]

section Boundary

variable {V : Type*} {G : SimpleGraph V} {I D : Finset V}

/-- **A boundary site near a pair on different sides.** Let `D` contain an endpoint of every edge
between `I` and its complement. If `x` and `y` lie on different sides of `I` at finite distance,
some `z ∈ D` has `d(x, z) ≤ d(x, y)`. -/
theorem exists_mem_boundary_edist_le
    (hD : ∀ u ∈ I, ∀ v ∉ I, G.Adj u v → u ∈ D ∨ v ∈ D) {x y : V} (hxy : ¬(x ∈ I ↔ y ∈ I))
    (h : G.edist x y ≠ ⊤) : ∃ z ∈ D, G.edist x z ≤ G.edist x y := by
  classical
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top h
  have hdart : ∃ d ∈ p.darts, d.fst ∈ D ∨ d.snd ∈ D := by
    by_cases hx : x ∈ I
    · have hy : y ∉ I := fun hy ↦ hxy ⟨fun _ ↦ hy, fun _ ↦ hx⟩
      obtain ⟨d, hd, h1, h2⟩ := p.exists_boundary_dart (I : Set V) hx hy
      exact ⟨d, hd, hD _ h1 _ h2 d.adj⟩
    · have hy : y ∈ I := by
        by_contra hy
        exact hxy ⟨fun h ↦ absurd h hx, fun h ↦ absurd h hy⟩
      obtain ⟨d, hd, h1, h2⟩ := p.exists_boundary_dart (I : Set V)ᶜ hx (fun h ↦ h hy)
      exact ⟨d, hd, (hD _ (not_not.mp h2) _ h1 d.adj.symm).symm⟩
  obtain ⟨d, hd, hdD⟩ := hdart
  have key (z : V) (hz : z ∈ p.support) : G.edist x z ≤ G.edist x y := by
    rw [← hp]
    exact (p.takeUntil z hz).edist_le.trans
      (by exact_mod_cast p.length_takeUntil_le_length hz)
  rcases hdD with h | h
  · exact ⟨_, h, key _ (p.dart_fst_mem_support_of_mem_darts hd)⟩
  · exact ⟨_, h, key _ (p.dart_snd_mem_support_of_mem_darts hd)⟩

variable {κ : Type*} [Fintype κ] {T : κ → Finset V} {β : κ → ℝ} {F : ℕ∞ → ℝ} {b : ℝ}

/-- When `F(⊤) = 0`, two sites of the support of a term of nonzero weight are at finite distance. -/
theorem HasDecayBound.edist_ne_top [DecidableEq V] (hb : HasDecayBound G T β F b)
    (hβ : ∀ k, 0 ≤ β k) (hF : F ⊤ = 0) {k : κ} (hk : β k ≠ 0) {x y : V} (hx : x ∈ T k)
    (hy : y ∈ T k) : G.edist x y ≠ ⊤ := fun h ↦ by
  have h1 := hb x y
  rw [h, hF, mul_zero] at h1
  have h2 : β k ≤ ∑ k with x ∈ T k ∧ y ∈ T k, β k :=
    Finset.single_le_sum (f := β) (fun k _ ↦ hβ k)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hx, hy⟩)
  exact hk (le_antisymm (h2.trans h1) (hβ k))

/-- **The weight of the terms with a pair beyond a boundary site.** If every index of `P` with
nonzero weight has two sites `x`, `y` in its support and a site `z ∈ D` with
`d(x, z) ≤ d(x, y)` and `d(x, y) ≥ m`, the weights of `P` sum to at most `b` times the sum of `F`
over all such pairs. -/
theorem HasDecayBound.sum_le_of_boundary [Fintype V] [DecidableEq V]
    (hb : HasDecayBound G T β F b) (hβ : ∀ k, 0 ≤ β k) (hb0 : 0 ≤ b) {m : ℕ}
    {S : ℝ} (hS : ∀ z : V, ∑ x, ∑ y, (if G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y then
      F (G.edist x y) else 0) ≤ S) {P : Finset κ}
    (hP : ∀ k ∈ P, β k ≠ 0 → ∃ z ∈ D, ∃ x ∈ T k, ∃ y ∈ T k,
      G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y) :
    ∑ k ∈ P, β k ≤ b * (D.card * S) := by
  classical
  have hnn (k : κ) (z x y : V) : 0 ≤ if (x ∈ T k ∧ y ∈ T k) ∧
      G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y then β k else 0 := by
    split_ifs
    exacts [hβ k, le_rfl]
  calc ∑ k ∈ P, β k ≤ ∑ k ∈ P, ∑ z ∈ D, ∑ x, ∑ y, (if (x ∈ T k ∧ y ∈ T k) ∧
          G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y then β k else 0) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        by_cases h0 : β k = 0
        · simp [h0]
        obtain ⟨z, hz, x, hx, y, hy, h⟩ := hP k hk h0
        calc β k = if (x ∈ T k ∧ y ∈ T k) ∧ G.edist x z ≤ G.edist x y ∧
              (m : ℕ∞) ≤ G.edist x y then β k else 0 := by simp [hx, hy, h]
          _ ≤ ∑ y, if (x ∈ T k ∧ y ∈ T k) ∧ G.edist x z ≤ G.edist x y ∧
              (m : ℕ∞) ≤ G.edist x y then β k else 0 :=
              Finset.single_le_sum (f := fun y ↦ if (x ∈ T k ∧ y ∈ T k) ∧
                G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y then β k else 0)
                (fun y _ ↦ hnn k z x y) (Finset.mem_univ y)
          _ ≤ ∑ x, ∑ y, if (x ∈ T k ∧ y ∈ T k) ∧ G.edist x z ≤ G.edist x y ∧
              (m : ℕ∞) ≤ G.edist x y then β k else 0 :=
              Finset.single_le_sum (f := fun x ↦ ∑ y, if (x ∈ T k ∧ y ∈ T k) ∧
                G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y then β k else 0)
                (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnn k z x y) (Finset.mem_univ x)
          _ ≤ _ := Finset.single_le_sum (f := fun z ↦ ∑ x, ∑ y, if (x ∈ T k ∧ y ∈ T k) ∧
                G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y then β k else 0)
                (fun z _ ↦ Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
                  hnn k z x y) hz
    _ ≤ ∑ k, ∑ z ∈ D, ∑ x, ∑ y, (if (x ∈ T k ∧ y ∈ T k) ∧
          G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y then β k else 0) :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦ Finset.sum_nonneg fun z _ ↦
          Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnn k z x y
    _ = ∑ z ∈ D, ∑ x, ∑ y, (if G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y then
          ∑ k with x ∈ T k ∧ y ∈ T k, β k else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases h : G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y
        · simp [h, Finset.sum_filter]
        · simp [h]
    _ ≤ ∑ z ∈ D, ∑ x, ∑ y, b * (if G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y then
          F (G.edist x y) else 0) := by
        gcongr with z _ x _ y _
        split_ifs
        · exact hb x y
        · simp
    _ ≤ ∑ _z ∈ D, b * S := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        simp only [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hS z) hb0
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **A crossing support near neither part of the boundary.** Let the neighbourhoods of radius
`l ≥ 2m` of `D₁` and `D₂` be disjoint, and let `D₁ ∪ D₂` contain an endpoint of every edge between
`I` and its complement. A support of finite diameter that meets `I` and `Iᶜ` and is contained
neither in `N_m(D₁)` nor in `N_m(D₂)` has two sites `x`, `y` and a site `z ∈ D₁ ∪ D₂` with
`d(x, z) ≤ d(x, y)` and `d(x, y) ≥ m`. -/
theorem exists_boundary_pair_of_not_subset [Fintype V] [DecidableEq V] {D₁ D₂ S : Finset V}
    {l m : ℕ} (hD : ∀ u ∈ I, ∀ v ∉ I, G.Adj u v → u ∈ D₁ ∪ D₂ ∨ v ∈ D₁ ∪ D₂)
    (hlm : m + m ≤ l) (hdisj : Disjoint (graphNeighborhood G D₁ l) (graphNeighborhood G D₂ l))
    (hS : ∀ x ∈ S, ∀ y ∈ S, G.edist x y ≠ ⊤) (hSI : ¬S ⊆ I) (hSI' : ¬Disjoint S I)
    (h₁ : ¬S ⊆ graphNeighborhood G D₁ m) (h₂ : ¬S ⊆ graphNeighborhood G D₂ m) :
    ∃ z ∈ D₁ ∪ D₂, ∃ x ∈ S, ∃ y ∈ S, G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y := by
  obtain ⟨u, huS, huI⟩ := Finset.not_subset.mp hSI
  obtain ⟨v, hvS, hvI⟩ := Finset.not_disjoint_iff.mp hSI'
  -- a site outside both neighbourhoods, with a site on the other side of `I`
  have hout (w : V) (hw : w ∈ S) (hw₁ : w ∉ graphNeighborhood G D₁ m)
      (hw₂ : w ∉ graphNeighborhood G D₂ m) : ∃ z ∈ D₁ ∪ D₂, ∃ x ∈ S, ∃ y ∈ S,
        G.edist x z ≤ G.edist x y ∧ (m : ℕ∞) ≤ G.edist x y := by
    obtain ⟨y, hyS, hy⟩ : ∃ y ∈ S, ¬(w ∈ I ↔ y ∈ I) := by
      by_cases hwI : w ∈ I
      · exact ⟨u, huS, fun h ↦ huI (h.mp hwI)⟩
      · exact ⟨v, hvS, fun h ↦ hwI (h.mpr hvI)⟩
    obtain ⟨z, hz, hzd⟩ := exists_mem_boundary_edist_le hD hy (hS w hw y hyS)
    refine ⟨z, hz, w, hw, y, hyS, hzd, le_trans ?_ hzd⟩
    rw [G.edist_comm]
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (lt_edist_of_notMem_graphNeighborhood hw₁ hz).le
    · exact (lt_edist_of_notMem_graphNeighborhood hw₂ hz).le
  obtain ⟨w₁, hw₁S, hw₁⟩ := Finset.not_subset.mp h₁
  obtain ⟨w₂, hw₂S, hw₂⟩ := Finset.not_subset.mp h₂
  by_cases hw₁' : w₁ ∈ graphNeighborhood G D₂ m
  · by_cases hw₂' : w₂ ∈ graphNeighborhood G D₁ m
    · obtain ⟨z, hz, hzd⟩ := mem_graphNeighborhood.mp hw₂'
      have hfar : (m : ℕ∞) ≤ G.edist w₂ w₁ := by
        by_contra hlt
        have hw₁l : w₁ ∈ graphNeighborhood G D₁ l := graphNeighborhood_mono G D₁ hlm
          (graphBall_subset_graphNeighborhood_add hw₂' m (mem_graphBall.mpr (not_le.mp hlt).le))
        exact Finset.disjoint_left.mp hdisj hw₁l
          (graphNeighborhood_mono G D₂ (le_trans (Nat.le_add_right m m) hlm) hw₁')
      exact ⟨z, Finset.mem_union_left _ hz, w₂, hw₂S, w₁, hw₁S,
        (by rw [G.edist_comm]; exact hzd.trans hfar), hfar⟩
    · exact hout w₂ hw₂S hw₂' hw₂
  · exact hout w₁ hw₁S hw₁ hw₁'

end Boundary

end ManyBody
