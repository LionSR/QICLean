/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.Analysis.Exponential.HalfExponential
import QICLean.ManyBody.Sites.Placement.Basic
import QICLean.ManyBody.Dynamics.OneDimensionalImaginaryTime

/-!
# Cutting the exponential of a one-dimensional Hamiltonian

Let `pos : V → ℕ` give every site a position, and let every term of an interaction act on sites
whose positions differ by at most one. For `k ≤ m` the terms on the positions from `k` on split
into those before `m`, those from `m` on, and those crossing the cut at `m`. The factorization
`e^{-H_{[k,∞)}/2} = e^{-H_{[k,m)}/2} e^{-H_{[m,∞)}/2} U` holds with an operator `U` that is bounded,
has a bounded inverse, and is close to operators supported near the cut, with constants that depend
only on the strength of the interaction.

## Main definitions

* `ManyBody.Interaction.fromHam`, `ManyBody.Interaction.betweenHam`: the sums of the terms on the
  positions at least `k`, and on the positions in `[k, m)`.

## Main results

* `ManyBody.Interaction.exists_cut`: the factorization and its bounds.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset Matrix

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {S : ι → Finset V}

/-- The sites at positions at least `k`. -/
def fromRegion (pos : V → ℕ) (k : ℕ) : Finset V := {v | k ≤ pos v}

/-- The sites at positions in `[k, m)`. -/
def betweenRegion (pos : V → ℕ) (k m : ℕ) : Finset V := {v | k ≤ pos v ∧ pos v < m}

omit [DecidableEq V] in
@[simp] theorem mem_fromRegion {pos : V → ℕ} {k : ℕ} {v : V} :
    v ∈ fromRegion pos k ↔ k ≤ pos v := by simp [fromRegion]

omit [DecidableEq V] in
@[simp] theorem mem_betweenRegion {pos : V → ℕ} {k m : ℕ} {v : V} :
    v ∈ betweenRegion pos k m ↔ k ≤ pos v ∧ pos v < m := by simp [betweenRegion]

omit [DecidableEq V] in
theorem betweenRegion_mono {pos : V → ℕ} {k m m' : ℕ} (h : m ≤ m') :
    betweenRegion pos k m ⊆ betweenRegion pos k m' := fun _ hv ↦ by
  have h1 := mem_betweenRegion.1 hv
  exact mem_betweenRegion.2 ⟨h1.1, h1.2.trans_le h⟩

omit [DecidableEq V] in
theorem fromRegion_anti {pos : V → ℕ} {k m : ℕ} (h : k ≤ m) :
    fromRegion pos m ⊆ fromRegion pos k := fun _ hv ↦
  mem_fromRegion.2 (h.trans (mem_fromRegion.1 hv))

omit [DecidableEq V] in
theorem disjoint_betweenRegion_fromRegion (pos : V → ℕ) (k m : ℕ) :
    Disjoint (betweenRegion pos k m) (fromRegion pos m) :=
  disjoint_left.2 fun _ hv hv' ↦
    (mem_betweenRegion.1 hv).2.not_ge (mem_fromRegion.1 hv')

namespace Interaction

/-- The sum `H_{[k,∞)}` of the terms supported on the positions at least `k`. -/
noncomputable def fromHam (Φ : Interaction X S) (pos : V → ℕ) (k : ℕ) :
    Matrix (Config X) (Config X) ℂ :=
  ∑ i with S i ⊆ fromRegion pos k, Φ.term i

/-- The sum `H_{[k,m)}` of the terms of nonempty support on the positions in `[k, m)`. -/
noncomputable def betweenHam (Φ : Interaction X S) (pos : V → ℕ) (k m : ℕ) :
    Matrix (Config X) (Config X) ℂ :=
  ∑ i with S i ⊆ betweenRegion pos k m ∧ (S i).Nonempty, Φ.term i

variable {Φ : Interaction X S} {pos : V → ℕ} {J : ℝ}

theorem fromHam_zero : Φ.fromHam pos 0 = Φ.hamiltonian := by
  rw [fromHam, LocalInteraction.hamiltonian]
  refine sum_congr (filter_true_of_mem fun i _ v _ ↦ ?_) fun _ _ ↦ rfl
  simp

theorem fromHam_mem (k : ℕ) : Φ.fromHam pos k ∈ supportedOperators X (fromRegion pos k) :=
  sum_mem fun i hi ↦ supportedOperators_mono (mem_filter.1 hi).2 (Φ.mem i)

theorem betweenHam_mem (k m : ℕ) :
    Φ.betweenHam pos k m ∈ supportedOperators X (betweenRegion pos k m) :=
  sum_mem fun i hi ↦ supportedOperators_mono (mem_filter.1 hi).2.1 (Φ.mem i)

theorem isHermitian_fromHam (hΦ : ∀ i, (Φ.term i).IsHermitian) (k : ℕ) :
    (Φ.fromHam pos k).IsHermitian :=
  isSelfAdjoint_sum _ fun i _ ↦ (hΦ i).isSelfAdjoint

theorem isHermitian_betweenHam (hΦ : ∀ i, (Φ.term i).IsHermitian) (k m : ℕ) :
    (Φ.betweenHam pos k m).IsHermitian :=
  isSelfAdjoint_sum _ fun i _ ↦ (hΦ i).isSelfAdjoint

/-- The norm of the terms on `n` consecutive positions is at most `n J`. -/
theorem norm_betweenHam_le (hJ : ∀ j, ∑ i with ∃ x ∈ S i, pos x = j, ‖Φ.term i‖ ≤ J) (k n : ℕ) :
    ‖Φ.betweenHam pos k (k + n)‖ ≤ n * J := by
  classical
  calc _ ≤ ∑ i with S i ⊆ betweenRegion pos k (k + n) ∧ (S i).Nonempty, ‖Φ.term i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ range n, ∑ i with ∃ x ∈ S i, pos x = k + j, ‖Φ.term i‖ := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun i _ ↦ ?_
        have h0 (j : ℕ) : 0 ≤ if ∃ x ∈ S i, pos x = k + j then ‖Φ.term i‖ else 0 := by
          split_ifs <;> positivity
        split_ifs with hi
        · obtain ⟨x, hx⟩ := hi.2
          have h1 := mem_betweenRegion.1 (hi.1 hx)
          have h4 := single_le_sum (fun j _ ↦ h0 j) (mem_range.2 (by omega : pos x - k < n))
          rwa [ite_eq_left ⟨x, hx, by omega⟩] at h4
        · exact sum_nonneg fun j _ ↦ h0 j
    _ ≤ ∑ _j ∈ range n, J := sum_le_sum fun j _ ↦ hJ _
    _ = _ := by simp

/-- The constant bounding the cut operators. -/
noncomputable def cutBound (J : ℝ) : ℝ :=
  Real.exp (1 / 2 * J * Real.exp (Real.exp (2 * ((1 + 1) * (2 * J)) * (1 / 2)) - 1))

theorem one_le_cutBound (hJ : 0 ≤ J) : 1 ≤ cutBound J :=
  Real.one_le_exp (by positivity)

/-- The constant in the locality of the cut operators, for the rate `θ`. -/
noncomputable def cutTail (J θ : ℝ) : ℝ :=
  2 * (1 / 2) * J * Real.exp (Real.exp (2 * ((1 + 1) * (2 * J)) * (1 / 2) / θ) - 1) *
    Real.exp (2 * (1 / 2 * J * Real.exp (Real.exp (2 * ((1 + 1) * (2 * J)) * (1 / 2)) - 1)))

theorem cutTail_nonneg (hJ : 0 ≤ J) (θ : ℝ) : 0 ≤ cutTail J θ := by
  unfold cutTail
  positivity

/-- **Cutting an exponential.** Let the terms act on sites whose positions differ by at most one,
with norms summing to at most `J` over the terms meeting a position. For `k ≤ m`,
`e^{-H_{[k,∞)}/2} = e^{-H_{[k,m)}/2} e^{-H_{[m,∞)}/2} U`, where `U` and its inverse have norm at
most a constant `c(J)`. For every `N ≥ 1` there is `U_N`, supported on the positions in
`[m - 1 - N, m + N]` that are at least `k`, with the same bounds and
`‖U - U_N‖ ≤ c(J, θ) θ^N` for `0 < θ ≤ 1`. -/
theorem exists_cut [Nonempty (Config X)] (hS : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, pos x ≤ pos y + 1)
    (hJ : ∀ j, ∑ i with ∃ x ∈ S i, pos x = j, ‖Φ.term i‖ ≤ J) {k m : ℕ} (hkm : k ≤ m) :
    ∃ U U' : Matrix (Config X) (Config X) ℂ,
      halfExp (Φ.fromHam pos k) =
        halfExp (Φ.betweenHam pos k m) * halfExp (Φ.fromHam pos m) * U ∧
      U * U' = 1 ∧ ‖U‖ ≤ cutBound J ∧ ‖U'‖ ≤ cutBound J ∧
      U ∈ supportedOperators X (fromRegion pos k) ∧
      ∀ N : ℕ, 0 < N → ∃ W W' : Matrix (Config X) (Config X) ℂ,
        W ∈ supportedOperators X (fromRegion pos k ∩ betweenRegion pos (m - 1 - N) (m + N + 1)) ∧
        W * W' = 1 ∧ ‖W‖ ≤ cutBound J ∧ ‖W'‖ ≤ cutBound J ∧
        ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ‖U - W‖ ≤ cutTail J θ * θ ^ N := by
  classical
  let : NormedAlgebra ℚ (Matrix (Config X) (Config X) ℂ) := .restrictScalars ℚ ℂ _
  have hJ0 : 0 ≤ J := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hJ 0)
  let δ : V → ℕ := fun v ↦ if pos v < m then m - 1 - pos v else pos v - m
  -- the terms on the positions from `k` on that do not cross the cut, and those that do
  let s : Finset ι := {i | S i ⊆ fromRegion pos k ∧
    (S i ⊆ fromRegion pos m ∨ S i ⊆ betweenRegion pos k m ∧ (S i).Nonempty)}
  let c : Finset ι := {i | S i ⊆ fromRegion pos k ∧
    ¬(S i ⊆ fromRegion pos m ∨ S i ⊆ betweenRegion pos k m ∧ (S i).Nonempty)}
  have hc (i : ι) (hi : i ∈ c) : (∃ x ∈ S i, pos x = m) ∧
      ∀ x ∈ S i, k ≤ pos x ∧ (pos x + 1 = m ∨ pos x = m) := by
    obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
    rw [not_or] at h2
    obtain ⟨x, hx, hxm⟩ := not_subset.1 h2.1
    rw [mem_fromRegion, not_le] at hxm
    have h3 : ¬S i ⊆ betweenRegion pos k m := fun h ↦ h2.2 ⟨h, x, hx⟩
    obtain ⟨y, hy, hym⟩ := not_subset.1 h3
    rw [mem_betweenRegion] at hym
    have hyk := mem_fromRegion.1 (h1 hy)
    have hyx := hS i y hy x hx
    refine ⟨⟨y, hy, by omega⟩, fun v hv ↦ ⟨mem_fromRegion.1 (h1 hv), ?_⟩⟩
    have a1 := hS i v hv x hx
    have a2 := hS i y hy v hv
    omega
  set P := ∑ i ∈ c, Φ.term i
  have hsum : Φ.fromHam pos k = ∑ i ∈ s, Φ.term i + P := by
    rw [fromHam, ← sum_filter_add_sum_filter_not _ fun i ↦
      S i ⊆ fromRegion pos m ∨ S i ⊆ betweenRegion pos k m ∧ (S i).Nonempty,
      filter_filter, filter_filter]
  have hs : ∑ i ∈ s, Φ.term i = Φ.betweenHam pos k m + Φ.fromHam pos m := by
    rw [betweenHam, fromHam, ← sum_union]
    · refine sum_congr (ext fun i ↦ ?_) fun _ _ ↦ rfl
      simp only [s, mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨-, h | h⟩
        exacts [Or.inr h, Or.inl h]
      · rintro (h | h)
        · exact ⟨fun v hv ↦ mem_fromRegion.2 (mem_betweenRegion.1 (h.1 hv)).1, Or.inr h⟩
        · exact ⟨fun v hv ↦ mem_fromRegion.2 (hkm.trans (mem_fromRegion.1 (h hv))), Or.inl h⟩
    · refine disjoint_left.2 fun i hi hi' ↦ ?_
      obtain ⟨h1, x, hx⟩ := (mem_filter.1 hi).2
      have h2 := mem_fromRegion.1 ((mem_filter.1 hi').2 hx)
      have h3 := mem_betweenRegion.1 (h1 hx)
      omega
  have hcomm : Commute (Φ.betweenHam pos k m) (Φ.fromHam pos m) :=
    (isLocalNet_supportedOperators X).commute_of_disjoint
      (disjoint_left.2 fun v hv hv' ↦ by
        have h1 := mem_betweenRegion.1 hv
        have h2 := mem_fromRegion.1 hv'
        omega) (betweenHam_mem k m) (fromHam_mem m)
  -- the hypotheses of the one-dimensional bounds
  have hδ : ∀ i ∈ s, ∀ x ∈ S i, ∀ y ∈ S i, δ x ≤ δ y + 1 := by
    intro i _ x hx y hy
    have h1 := hS i x hx y hy
    have h2 := hS i y hy x hx
    dsimp only [δ]
    split_ifs <;> omega
  have hJδ : ∀ j, ∑ i ∈ s with ∃ x ∈ S i, δ x = j, ‖Φ.term i‖ ≤ 2 * J := by
    intro j
    calc _ ≤ ∑ i ∈ univ.filter (fun i ↦ ∃ x ∈ S i, pos x = m - 1 - j) ∪
          univ.filter (fun i ↦ ∃ x ∈ S i, pos x = m + j), ‖Φ.term i‖ := by
          refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ norm_nonneg _
          obtain ⟨x, hx, hxj⟩ := (mem_filter.1 hi).2
          simp only [mem_union, mem_filter, mem_univ, true_and]
          dsimp only [δ] at hxj
          split_ifs at hxj
          · exact Or.inl ⟨x, hx, by omega⟩
          · exact Or.inr ⟨x, hx, by omega⟩
      _ ≤ _ := by
          rw [two_mul]
          refine le_trans ?_ (add_le_add (hJ (m - 1 - j)) (hJ (m + j)))
          rw [← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ norm_nonneg _)
  let D : Finset V := {v | k ≤ pos v ∧ (pos v + 1 = m ∨ pos v = m)}
  have hD : ∀ x ∈ D, δ x = 0 := by
    intro x hx
    have h1 := (mem_filter.1 hx).2
    dsimp only [δ]
    split_ifs <;> omega
  have hPD : P ∈ supportedOperators X D :=
    sum_mem fun i hi ↦ supportedOperators_mono
      (fun v hv ↦ mem_filter.2 ⟨mem_univ v, (hc i hi).2 v hv⟩) (Φ.mem i)
  have hPn : ‖P‖ ≤ J := by
    refine (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
      fun _ _ _ ↦ norm_nonneg _).trans (hJ m))
    exact mem_filter.2 ⟨mem_univ i, (hc i hi).1⟩
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hexp : Real.exp (‖(1 / 2 : ℂ)‖ * ‖P‖ *
      Real.exp (Real.exp (2 * (((1 : ℕ) + 1) * (2 * J)) * ‖(1 / 2 : ℂ)‖) - 1)) ≤ cutBound J := by
    rw [hhalf, cutBound, Nat.cast_one]
    gcongr
  have hinv (H Q : Matrix (Config X) (Config X) ℂ) :
      NormedSpace.exp ((1 / 2 : ℂ) • H) * NormedSpace.exp (-((1 / 2 : ℂ) • H + (1 / 2 : ℂ) • Q)) *
        (NormedSpace.exp ((1 / 2 : ℂ) • H + (1 / 2 : ℂ) • Q) *
          NormedSpace.exp (-((1 / 2 : ℂ) • H))) = 1 := by
    have h1 (M : Matrix (Config X) (Config X) ℂ) :
        NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl M).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]
    have h2 (M : Matrix (Config X) (Config X) ℂ) :
        NormedSpace.exp M * NormedSpace.exp (-M) = 1 := by
      simpa using h1 (-M)
    rw [mul_assoc, ← mul_assoc (NormedSpace.exp (-_)), h1, one_mul, h2]
  have hmem {R : Finset V} {H Q : Matrix (Config X) (Config X) ℂ}
      (hH : H ∈ supportedOperators X R) (hQ : Q ∈ supportedOperators X R) :
      NormedSpace.exp ((1 / 2 : ℂ) • H) * NormedSpace.exp (-((1 / 2 : ℂ) • H + (1 / 2 : ℂ) • Q)) ∈
        supportedOperators X R := by
    have h1 := Subalgebra.smul_mem (supportedOperators X R).toSubalgebra hH (1 / 2 : ℂ)
    have h2 := Subalgebra.smul_mem (supportedOperators X R).toSubalgebra hQ (1 / 2 : ℂ)
    exact mul_mem (exp_mem_supportedOperators h1)
      (exp_mem_supportedOperators (neg_mem (add_mem h1 h2)))
  refine ⟨NormedSpace.exp ((1 / 2 : ℂ) • ∑ i ∈ s, Φ.term i) *
      NormedSpace.exp (-((1 / 2 : ℂ) • ∑ i ∈ s, Φ.term i + (1 / 2 : ℂ) • P)),
    NormedSpace.exp ((1 / 2 : ℂ) • ∑ i ∈ s, Φ.term i + (1 / 2 : ℂ) • P) *
      NormedSpace.exp (-((1 / 2 : ℂ) • ∑ i ∈ s, Φ.term i)), ?_, hinv _ _,
    (norm_exp_mul_exp_neg_add_levels_le one_pos hδ hJδ hD hPD _).trans hexp,
    (norm_exp_add_mul_exp_neg_levels_le one_pos hδ hJδ hD hPD _).trans hexp, ?_, fun N hN ↦ ?_⟩
  · have hprod : halfExp (Φ.betweenHam pos k m) * halfExp (Φ.fromHam pos m) =
        NormedSpace.exp (-((1 / 2 : ℂ) • ∑ i ∈ s, Φ.term i)) := by
      rw [halfExp, halfExp, ← NormedSpace.exp_add_of_commute
        ((hcomm.smul_left _).smul_right _).neg_left.neg_right, hs, smul_add, neg_add]
    rw [hprod, ← mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,
      neg_add_cancel, NormedSpace.exp_zero, one_mul, halfExp, hsum, smul_add]
  · refine hmem (sum_mem fun i hi ↦ supportedOperators_mono (mem_filter.1 hi).2.1 (Φ.mem i))
      (supportedOperators_mono (fun v hv ↦ ?_) hPD)
    exact mem_fromRegion.2 (mem_filter.1 hv).2.1
  · let s' : Finset ι := s.filter fun i ↦ ∀ x ∈ S i, δ x ≤ N * 1
    have hδ' : ∀ i ∈ s', ∀ x ∈ S i, ∀ y ∈ S i, δ x ≤ δ y + 1 := fun i hi ↦
      hδ i (mem_filter.1 hi).1
    have hJ' : ∀ j, ∑ i ∈ s' with ∃ x ∈ S i, δ x = j, ‖Φ.term i‖ ≤ 2 * J := fun j ↦
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
        fun _ _ _ ↦ norm_nonneg _).trans (hJδ j)
    refine ⟨_, _, ?_, hinv (∑ i ∈ s', Φ.term i) P,
      (norm_exp_mul_exp_neg_add_levels_le one_pos hδ' hJ' hD hPD _).trans hexp,
      (norm_exp_add_mul_exp_neg_levels_le one_pos hδ' hJ' hD hPD _).trans hexp, fun θ hθ hθ1 ↦ ?_⟩
    · refine hmem (sum_mem fun i hi ↦ supportedOperators_mono (fun v hv ↦ ?_) (Φ.mem i))
        (supportedOperators_mono (fun v hv ↦ ?_) hPD)
      · obtain ⟨h1, h2⟩ := mem_filter.1 hi
        have h3 := h2 v hv
        have h4 := mem_fromRegion.1 ((mem_filter.1 h1).2.1 hv)
        rw [mem_inter, mem_fromRegion, mem_betweenRegion]
        dsimp only [δ] at h3
        split_ifs at h3 <;> omega
      · have h1 := (mem_filter.1 hv).2
        rw [mem_inter, mem_fromRegion, mem_betweenRegion]
        omega
    · refine (norm_exp_mul_exp_neg_add_levels_sub_le one_pos hδ hJδ hD hPD _ hN hθ hθ1).trans ?_
      rw [hhalf, cutTail, Nat.cast_one]
      calc _ ≤ 2 * (1 / 2) * J * θ ^ N *
            Real.exp (Real.exp (2 * ((1 + 1) * (2 * J)) * (1 / 2) / θ) - 1) *
            Real.exp (2 * (1 / 2 * J *
              Real.exp (Real.exp (2 * ((1 + 1) * (2 * J)) * (1 / 2)) - 1))) := by gcongr
        _ = _ := by ring

end Interaction

end ManyBody
