/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Sites.Lattice.Chain
import QICLean.Analysis.Exponential.LayeredConjugation
import QICLean.Analysis.Exponential.RelativeExponential

/-!
# Imaginary-time evolution in one dimension

Let `δ : V → ℕ` be a function on the sites, such as the distance to a region of a chain, that
varies by at most `r` on the support of every term of an interaction, and let the norms of the
terms meeting a level `{δ = j}` sum to at most `J`. If `A` is supported on `{δ = 0}`, then
`e^{zH} A e^{-zH}` is an entire function of `z` bounded by a constant depending only on `r J |z|`,
and its part outside `{δ ≤ N r}` is smaller than every exponential in `N`. On a chain this is
Araki's theorem.

## Main results

* `ManyBody.Interaction.norm_exp_conjugation_levels_le`: the uniform bound.
* `ManyBody.Interaction.norm_exp_conjugation_levels_sub_le`: the locality estimate.

## References

* H. Araki, *Gibbs states of a one dimensional quantum lattice*, Commun. Math. Phys. 14 (1969).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset

namespace ManyBody.Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} {S : ι → Finset V}

/-- The sum of the terms with nonempty support in the `j`-th layer: those whose largest level is
in `(j r, (j + 1) r]`, or at most `r` for `j = 0`. -/
private noncomputable def layerSum (Φ : Interaction X S) (s : Finset ι) (δ : V → ℕ) (r j : ℕ) :
    Matrix (Config X) (Config X) ℂ :=
  ∑ i ∈ s with (S i).Nonempty ∧ ((S i).sup δ - 1) / r = j, Φ.term i

variable {Φ : Interaction X S} {s : Finset ι} {δ : V → ℕ} {r : ℕ} {J : ℝ}

private theorem commute_term {i : ι} {D : Finset V} {A : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X D) (h : Disjoint (S i) D) : Commute (Φ.term i) A :=
  (isLocalNet_supportedOperators X).commute_of_disjoint h (Φ.mem i) hA

omit [Fintype V] [DecidableEq V] in
/-- The levels of a term of layer `j ≥ 1` are larger than `(j - 1) r`. -/
private theorem lt_level_of_layer (hr : 0 < r) (hδ : ∀ i ∈ s, ∀ x ∈ S i, ∀ y ∈ S i, δ x ≤ δ y + r)
    {i : ι} (hi : i ∈ s) {j : ℕ} (hj : j + 1 ≤ ((S i).sup δ - 1) / r) {y : V} (hy : y ∈ S i) :
    j * r < δ y := by
  obtain ⟨x, hx, hxs⟩ := exists_mem_eq_sup (S i) ⟨y, hy⟩ δ
  have h1 := (Nat.le_div_iff_mul_le hr).1 hj
  have h2 := hδ i hi x hx y hy
  rw [hxs] at h1
  have h3 : 0 < (j + 1) * r := by positivity
  rw [Nat.succ_mul] at h1 h3
  omega

omit [Fintype V] [DecidableEq V] in
/-- The levels of a term of layer `j` are at most `(j + 1) r`. -/
private theorem level_le_of_layer (hr : 0 < r) {i : ι} {j : ℕ} (hj : ((S i).sup δ - 1) / r ≤ j)
    {y : V} (hy : y ∈ S i) : δ y ≤ (j + 1) * r := by
  have h1 : (S i).sup δ - 1 < (j + 1) * r := (Nat.div_lt_iff_lt_mul hr).1 (by omega)
  have h2 := le_sup (f := δ) hy
  omega

private theorem commute_layerSum (hr : 0 < r)
    (hδ : ∀ i ∈ s, ∀ x ∈ S i, ∀ y ∈ S i, δ x ≤ δ y + r) (a b : ℕ) (hab : a + 2 ≤ b) :
    Commute (layerSum Φ s δ r a) (layerSum Φ s δ r b) := by
  refine Commute.sum_left _ _ _ fun i hi ↦ Commute.sum_right _ _ _ fun k hk ↦ ?_
  rw [mem_filter] at hi hk
  refine commute_term (Φ.mem k) (disjoint_left.2 fun y hy hy' ↦ ?_)
  have h1 := level_le_of_layer hr hi.2.2.le hy
  have h2 := lt_level_of_layer hr hδ hk.1 (j := a + 1) (by omega) hy'
  omega

private theorem commute_layerSum_of_mem (hr : 0 < r)
    (hδ : ∀ i ∈ s, ∀ x ∈ S i, ∀ y ∈ S i, δ x ≤ δ y + r) {D : Finset V} (hD : ∀ x ∈ D, δ x = 0)
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X D) (j : ℕ) (hj : 1 ≤ j) :
    Commute (layerSum Φ s δ r j) A := by
  refine Commute.sum_left _ _ _ fun i hi ↦ ?_
  rw [mem_filter] at hi
  refine commute_term hA (disjoint_left.2 fun y hy hy' ↦ ?_)
  have h2 := lt_level_of_layer hr hδ hi.1 (j := 0) (by omega) hy
  rw [hD y hy'] at h2
  omega

private theorem norm_layerSum_le (hr : 0 < r)
    (hJ : ∀ j, ∑ i ∈ s with ∃ x ∈ S i, δ x = j, ‖Φ.term i‖ ≤ J) (j : ℕ) :
    ‖layerSum Φ s δ r j‖ ≤ (r + 1) * J := by
  classical
  calc _ ≤ ∑ i ∈ s with (S i).Nonempty ∧ ((S i).sup δ - 1) / r = j, ‖Φ.term i‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (r + 1), ∑ i ∈ s with ∃ x ∈ S i, δ x = j * r + k, ‖Φ.term i‖ := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun i _ ↦ ?_
        have h0 (k : ℕ) : 0 ≤ if ∃ x ∈ S i, δ x = j * r + k then ‖Φ.term i‖ else 0 := by
          split_ifs <;> positivity
        split_ifs with hi
        · obtain ⟨x, hx, hxs⟩ := exists_mem_eq_sup (S i) hi.1 δ
          have h1 := level_le_of_layer hr hi.2.le hx
          have h2 := (Nat.le_div_iff_mul_le hr).1 hi.2.ge
          rw [hxs] at h2
          have h3 : j * r ≤ δ x := by omega
          rw [Nat.succ_mul] at h1
          have h4 := single_le_sum (fun k _ ↦ h0 k)
            (mem_range.2 (by omega : δ x - j * r < r + 1))
          rwa [ite_eq_left ⟨x, hx, by omega⟩] at h4
        · exact sum_nonneg fun k _ ↦ h0 k
    _ ≤ ∑ _k ∈ range (r + 1), J := sum_le_sum fun k _ ↦ hJ _
    _ = _ := by simp

/-- Terms of empty support are scalar and do not change a conjugation. -/
private theorem exp_conjugation_eq (z : ℂ) (A : Matrix (Config X) (Config X) ℂ) :
    NormedSpace.exp (z • ∑ i ∈ s, Φ.term i) * A * NormedSpace.exp (-(z • ∑ i ∈ s, Φ.term i)) =
      NormedSpace.exp (z • ∑ i ∈ s with (S i).Nonempty, Φ.term i) * A *
        NormedSpace.exp (-(z • ∑ i ∈ s with (S i).Nonempty, Φ.term i)) := by
  let : NormedAlgebra ℚ (Matrix (Config X) (Config X) ℂ) := .restrictScalars ℚ ℂ _
  set H := ∑ i ∈ s with (S i).Nonempty, Φ.term i
  set C := ∑ i ∈ s with ¬(S i).Nonempty, Φ.term i
  have hC (B : Matrix (Config X) (Config X) ℂ) : Commute C B := by
    refine Commute.sum_left _ _ _ fun i hi ↦ commute_term (D := univ) ?_ ?_
    · simp
    · rw [not_nonempty_iff_eq_empty.1 (mem_filter.1 hi).2]
      exact disjoint_empty_left _
  have hsum : ∑ i ∈ s, Φ.term i = H + C :=
    (sum_filter_add_sum_filter_not s (fun i ↦ (S i).Nonempty) _).symm
  rw [hsum, smul_add, neg_add,
    NormedSpace.exp_add_of_commute ((hC _).symm.smul_left z |>.smul_right z),
    NormedSpace.exp_add_of_commute (((hC _).symm.smul_left z |>.smul_right z).neg_left.neg_right)]
  have hE : Commute (NormedSpace.exp (z • C)) (A * NormedSpace.exp (-(z • H))) :=
    ((hC _).smul_left z).exp_left
  calc _ = NormedSpace.exp (z • H) *
        (NormedSpace.exp (z • C) * (A * NormedSpace.exp (-(z • H)))) *
          NormedSpace.exp (-(z • C)) := by simp only [mul_assoc]
    _ = _ := by
        rw [hE.eq]
        simp only [mul_assoc]
        rw [← NormedSpace.exp_add_of_commute (Commute.refl (z • C)).neg_right, add_neg_cancel,
          NormedSpace.exp_zero, mul_one]

private theorem sum_layerSum (hr : 0 < r) (N : ℕ) (hN : 0 < N) :
    ∑ j ∈ range N, layerSum Φ s δ r j =
      ∑ i ∈ (s.filter fun i ↦ ∀ x ∈ S i, δ x ≤ N * r) with (S i).Nonempty, Φ.term i := by
  classical
  simp only [layerSum]
  rw [← sum_biUnion fun a _ b _ hab ↦ disjoint_left.2 fun i hi hi' ↦
    hab ((mem_filter.1 hi).2.2.symm.trans (mem_filter.1 hi').2.2)]
  refine sum_congr (ext fun i ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_biUnion, mem_range, mem_filter]
  constructor
  · rintro ⟨j, hj, hi, hne, he⟩
    exact ⟨⟨hi, fun x hx ↦ (level_le_of_layer hr he.le hx).trans (Nat.mul_le_mul_right r hj)⟩, hne⟩
  · rintro ⟨⟨hi, hx⟩, hne⟩
    refine ⟨_, (Nat.div_lt_iff_lt_mul hr).2 ?_, hi, hne, rfl⟩
    have h1 : (S i).sup δ ≤ N * r := Finset.sup_le hx
    have h2 : 0 < N * r := by positivity
    omega

private theorem exists_filter_eq (s : Finset ι) (δ : V → ℕ) (hr : 0 < r) (N : ℕ) :
    ∃ M, N ≤ M ∧ 0 < M ∧ s.filter (fun i ↦ ∀ x ∈ S i, δ x ≤ M * r) = s := by
  refine ⟨N + univ.sup δ + 1, by omega, by omega, filter_true_of_mem fun i _ x _ ↦ ?_⟩
  have h := le_sup (f := δ) (mem_univ x)
  nlinarith

/-- **Imaginary-time evolution in one dimension.** Let the level `δ` vary by at most `r` on the
supports of the terms with index in `s`, let the norms of the terms meeting each level sum to at
most `J`, and let `A` be supported on the level `0`. Then the conjugate of `A` by
`e^{zH}`, with `H = ∑_{i ∈ s} hᵢ`, has norm at most `‖A‖ exp(e^{2(r + 1)J|z|} - 1)` for every
complex `z`, independently of the number of sites. Araki, *Gibbs states of a one dimensional
quantum lattice* (1969), for finite range. -/
theorem norm_exp_conjugation_levels_le (hr : 0 < r)
    (hδ : ∀ i ∈ s, ∀ x ∈ S i, ∀ y ∈ S i, δ x ≤ δ y + r)
    (hJ : ∀ j, ∑ i ∈ s with ∃ x ∈ S i, δ x = j, ‖Φ.term i‖ ≤ J)
    {D : Finset V} (hD : ∀ x ∈ D, δ x = 0) {A : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X D) (z : ℂ) :
    ‖NormedSpace.exp (z • ∑ i ∈ s, Φ.term i) * A *
        NormedSpace.exp (-(z • ∑ i ∈ s, Φ.term i))‖ ≤
      ‖A‖ * Real.exp (Real.exp (2 * ((r + 1) * J) * ‖z‖) - 1) := by
  obtain ⟨M, -, hM, hs⟩ := exists_filter_eq (S := S) s δ hr 0
  have h := Matrix.norm_exp_conjugation_layers_le M (commute_layerSum (Φ := Φ) hr hδ)
    (norm_layerSum_le hr hJ) (commute_layerSum_of_mem hr hδ hD hA) z
  rwa [sum_layerSum hr M hM, hs, ← exp_conjugation_eq] at h

/-- **Locality of the imaginary-time evolution in one dimension.** In the setting of
`ManyBody.Interaction.norm_exp_conjugation_levels_le`, keeping only the terms supported on the
levels at most `N r`, with `N ≥ 1`, changes `e^{zH} A e^{-zH}` by at most
`2 ‖A‖ θ^N exp(e^{2(r + 1)J|z|/θ} - 1)`, for every `0 < θ ≤ 1`. -/
theorem norm_exp_conjugation_levels_sub_le (hr : 0 < r)
    (hδ : ∀ i ∈ s, ∀ x ∈ S i, ∀ y ∈ S i, δ x ≤ δ y + r)
    (hJ : ∀ j, ∑ i ∈ s with ∃ x ∈ S i, δ x = j, ‖Φ.term i‖ ≤ J)
    {D : Finset V} (hD : ∀ x ∈ D, δ x = 0) {A : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X D) (z : ℂ) {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) :
    ‖NormedSpace.exp (z • ∑ i ∈ s, Φ.term i) * A *
          NormedSpace.exp (-(z • ∑ i ∈ s, Φ.term i)) -
        NormedSpace.exp (z • ∑ i ∈ s with ∀ x ∈ S i, δ x ≤ N * r, Φ.term i) * A *
          NormedSpace.exp (-(z • ∑ i ∈ s with ∀ x ∈ S i, δ x ≤ N * r, Φ.term i))‖ ≤
      2 * ‖A‖ * θ ^ N * Real.exp (Real.exp (2 * ((r + 1) * J) * ‖z‖ / θ) - 1) := by
  obtain ⟨M, hNM, hM, hs⟩ := exists_filter_eq (S := S) s δ hr N
  have h := Matrix.norm_exp_conjugation_layers_sub_le hNM (commute_layerSum (Φ := Φ) hr hδ)
    (norm_layerSum_le hr hJ) (commute_layerSum_of_mem hr hδ hD hA) z hθ hθ1
  rwa [sum_layerSum hr M hM, sum_layerSum hr N hN, hs, ← exp_conjugation_eq,
    ← exp_conjugation_eq] at h

section RelativeExponential

variable (hr : 0 < r) (hδ : ∀ i ∈ s, ∀ x ∈ S i, ∀ y ∈ S i, δ x ≤ δ y + r)
  (hJ : ∀ j, ∑ i ∈ s with ∃ x ∈ S i, δ x = j, ‖Φ.term i‖ ≤ J)
  {D : Finset V} (hD : ∀ x ∈ D, δ x = 0) {P : Matrix (Config X) (Config X) ℂ}
  (hP : P ∈ supportedOperators X D) (z : ℂ)
include hr hδ hJ hD hP

private theorem norm_conjugation_smul_le (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖NormedSpace.exp (t • (z • ∑ i ∈ s, Φ.term i)) * (z • P) *
        NormedSpace.exp (-(t • (z • ∑ i ∈ s, Φ.term i)))‖ ≤
      ‖z‖ * ‖P‖ * Real.exp (Real.exp (2 * ((r + 1) * J) * ‖z‖) - 1) := by
  have hJ0 : 0 ≤ J := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hJ 0)
  have hz : t • (z • ∑ i ∈ s, Φ.term i) = ((t : ℂ) * z) • ∑ i ∈ s, Φ.term i := by
    rw [mul_smul, Complex.coe_smul]
  have h := norm_exp_conjugation_levels_le hr hδ hJ hD hP ((t : ℂ) * z)
  have ht' : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hw : 0 ≤ 2 * ((r + 1) * J) := by positivity
  have he : ‖P‖ * Real.exp (Real.exp (2 * ((r + 1) * J) * ‖(t : ℂ) * z‖) - 1) ≤
      ‖P‖ * Real.exp (Real.exp (2 * ((r + 1) * J) * ‖z‖) - 1) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sub_le_sub_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht' hw)) 1)) (norm_nonneg P)
  rw [hz, mul_smul_comm, smul_mul_assoc, norm_smul, mul_assoc ‖z‖]
  exact mul_le_mul_of_nonneg_left (h.trans he) (norm_nonneg z)

/-- **Relative exponentials in one dimension are bounded.** In the setting of
`ManyBody.Interaction.norm_exp_conjugation_levels_le`, let `P` be supported on the level `0`.
Then `e^{zH} e^{-z(H + P)}` has a norm bounded by a constant depending only on `z`, `‖P‖` and
`r J`, not on the number of sites. Araki (1969). -/
theorem norm_exp_mul_exp_neg_add_levels_le [Nonempty (Config X)] :
    ‖NormedSpace.exp (z • ∑ i ∈ s, Φ.term i) *
        NormedSpace.exp (-(z • ∑ i ∈ s, Φ.term i + z • P))‖ ≤
      Real.exp (‖z‖ * ‖P‖ * Real.exp (Real.exp (2 * ((r + 1) * J) * ‖z‖) - 1)) := by
  simpa using NormedSpace.norm_exp_mul_exp_neg_add_le
    (norm_conjugation_smul_le hr hδ hJ hD hP z)

/-- The inverse `e^{z(H + P)} e^{-zH}` of the relative exponential of
`ManyBody.Interaction.norm_exp_mul_exp_neg_add_levels_le` satisfies the same bound. -/
theorem norm_exp_add_mul_exp_neg_levels_le [Nonempty (Config X)] :
    ‖NormedSpace.exp (z • ∑ i ∈ s, Φ.term i + z • P) *
        NormedSpace.exp (-(z • ∑ i ∈ s, Φ.term i))‖ ≤
      Real.exp (‖z‖ * ‖P‖ * Real.exp (Real.exp (2 * ((r + 1) * J) * ‖z‖) - 1)) := by
  simpa using NormedSpace.norm_exp_add_mul_exp_neg_le
    (norm_conjugation_smul_le hr hδ hJ hD hP z)

/-- **Relative exponentials in one dimension are local.** In the setting of
`ManyBody.Interaction.norm_exp_mul_exp_neg_add_levels_le`, keeping only the terms of `H`
supported on the levels at most `N r`, with `N ≥ 1`, changes `e^{zH} e^{-z(H + P)}` by at most a
constant times `θ^N`, for every `0 < θ ≤ 1`. -/
theorem norm_exp_mul_exp_neg_add_levels_sub_le [Nonempty (Config X)] {N : ℕ} (hN : 0 < N) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ‖NormedSpace.exp (z • ∑ i ∈ s, Φ.term i) *
          NormedSpace.exp (-(z • ∑ i ∈ s, Φ.term i + z • P)) -
        NormedSpace.exp (z • ∑ i ∈ s with ∀ x ∈ S i, δ x ≤ N * r, Φ.term i) *
          NormedSpace.exp
            (-(z • ∑ i ∈ s with ∀ x ∈ S i, δ x ≤ N * r, Φ.term i + z • P))‖ ≤
      2 * ‖z‖ * ‖P‖ * θ ^ N * Real.exp (Real.exp (2 * ((r + 1) * J) * ‖z‖ / θ) - 1) *
        Real.exp (2 * (‖z‖ * ‖P‖ * Real.exp (Real.exp (2 * ((r + 1) * J) * ‖z‖) - 1))) := by
  have hJ0 : 0 ≤ J := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hJ 0)
  have hδ' : ∀ i ∈ s.filter (fun i ↦ ∀ x ∈ S i, δ x ≤ N * r), ∀ x ∈ S i, ∀ y ∈ S i,
      δ x ≤ δ y + r := fun i hi ↦ hδ i (mem_filter.1 hi).1
  have hJ' : ∀ j, ∑ i ∈ s.filter (fun i ↦ ∀ x ∈ S i, δ x ≤ N * r) with ∃ x ∈ S i, δ x = j,
      ‖Φ.term i‖ ≤ J := fun j ↦ (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (filter_subset _ _)) fun _ _ _ ↦ norm_nonneg _).trans (hJ j)
  refine (NormedSpace.norm_exp_mul_exp_neg_add_sub_le
    (norm_conjugation_smul_le hr hδ hJ hD hP z) (norm_conjugation_smul_le hr hδ' hJ' hD hP z)
    (δ := 2 * ‖z‖ * ‖P‖ * θ ^ N * Real.exp (Real.exp (2 * ((r + 1) * J) * ‖z‖ / θ) - 1))
    fun t ht ↦ ?_).trans_eq (by simp)
  have hz (H : Matrix (Config X) (Config X) ℂ) : t • (z • H) = ((t : ℂ) * z) • H := by
    rw [mul_smul, Complex.coe_smul]
  have ht' : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  rw [hz, hz, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul]
  refine (mul_le_mul_of_nonneg_left
    (norm_exp_conjugation_levels_sub_le hr hδ hJ hD hP _ hN hθ hθ1) (norm_nonneg z)).trans ?_
  calc _ ≤ ‖z‖ * (2 * ‖P‖ * θ ^ N *
        Real.exp (Real.exp (2 * ((r + 1) * J) * ‖z‖ / θ) - 1)) := by gcongr
    _ = _ := by ring

end RelativeExponential

/-! ### The chain -/

section Chain

variable {L : ℕ} {Y : Fin L → Type*} [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)] {κ : Type*}
  [Fintype κ] {T : κ → Finset (Fin L)} {Ψ : Interaction Y T} {a b : ℕ}

/-- The distance of a site of the chain to the interval `[a, b)`. -/
private def intervalLevel (a b : ℕ) (x : Fin L) : ℕ := (a - x.val) + (x.val + 1 - b)

omit [Fintype κ] in
private theorem intervalLevel_le_add (hab : a < b) (hT : ∀ k, ∀ x ∈ T k, ∀ y ∈ T k,
    y.val ≤ x.val + r) (k : κ) (x : Fin L) (hx : x ∈ T k) (y : Fin L) (hy : y ∈ T k) :
    intervalLevel a b x ≤ intervalLevel a b y + r := by
  have h1 := hT k x hx y hy
  have h2 := hT k y hy x hx
  unfold intervalLevel
  omega

private theorem sum_intervalLevel_le (hab : a < b) (hJ0 : 0 ≤ J)
    (hJ : ∀ x, ∑ k with x ∈ T k, ‖Ψ.term k‖ ≤ J) (j : ℕ) :
    ∑ k with ∃ x ∈ T k, intervalLevel a b x = j, ‖Ψ.term k‖ ≤ (max (b - a) 2 : ℕ) * J := by
  classical
  have hcard : #{x : Fin L | intervalLevel a b x = j} ≤ max (b - a) 2 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine le_max_of_le_left ((card_le_card fun x hx ↦ ?_).trans (card_interval_le (L := L) a b))
      rw [mem_filter, intervalLevel] at hx
      rw [mem_interval]
      omega
    · refine le_max_of_le_right ?_
      rw [← card_image_of_injective _ Fin.val_injective]
      refine (card_le_card (t := {a - j, b + j - 1}) fun x hx ↦ ?_).trans card_le_two
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      rw [mem_filter, intervalLevel] at hy
      rw [mem_insert, mem_singleton]
      omega
  calc _ ≤ ∑ x : Fin L with intervalLevel a b x = j, ∑ k with x ∈ T k, ‖Ψ.term k‖ := by
        rw [sum_comm' (t' := univ) (s' := fun k ↦ {x | intervalLevel a b x = j ∧ x ∈ T k})
          (by simp), sum_filter]
        refine sum_le_sum fun k _ ↦ ?_
        rw [sum_const, nsmul_eq_mul]
        split_ifs with h
        · obtain ⟨x, hx, hxj⟩ := h
          refine le_mul_of_one_le_left (norm_nonneg _) ?_
          exact_mod_cast card_pos.2 ⟨x, by simp [hx, hxj]⟩
        · positivity
    _ ≤ ∑ x : Fin L with intervalLevel a b x = j, J := sum_le_sum fun x _ ↦ hJ x
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr

private theorem intervalLevel_eq_zero (x : Fin L) (hx : x ∈ interval L a b) :
    intervalLevel a b x = 0 := by
  rw [mem_interval] at hx
  unfold intervalLevel
  omega

/-- **Araki's bound on a finite chain.** Let an interaction on a chain have terms of diameter at
most `R` whose norms, at every site, sum to at most `J`, and let `A` be supported on the sites
`[a, b)`. Then `‖e^{zH} A e^{-zH}‖ ≤ ‖A‖ exp(e^{2(R + 1) max(b - a, 2) J|z|} - 1)` for every complex
`z`, independently of the length of the chain and of the local dimensions. Araki, *Gibbs states
of a one dimensional quantum lattice* (1969), for finite range. -/
theorem norm_exp_conjugation_chain_le (hr : 0 < r) (hT : ∀ k, ∀ x ∈ T k, ∀ y ∈ T k,
    y.val ≤ x.val + r) (hJ0 : 0 ≤ J) (hJ : ∀ x, ∑ k with x ∈ T k, ‖Ψ.term k‖ ≤ J)
    (hab : a < b) {A : Matrix (Config Y) (Config Y) ℂ}
    (hA : A ∈ supportedOperators Y (interval L a b)) (z : ℂ) :
    ‖NormedSpace.exp (z • Ψ.hamiltonian) * A * NormedSpace.exp (-(z • Ψ.hamiltonian))‖ ≤
      ‖A‖ * Real.exp (Real.exp (2 * ((r + 1) * ((max (b - a) 2 : ℕ) * J)) * ‖z‖) - 1) :=
by
  have hJ' (j : ℕ) : ∑ k with ∃ x ∈ T k, intervalLevel a b x = j, ‖Ψ.term k‖ ≤
      (max (b - a) 2 : ℕ) * J := sum_intervalLevel_le hab hJ0 hJ j
  refine norm_exp_conjugation_levels_le (δ := intervalLevel a b) hr
    (fun k _ ↦ intervalLevel_le_add hab hT k) (fun j ↦ ?_) intervalLevel_eq_zero hA z
  convert hJ' j

/-- **Locality of the imaginary-time evolution on a chain.** In the setting of
`ManyBody.Interaction.norm_exp_conjugation_chain_le`, replacing `H` by the sum of the terms
supported on `[a - N R, b + N R)`, with `N ≥ 1`, changes `e^{zH} A e^{-zH}` by at most `‖A‖ θ^N`
times a constant that depends only on `θ`, `R`, `b - a` and `J|z|`, for every `0 < θ ≤ 1`. -/
theorem norm_exp_conjugation_chain_sub_le (hr : 0 < r) (hT : ∀ k, ∀ x ∈ T k, ∀ y ∈ T k,
    y.val ≤ x.val + r) (hJ0 : 0 ≤ J) (hJ : ∀ x, ∑ k with x ∈ T k, ‖Ψ.term k‖ ≤ J)
    (hab : a < b) {A : Matrix (Config Y) (Config Y) ℂ}
    (hA : A ∈ supportedOperators Y (interval L a b)) (z : ℂ)
    {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ‖NormedSpace.exp (z • Ψ.hamiltonian) * A * NormedSpace.exp (-(z • Ψ.hamiltonian)) -
        NormedSpace.exp (z • ∑ k with T k ⊆ interval L (a - N * r) (b + N * r), Ψ.term k) * A *
          NormedSpace.exp
            (-(z • ∑ k with T k ⊆ interval L (a - N * r) (b + N * r), Ψ.term k))‖ ≤
      2 * ‖A‖ * θ ^ N *
        Real.exp (Real.exp (2 * ((r + 1) * ((max (b - a) 2 : ℕ) * J)) * ‖z‖ / θ) - 1) := by
  have hJ' (j : ℕ) : ∑ k with ∃ x ∈ T k, intervalLevel a b x = j, ‖Ψ.term k‖ ≤
      (max (b - a) 2 : ℕ) * J := sum_intervalLevel_le hab hJ0 hJ j
  have hs : ∑ k with T k ⊆ interval L (a - N * r) (b + N * r), Ψ.term k =
      ∑ k with ∀ x ∈ T k, intervalLevel a b x ≤ N * r, Ψ.term k := by
    refine sum_congr (filter_congr fun k _ ↦ forall₂_congr fun x _ ↦ ?_) fun _ _ ↦ rfl
    rw [mem_interval]
    unfold intervalLevel
    omega
  have h := norm_exp_conjugation_levels_sub_le (Φ := Ψ) (s := univ) (δ := intervalLevel a b)
    (J := (max (b - a) 2 : ℕ) * J) hr (fun k _ ↦ intervalLevel_le_add hab hT k)
    (fun j ↦ by convert hJ' j) intervalLevel_eq_zero hA z hN hθ hθ1
  rw [hs, LocalInteraction.hamiltonian]
  convert h

end Chain

end ManyBody.Interaction
