/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Integer energies of the fragmented chain `H₃`

The chain of arXiv:2106.14897 (Mukherjee, Banerjee, Sengupta, Sen), Eq. `H3def`, lives on a ring of
`L` spins `σ : Fin L → Bool`, with `true` for `↑`. Its term at the site `j` exchanges `↓↑↓` and
`↑↓↑` on the sites `j - 1, j, j + 1` when the sites `j - 2` and `j + 2` are `↓`.

*Bubble Fock states* (Section `sec:bubblestates`) consist of units `↑↓↑` or `↓↑↓` with centres at
cyclic distance at least five, in a background of `↓`. Their span is invariant under `H₃`, and the
*bubble eigenstates* are eigenvectors in it. With `n₀ = ⌊L/5⌋`, the paper conjectures that
for every `L` the eigenstates at energy `n₀` are bubble eigenstates.

For every `L ≥ 8` the `2L` configurations whose `↑` sites are `{i, i + 3}` or `{i, i + 2, i + 4}`
form a cycle under `H₃`. The vector equal to one on them is therefore an eigenvector with
eigenvalue `2`, and none of these configurations is a bubble Fock state. Since `⌊L/5⌋ = 2` for
`L = 10, 12, 14`, the conjecture fails for these lengths, as this file proves. By translation
invariance the facts about the cycle reduce to two configurations, which are checked by evaluation
in the kernel for each length. That the cycle vector has eigenvalue 2 for every `L ≥ 8` is shown
on paper in `docs/conjectures/fragmented_chain_bubbles.md`, not here.

## Main definitions

* `FragmentedChain.hamiltonian`: the matrix of `H₃` on all spin configurations.
* `FragmentedChain.IsBubbleFock`: bubble Fock states.
* `FragmentedChain.cycleVector`: the vector equal to one on the cycle.

## Main results

* `FragmentedChain.hamiltonian_mulVec_cycleVector`: `H₃ v = 2 v` whenever the finite facts
  `FragmentedChain.CycleFacts L` hold; `FragmentedChain.cycleFacts_of_baseFacts` reduces them
  to two configurations by translation, and they hold for `L = 10, 12, 14`.
* `FragmentedChain.cycleVector_orthogonal_bubble`: `v` is orthogonal to every vector supported on
  bubble Fock states.
* `FragmentedChain.not_bubble_spans_top_energy`: the conjecture fails for `L = 10, 12, 14`.
-/

@[expose] public section

namespace FragmentedChain

open Fin.CommRing

variable {L : ℕ} [NeZero L]

/-- The term of `H₃` at the site `j` acts on `σ`: the sites `j ± 2` are `↓` and the sites
`j - 1, j, j + 1` read `↓↑↓` or `↑↓↑`. -/
def IsActive (j : Fin L) (σ : Fin L → Bool) : Prop :=
  σ (j - 2) = false ∧ σ (j + 2) = false ∧
    ((σ (j - 1) = false ∧ σ j = true ∧ σ (j + 1) = false) ∨
      (σ (j - 1) = true ∧ σ j = false ∧ σ (j + 1) = true))

instance (j : Fin L) (σ : Fin L → Bool) : Decidable (IsActive j σ) := by
  unfold IsActive; infer_instance

/-- The configuration `σ` with the spins at `j - 1, j, j + 1` reversed. -/
def flip (j : Fin L) (σ : Fin L → Bool) : Fin L → Bool :=
  fun i ↦ if i = j - 1 ∨ i = j ∨ i = j + 1 then !σ i else σ i

/-- **The Hamiltonian `H₃`** of arXiv:2106.14897, Eq. `H3def`, with `w_s = 1`, as a matrix on all
spin configurations: the entry at `(σ, τ)` counts the sites `j` whose term acts on `τ` and gives
`σ`. It preserves the configurations without two adjacent `↑`, the space of the paper. -/
def hamiltonian (L : ℕ) [NeZero L] : Matrix (Fin L → Bool) (Fin L → Bool) ℤ :=
  fun σ τ ↦ ∑ j : Fin L, if IsActive j τ ∧ σ = flip j τ then 1 else 0

/-- The cyclic distance of two sites. -/
def cycDist (a b : Fin L) : ℕ := min (a - b).val (b - a).val

/-- **Bubble Fock states** (arXiv:2106.14897, Section `sec:bubblestates`): there is a set of
centres at mutual cyclic distance at least five, the spins at `a - 1, a, a + 1` read `↑↓↑` or
`↓↑↓` for each centre `a`, and every `↑` lies next to or at a centre. -/
def IsBubbleFock (σ : Fin L → Bool) : Prop :=
  ∃ c : Finset (Fin L), (∀ a ∈ c, ∀ b ∈ c, a ≠ b → 5 ≤ cycDist a b) ∧
    (∀ a ∈ c, (σ (a - 1) = true ∧ σ a = false ∧ σ (a + 1) = true) ∨
      (σ (a - 1) = false ∧ σ a = true ∧ σ (a + 1) = false)) ∧
    ∀ i, σ i = true → ∃ a ∈ c, i = a - 1 ∨ i = a ∨ i = a + 1

/-- The configuration with `↑` exactly on the sites in the list. -/
def ups (l : List (Fin L)) : Fin L → Bool := fun i ↦ decide (i ∈ l)

/-- The `2L` configurations of the cycle: `↑` on `{i, i + 3}` or on `{i, i + 2, i + 4}`. -/
def cycleSet (L : ℕ) [NeZero L] : Finset (Fin L → Bool) :=
  Finset.univ.image (fun i : Fin L ↦ ups [i, i + 3]) ∪
    Finset.univ.image (fun i : Fin L ↦ ups [i, i + 2, i + 4])

/-- The vector equal to one on the cycle and zero elsewhere. -/
def cycleVector (L : ℕ) [NeZero L] : (Fin L → Bool) → ℤ :=
  fun σ ↦ if σ ∈ cycleSet L then 1 else 0

/-! ### The action of `H₃` -/

/-- The sites near `j` are distinct. -/
def Separated (L : ℕ) [NeZero L] : Prop :=
  ∀ j : Fin L, j - 2 ≠ j - 1 ∧ j - 2 ≠ j ∧ j - 2 ≠ j + 1 ∧ j + 2 ≠ j - 1 ∧ j + 2 ≠ j ∧
    j + 2 ≠ j + 1 ∧ j - 1 ≠ j ∧ j - 1 ≠ j + 1 ∧ j ≠ j + 1

theorem flip_flip (j : Fin L) (σ : Fin L → Bool) : flip j (flip j σ) = σ := by
  funext i; unfold flip; split_ifs <;> simp

theorem isActive_flip (hL : Separated L) (j : Fin L) (σ : Fin L → Bool) :
    IsActive j (flip j σ) ↔ IsActive j σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hL j
  simp only [IsActive, flip, h1, h2, h3, h4, h5, h6, h7, h8, h9, Ne.symm h7, Ne.symm h8,
    Ne.symm h9, true_or, or_true, or_self, ite_true, ite_false, Bool.not_eq_true',
    Bool.not_eq_false']
  tauto

/-- The action of `H₃` on a vector, as a sum over the active terms. -/
theorem hamiltonian_mulVec_apply (hL : Separated L) (v : (Fin L → Bool) → ℤ) (σ : Fin L → Bool) :
    (hamiltonian L).mulVec v σ = ∑ j : Fin L, if IsActive j σ then v (flip j σ) else 0 := by
  simp only [Matrix.mulVec, dotProduct, hamiltonian, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (flip j σ)]
  · simp only [flip_flip, isActive_flip hL, and_true]
    split_ifs <;> simp
  · intro τ _ hτ
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (by rw [h.2, flip_flip]) hτ, zero_mul]
  · simp

/-! ### The cycle -/

/-- The unit of a centre: `↑↓↑` or `↓↑↓` on the sites `a - 1, a, a + 1`. -/
def IsBubbleUnit (σ : Fin L → Bool) (a : Fin L) : Prop :=
  (σ (a - 1) = true ∧ σ a = false ∧ σ (a + 1) = true) ∨
    (σ (a - 1) = false ∧ σ a = true ∧ σ (a + 1) = false)

instance (σ : Fin L → Bool) (a : Fin L) : Decidable (IsBubbleUnit σ a) := by
  unfold IsBubbleUnit; infer_instance

/-- Two `↑` sites of a bubble Fock state lie in the units of the same centre or of two centres at
cyclic distance at least five. -/
theorem exists_centres_of_isBubbleFock {σ : Fin L → Bool} (h : IsBubbleFock σ) {i i' : Fin L}
    (hi : σ i = true) (hi' : σ i' = true) : ∃ a a' : Fin L, (i = a - 1 ∨ i = a ∨ i = a + 1) ∧
      (i' = a' - 1 ∨ i' = a' ∨ i' = a' + 1) ∧ IsBubbleUnit σ a ∧ IsBubbleUnit σ a' ∧
        (a = a' ∨ 5 ≤ cycDist a a') := by
  obtain ⟨c, hsep, hunit, hcov⟩ := h
  obtain ⟨a, ha, hia⟩ := hcov i hi
  obtain ⟨a', ha', hia'⟩ := hcov i' hi'
  refine ⟨a, a', hia, hia', hunit a ha, hunit a' ha', ?_⟩
  by_cases hab : a = a'
  · exact Or.inl hab
  · exact Or.inr (hsep a ha a' ha' hab)

/-- The cycle is closed under the terms of `H₃`. -/
def CycleClosed (L : ℕ) [NeZero L] : Prop :=
  ∀ τ ∈ cycleSet L, ∀ j : Fin L, IsActive j τ → flip j τ ∈ cycleSet L

/-- Exactly two terms of `H₃` act on each configuration of the cycle. -/
def CycleDegree (L : ℕ) [NeZero L] : Prop :=
  ∀ τ ∈ cycleSet L, (Finset.univ.filter fun j : Fin L ↦ IsActive j τ).card = 2

/-- The `↑` sites `i` and `i + d` of the configuration `ups l` do not lie in units of admissible
centres. -/
def NoCentres (L : ℕ) [NeZero L] (d : Fin L) (l : Fin L → List (Fin L)) : Prop :=
  ∀ i : Fin L, ¬ ∃ a a' : Fin L, (i = a - 1 ∨ i = a ∨ i = a + 1) ∧
    (i + d = a' - 1 ∨ i + d = a' ∨ i + d = a' + 1) ∧ IsBubbleUnit (ups (l i)) a ∧
      IsBubbleUnit (ups (l i)) a' ∧ (a = a' ∨ 5 ≤ cycDist a a')

instance : Decidable (Separated L) := by unfold Separated; infer_instance
instance : Decidable (CycleClosed L) := by unfold CycleClosed; infer_instance
instance : Decidable (CycleDegree L) := by unfold CycleDegree; infer_instance
instance (d : Fin L) (l : Fin L → List (Fin L)) : Decidable (NoCentres L d l) := by
  unfold NoCentres; infer_instance

/-- The finite facts about the cycle for a given length, checked by evaluation. -/
def CycleFacts (L : ℕ) [NeZero L] : Prop :=
  Separated L ∧ CycleClosed L ∧ CycleDegree L ∧ NoCentres L 3 (fun i ↦ [i, i + 3]) ∧
    NoCentres L 4 (fun i ↦ [i, i + 2, i + 4])

instance : Decidable (CycleFacts L) := by unfold CycleFacts; infer_instance

/-! ### Reduction to two configurations by translation -/

/-- The configuration `σ` translated by `i`. -/
def shift (i : Fin L) (σ : Fin L → Bool) : Fin L → Bool := fun x ↦ σ (x - i)

theorem shift_shift (i k : Fin L) (σ : Fin L → Bool) :
    shift i (shift k σ) = shift (k + i) σ := by
  funext x; simp only [shift, sub_sub, add_comm i k]

theorem ups_eq_shift_three (i : Fin L) : ups [i, i + 3] = shift i (ups [0, 3]) := by
  funext x; simp [ups, shift, sub_eq_iff_eq_add']

theorem ups_eq_shift_four (i : Fin L) : ups [i, i + 2, i + 4] = shift i (ups [0, 2, 4]) := by
  funext x; simp [ups, shift, sub_eq_iff_eq_add']

theorem isActive_shift (i j : Fin L) (σ : Fin L → Bool) :
    IsActive j (shift i σ) ↔ IsActive (j - i) σ := by
  simp only [IsActive, shift, sub_right_comm j 2 i, sub_right_comm j 1 i, add_sub_right_comm j 2 i,
    add_sub_right_comm j 1 i]

theorem flip_shift (i j : Fin L) (σ : Fin L → Bool) :
    flip j (shift i σ) = shift i (flip (j - i) σ) := by
  funext x
  simp only [flip, shift, sub_right_comm j i 1, ← add_sub_right_comm j 1 i, sub_left_inj]

theorem isBubbleUnit_shift (i a : Fin L) (σ : Fin L → Bool) :
    IsBubbleUnit (shift i σ) a ↔ IsBubbleUnit σ (a - i) := by
  simp only [IsBubbleUnit, shift, sub_right_comm a 1 i, add_sub_right_comm a 1 i]

theorem cycDist_sub (i a b : Fin L) : cycDist (a - i) (b - i) = cycDist a b := by
  simp only [cycDist, sub_sub_sub_cancel_right]

/-- The finite facts about the two configurations `↑` on `{0, 3}` and on `{0, 2, 4}`, from which
`CycleFacts` follows by translation. -/
def BaseFacts (L : ℕ) [NeZero L] : Prop :=
  Separated L ∧
    (∀ j : Fin L, IsActive j (ups [0, 3]) →
      ∃ k : Fin L, flip j (ups [0, 3]) = shift k (ups [0, 3]) ∨
        flip j (ups [0, 3]) = shift k (ups [0, 2, 4])) ∧
    (∀ j : Fin L, IsActive j (ups [0, 2, 4]) →
      ∃ k : Fin L, flip j (ups [0, 2, 4]) = shift k (ups [0, 3]) ∨
        flip j (ups [0, 2, 4]) = shift k (ups [0, 2, 4])) ∧
    (Finset.univ.filter fun j : Fin L ↦ IsActive j (ups [0, 3])).card = 2 ∧
    (Finset.univ.filter fun j : Fin L ↦ IsActive j (ups [0, 2, 4])).card = 2 ∧
    (¬ ∃ a a' : Fin L, (0 = a - 1 ∨ 0 = a ∨ 0 = a + 1) ∧ (3 = a' - 1 ∨ 3 = a' ∨ 3 = a' + 1) ∧
      IsBubbleUnit (ups [0, 3]) a ∧ IsBubbleUnit (ups [0, 3]) a' ∧ (a = a' ∨ 5 ≤ cycDist a a')) ∧
    (¬ ∃ a a' : Fin L, (0 = a - 1 ∨ 0 = a ∨ 0 = a + 1) ∧ (4 = a' - 1 ∨ 4 = a' ∨ 4 = a' + 1) ∧
      IsBubbleUnit (ups [0, 2, 4]) a ∧ IsBubbleUnit (ups [0, 2, 4]) a' ∧
        (a = a' ∨ 5 ≤ cycDist a a'))

instance : Decidable (BaseFacts L) := by unfold BaseFacts; infer_instance

theorem mem_cycleSet_iff {σ : Fin L → Bool} :
    σ ∈ cycleSet L ↔ ∃ k, σ = shift k (ups [0, 3]) ∨ σ = shift k (ups [0, 2, 4]) := by
  simp only [cycleSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    ups_eq_shift_three, ups_eq_shift_four]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [⟨k, Or.inl rfl⟩, ⟨k, Or.inr rfl⟩]
  · rintro ⟨k, rfl | rfl⟩
    exacts [Or.inl ⟨k, rfl⟩, Or.inr ⟨k, rfl⟩]

private theorem card_filter_shift (i : Fin L) (σ : Fin L → Bool) :
    (Finset.univ.filter fun j : Fin L ↦ IsActive j (shift i σ)).card =
      (Finset.univ.filter fun j : Fin L ↦ IsActive j σ).card := by
  simp only [Finset.card_filter, isActive_shift]
  exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl

theorem cycleFacts_of_baseFacts (h : BaseFacts L) : CycleFacts L := by
  obtain ⟨hsep, hc1, hc2, hd1, hd2, hn1, hn2⟩ := h
  refine ⟨hsep, fun τ hτ j hj ↦ ?_, fun τ hτ ↦ ?_, fun i ⟨a, a', h1, h2, h3, h4, h5⟩ ↦ ?_,
    fun i ⟨a, a', h1, h2, h3, h4, h5⟩ ↦ ?_⟩
  · obtain ⟨i, rfl | rfl⟩ := mem_cycleSet_iff.mp hτ
    · rw [isActive_shift] at hj
      obtain ⟨k, hk | hk⟩ := hc1 _ hj <;>
        exact mem_cycleSet_iff.mpr ⟨k + i, by simp [flip_shift, hk, shift_shift]⟩
    · rw [isActive_shift] at hj
      obtain ⟨k, hk | hk⟩ := hc2 _ hj <;>
        exact mem_cycleSet_iff.mpr ⟨k + i, by simp [flip_shift, hk, shift_shift]⟩
  · obtain ⟨i, rfl | rfl⟩ := mem_cycleSet_iff.mp hτ
    · rw [card_filter_shift, hd1]
    · rw [card_filter_shift, hd2]
  · rw [ups_eq_shift_three, isBubbleUnit_shift] at h3 h4
    refine hn1 ⟨a - i, a' - i, ?_, ?_, h3, h4, ?_⟩
    · rcases h1 with h | h | h
      exacts [Or.inl (by linear_combination h), Or.inr (Or.inl (by linear_combination h)),
        Or.inr (Or.inr (by linear_combination h))]
    · rcases h2 with h | h | h
      exacts [Or.inl (by linear_combination h), Or.inr (Or.inl (by linear_combination h)),
        Or.inr (Or.inr (by linear_combination h))]
    · rcases h5 with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rwa [cycDist_sub])
  · rw [ups_eq_shift_four, isBubbleUnit_shift] at h3 h4
    refine hn2 ⟨a - i, a' - i, ?_, ?_, h3, h4, ?_⟩
    · rcases h1 with h | h | h
      exacts [Or.inl (by linear_combination h), Or.inr (Or.inl (by linear_combination h)),
        Or.inr (Or.inr (by linear_combination h))]
    · rcases h2 with h | h | h
      exacts [Or.inl (by linear_combination h), Or.inr (Or.inl (by linear_combination h)),
        Or.inr (Or.inr (by linear_combination h))]
    · rcases h5 with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rwa [cycDist_sub])

theorem cycleFacts_ten : CycleFacts 10 := cycleFacts_of_baseFacts (by decide +kernel)

theorem cycleFacts_twelve : CycleFacts 12 := cycleFacts_of_baseFacts (by decide +kernel)

theorem cycleFacts_fourteen : CycleFacts 14 := cycleFacts_of_baseFacts (by decide +kernel)


/-- **The cycle vector has eigenvalue two.** -/
theorem hamiltonian_mulVec_cycleVector (hF : CycleFacts L) :
    (hamiltonian L).mulVec (cycleVector L) = 2 • cycleVector L := by
  obtain ⟨hL, hclosed, hdeg, -, -⟩ := hF
  funext σ
  rw [hamiltonian_mulVec_apply hL, Pi.smul_apply, nsmul_eq_mul]
  by_cases hσ : σ ∈ cycleSet L
  · rw [cycleVector, ite_eq_left hσ, mul_one, ← hdeg σ hσ, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold cycleVector
    split_ifs with h1 h2 <;> first | rfl | exact absurd (hclosed σ hσ j h1) h2
  · rw [cycleVector, ite_eq_right hσ, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    unfold cycleVector
    split_ifs with h1 h2
    · refine absurd ?_ hσ
      have := hclosed _ h2 j ((isActive_flip hL j σ).mpr h1)
      rwa [flip_flip] at this
    · rfl
    · rfl

/-- No configuration of the cycle is a bubble Fock state. -/
theorem not_isBubbleFock_of_mem_cycleSet (hF : CycleFacts L) {σ : Fin L → Bool}
    (hσ : σ ∈ cycleSet L) : ¬ IsBubbleFock σ := by
  obtain ⟨-, -, -, h2, h3⟩ := hF
  intro hb
  rcases Finset.mem_union.mp hσ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
  · exact h2 i (exists_centres_of_isBubbleFock hb (i := i) (i' := i + 3) (by simp [ups])
      (by simp [ups]))
  · exact h3 i (exists_centres_of_isBubbleFock hb (i := i) (i' := i + 4) (by simp [ups])
      (by simp [ups]))

/-- **The cycle vector is orthogonal to every vector supported on bubble Fock states**, in
particular to every bubble eigenstate. -/
theorem cycleVector_orthogonal_bubble (hF : CycleFacts L) (w : (Fin L → Bool) → ℤ)
    (hw : ∀ σ, w σ ≠ 0 → IsBubbleFock σ) : ∑ σ, w σ * cycleVector L σ = 0 := by
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  unfold cycleVector
  split_ifs with hσ
  · by_contra hne
    exact not_isBubbleFock_of_mem_cycleSet hF hσ (hw σ fun h ↦ hne (by rw [h, zero_mul]))
  · rw [mul_zero]

/-- **The conjecture of arXiv:2106.14897 (Section `sec:bubblestates`, after Table `table1`) fails
for `L = 10, 12, 14`.** The paper conjectures that for every `L` the eigenstates of `H₃` at the
energy `n₀ = ⌊L/5⌋` are bubble eigenstates. For these lengths `n₀ = 2`, and the cycle vector is a
nonzero eigenvector at energy `n₀` that is orthogonal to every vector supported on bubble Fock
states. -/
theorem not_bubble_spans_top_energy (hL : L = 10 ∨ L = 12 ∨ L = 14) :
    L / 5 = 2 ∧ cycleVector L ≠ 0 ∧
      (hamiltonian L).mulVec (cycleVector L) = (L / 5 : ℕ) • cycleVector L ∧
      ∀ w : (Fin L → Bool) → ℤ, (∀ σ, w σ ≠ 0 → IsBubbleFock σ) →
        ∑ σ, w σ * cycleVector L σ = 0 := by
  have hF : CycleFacts L := by
    rcases hL with rfl | rfl | rfl
    exacts [cycleFacts_ten, cycleFacts_twelve, cycleFacts_fourteen]
  have h5 : L / 5 = 2 := by omega
  refine ⟨h5, fun h ↦ ?_, by rw [h5]; exact hamiltonian_mulVec_cycleVector hF,
    cycleVector_orthogonal_bubble hF⟩
  have hmem : ups [(0 : Fin L), 0 + 3] ∈ cycleSet L :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  have := congrFun h (ups [(0 : Fin L), 0 + 3])
  rw [cycleVector, ite_eq_left hmem] at this
  exact one_ne_zero this

end FragmentedChain
