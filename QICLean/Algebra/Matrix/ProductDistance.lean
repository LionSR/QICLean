/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.ProductUnextendible

/-!
# Optimal erasure tolerance of product tests

For a nonzero product functional, count the tests on which it does
not vanish. The least count is the number of erasures first allowing
an extension. We prove the sharp upper bound and determine all families
attaining it in the nontrivial regime.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {K ι m n : Type*} [Field K] [Fintype m] [Fintype n] [Fintype ι]
  {x : ι → m → K} {y : ι → n → K}

open Classical in
/-- The number of tests detecting a given product functional. -/
noncomputable def productCount (x : ι → m → K) (y : ι → n → K)
    (u : m → K) (v : n → K) : ℕ :=
  (Finset.univ.filter fun i => u ⬝ᵥ x i ≠ 0 ∧ v ⬝ᵥ y i ≠ 0).card

/-- The minimum number of detections over nonzero product functionals.
Only used for positive local dimensions. -/
noncomputable def productDistance (x : ι → m → K) (y : ι → n → K) : ℕ :=
  sInf {r | ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ productCount x y u v = r}

/-- Each nonzero product functional gives an upper bound on the distance. -/
theorem productDistance_le_count (x : ι → m → K) (y : ι → n → K)
    {u : m → K} {v : n → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    productDistance x y ≤ productCount x y u v :=
  Nat.sInf_le ⟨u, v, hu, hv, rfl⟩

variable [Nonempty m] [Nonempty n]

/-- A worst case always exists. -/
theorem exists_productCount_eq_distance (x : ι → m → K) (y : ι → n → K) :
    ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ productCount x y u v = productDistance x y := by
  apply Nat.sInf_mem (s := {r | ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ productCount x y u v = r})
  exact ⟨_, 1, 1, one_ne_zero, one_ne_zero, rfl⟩

/-- The exact threshold against arbitrary erasures. Keeping any set
whose complement has size less than `r` suffices precisely when the
distance is at least `r`. -/
theorem le_productDistance_iff {r : ℕ} :
    r ≤ productDistance x y ↔ ∀ s : Finset ι, Fintype.card ι < s.card + r →
      ProductUnextendible (fun i : s => x i) (fun i : s => y i) := by
  classical
  constructor
  · intro hr s hs u v huv
    by_contra! hn
    have hc := hr.trans (productDistance_le_count x y hn.1 hn.2)
    have he : productCount x y u v ≤ sᶜ.card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_compl.mpr fun h =>
        (huv ⟨i, h⟩).elim hu hv
    rw [Finset.card_compl] at he
    have := Finset.card_le_univ s
    omega
  · intro h
    obtain ⟨u, v, hu, hv, he⟩ := exists_productCount_eq_distance x y
    let t := Finset.univ.filter fun i => u ⬝ᵥ x i ≠ 0 ∧ v ⬝ᵥ y i ≠ 0
    change t.card = _ at he
    by_contra! hr
    have hp := h tᶜ (by rw [Finset.card_compl]; omega)
    refine hv ((hp u v fun i => ?_).resolve_left hu)
    by_contra! hn
    exact Finset.mem_compl.mp i.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)

/-- Positive distance means unextendibility. -/
theorem productDistance_pos_iff : 0 < productDistance x y ↔ ProductUnextendible x y := by
  rw [Nat.lt_iff_add_one_le, zero_add, le_productDistance_iff]
  constructor
  · intro h u v huv
    exact h Finset.univ (by simp) u v fun i => huv i
  · intro h s hs u v huv
    have he : s = Finset.univ :=
      Finset.eq_univ_of_card s (by have := Finset.card_le_univ s; omega)
    exact h u v fun i => huv ⟨i, by rw [he]; exact Finset.mem_univ _⟩

/-- An upper bound valid for arbitrary tests and fields. -/
theorem productDistance_le (x : ι → m → K) (y : ι → n → K) :
    productDistance x y ≤ Fintype.card ι + 2 - (Fintype.card m + Fintype.card n) := by
  have hm := Fintype.card_pos (α := m)
  have hn := Fintype.card_pos (α := n)
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := ι))
    (min_le_right (Fintype.card m + Fintype.card n - 2) _)
  rw [Finset.card_univ] at hs
  by_contra! h
  have hc := (le_productDistance_iff.mp (le_refl (productDistance x y)) s (by omega)).card_le
  rw [Fintype.card_coe] at hc
  omega

/-- Interchanging the two parties leaves the distance unchanged. -/
theorem productDistance_swap (x : ι → m → K) (y : ι → n → K) :
    productDistance x y = productDistance y x := by
  apply le_antisymm
  · exact le_productDistance_iff.mpr fun s hs =>
      (le_productDistance_iff.mp (le_refl (productDistance x y)) s hs).swap
  · exact le_productDistance_iff.mpr fun s hs =>
      (le_productDistance_iff.mp (le_refl (productDistance y x)) s hs).swap

variable {a b : ℕ} [NeZero a] [NeZero b] {X : ι → Fin a → K} {Y : ι → Fin b → K}

/-- Full spark gives the largest possible distance in every size. -/
theorem FullSpark.productDistance_eq (hx : FullSpark X) (hy : FullSpark Y) :
    productDistance X Y = Fintype.card ι + 2 - (a + b) := by
  refine le_antisymm (by simpa using productDistance_le X Y) ?_
  apply le_productDistance_iff.mpr
  intro s hs
  have := Finset.card_le_univ s
  exact (hx.reindex (a := fun i : s => i.val) Subtype.val_injective).productUnextendible
    (hy.reindex Subtype.val_injective) (by rw [Fintype.card_coe]; omega)

private theorem fullSpark_left_of_productDistance_eq
    (hc : a + b ≤ Fintype.card ι + 1)
    (he : productDistance X Y = Fintype.card ι + 2 - (a + b)) : FullSpark X := by
  classical
  have hb := NeZero.pos b
  apply fullSpark_of_maximal (by omega)
  intro f hf
  obtain ⟨s, hsub, _, hs⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (Finset.univ.image f)) (n := a + b - 1)
    (by rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]; omega)
    (by rw [Finset.card_univ]; omega)
  have hp := le_productDistance_iff.mp he.ge s (by omega)
  let g (i : Fin a) : s := ⟨f i, hsub (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩
  exact hp.fullSpark_left (by rw [Fintype.card_coe]; omega) le_rfl g
    fun _ _ e => hf (congrArg Subtype.val e)

/-- Characterization of all extremizers whenever nonzero distance is possible. -/
theorem productDistance_eq_iff_fullSpark (hc : a + b ≤ Fintype.card ι + 1) :
    productDistance X Y = Fintype.card ι + 2 - (a + b) ↔ FullSpark X ∧ FullSpark Y := by
  refine ⟨fun h => ⟨fullSpark_left_of_productDistance_eq hc h, ?_⟩,
    fun h => h.1.productDistance_eq h.2⟩
  exact fullSpark_left_of_productDistance_eq (Y := X) (by omega)
    (by rw [productDistance_swap, h, add_comm b a])

end Matrix
