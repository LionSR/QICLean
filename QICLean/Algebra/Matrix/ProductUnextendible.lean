/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.FullSpark
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Unextendible product families

A product family is unextendible when no nonzero product functional
annihilates every member. Over a field with conjugation one can equivalently
test orthogonality, since we quantify over all functionals. Orthogonality
between family members and unit norms are unnecessary.

In positive dimensions `a,b` the number of tests is at least `a+b-1`.
At this size unextendibility is equivalent to full spark on both sides.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {K ι m n : Type*} [Field K] [Fintype m] [Fintype n]
  {x : ι → m → K} {y : ι → n → K}

/-- No nonzero product functional vanishes on the entire product family. -/
def ProductUnextendible (x : ι → m → K) (y : ι → n → K) : Prop :=
  ∀ (u : m → K) (v : n → K), (∀ i, u ⬝ᵥ x i = 0 ∨ v ⬝ᵥ y i = 0) → u = 0 ∨ v = 0

/-- Interchanging the factors preserves unextendibility. -/
theorem ProductUnextendible.swap (h : ProductUnextendible x y) :
    ProductUnextendible y x :=
  fun u v huv => (h v u fun i => (huv i).symm).symm

/-- The criterion holds for arbitrary linear observations on either side,
even with different numbers of output rows. -/
theorem ProductUnextendible.eq_zero_or_eq_zero {p q : Type*}
    (h : ProductUnextendible x y) {A : Matrix p m K} {B : Matrix q n K}
    (hz : ∀ i, A *ᵥ x i = 0 ∨ B *ᵥ y i = 0) : A = 0 ∨ B = 0 := by
  by_contra! hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (fun i => A i) ≠ (0 : p → m → K) from hn.1)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (show (fun j => B j) ≠ (0 : q → n → K) from hn.2)
  exact hj ((h (A i) (B j) fun k =>
    (hz k).imp (fun e => congrFun e i) (fun e => congrFun e j)).resolve_left hi)

/-- Fewer linear constraints than unknowns leave a nonzero functional. -/
theorem exists_dotProduct_zero_of_card_lt (x : ι → m → K)
    (s : Finset ι) (hs : s.card < Fintype.card m) :
    ∃ u : m → K, u ≠ 0 ∧ ∀ i ∈ s, u ⬝ᵥ x i = 0 := by
  let A : Matrix s m K := of fun i => x i
  have hn : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi, Fintype.card_coe] using hs
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨u, hne, fun i hi => ?_⟩
  rw [dotProduct_comm]
  exact congrFun (show A *ᵥ u = 0 from hu) ⟨i, hi⟩

/-- On every partition, at least one of the two corresponding local
subfamilies separates linear functionals. -/
theorem productUnextendible_iff_partition [Finite ι] :
    ProductUnextendible x y ↔ ∀ s : Finset ι,
      (∀ u : m → K, (∀ i ∈ s, u ⬝ᵥ x i = 0) → u = 0) ∨
      (∀ v : n → K, (∀ i ∉ s, v ⬝ᵥ y i = 0) → v = 0) := by
  classical
  let _ := Fintype.ofFinite ι
  constructor
  · intro h s
    by_contra! he
    obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := he
    exact hv' ((h u v fun i => if hi : i ∈ s then .inl (hu i hi) else
      .inr (hv i hi)).resolve_left hu')
  · intro h u v huv
    let s := Finset.univ.filter fun i => u ⬝ᵥ x i = 0
    rcases h s with hl | hr
    · exact .inl (hl u fun _ hi => (Finset.mem_filter.mp hi).2)
    · exact .inr (hr v fun i hi => (huv i).resolve_left fun e =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩))

variable [Fintype ι]

/-- The sharp lower bound on the size of an unextendible product family. -/
theorem ProductUnextendible.card_le [Nonempty m] [Nonempty n]
    (h : ProductUnextendible x y) :
    Fintype.card m + Fintype.card n ≤ Fintype.card ι + 1 := by
  classical
  have hm := Fintype.card_pos (α := m)
  have hn := Fintype.card_pos (α := n)
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := ι))
    (min_le_right (Fintype.card m - 1) _)
  rw [Finset.card_univ] at hs
  by_contra! hc
  obtain ⟨u, hu, hux⟩ := exists_dotProduct_zero_of_card_lt x s (by omega)
  obtain ⟨v, hv, hvy⟩ := exists_dotProduct_zero_of_card_lt y sᶜ (by
    rw [Finset.card_compl]
    omega)
  rcases productUnextendible_iff_partition.mp h s with hl | hr
  · exact hu (hl u hux)
  · exact hv (hr v fun _ hi => hvy _ (Finset.mem_compl.mpr hi))

variable {a b : ℕ} {X : ι → Fin a → K} {Y : ι → Fin b → K}

/-- At or above the threshold, full spark on each side suffices. -/
theorem FullSpark.productUnextendible (hx : FullSpark X) (hy : FullSpark Y)
    (hc : a + b ≤ Fintype.card ι + 1) : ProductUnextendible X Y := by
  classical
  intro u v huv
  by_contra! hn
  let s := Finset.univ.filter fun i => u ⬝ᵥ X i = 0
  have hu : replicateRow (Fin 1) u ≠ 0 := fun e => hn.1 (congrFun (congrArg Matrix.row e) 0)
  have hv : replicateRow (Fin 1) v ≠ 0 := fun e => hn.2 (congrFun (congrArg Matrix.row e) 0)
  have h₁ := hx.card_annihilated_lt hu s fun _ hi =>
    funext fun _ => (Finset.mem_filter.mp hi).2
  have h₂ := hy.card_annihilated_lt hv sᶜ fun i hi =>
    funext fun _ => (huv i).resolve_left fun e =>
      Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
  rw [Finset.card_compl] at h₂
  omega

/-- At minimum size every selection of `a` first factors is a basis. -/
theorem ProductUnextendible.fullSpark_left [NeZero b] (h : ProductUnextendible X Y)
    (hc : a + b = Fintype.card ι + 1) : FullSpark X := by
  classical
  have hb := NeZero.pos b
  apply fullSpark_of_maximal (by omega)
  intro f hf
  let A : Matrix (Fin a) (Fin a) K := of (X ∘ f)
  change LinearIndependent K A.row
  rw [linearIndependent_row_iff_isUnit, ← mulVec_injective_iff_isUnit]
  let s := Finset.univ.image f
  obtain ⟨v, hv, hvy⟩ := exists_dotProduct_zero_of_card_lt Y sᶜ (by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hf, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega)
  intro u w he
  apply sub_eq_zero.mp
  have hz : A *ᵥ (u - w) = 0 := by rw [mulVec_sub, he, sub_self]
  refine (h _ v ?_).resolve_right hv
  intro i
  by_cases hi : i ∈ s
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    left
    rw [dotProduct_comm]
    exact congrFun hz j
  · exact .inr (hvy _ (Finset.mem_compl.mpr hi))

/-- At the smallest possible size, full spark is also necessary. -/
theorem productUnextendible_iff_fullSpark [NeZero a] [NeZero b]
    (hc : a + b = Fintype.card ι + 1) :
    ProductUnextendible X Y ↔ FullSpark X ∧ FullSpark Y :=
  ⟨fun h => ⟨h.fullSpark_left hc, h.swap.fullSpark_left (by omega)⟩,
    fun h => h.1.productUnextendible h.2 hc.le⟩

end Matrix
