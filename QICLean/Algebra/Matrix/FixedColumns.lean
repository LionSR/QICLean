/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.FullSpark

/-!
# Adjoining fixed columns to a symmetric orbit

A spanning family whose members can be freely permuted by field
automorphisms stays full spark after adjoining any full spark family
fixed by those automorphisms. This handles configurations with several
components, such as an orbit and a separate rational curve.
-/

@[expose] public section

open Module Submodule

namespace Matrix

variable {K L ι κ : Type*} [Field K] [Field L] {m : ℕ}

/-- Arbitrary finite selections up to the ambient dimension. -/
theorem FullSpark.linearIndependent {x : ι → Fin m → K} (hx : FullSpark x)
    [Fintype κ] (hc : Fintype.card κ ≤ m) (a : κ → ι) (ha : Function.Injective a) :
    LinearIndependent K (x ∘ a) :=
  (linearIndependent_equiv (Fintype.equivFin κ).symm).mp
    (hx hc _ (ha.comp (Fintype.equivFin κ).symm.injective))

/-- Transfer full spark from any spanning family along a field embedding.
Only maximal determinants are needed. -/
theorem FullSpark.map [Fintype ι] {x : ι → Fin m → K} (hx : FullSpark x)
    (hm : m ≤ Fintype.card ι) (φ : K →+* L)
    {z : ι → Fin m → L} (he : ∀ i j, φ (x i j) = z i j) : FullSpark z := by
  apply fullSpark_of_maximal hm
  intro b hb
  let A := Matrix.of fun i j => x (b j) i
  have hu : IsUnit A := linearIndependent_col_iff_isUnit.mp (hx le_rfl b hb)
  exact linearIndependent_of_map_det φ (isUnit_iff_ne_zero.mp
    ((isUnit_iff_isUnit_det A).mp hu)) (fun i j => he (b j) i)

private theorem map_mem_span {α : Type*} {z : α → Fin m → K} {s : Set α}
    (σ : K ≃+* K) (he : ∀ i ∈ s, ∀ j, σ (z i j) = z i j)
    {v : Fin m → K} (hv : v ∈ span K (z '' s)) : σ ∘ v ∈ span K (z '' s) := by
  induction hv using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, hi, rfl⟩ := h
    rw [show σ ∘ z i = z i from funext (he i hi)]
    exact subset_span (Set.mem_image_of_mem z hi)
  | zero =>
    rw [show σ ∘ (0 : Fin m → K) = 0 from funext fun _ => map_zero σ]
    exact (span K _).zero_mem
  | add v w _ _ hv hw =>
    rw [show σ ∘ (v + w) = (σ ∘ v) + (σ ∘ w) from funext fun i => map_add σ _ _]
    exact (span K _).add_mem hv hw
  | smul a v _ hv =>
    rw [show σ ∘ (a • v) = σ a • (σ ∘ v) from funext fun i => map_mul σ _ _]
    exact (span K _).smul_mem _ hv

/-- Mixing freely permutable columns with columns fixed pointwise preserves
full spark. The orbit must span, while the fixed columns can be fewer than
the ambient dimension. -/
theorem fullSpark_sum_of_symmetric_columns [Fintype ι] (A : Matrix (Fin m) ι K)
    (hA : Function.Surjective A.mulVec) {y : κ → Fin m → K} (hy : FullSpark y)
    (hs : ∀ π : Equiv.Perm ι, ∃ σ : K ≃+* K,
      (∀ i j, σ (A i j) = A i (π j)) ∧ ∀ i j, σ (y i j) = y i j) :
    FullSpark (Sum.elim A.col y) := by
  classical
  let z := Sum.elim A.col y
  suffices h : ∀ s : Finset (ι ⊕ κ), s.card ≤ m → LinearIndepOn K z (↑s) by
    intro k hk a ha
    let s := Finset.univ.image a
    have hm : s.card ≤ m := by simpa [s, Finset.card_image_of_injective _ ha] using hk
    let g : Fin k → s := fun i => ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    exact (h s hm).linearIndependent.comp g fun _ _ e => ha (congrArg Subtype.val e)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hc
    by_cases h : ∃ a, Sum.inl a ∈ s
    · obtain ⟨a, ha⟩ := h
      let t := s.erase (Sum.inl a)
      have ht : t.card < m := (Finset.card_lt_card (Finset.erase_ssubset ha)).trans_le hc
      have hi := ih t (Finset.erase_ssubset ha) ht.le
      rw [← Finset.insert_erase ha, Finset.coe_insert]
      apply hi.insert
      intro hm
      have htop : span K (z '' (↑t : Set (ι ⊕ κ))) = ⊤ := by
        apply top_unique
        rw [← LinearMap.range_eq_top.mpr (show Function.Surjective A.mulVecLin from hA),
          Matrix.range_mulVecLin]
        apply span_le.mpr
        rintro _ ⟨b, rfl⟩
        by_cases hb : Sum.inl b ∈ t
        · exact subset_span (Set.mem_image_of_mem z hb)
        obtain ⟨σ, hσ, hfix⟩ := hs (Equiv.swap a b)
        have hfix' : ∀ i ∈ (↑t : Set (ι ⊕ κ)), ∀ j, σ (z i j) = z i j := by
          rintro (i | i) hit j
          · change σ (A j i) = A j i
            rw [hσ, Equiv.swap_apply_of_ne_of_ne]
            · rintro rfl
              exact Finset.notMem_erase _ _ hit
            · exact fun he => hb (he ▸ hit)
          · exact hfix i j
        have he : σ ∘ z (.inl a) = A.col b := by
          ext j
          change σ (A j a) = A j b
          rw [hσ, Equiv.swap_apply_left]
        rw [← he]
        exact map_mem_span σ hfix' hm
      have hd := finrank_span_eq_card hi.linearIndependent_restrict
      rw [Set.range_domRestrict] at hd
      rw [htop, finrank_top, finrank_pi, Fintype.card_fin] at hd
      change m = Fintype.card t at hd
      rw [Fintype.card_coe] at hd
      exact ht.ne hd.symm
    · push Not at h
      have he : ∀ i : s, ∃ j, (i : ι ⊕ κ) = Sum.inr j := by
        rintro ⟨(a | b), hi⟩
        · exact (h a hi).elim
        · exact ⟨b, rfl⟩
      choose a ha using he
      have hi : Function.Injective a := fun i j e => Subtype.ext
        ((ha i).trans ((congrArg Sum.inr e).trans (ha j).symm))
      have hz : (fun i : s => z i.val) = y ∘ a := by
        funext i
        rw [ha i]
        rfl
      exact show LinearIndependent K (fun i : s => z i.val) by
        rw [hz]
        exact hy.linearIndependent (by simpa using hc) a hi

end Matrix
