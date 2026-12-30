/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Matrix.GaloisMinors
import Mathlib.Logic.Equiv.Fintype

/-!
# Full spark families of vectors

A family in dimension `m` has full spark when every selection of
at most `m` vectors is linearly independent. A nonzero linear
operator then annihilates fewer than `m` of the vectors.
-/

@[expose] public section

namespace Matrix

variable {K ι : Type*} [Field K] {m n : ℕ}

/-- Independence of every choice of at most `m` members. -/
def FullSpark (x : ι → Fin m → K) : Prop :=
  ∀ ⦃k : ℕ⦄, k ≤ m → ∀ a : Fin k → ι, Function.Injective a → LinearIndependent K (x ∘ a)

variable {x : ι → Fin m → K}

/-- For a family with at least `m` indices it suffices to check selections
of exactly `m` members. -/
theorem fullSpark_of_maximal [Fintype ι] (hm : m ≤ Fintype.card ι)
    (h : ∀ b : Fin m → ι, Function.Injective b → LinearIndependent K (x ∘ b)) :
    FullSpark x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_iff_card_le.mpr
    (show Fintype.card (Fin m) ≤ Fintype.card ι by simpa using hm)
  intro k hk a ha
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (e ∘ Fin.castLE hk) a
    (e.injective.comp (Fin.castLE_injective hk)) ha
  have he : (π ∘ e) ∘ Fin.castLE hk = a := funext hπ
  rw [← he]
  exact (h (π ∘ e) (π.injective.comp e.injective)).comp _ (Fin.castLE_injective hk)

/-- All members are nonzero in positive dimension. -/
theorem FullSpark.ne_zero (hx : FullSpark x) (hm : 0 < m) (i : ι) : x i ≠ 0 :=
  (hx hm (fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)).ne_zero 0

/-- Selecting distinct members preserves full spark. -/
theorem FullSpark.reindex {κ : Type*} (hx : FullSpark x) {a : κ → ι}
    (ha : Function.Injective a) : FullSpark (x ∘ a) :=
  fun _ hk b hb => hx hk (a ∘ b) (ha.comp hb)

/-- A nonzero operator cannot kill as many members as the dimension. -/
theorem FullSpark.card_annihilated_lt (hx : FullSpark x)
    {A : Matrix (Fin n) (Fin m) K} (hA : A ≠ 0)
    (s : Finset ι) (hs : ∀ i ∈ s, A *ᵥ x i = 0) : s.card < m := by
  classical
  by_contra! hc
  obtain ⟨a⟩ := Function.Embedding.nonempty_iff_card_le.mpr
    (show Fintype.card (Fin m) ≤ Fintype.card s by simpa using hc)
  let b := fun i : Fin m => (a i : ι)
  have hb : Function.Injective b := Subtype.val_injective.comp a.injective
  let B : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => x (b j) i
  have hu : IsUnit B := linearIndependent_col_iff_isUnit.mp (hx le_rfl b hb)
  have hz : A * B = 0 := Matrix.ext fun i j => congrFun (hs _ (a j).property) i
  apply hA
  obtain ⟨U, hU⟩ := hu
  calc
    A = A * B * (↑U⁻¹ : Matrix (Fin m) (Fin m) K) := by rw [← hU, Matrix.mul_assoc]; simp
    _ = 0 := by rw [hz, Matrix.zero_mul]

/-- Linear independence of maximal selections transfers from a field
of definition to every field into which it embeds. -/
theorem fullSpark_of_symmetric_columns [Fintype ι] {L : Type*} [Field L] (φ : K →+* L)
    (hm : m ≤ Fintype.card ι) (A : Matrix (Fin m) ι K) (hA : Function.Surjective A.mulVec)
    (hs : ∀ π : Equiv.Perm ι, ∃ σ : K ≃+* K, ∀ i j, σ (A i j) = A i (π j))
    {v : ι → Fin m → L} (he : ∀ i j, φ (A i j) = v j i) : FullSpark v := by
  apply fullSpark_of_maximal hm
  intro b hb
  exact linearIndependent_of_map_det φ (det_ne_zero_of_symmetric_columns A hA hs b hb)
    (fun i j => he i (b j))

end Matrix
