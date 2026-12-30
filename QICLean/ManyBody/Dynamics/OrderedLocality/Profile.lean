/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.OrderedLocality.Supremum
public import QICLean.ManyBody.Sites.OnsiteCost

/-!
# Schedules with a common interaction profile

A profile `W` gives a cost bound on each support, uniformly over
all time slices. This allows a site-dependent iteration of Duhamel's
identity. The auxiliary schedules introduced by moving an on-site
unitary through the evolution obey exactly the same profile.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [SupportRange Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    {W : Finset Ω → ℝ} {r : ℕ} {J β : ℝ} {A B C : Finset Ω}

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- A coefficient budget on each support of a local Hamiltonian. -/
def LocalTermFamily.HasProfile (K : LocalTermFamily X r J) (W : Finset Ω → ℝ) : Prop :=
  ∀ Z, HasOnsiteCost Z (K.term Z) (W Z)

theorem LocalTermFamily.HasProfile.neg {K : LocalTermFamily X r J} (h : K.HasProfile W) :
    K.neg.HasProfile W := fun Z ↦ (h Z).neg

theorem LocalTermFamily.HasProfile.conj {K : LocalTermFamily X r J} (h : K.HasProfile W)
    (U : Op) (hu : U ∈ Matrix.unitaryGroup (Config X) ℂ)
    (hs : ∀ Z M, M ∈ supportedOperators X Z → Uᴴ * M * U ∈ supportedOperators X Z) :
    (K.conj U hu hs).HasProfile W := fun Z ↦ (h Z).conj U hu hs

/-- A schedule obeys the given support-wise cost bound on every slice. -/
def FollowsProfile (W : Finset Ω → ℝ) (P : List (LocalStep X r J)) : Prop :=
  ∀ s ∈ P, s.ham.HasProfile W

namespace FollowsProfile

variable {P : List (LocalStep X r J)}

@[simp] theorem nil : FollowsProfile W ([] : List (LocalStep X r J)) := by
  simp [FollowsProfile]

@[simp] theorem cons {s : LocalStep X r J} :
    FollowsProfile W (s :: P) ↔ s.ham.HasProfile W ∧ FollowsProfile W P := by
  simp [FollowsProfile]

theorem active (h : FollowsProfile W P) (hw : ∀ Z, 0 ≤ W Z) (hJ : 0 ≤ J) (s : ℝ) :
    (activeHam hJ P s).HasProfile W := by
  induction P generalizing s with
  | nil => exact fun Z ↦ HasOnsiteCost.zero.mono (hw Z)
  | cons p P ih =>
    rw [cons] at h
    rw [activeHam]
    split
    · exact h.1
    · exact ih h.2 _

theorem truncate (h : FollowsProfile W P) (s : ℝ) :
    FollowsProfile W (truncateSteps P s) := by
  induction P generalizing s with
  | nil => exact nil
  | cons p P ih =>
    rw [cons] at h
    rw [truncateSteps]
    split_ifs
    · exact nil
    · exact cons.mpr ⟨h.1, nil⟩
    · exact cons.mpr ⟨h.1, ih h.2 _⟩

theorem conjAfter (h : FollowsProfile W P)
    (U : Op) (hu : U ∈ Matrix.unitaryGroup (Config X) ℂ)
    (hs : ∀ Z M, M ∈ supportedOperators X Z → Uᴴ * M * U ∈ supportedOperators X Z)
    (s : ℝ) : FollowsProfile W (conjAfterSteps U hu hs P s) := by
  induction P generalizing s with
  | nil => exact nil
  | cons p P ih =>
    rw [cons] at h
    have hm : FollowsProfile W (P.map fun q ↦
        (⟨q.duration, q.duration_nonneg, q.ham.conj U hu hs⟩ : LocalStep X r J)) := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (h.2 b hb).conj U hu hs
    rw [conjAfterSteps]
    split_ifs
    · exact cons.mpr ⟨h.1.conj U hu hs, hm⟩
    · exact cons.mpr ⟨h.1, cons.mpr ⟨h.1.conj U hu hs, hm⟩⟩
    · exact cons.mpr ⟨h.1, ih h.2 _⟩

end FollowsProfile

/-- The supremum of the ordered norm over schedules with the same
support-wise cost profile. -/
noncomputable def profileSup (W : Finset Ω → ℝ)
    (X : Ω → Type*) [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    (A B C : Finset Ω) (r : ℕ) (J β t : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ P : List (LocalStep X r J), FollowsProfile W P ∧
    y = orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P t)}

theorem FollowsProfile.le_sup {P : List (LocalStep X r J)} (h : FollowsProfile W P)
    (hcover : A ∪ B ∪ C = Finset.univ) (β t : ℝ) :
    orderedNorm A B C (pieceEvolution (fun _ ↦ True) β P t) ≤
      profileSup W X A B C r J β t := by
  unfold profileSup
  refine le_csSup ?_ ⟨P, h, rfl⟩
  refine (orderedLocalitySup_bddAbove (X := X) hcover r J β t).mono ?_
  rintro y ⟨Q, -, rfl⟩
  exact ⟨Q, rfl⟩

theorem profileSup_nonneg (W : Finset Ω → ℝ) (hcover : A ∪ B ∪ C = Finset.univ)
    (r : ℕ) (J β t : ℝ) : 0 ≤ profileSup W X A B C r J β t :=
  (orderedProductNorm_nonneg _ _ _).trans (FollowsProfile.nil.le_sup hcover β t)

theorem one_le_profileSup [∀ x, Nonempty (X x)] (W : Finset Ω → ℝ)
    (hcover : A ∪ B ∪ C = Finset.univ) (r : ℕ) (J β t : ℝ) :
    1 ≤ profileSup W X A B C r J β t := by
  have h := FollowsProfile.nil.le_sup (X := X) (W := W) (r := r) (J := J) hcover β t
  simpa [pieceEvolution, orderedNorm] using h

theorem monotoneOn_profileSup (W : Finset Ω → ℝ) (hcover : A ∪ B ∪ C = Finset.univ)
    (r : ℕ) (J β : ℝ) : MonotoneOn (profileSup W X A B C r J β) (Set.Ici 0) := by
  intro u hu v _ huv
  refine csSup_le ⟨orderedNorm A B C 1, [], FollowsProfile.nil, rfl⟩ ?_
  rintro y ⟨P, hP, rfl⟩
  rw [← pieceEvolution_truncateSteps (fun _ ↦ True) β P hu huv]
  exact (hP.truncate u).le_sup hcover β v

end ManyBody
