/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.OptimalExcess

/-!
# All achievable relative excesses on a fixed hypergraph

Keep the site set, support labels, budgets and derivative order
fixed. The zero denominator is excluded. If at least one support
contains a pair, the possible excesses fill a closed interval
starting at zero.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset Incidence
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}
variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {w : ι → ℝ} {b c : V → ℝ} {k : ℕ}
variable {B : ℝ} {I : Finset ι} {Φ : Interaction (fun _ : V ↦ Bool) T}

variable {g : V → ℝ} {s t r : ℝ}

/-- All optimized relative excesses on this support family. -/
def familyExcesses (T : ι → Finset V) (k : ℕ) : Set ℝ :=
  {s | ∃ f, HasResponseExcess T f k s}

/-- Worst excess on a single prescribed hypergraph. -/
noncomputable def familyWorst (T : ι → Finset V) (k : ℕ) : ℝ := sSup (familyExcesses T k)

theorem familyExcesses_eq_image (T : ι → Finset V) (hk : 0 < k) :
    familyExcesses T k =
      fieldExcess T k '' ((integralProfile_optimal T hk).root.nullSpace : Set (V → ℝ))ᶜ := by
  ext s
  simp only [familyExcesses, Set.mem_ofPred_eq, hasResponseExcess_iff hk, totalProfile_pos_iff T hk,
    Set.mem_image, Set.mem_compl_iff, SetLike.mem_coe]

/-- Interpolating two fields realizes every intermediate excess
without changing any support. -/
theorem HasResponseExcess.interpolate (hf : HasResponseExcess T f k s)
    (hg : HasResponseExcess T g k t) (hk : 0 < k) (hr : r ∈ Set.Icc s t) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, HasResponseExcess T ((1 - u) • f + u • g) k r := by
  obtain ⟨h₁, rfl⟩ := (hasResponseExcess_iff hk).mp hf
  obtain ⟨h₂, rfl⟩ := (hasResponseExcess_iff hk).mp hg
  obtain ⟨u, hu, hn, he⟩ := (isProjectiveValue_fieldExcess T hk).interpolate
    ((totalProfile_pos_iff T hk _).mp h₁) ((totalProfile_pos_iff T hk _).mp h₂) hr
  exact ⟨u, hu, (hasResponseExcess_iff hk).mpr ⟨(totalProfile_pos_iff T hk _).mpr hn, he⟩⟩

theorem zero_mem_familyExcesses (ht : ∃ i, 1 < (T i).card) (hk : 0 < k) :
    0 ∈ familyExcesses T k := by
  obtain ⟨i, hi⟩ := ht
  obtain ⟨x, y, hx, hy, hne⟩ := one_lt_card_iff.mp hi
  let u (z : V) : ℝ := if z = x then 1 else 0
  obtain ⟨hi, hf⟩ := profiles_spike hx hy hne hk
  have hu : totalProfile T 1 k u = 1 := le_antisymm
    ((totalProfile_le_fractional (b := 1) T (fun _ ↦ zero_le_one) u hk).trans_eq hf)
    (hi.ge.trans (integralProfile_le_total T u hk))
  refine ⟨u, (hasResponseExcess_iff hk).mpr ?_⟩
  rw [fieldExcess, hu, show fractionalProfile T 1 k u = 1 from hf]
  norm_num

theorem HasResponseExcess.exists_pair (h : HasResponseExcess T f k s) (hk : 0 < k) :
    ∃ i, 1 < (T i).card := by
  by_contra! ht
  have hu : totalProfile T 1 k f = 0 := by
    rw [totalProfile_zero_iff T hk, integralProfile_zero_iff T hk]
    intro i
    rw [medianCost_eq_zero_iff]
    rcases (T i).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact ⟨0, by simp [he]⟩
    exact ⟨f x, fun y hy ↦ congrArg f (card_le_one_iff.mp (ht i) hy hx)⟩
  exact ((hasResponseExcess_iff hk).mp h).1.ne' hu

theorem familyExcesses_nonempty_iff (T : ι → Finset V) (hk : 0 < k) :
    (familyExcesses T k).Nonempty ↔ ∃ i, 1 < (T i).card := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h.exists_pair hk
  exact fun ht ↦ ⟨0, zero_mem_familyExcesses ht hk⟩

theorem isGreatest_familyWorst (ht : ∃ i, 1 < (T i).card) (hk : 0 < k) :
    IsGreatest (familyExcesses T k) (familyWorst T k) := by
  have hn := (familyExcesses_nonempty_iff T hk).mpr ht
  unfold familyWorst
  rw [familyExcesses_eq_image T hk] at hn ⊢
  exact (isProjectiveValue_fieldExcess T hk).isCompact_image.isGreatest_sSup hn

/-- The entire range, including both endpoints. -/
theorem familyExcesses_eq_Icc (ht : ∃ i, 1 < (T i).card) (hk : 0 < k) :
    familyExcesses T k = Set.Icc 0 (familyWorst T k) := by
  have hl : IsLeast (familyExcesses T k) 0 := by
    refine ⟨zero_mem_familyExcesses ht hk, ?_⟩
    rintro _ ⟨_, h⟩
    exact h.nonneg hk
  unfold familyWorst
  rw [familyExcesses_eq_image T hk] at hl ⊢
  exact (isProjectiveValue_fieldExcess T hk).image_eq_Icc hl

theorem HasResponseExcess.downward (h : HasResponseExcess T f k s) (hk : 0 < k)
    (hr : r ∈ Set.Icc 0 s) : ∃ g, HasResponseExcess T g k r := by
  obtain ⟨u, hu⟩ := zero_mem_familyExcesses (h.exists_pair hk) hk
  obtain ⟨_, _, he⟩ := hu.interpolate h hk hr
  exact ⟨_, he⟩

end ManyBody.Wire
