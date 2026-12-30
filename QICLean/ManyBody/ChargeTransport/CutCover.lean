/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Propagation.Geometry

/-!
# A cut with two separated boundary regions

Only pairs straddling the cut at distance below the chosen scale
need to lie in one of the two regions. The diameter of an interaction
support can be arbitrary.
-/

@[expose] public section

namespace ManyBody

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {Γ D E S : Finset V}
  {R : ℕ} {x y : V} {W : ℕ → ℝ}

/-- Every short pair crossing `Γ` fits in one of two disjoint regions. -/
structure IsCutCover (G : SimpleGraph V) (Γ D E : Finset V) (R : ℕ) : Prop where
  disjoint : Disjoint D E
  cover : ∀ x y, (x ∈ Γ ↔ y ∉ Γ) → G.edist x y < (R : ℕ∞) →
    (x ∈ D ∧ y ∈ D) ∨ (x ∈ E ∧ y ∈ E)

namespace IsCutCover

omit [DecidableEq V] in
theorem symm (h : IsCutCover G Γ D E R) : IsCutCover G Γ E D R :=
  ⟨h.disjoint.symm, fun x y hxy hd ↦ (h.cover x y hxy hd).symm⟩

omit [DecidableEq V] in
theorem near (h : IsCutCover G Γ D E R) (hx : x ∈ D)
    (hxy : x ∈ Γ ↔ y ∉ Γ) (hd : G.edist x y < (R : ℕ∞)) : y ∈ D :=
  ((h.cover x y hxy hd).resolve_right fun he ↦
    Finset.disjoint_left.mp h.disjoint hx he.1).2

/-- If the support of a term fits in neither region, then all sites
on at least one side see a distant site on the other side. -/
theorem far (h : IsCutCover G Γ D E R) (hd : ¬ S ⊆ D) (he : ¬ S ⊆ E) :
    (∀ x ∈ Γ ∩ S, ∃ y ∈ S, y ∉ Γ ∧ (R : ℕ∞) ≤ G.edist x y) ∨
    (∀ y ∈ S \ Γ, ∃ x ∈ S, x ∈ Γ ∧ (R : ℕ∞) ≤ G.edist y x) := by
  by_contra! hn
  obtain ⟨⟨x, hx, hxy⟩, y, hy, hyx⟩ := hn
  obtain ⟨hxΓ, hxS⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyS, hyΓ⟩ := Finset.mem_sdiff.mp hy
  have hsub {A B : Finset V} (h' : IsCutCover G Γ A B R) (ha : x ∈ A ∧ y ∈ A) : S ⊆ A := by
    intro z hz
    by_cases hΓ : z ∈ Γ
    · exact h'.near ha.2 (by simp [hyΓ, hΓ]) (hyx z hz hΓ)
    exact h'.near ha.1 (by simp [hxΓ, hΓ]) (hxy z hz hΓ)
  rcases h.cover x y (by simp [hxΓ, hyΓ]) (hxy y hyS hyΓ) with ha | ha
  exacts [hd (hsub h ha), he (hsub h.symm ha)]

/-- The distance to the opposite side and the distance to the
exterior of the region pay for the entire separation scale together. -/
theorem escape [Fintype V] (h : IsCutCover G Γ D E R) (hx : x ∈ D)
    (hxy : x ∈ Γ ↔ y ∉ Γ) (z : V) (hz : z ∈ Dᶜ) :
    (R : ℕ∞) ≤ G.edist x y + G.edist x z := by
  by_contra! hd
  apply Finset.mem_compl.mp hz
  by_cases hxz : x ∈ Γ ↔ z ∉ Γ
  · exact h.near hx hxz (le_add_self.trans_lt hd)
  have hy := h.near hx hxy (le_self_add.trans_lt hd)
  refine h.near hy (by tauto) ((G.edist_triangle (v := x)).trans_lt ?_)
  rwa [G.edist_comm]

theorem weight [Fintype V] (h : IsCutCover G Γ D E R) (hW : IsRadialWeight W)
    (hx : x ∈ D) (hxy : x ∈ Γ ↔ y ∉ Γ) :
    escapeWeight G D W R x * W R ≤ W (capDistance R (G.edist x y)) :=
  hW.escape_mul_le (h.escape hx hxy)

end IsCutCover

end ManyBody
