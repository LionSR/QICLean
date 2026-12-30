/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.CutCapacity
public import QICLean.ManyBody.Sites.Lattice.BoxCrossing
public import QICLean.ManyBody.Sites.Lattice.CirculantCrossing

/-!
# Bounding the capacity of a cut

Either side pays for all the crossing pairs. Smaller covers can be used
as well. For finite abelian Cayley graphs and open boxes use a bound
linear in the range and the number of boundary edges. An exact formula
for regular support families allows fractional capacities.
-/

@[expose] public section

open Finset Incidence SimpleGraph

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {Γ : Finset V} {b c : V → ℝ} {w : ι → ℝ} {C J : ℝ}
variable [Fintype V] {R : ℕ}

/-- A sufficient certificate obtained by covering all opposite pairs. -/
theorem cutCapacity_le_of_pairs (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (h : ∀ i, ∀ x ∈ T i, x ∈ Γ → ∀ y ∈ T i, y ∉ Γ → 1 ≤ c x + c y) :
    cutCapacity T Γ b ≤ ∑ x, b x * c x := by
  obtain ⟨w, _, hw, _, he, -⟩ := exists_cutCapacity T Γ hb
  rw [← he, cutMoment_first]
  refine hw.le ⟨hc, fun i ↦ ?_⟩
  rcases (Nat.zero_le (cutMultiplicity Γ (T i))).eq_or_lt with hi | hi
  · simp only [← hi, Nat.cast_zero]
    exact sum_nonneg fun x _ ↦ hc x
  obtain ⟨hl, hr⟩ := (cutMultiplicity_pos Γ _).mp hi
  simpa only [mul_one] using cutMultiplicity_mul_le Γ _ c hc 1 hl hr (h i)

omit [Fintype V] in
/-- A cover of sites touching either endpoint of every relevant crossing pair. -/
theorem cutCapacity_le_of_cover [Finite V] (hb : ∀ x, 0 ≤ b x) (D : Finset V)
    (h : ∀ i, ∀ x ∈ T i, x ∈ Γ → ∀ y ∈ T i, y ∉ Γ → x ∈ D ∨ y ∈ D) :
    cutCapacity T Γ b ≤ ∑ x ∈ D, b x := by
  let := Fintype.ofFinite V
  refine (cutCapacity_le_of_pairs (T := T) (Γ := Γ) hb
    (c := fun x ↦ if x ∈ D then 1 else 0) (fun _ ↦ by split <;> simp) ?_).trans_eq ?_
  · intro i x hx hx' y hy hy'
    rcases h i x hx hx' y hy hy' with hl | hr
    · simp only [ite_eq_left hl]
      split <;> simp
    · simp only [ite_eq_left hr]
      split <;> simp
  simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]

theorem cutCapacity_le_min (T : ι → Finset V) (Γ : Finset V) (hb : ∀ x, 0 ≤ b x) :
    cutCapacity T Γ b ≤ min (∑ x ∈ Γ, b x) (∑ x ∈ Γᶜ, b x) :=
  le_min (cutCapacity_le_of_cover hb _ fun _ _ _ hx _ _ _ ↦ .inl hx)
    (cutCapacity_le_of_cover hb _ fun _ _ _ _ _ _ hy ↦ .inr (mem_compl.mpr hy))

theorem cutCapacity_le_half (T : ι → Finset V) (Γ : Finset V) :
    cutCapacity T Γ 1 ≤ Fintype.card V / (2 : ℝ) := by
  refine (cutCapacity_le_of_pairs (T := T) (Γ := Γ) (b := 1) (fun _ ↦ zero_le_one)
    (c := fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (fun _ _ _ _ _ _ _ ↦ by norm_num)).trans_eq ?_
  simp [div_eq_mul_inv]

/-- Fractional optimum for constant cut fraction and constant site degree. -/
theorem cutCapacity_regular {r : ℕ} (hr : 0 < r) {p : ℝ} (hp : 0 ≤ p)
    (hT : ∀ x, (univ.filter fun i ↦ x ∈ T i).card = r)
    (hu : ∀ i, (cutMultiplicity Γ (T i) : ℝ) = (T i).card * p) :
    cutCapacity T Γ 1 = Fintype.card V * p := by
  let w (_ : ι) := (r : ℝ)⁻¹
  let c (_ : V) := p
  have hx (x : V) : (∑ i with x ∈ T i, w i) = 1 := by
    rw [sum_const, nsmul_eq_mul, hT, mul_inv_cancel₀ (by positivity)]
  have hi (i : ι) : (cutMultiplicity Γ (T i) : ℝ) = ∑ x ∈ T i, c x := by
    simp [hu, c]
  have hw : Packing T 1 w := ⟨fun _ ↦ by unfold w; positivity, fun x ↦ (hx x).le⟩
  have hc : Cover T (fun i ↦ cutMultiplicity Γ (T i)) c :=
    ⟨fun _ ↦ hp, fun i ↦ (hi i).le⟩
  have he := (hw.eq_iff hc).mpr ⟨fun x _ ↦ hx x, fun i _ ↦ hi i⟩
  rw [cutCapacity_eq_of_tight hw hc (fun x _ ↦ hx x) (fun i _ ↦ hi i),
    cutMoment_first, he]
  simp [c]

theorem integerBoxGraph.cutCapacity_le {d : ℕ} {a b : Fin d → ℤ}
    {T : ι → Finset (integerBox a b)}
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, l1Dist x.val y.val ≤ R)
    (Γ : Finset (integerBox a b)) :
    cutCapacity T Γ 1 ≤ R * ((edgeBoundary (integerBoxGraph a b) Γ).card : ℝ) := by
  obtain ⟨w, _, hw, _, he, -⟩ := exists_cutCapacity T Γ (b := 1) (fun _ ↦ zero_le_one)
  rw [← he, cutMoment_one]
  simpa only [mul_one] using integerBoxGraph.sum_weight_mul_cutMultiplicity_le_edgeBoundary
    _ _ _ 1 _ hw.1 zero_le_one hR hw.2

theorem cutCapacity_le_circulant {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V]
    {T : ι → Finset V} (U : Set V)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (circulantGraph U).edist x y ≤ R) (Γ : Finset V) :
    cutCapacity T Γ 1 ≤ R * ((edgeBoundary (circulantGraph U) Γ).card : ℝ) := by
  obtain ⟨w, _, hw, _, he, -⟩ := exists_cutCapacity T Γ (b := 1) (fun _ ↦ zero_le_one)
  rw [← he, cutMoment_one]
  simpa only [mul_one] using
    sum_weight_mul_cutMultiplicity_le_circulant _ U _ _ hw.1 zero_le_one hR hw.2

end ManyBody
