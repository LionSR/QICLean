/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.Reflection

/-!
# Constant fields maximize a reflection positive function

Let `F` be a positive function of the fields on a finite set of sites that satisfies
`F(f)² ≤ F(fₗ) F(fᵣ)` for a family of reflections. If every pair of neighbours is exchanged by
one of the reflections, then `F` is bounded by its values at constant fields.

The source moves a maximizer to a constant field by successive reflections, after showing that a
maximizer exists because `F` vanishes at infinity. Here the field takes its values in the finite
set of values of the given field, so that a maximizer exists for free, and among the maximizers
one takes a field with the fewest pairs of neighbours with different values. The two reflections
of this field are maximizers too, and the pairs exchanged by the reflection drop out of the
count.

## Main results

* `ManyBody.exists_le_const_of_reflections`

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, Corollary `cor GD`.
-/

@[expose] public section

namespace ManyBody

variable {V α : Type*}

private theorem reflectLeft_comp {W β : Type*} (e : W ⊕ W ≃ V) (g : α → β) (f : V → α) :
    reflectLeft e (g ∘ f) = g ∘ reflectLeft e f := by
  funext v
  obtain ⟨w | w, rfl⟩ := e.surjective v <;> simp

private theorem reflectRight_comp {W β : Type*} (e : W ⊕ W ≃ V) (g : α → β) (f : V → α) :
    reflectRight e (g ∘ f) = g ∘ reflectRight e f := by
  funext v
  obtain ⟨w | w, rfl⟩ := e.surjective v <;> simp

open scoped Classical in
/-- The number of ordered pairs of neighbours at which the field takes different values. -/
private noncomputable def jumps [Fintype V] (A : V → V → Prop) (f : V → α) : ℕ :=
  ∑ x, ∑ y, if A x y ∧ f x ≠ f y then 1 else 0

open scoped Classical in
/-- The two reflected fields together have as many jumps as twice the field, without the jumps
across the reflection plane. -/
private theorem jumps_reflect [Fintype V] {W : Type*} [Fintype W] {A : V → V → Prop}
    (e : W ⊕ W ≃ V) (h1 : ∀ w w', A (e (.inl w)) (e (.inl w')) ↔ A (e (.inr w)) (e (.inr w')))
    (h2 : ∀ w w', A (e (.inl w)) (e (.inr w')) → w = w')
    (h3 : ∀ w w', A (e (.inr w)) (e (.inl w')) → w = w') (f : V → α) :
    jumps A (reflectLeft e f) + jumps A (reflectRight e f) +
      2 * ∑ w, ∑ w', (if A (e (.inl w)) (e (.inr w')) ∧ f (e (.inl w)) ≠ f (e (.inr w'))
        then 1 else 0) ≤ 2 * jumps A f := by
  have hz1 : ∀ (g : W → α) w w', (if A (e (.inl w)) (e (.inr w')) ∧ g w ≠ g w' then 1 else 0) =
      0 := fun g w w' ↦ ite_eq_right fun h ↦ h.2 (by rw [h2 w w' h.1])
  have hz2 : ∀ (g : W → α) w w', (if A (e (.inr w)) (e (.inl w')) ∧ g w ≠ g w' then 1 else 0) =
      0 := fun g w w' ↦ ite_eq_right fun h ↦ h.2 (by rw [h3 w w' h.1])
  simp only [jumps, ← e.sum_comp, Fintype.sum_sum_type, reflectLeft_inl, reflectLeft_inr,
    reflectRight_inl, reflectRight_inr, Finset.sum_add_distrib, h1,
    hz1 (fun w ↦ f (e (.inl w))), hz1 (fun w ↦ f (e (.inr w))), hz2 (fun w ↦ f (e (.inl w))),
    hz2 (fun w ↦ f (e (.inr w))), Finset.sum_const_zero]
  omega

/-- **Constant fields maximize.** Let `F` be a positive function of the fields `V → α` on a
finite set `V`, let `A` be a relation of neighbours, and let `eᵢ : Wᵢ ⊕ Wᵢ ≃ V` be reflections
that preserve `A`, such that a site and its neighbour across the reflection plane are exchanged,
and every pair of neighbours is exchanged by some reflection. If `F(f)² ≤ F(fₗ) F(fᵣ)` for all
the reflections, and a field that is equal at neighbours is constant, then every field `f` has
`F(f) ≤ F(c)` for some constant field `c` (arXiv:2204.12896, Corollary `cor GD`). -/
theorem exists_le_const_of_reflections [Finite V] {ι : Type*} {W : ι → Type*}
    {F : (V → α) → ℝ} (hpos : ∀ f, 0 < F f) {A : V → V → Prop} (e : ∀ i, W i ⊕ W i ≃ V)
    (h1 : ∀ i w w', A (e i (.inl w)) (e i (.inl w')) ↔ A (e i (.inr w)) (e i (.inr w')))
    (h2 : ∀ i w w', A (e i (.inl w)) (e i (.inr w')) → w = w')
    (h3 : ∀ i w w', A (e i (.inr w)) (e i (.inl w')) → w = w')
    (hedge : ∀ x y, A x y → ∃ i w, (x = e i (.inl w) ∧ y = e i (.inr w)))
    (hconst : ∀ f : V → α, (∀ x y, A x y → f x = f y) → ∀ x y, f x = f y)
    (hF : ∀ i f, F f ^ 2 ≤ F (reflectLeft (e i) f) * F (reflectRight (e i) f)) [Nonempty α]
    (f : V → α) : ∃ c : α, F f ≤ F fun _ ↦ c := by
  classical
  have := Fintype.ofFinite V
  -- fields with values in the range of `f`
  let G : (V → Set.range f) → ℝ := fun g ↦ F (Subtype.val ∘ g)
  have : Nonempty (V → Set.range f) := ⟨fun v ↦ ⟨f v, v, rfl⟩⟩
  obtain ⟨g₀, hg₀⟩ := Finite.exists_max G
  -- among the maximizers, one with the fewest jumps
  obtain ⟨g, hg, hmin⟩ := (measure (jumps A)).wf.has_min {g | G g = G g₀} ⟨g₀, rfl⟩
  have hjump : ∀ g', G g' = G g₀ → jumps A g ≤ jumps A g' := fun g' h ↦ not_lt.mp (hmin g' h)
  have hg0 : 0 < G g₀ := hpos _
  have hrefl : ∀ i, G (reflectLeft (e i) g) = G g₀ ∧ G (reflectRight (e i) g) = G g₀ := by
    intro i
    have h := hF i (Subtype.val ∘ g)
    rw [reflectLeft_comp, reflectRight_comp] at h
    change G g ^ 2 ≤ G _ * G _ at h
    rw [show G g = G g₀ from hg] at h
    have hl := hg₀ (reflectLeft (e i) g)
    have hr := hg₀ (reflectRight (e i) g)
    have hl0 : 0 < G (reflectLeft (e i) g) := hpos _
    have hr0 : 0 < G (reflectRight (e i) g) := hpos _
    constructor <;> nlinarith
  have hg' : ∀ x y, g x = g y := by
    refine fun x y ↦ Subtype.ext (hconst (Subtype.val ∘ g) (fun x y hxy ↦ ?_) x y)
    obtain ⟨i, w, rfl, rfl⟩ := hedge x y hxy
    by_contra hne
    have : Finite (W i) := .of_injective (fun w ↦ e i (.inl w))
      ((e i).injective.comp Sum.inl_injective)
    have := Fintype.ofFinite (W i)
    have hJ := jumps_reflect (e i) (h1 i) (h2 i) (h3 i) g
    have hl := hjump _ (hrefl i).1
    have hr := hjump _ (hrefl i).2
    have hpos' : 0 < ∑ w, ∑ w', (if A (e i (.inl w)) (e i (.inr w')) ∧
        g (e i (.inl w)) ≠ g (e i (.inr w')) then 1 else 0) := by
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨w, Finset.mem_univ _, ?_⟩
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨w, Finset.mem_univ _, ?_⟩
      rw [ite_eq_left ⟨hxy, fun h ↦ hne (congrArg Subtype.val h)⟩]
      exact Nat.one_pos
    omega
  have hfg : F f ≤ F (Subtype.val ∘ g) :=
    (hg₀ fun v ↦ ⟨f v, v, rfl⟩).trans (le_of_eq hg.symm)
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨Classical.arbitrary α, le_of_eq (congrArg F (Subsingleton.elim _ _))⟩
  | inr h =>
    obtain ⟨v₀⟩ := h
    exact ⟨g v₀, hfg.trans_eq (congrArg F (funext fun v ↦ congrArg Subtype.val (hg' v v₀)))⟩

end ManyBody
