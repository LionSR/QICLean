/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Calculus.JumpEvolution
public import QICLean.Probability.MTP2Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Log-supermodularity for heat equations with jumps

Suppose a jump commutes with taking a minimum or a maximum, and that
sorting a shifted pair amounts to sorting it first and shifting one of
the sorted points. These conditions suffice for the corresponding
two-point average to preserve log-supermodularity. The choice of which
point to shift may depend on the pair.

Together with a submodular killing rate this gives a continuous-time
criterion for the lattice inequality, as needed in Theorem 2 of
[the compact QED problem](https://github.com/LionSR/LGTLean/blob/main/docs/conjectures/compact_qed_gap.md).
-/

@[expose] public section

open Set JumpEvolution

namespace ProbabilityTheory

variable {α J : Type*} [DistribLattice α]

private theorem mixed_sum {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : a ≤ max c d) (hb : b ≤ max c d) (hp : a * b ≤ c * d) : a + b ≤ c + d := by
  have H (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : a ≤ v) (hb : b ≤ v)
      (hp : a * b ≤ u * v) : a + b ≤ u + v := by
    rcases hv.eq_or_lt with h | h
    · linarith
    apply le_of_mul_le_mul_right _ h
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb), hp]
  rcases le_total c d with h | h
  · rw [max_eq_right h] at ha hb
    exact H c d hc hd ha hb hp
  · rw [max_eq_left h] at ha hb
    rw [add_comm c d]
    exact H d c hd hc ha hb ((mul_comm c d) ▸ hp)

/-- Average a log-supermodular weight with its translate. The mixed
sorting condition allows one shift to go to either sorted point. -/
theorem IsMTP2.average {f : α → ℝ} (hf : IsMTP2 f) (σ : α ≃o α)
    (hσ : ∀ x y, (σ x ⊓ y = σ (x ⊓ y) ∧ σ x ⊔ y = x ⊔ y) ∨
      (σ x ⊓ y = x ⊓ y ∧ σ x ⊔ y = σ (x ⊔ y)))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsMTP2 (fun x ↦ a * f x + b * f (σ x)) := by
  have H (x y : α) : f (σ x) * f y ≤
      max (f (σ (x ⊓ y)) * f (x ⊔ y)) (f (x ⊓ y) * f (σ (x ⊔ y))) := by
    refine (hf.2 _ _).trans ?_
    rcases hσ x y with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
      exact le_max_left _ _
    · rw [hl, hr]
      exact le_max_right _ _
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hf.1 x)) (mul_nonneg hb (hf.1 _)), fun x y ↦ ?_⟩
  have h₀ := hf.2 x y
  have h₁ := hf.2 (σ x) (σ y)
  rw [← σ.map_inf, ← σ.map_sup] at h₁
  have h₂ : f (σ x) * f y + f (σ y) * f x ≤
      f (σ (x ⊓ y)) * f (x ⊔ y) + f (x ⊓ y) * f (σ (x ⊔ y)) := by
    refine mixed_sum (mul_nonneg (hf.1 _) (hf.1 _)) (mul_nonneg (hf.1 _) (hf.1 _))
      (H x y) (by simpa only [inf_comm y, sup_comm y] using H y x) ?_
    convert mul_le_mul h₀ h₁ (mul_nonneg (hf.1 _) (hf.1 _))
      (mul_nonneg (hf.1 _) (hf.1 _)) using 1 <;> ring
  linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg a),
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg b), mul_le_mul_of_nonneg_left h₂ (mul_nonneg ha hb)]

/-- A nonnegative time times the negative of a submodular potential
gives a log-supermodular Boltzmann factor. -/
theorem isMTP2_exp_neg {V : α → ℝ}
    (hV : ∀ x y, V (x ⊓ y) + V (x ⊔ y) ≤ V x + V y) {t : ℝ} (ht : 0 ≤ t) :
    IsMTP2 (fun x ↦ Real.exp (-V x * t)) := by
  refine ⟨fun x ↦ (Real.exp_pos _).le, fun x y ↦ ?_⟩
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← add_mul, ← add_mul, ← neg_add, ← neg_add]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (hV x y)) ht

/-- A squared difference with arbitrary offset is submodular. In
particular either endpoint can be pinned to a constant. -/
theorem submodular_sq_difference (a b c d s : ℝ) :
    (min a b - min c d + s) ^ 2 + (max a b - max c d + s) ^ 2 ≤
      (a - c + s) ^ 2 + (b - d + s) ^ 2 := by
  rcases le_total a b with h | h <;> rcases le_total c d with k | k
  · rw [min_eq_left h, max_eq_right h, min_eq_left k, max_eq_right k]
  · rw [min_eq_left h, max_eq_right h, min_eq_right k, max_eq_left k]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [min_eq_right h, max_eq_left h, min_eq_left k, max_eq_right k]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [min_eq_right h, max_eq_left h, min_eq_right k, max_eq_left k, add_comm]

private theorem compact_mtp2 :
    IsCompact {f : α → ℝ | IsMTP2 f ∧ ∀ x, f x ≤ 1} := by
  let S : Set (α → ℝ) := {f | ∀ x y, f x * f y ≤ f (x ⊓ y) * f (x ⊔ y)}
  have hs : IsClosed S := by
    unfold S
    simp only [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le
      ((continuous_apply x).mul (continuous_apply y))
      ((continuous_apply (x ⊓ y)).mul (continuous_apply (x ⊔ y)))
  have he : {f : α → ℝ | IsMTP2 f ∧ ∀ x, f x ≤ 1} = Icc (0 : α → ℝ) 1 ∩ S :=
    Set.ext fun _ ↦ ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right hs

/-- A bounded solution of the jump equation with submodular killing
preserves the lattice inequality and the unit interval. The bound `B`
can depend on the terminal time. -/
theorem IsMTP2.of_generator {s : Finset J} {σ : J → α ≃o α} {r : J → ℝ} {V : α → ℝ}
    (hr : ∀ j ∈ s, 0 ≤ r j) (hV : ∀ x, 0 ≤ V x)
    (hsub : ∀ x y, V (x ⊓ y) + V (x ⊔ y) ≤ V x + V y)
    (hσ : ∀ j ∈ s, ∀ x y, (σ j x ⊓ y = σ j (x ⊓ y) ∧ σ j x ⊔ y = x ⊔ y) ∨
      (σ j x ⊓ y = x ⊓ y ∧ σ j x ⊔ y = σ j (x ⊔ y)))
    {w : α → ℝ} (hw : ∀ x, 0 < w x) (hfin : ∀ b : ℝ, {x | w x < b}.Finite)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ j ∈ s, ∀ x, w (σ j x) ≤ C * w x)
    {u : ℝ → α → ℝ} (h₀ : IsMTP2 (u 0)) (h₁ : ∀ x, u 0 x ≤ 1)
    (hsol : ∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun h ↦ u h x)
      (generator s (fun j ↦ σ j) r V (u t) x) (Ici 0) t)
    {T B : ℝ} (hT : 0 ≤ T) (hb : ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ B) :
    IsMTP2 (u T) ∧ ∀ x, u T x ≤ 1 := by
  refine mem_of_generator (σ := fun j ↦ σ j) hr hV hw hfin hC₀ hC compact_mtp2
    ?_ ?_ ⟨h₀, h₁⟩ hsol hT (B := 1 + B) ?_
  · rintro j hj p hp f ⟨hf, hu⟩
    refine ⟨hf.average _ (hσ _ hj) (sub_nonneg.mpr hp.2) hp.1, fun x ↦ ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left (hu x) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (hu (σ j x)) hp.1)).trans (by simp)
  · rintro t ht f ⟨hf, hu⟩
    refine ⟨(isMTP2_exp_neg hsub ht).mul hf, fun x ↦ ?_⟩
    have H := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hV x)) ht)
    exact (mul_le_of_le_one_left (hf.1 x) H).trans (hu x)
  · rintro t ht f ⟨hf, hu⟩ x
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (hf.1 x)]; exact hu x)
      (hb t ht x))

end ProbabilityTheory
