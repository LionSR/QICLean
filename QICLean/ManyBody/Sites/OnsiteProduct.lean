/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.OnsiteCost
import QICLean.Analysis.Norm.Grothendieck.UnitaryAverage
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Products and mixtures of on-site expansions

On-site costs are submultiplicative even when the supports overlap.
One may enlarge the support without increasing the cost and test
uniform linear bounds just on unitaries. On one site the minimum cost
is precisely the operator norm.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.HasOnsiteCost

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]

local notation "Op" => Matrix (Config X) (Config X) ℂ

variable {P Q : Finset Ω} {M N : Matrix (Config X) (Config X) ℂ} {c d : ℝ}

theorem one : HasOnsiteCost P (1 : Op) 1 := by
  have h := atom (Z := P) (fun _ ↦ (1 : Op)) (fun _ ↦ one_mem _) (fun _ ↦ one_mem _)
  simpa using h

theorem real_smul (h : HasOnsiteCost P M c) {a : ℝ} (ha : 0 ≤ a) :
    HasOnsiteCost P (a • M) (a * c) := by
  simpa only [Complex.coe_smul, Complex.norm_real, Real.norm_of_nonneg ha] using h.smul (a : ℂ)

/-- A fixed upper bound on the cost gives a convex set of operators. -/
theorem mix (h : HasOnsiteCost P M c) (h' : HasOnsiteCost P N c)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    HasOnsiteCost P (a • M + b • N) c := by
  simpa only [← add_mul, hab, one_mul] using (h.real_smul ha).add (h'.real_smul hb)

private theorem product_mul (h : HasOnsiteCost Q N d)
    (u : Ω → Op) (hs : ∀ x, u x ∈ supportedOperators X {x})
    (hu : ∀ x, u x ∈ Matrix.unitaryGroup (Config X) ℂ)
    (l : List Ω) (hl : ∀ x ∈ l, x ∈ Q) :
    HasOnsiteCost Q ((l.map u).prod * N) d := by
  induction l with
  | nil => simpa using h
  | cons x l ih =>
    have h' := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    have hh := h'.insert_unitaries (hl x List.mem_cons_self) (hs x) (one_mem _) (hu x) (one_mem _)
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    rwa [Matrix.mul_one] at hh

/-- Left multiplication by a second expansion supported inside the first region. -/
theorem mul_of_subset (h : HasOnsiteCost P M c) (h' : HasOnsiteCost Q N d) (hp : P ⊆ Q) :
    HasOnsiteCost Q (M * N) (c * d) := by
  induction h with
  | zero => rw [Matrix.zero_mul, zero_mul]; exact zero
  | atom u hs hu =>
    rw [one_mul]
    exact product_mul h' u hs hu P.toList fun _ hx ↦ hp (mem_toList.mp hx)
  | add _ _ ih ih' => rw [Matrix.add_mul, add_mul]; exact ih.add ih'
  | smul a _ ih => rw [Matrix.smul_mul, mul_assoc]; exact ih.smul a
  | mono _ hle ih => exact ih.mono (mul_le_mul_of_nonneg_right hle h'.nonneg)

/-- Pad with identities on any additional sites. -/
theorem enlarge (h : HasOnsiteCost P M c) (hp : P ⊆ Q) : HasOnsiteCost Q M c := by
  simpa using h.mul_of_subset one hp

/-- Multiplication allows arbitrary overlap of the supports. -/
theorem mul (h : HasOnsiteCost P M c) (h' : HasOnsiteCost Q N d) :
    HasOnsiteCost (P ∪ Q) (M * N) (c * d) :=
  h.mul_of_subset (h'.enlarge subset_union_right) subset_union_left

/-- It suffices to bound the cost of each regional unitary by `c` to
control every supported operator by `c` times its norm. -/
theorem of_unitaries (hM : M ∈ supportedOperators X P)
    (hu : ∀ U ∈ supportedOperators X P, U ∈ Matrix.unitaryGroup (Config X) ℂ →
      HasOnsiteCost P U c) :
    HasOnsiteCost P M (c * ‖M‖) := by
  rcases isEmpty_or_nonempty (Config X) with h | ⟨⟨σ⟩⟩
  · rw [Subsingleton.elim M 0, norm_zero, mul_zero]
    exact zero
  have (v : Ω) : Nonempty (X v) := ⟨σ v⟩
  obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hM
  obtain ⟨U, V, he⟩ := Grothendieck.exists_unitary_average K
  have h₁ := hu _ (place_mem_supportedOperators _) (place_mem_unitaryGroup U.property)
  have h₂ := hu _ (place_mem_supportedOperators _) (place_mem_unitaryGroup V.property)
  have h := (h₁.add h₂).real_smul (show 0 ≤ ‖K‖ / 2 by positivity)
  rw [show ‖K‖ / 2 * (c + c) = c * ‖K‖ by ring] at h
  rw [norm_place]
  rw [← Complex.coe_smul] at he
  conv => arg 2; rhs; rw [he]
  rw [place_smul, place_add, Complex.coe_smul]
  exact h

/-- On a single site the operator norm is attainable as cost. -/
theorem of_singleton {x : Ω} (hs : M ∈ supportedOperators X {x}) :
    HasOnsiteCost {x} M ‖M‖ := by
  refine (of_unitaries (c := 1) hs ?_).mono (one_mul _).le
  intro U hU hu
  have h := (one (P := {x}) (X := X)).insert_unitaries (mem_singleton_self x)
    hU (one_mem _) hu (one_mem _)
  simpa using h

private theorem factor_atom (u : Ω → Op) (hs : ∀ x, u x ∈ supportedOperators X {x})
    (hu : ∀ x, u x ∈ Matrix.unitaryGroup (Config X) ℂ)
    (l : List Ω) (hl : ∀ x ∈ l, x ∈ P ∪ Q) :
    ∃ U ∈ supportedOperators X P, U ∈ Matrix.unitaryGroup (Config X) ℂ ∧
      ∃ V ∈ supportedOperators X Q, V ∈ Matrix.unitaryGroup (Config X) ℂ ∧
        (l.map u).prod = U * V := by
  induction l with
  | nil => exact ⟨1, one_mem _, one_mem _, 1, one_mem _, one_mem _, by simp⟩
  | cons x l ih =>
    obtain ⟨U, hU, hu', V, hV, hv, he⟩ := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.prod_cons, he, ← Matrix.mul_assoc]
    by_cases hx : x ∈ P
    · exact ⟨_, mul_mem (supportedOperators_mono (singleton_subset_iff.mpr hx) (hs x)) hU,
        mul_mem (hu x) hu', V, hV, hv, rfl⟩
    have hx' := (mem_union.mp (hl x List.mem_cons_self)).resolve_left hx
    rw [(commute_of_mem_supportedOperators_of_disjoint (hs x) hU
      (disjoint_singleton_left.mpr hx)).eq, Matrix.mul_assoc]
    exact ⟨U, hU, hu', _, mul_mem (supportedOperators_mono
      (singleton_subset_iff.mpr hx') (hs x)) hV, mul_mem (hu x) hv, rfl⟩

/-- Any functional bounded by one on products of two regional
unitaries gives a lower bound on every on-site cost for the union.
The union need not cover the system. -/
theorem norm_map_le_of_product (h : HasOnsiteCost (P ∪ Q) M c)
    (F : Op →ₗ[ℂ] ℂ)
    (hf : ∀ U ∈ supportedOperators X P, U ∈ Matrix.unitaryGroup (Config X) ℂ →
      ∀ V ∈ supportedOperators X Q, V ∈ Matrix.unitaryGroup (Config X) ℂ → ‖F (U * V)‖ ≤ 1) :
    ‖F M‖ ≤ c := by
  induction h with
  | zero => simp
  | atom u hs hu =>
    obtain ⟨U, hU, hu', V, hV, hv, he⟩ :=
      factor_atom (P := P) (Q := Q) u hs hu (P ∪ Q).toList fun _ hx ↦ mem_toList.mp hx
    rw [he]
    exact hf U hU hu' V hV hv
  | add _ _ ih ih' => rw [map_add]; exact (norm_add_le _ _).trans (add_le_add ih ih')
  | smul a _ ih => rw [map_smul, norm_smul]; exact mul_le_mul_of_nonneg_left ih (norm_nonneg a)
  | mono _ hle ih => exact ih.trans hle

end ManyBody.HasOnsiteCost
