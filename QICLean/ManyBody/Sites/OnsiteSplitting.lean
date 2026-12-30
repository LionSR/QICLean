/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.OnsiteProduct
public import QICLean.Analysis.Norm.Grothendieck.Kronecker
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.ManyBody.Sites.RegionProducts
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Reducing the dimension cost of local interactions

Splitting a support into two regions costs at most twice the smaller
Hilbert-space dimension, by the matrix Grothendieck inequality and
convex duality. Peel off one site at a time, leaving an arbitrary site
to the end. This saves the entire dimension of that site. In particular
for two sites of dimensions `d, D` we pay at most `2 min(d,D)`.
-/

@[expose] public section

open Matrix Matrix.Grothendieck Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {X : Ω → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Uniform overhead in expanding regional unitaries into products of
one-site unitaries. The definition applies even to empty site sets. -/
def IsOnsiteFactor (X : Ω → Type*) [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
    (P : Finset Ω) (c : ℝ) : Prop :=
  ∀ U ∈ supportedOperators X P, U ∈ Matrix.unitaryGroup (Config X) ℂ → HasOnsiteCost P U c

namespace IsOnsiteFactor

variable {P Q : Finset Ω} {c d : ℝ} {M : Matrix (Config X) (Config X) ℂ}

theorem nonneg (h : IsOnsiteFactor X P c) : 0 ≤ c :=
  (h _ (one_mem _) (one_mem _)).nonneg

theorem estimate (h : IsOnsiteFactor X P c) (hM : M ∈ supportedOperators X P) :
    HasOnsiteCost P M (c * ‖M‖) :=
  HasOnsiteCost.of_unitaries hM h

theorem mono (h : IsOnsiteFactor X P c) (hc : c ≤ d) : IsOnsiteFactor X P d :=
  fun U hU hu ↦ (h U hU hu).mono hc

theorem min_factor (h : IsOnsiteFactor X P c) (h' : IsOnsiteFactor X P d) :
    IsOnsiteFactor X P (min c d) := by
  rcases le_total c d with hle | hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

theorem singleton (x : Ω) : IsOnsiteFactor X {x} 1 :=
  fun _ hU hu ↦ (HasOnsiteCost.of_singleton hU).mono
    (IsIsometry.l2_opNorm_le_one (mem_unitaryGroup_iff'.mp hu))

/-- The trace-orthogonal expansion, useful for small site dimensions. -/
theorem dimension [∀ x, Nonempty (X x)] (P : Finset Ω) :
    IsOnsiteFactor X P (∏ x ∈ P, (Fintype.card (X x) : ℝ)) :=
  fun _ hU hu ↦ (HasOnsiteCost.of_supported hU).mono
    (mul_le_of_le_one_right (by positivity) (IsIsometry.l2_opNorm_le_one
      (mem_unitaryGroup_iff'.mp hu)))

/-- Combine bounds on disjoint subsystems. Costs are multiplied by
at most twice the smaller of the two subsystem dimensions. -/
theorem union (h : IsOnsiteFactor X P c) (h' : IsOnsiteFactor X Q d) (hd : Disjoint P Q) :
    IsOnsiteFactor X (P ∪ Q)
      (testCost (min (Fintype.card (RegionConfig X P)) (Fintype.card (RegionConfig X Q))) *
        (c * d)) := by
  intro M hM hu
  obtain ⟨W, hw, he⟩ := exists_scaled_of_convex_unitary_products hd hM
    (S := {A | HasOnsiteCost (P ∪ Q) A (c * d)})
    (fun _ h₁ _ h₂ _ _ ha hb hab ↦ HasOnsiteCost.mix h₁ h₂ ha hb hab)
    (fun U hU hu V hV hv ↦ (h U hU hu).mul (h' V hV hv))
  have hn := IsIsometry.l2_opNorm_le_one (mem_unitaryGroup_iff'.mp hu)
  have hc := mul_nonneg h.nonneg h'.nonneg
  conv => arg 2; rw [he]
  exact (HasOnsiteCost.real_smul hw (mul_nonneg (testCost_nonneg _) (norm_nonneg M))).mono
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (testCost_nonneg _) hn) hc)

/-- Peel off a single site at cost `min(d²,2d)` for its own dimension `d`. -/
theorem insert_site (h : IsOnsiteFactor X P c) {x : Ω} (hx : x ∉ P) :
    IsOnsiteFactor X (insert x P) (testCost (Fintype.card (X x)) * c) := by
  have hh := (singleton x).union h (disjoint_singleton_left.mpr hx)
  rw [singleton_union, card_regionConfig, prod_singleton, one_mul] at hh
  refine hh.mono (mul_le_mul_of_nonneg_right ?_ h.nonneg)
  exact le_min (testCost_le_sq (min_le_left _ _)) (testCost_le_two_mul (min_le_left _ _))

/-- No cost at the distinguished site. It may have arbitrarily large dimension. -/
theorem erase (P : Finset Ω) {x : Ω} (hx : x ∈ P) :
    IsOnsiteFactor X P (∏ y ∈ P.erase x, testCost (Fintype.card (X y))) := by
  suffices ∀ Q : Finset Ω, x ∉ Q →
      IsOnsiteFactor X (insert x Q) (∏ y ∈ Q, testCost (Fintype.card (X y))) by
    simpa only [insert_erase hx] using this (P.erase x) (notMem_erase _ _)
  intro Q
  induction Q using Finset.induction_on with
  | empty => intro; simpa using (singleton (X := X) x)
  | insert y Q hy ih =>
    intro hx'
    simp only [mem_insert, not_or] at hx'
    obtain ⟨hne, hxQ⟩ := hx'
    rw [prod_insert hy, insert_comm]
    exact (ih hxQ).insert_site (by simp [Ne.symm hne, hy])

end IsOnsiteFactor

/-- Expansion factor for `k`-body interactions on sites of dimension
at most `d`. For any nonempty system `d` is at least one. -/
noncomputable def arityCost (k d : ℕ) : ℝ :=
  min (((max 1 d : ℕ) : ℝ) ^ k) ((2 * (max 1 d : ℕ) : ℝ) ^ (k - 1))

theorem one_le_arityCost (k d : ℕ) : 1 ≤ arityCost k d := by
  have hd : (1 : ℝ) ≤ (max 1 d : ℕ) := by exact_mod_cast le_max_left 1 d
  exact le_min (one_le_pow₀ hd) (one_le_pow₀ (by linarith))

theorem arityCost_two (d : ℕ) (hd : 2 ≤ d) : arityCost 2 d = 2 * d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [arityCost, max_eq_right (show 1 ≤ d by omega), show 2 - 1 = 1 from rfl, pow_one,
    min_eq_right (by nlinarith)]

/-- Uniform on-site cost bound, taking the better of the trace-orthogonal
and successive two-region expansions. -/
theorem IsOnsiteFactor.arity [∀ x, Nonempty (X x)] {k d : ℕ} {P : Finset Ω}
    (hk : P.card ≤ k) (hd : ∀ x ∈ P, Fintype.card (X x) ≤ d) :
    IsOnsiteFactor X P (arityCost k d) := by
  have hd1 : (1 : ℝ) ≤ (max 1 d : ℕ) := by exact_mod_cast le_max_left 1 d
  have hcard (x) (hx : x ∈ P) : Fintype.card (X x) ≤ max 1 d := (hd x hx).trans (le_max_right _ _)
  rcases P.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · subst P
    exact (dimension ∅).mono (by simpa using one_le_arityCost k d)
  refine min_factor ((dimension P).mono ?_) ((erase P hx).mono ?_)
  · refine le_trans (b := ∏ _y ∈ P, ((max 1 d : ℕ) : ℝ))
      (prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun y hy ↦ Nat.cast_le.mpr (hcard _ hy)) ?_
    rw [prod_const]
    exact pow_le_pow_right₀ hd1 hk
  · refine le_trans (b := ∏ _y ∈ P.erase x, (2 * (max 1 d : ℕ) : ℝ))
      (prod_le_prod₀ (fun _ _ ↦ testCost_nonneg _) fun y hy ↦
        testCost_le_two_mul (hcard y (mem_of_mem_erase hy))) ?_
    rw [prod_const, card_erase_of_mem hx]
    exact pow_le_pow_right₀ (by linarith) (Nat.sub_le_sub_right hk 1)

end ManyBody
