/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ExchangePowers
public import QICLean.ManyBody.Sites.Lattice.BoundarySmoothing

/-!
# Active supports in a number sector

A nonzero transition in a positive field derivative moves at least
one particle. Both its endpoints have an occupied and a vacant site
on the support of the term.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}

/-- The occupied sites of a basis vector. -/
def occupied (σ : V → Bool) : Finset V := univ.filter fun x ↦ σ x

omit [DecidableEq V] in
theorem occupied_injective : Function.Injective (occupied (V := V)) := by
  intro σ τ h
  funext x
  have he : x ∈ occupied σ ↔ x ∈ occupied τ := by rw [h]
  simpa [occupied] using he

omit [DecidableEq V] in
theorem field_diagonal (f : V → ℝ) :
    field f = diagonal (fun σ ↦ ((∑ x ∈ occupied σ, f x : ℝ) : ℂ)) := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    simp [occupied, sum_filter, field, occupation, Matrix.sum_apply, Complex.real_smul, apply_ite]
  · simp [field, occupation, Matrix.sum_apply, diagonal_apply_ne _ h]

theorem field_commutator_pow_apply (f : V → ℝ) (A : Op) (k : ℕ) (σ τ : V → Bool) :
    (commutatorCLM (field f) ^ k) A σ τ =
      (((∑ x ∈ occupied σ, f x : ℝ) : ℂ) - (∑ x ∈ occupied τ, f x : ℝ)) ^ k * A σ τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [commutatorCLM_pow_succ_apply, Matrix.sub_apply]
    rw [field_diagonal] at ih ⊢
    rw [diagonal_mul, mul_diagonal, ih, pow_succ']
    ring

theorem occupied_card_eq_of_commute
    (hc : Commute A (regionCharge occupation Finset.univ)) {σ τ : V → Bool}
    (hne : A σ τ ≠ 0) : (occupied σ).card = (occupied τ).card := by
  have he : regionCharge (occupation (V := V)) Finset.univ =
      diagonal (fun σ ↦ ((occupied σ).card : ℂ)) := by
    classical
    rw [← field_indicator, field_diagonal]
    simp
  have h := congrArg (fun B : Op ↦ B σ τ) hc.eq
  simp only [he, diagonal_mul, mul_diagonal] at h
  rw [mul_comm] at h
  exact_mod_cast (mul_right_cancel₀ hne h.symm)

variable {σ τ : V → Bool}

omit [DecidableEq V] in
private theorem occupied_change (h : σ ≠ τ) (he : (occupied σ).card = (occupied τ).card) :
    ∃ x ∈ occupied σ, x ∉ occupied τ := by
  by_contra! hx
  exact h (occupied_injective (eq_of_subset_of_card_le hx he.ge))

/-- Positive field derivatives are confined to states where the
support is cut by the occupation pattern, on both matrix indices. -/
theorem cutMultiplicity_pos_of_response
    (hA : A ∈ supportedOperators Spins S)
    (hc : Commute A (regionCharge occupation Finset.univ))
    {k : ℕ} (hk : 0 < k) (h : (commutatorCLM (field f) ^ k) A σ τ ≠ 0) :
    0 < cutMultiplicity (occupied σ) S ∧ 0 < cutMultiplicity (occupied τ) S := by
  rw [field_commutator_pow_apply] at h
  have ha := right_ne_zero_of_mul h
  have hn : σ ≠ τ := by
    rintro rfl
    exact h (by rw [sub_self, zero_pow hk.ne', zero_mul])
  have he := occupied_card_eq_of_commute hc ha
  obtain ⟨x, hx, hx'⟩ := occupied_change hn he
  obtain ⟨y, hy, hy'⟩ := occupied_change hn.symm he.symm
  have hxS : x ∈ S := by
    by_contra ho
    exact ha (apply_eq_zero_of_mem_supportedOperators hA ho fun e ↦
      hx' (mem_filter.mpr ⟨mem_univ _, e ▸ (mem_filter.mp hx).2⟩))
  have hyS : y ∈ S := by
    by_contra ho
    exact ha (apply_eq_zero_of_mem_supportedOperators hA ho fun e ↦
      hy' (mem_filter.mpr ⟨mem_univ _, e.symm ▸ (mem_filter.mp hy).2⟩))
  exact ⟨(cutMultiplicity_pos _ _).mpr ⟨⟨x, hxS, hx⟩, ⟨y, hyS, hy'⟩⟩,
    (cutMultiplicity_pos _ _).mpr ⟨⟨y, hyS, hy⟩, ⟨x, hxS, hx'⟩⟩⟩

end ManyBody.Wire
