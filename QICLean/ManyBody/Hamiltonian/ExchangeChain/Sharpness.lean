/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ExchangeChain.WindowMode
import QICLean.Spectral.Gap.PositiveSquareGap
import Mathlib.Tactic.Linarith

/-!
# Sharpness of the spin-wave threshold

For any fixed window of `k` bonds, every long enough exchange ring has that exact
open gap on each window. The periodic gap above the common kernel nevertheless
tends to zero. Hence even within frustration-free translation-invariant qubit
chains no smaller local threshold can guarantee a uniform global gap.
This is the obstruction following Theorem 3 of arXiv:1512.00088, with
an explicit proof for every nontrivial finite spin alphabet.
-/

@[expose] public section

open scoped InnerProductSpace
open ProjectionGeometry Real Finset LinearMap

namespace ManyBody.ExchangeChain

variable {N k : ℕ} [NeZero N] {X : Type*} [Fintype X]

/-- A common zero-energy vector for all bonds. -/
theorem common_ground (X : Type*) [Fintype X] [Nonempty X] :
    ∃ v : Space N X, v ≠ 0 ∧ ∀ i, bond X i v = 0 := by
  let v : Space N X := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  refine ⟨v, ?_, fun i ↦ ?_⟩
  · intro he
    obtain ⟨a⟩ := ‹Nonempty X›
    exact one_ne_zero (α := ℂ) (congrArg (fun x : Space N X ↦ x (fun _ ↦ a)) he)
  rw [bond, antiProjection_apply, show exchange i v = v from rfl, sub_self, smul_zero]

/-- The exact local square inequality, for an arbitrary starting point. -/
theorem window_gap_iff (X : Type*) [Fintype X] [Nontrivial X] (hk : 2 ≤ k) (hN : k + 1 ≤ N)
    (s : ZMod N) (γ : ℝ) :
    (∀ v : Space N X, γ * (⟪cyclicWindowSum (bond X) k s v, v⟫_ℂ).re ≤
      (⟪cyclicWindowSum (bond X) k s v, cyclicWindowSum (bond X) k s v⟫_ℂ).re) ↔
    γ ≤ 1 - cos (π / (k + 1)) := by
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    obtain ⟨v, hv, he⟩ := window_eigenvector hab hk hN s
    have hθ : π / (k + 1) ≤ π := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pi_pos, Nat.cast_nonneg (α := ℝ) k]
    have hpos : 0 < 1 - cos (π / (k + 1)) := by
      exact sub_pos.mpr ((cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ (by positivity)).trans_eq
        cos_zero)
    exact le_of_square_of_apply_eq_smul hpos hv he (h v)
  intro h v
  have hp : 0 ≤ cyclicWindowSum (bond X) k s :=
    sum_nonneg fun _ _ ↦ nonneg_iff_isPositive.mpr (bond_projection X _).isPositive
  exact (mul_le_mul_of_nonneg_right h ((nonneg_iff_isPositive.mp hp).re_inner_nonneg_left v)).trans
    (window_gap X hk hN s v)

/-- **Optimality at each fixed length.** For any proposed positive global lower
bound `δ`, there are arbitrarily large exchange rings whose every window has gap
exactly `1 - cos (π/(k+1))` and for which `H² ≥ δ H` fails. The local Hilbert space
is fixed throughout, and can be taken to be a qubit by setting `X = Fin 2`. -/
theorem threshold_sharp (X : Type*) [Fintype X] [Nontrivial X] (hk : 2 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ N : ℕ, ∃ _ : NeZero N, M ≤ N ∧ 2 * k ≤ N ∧
      (∃ v : Space N X, v ≠ 0 ∧ ∀ i, bond X i v = 0) ∧
      (∀ (s : ZMod N) (γ : ℝ),
        (∀ v : Space N X, γ * (⟪cyclicWindowSum (bond X) k s v, v⟫_ℂ).re ≤
          (⟪cyclicWindowSum (bond X) k s v, cyclicWindowSum (bond X) k s v⟫_ℂ).re) ↔
        γ ≤ 1 - cos (π / (k + 1))) ∧
      (∃ v : Space N X, (⟪(∑ i, bond X i) v, (∑ i, bond X i) v⟫_ℂ).re <
        δ * (⟪(∑ i, bond X i) v, v⟫_ℂ).re) := by
  obtain ⟨N, hM, hN, hp, hl⟩ := ZMod.exists_large_cycleFourierGap_pos_lt hδ (max M (2 * k))
  let : NeZero N := ⟨by omega⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  obtain ⟨v, hv, he⟩ := cycle_eigenvector hN hab
  refine ⟨N, inferInstance, by omega, by omega, common_ground X, window_gap_iff X hk (by omega),
    v, lt_of_not_ge (fun h ↦ ?_)⟩
  exact hl.not_ge (le_of_square_of_apply_eq_smul hp hv he h)

end ManyBody.ExchangeChain
