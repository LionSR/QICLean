/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Wire.Exchange
public import QICLean.ManyBody.ChargeTransport.Wire.Supports

/-!
# Averaging the spectator rotations

All complementary pairs give the same mean Hamiltonian. Its
exponential equals the intended swap on the full Hilbert space.
-/

@[expose] public section

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder Real

namespace ManyBody.Wire

variable {d L n m w : ℕ} [NeZero L]

/-- Operators on the spin torus. -/
abbrev Operator (d L : ℕ) := Matrix (Site d L → Bool) (Site d L → Bool) ℂ

/-- Unscaled positive generator for one support. -/
noncomputable def basic (d L : ℕ) [NeZero L] (i : Label n m) : Operator d L :=
  tagged (axis d L n (src i.1)) (axis d L n (dst i.1)) (tags d L i.1 i.2)

/-- Mean generator of one pulse. -/
noncomputable def avg (d L m : ℕ) [NeZero L] (e : Edge n) : Operator d L :=
  ((2 : ℝ) ^ m)⁻¹ • ∑ u : Finset (Fin m), basic d L (e, u)

private theorem avg_of_pairs {A : Type*} [AddCommGroup A] [Module ℝ A]
    (f : Finset (Fin m) → A) (h : ∀ u, f u + f uᶜ = f univ + f ∅) :
    ((2 : ℝ) ^ m)⁻¹ • ∑ u, f u = (2 : ℝ)⁻¹ • (f univ + f ∅) := by
  let c : Equiv.Perm (Finset (Fin m)) := ⟨compl, compl, compl_compl, compl_compl⟩
  have hc : ∑ u, f uᶜ = ∑ u, f u := Equiv.sum_comp c f
  have he : (2 : ℝ) • ∑ u, f u = (2 : ℝ) ^ m • (f univ + f ∅) := by
    rw [two_smul]
    conv_lhs => rhs; rw [← hc]
    rw [← sum_add_distrib]
    simp only [h, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  rw [← smul_right_injective _ (two_ne_zero' ℝ) |>.eq_iff, smul_comm (2 : ℝ), he,
    inv_smul_smul₀ (by positivity : (2 : ℝ) ^ m ≠ 0), smul_inv_smul₀ (two_ne_zero' ℝ)]

theorem basic_pair (d : ℕ) (hL : 8 * (2 * n + 1) ≤ L) (hm : m ≤ 2 * n)
    (e : Edge n) (u : Finset (Fin m)) :
    basic d L (e, u) + basic d L (e, uᶜ) =
      basic d L (e, (univ : Finset (Fin m))) + basic d L (e, (∅ : Finset (Fin m))) := by
  simp only [basic, tagged, add_add_add_comm (π • singlet _ _) _ (π • singlet _ _),
    ← smul_add, regionCharge]
  rw [← sum_union_inter, tags_union_compl, tags_inter_compl hL hm]

/-- The pulse ends at the bare exchange, even on excited spectator states. -/
theorem exp_avg (d : ℕ) (hL : 8 * (2 * n + 1) ≤ L) (hm : m ≤ 2 * n) (e : Edge n) :
    exp (Complex.I • avg d L m e) = sitePermOp (α := Bool) (gate (axis d L n) e) := by
  rw [avg, avg_of_pairs _ (basic_pair d hL hm e)]
  exact exp_pair (disjoint_union_right.mpr
    ⟨disjoint_pair_tags d hL hm e univ, disjoint_pair_tags d hL hm e ∅⟩)

theorem norm_basic_le (d L : ℕ) [NeZero L] (i : Label n m) :
    ‖basic d L i‖ ≤ π * (4 * (m + 2 : ℝ) + 1) := by
  refine (norm_tagged_le _ _ _).trans ?_
  have h : ((tags d L i.1 i.2).card : ℝ) ≤ m + 2 := by exact_mod_cast card_tags_le i.1 i.2
  gcongr

end ManyBody.Wire
