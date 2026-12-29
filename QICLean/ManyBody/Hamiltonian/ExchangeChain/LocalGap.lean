/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Config
public import QICLean.Spectral.Gap.SpinWave.CyclicCriterion
public import QICLean.Analysis.Projection.BraidOverlap
public import Mathlib.Analysis.InnerProductSpace.PiL2
import QICLean.Spectral.Gap.SpinWave.PathOverlap
import Mathlib.GroupTheory.Perm.Support.Disjoint
import Mathlib.Tactic.Module

/-!
# The exchange ferromagnet on a ring

On a chain with basis `X` at each site the local Hamiltonian is half of one
minus the exchange of adjacent spins. For qubits it is the singlet projector.
On the full tensor product, every open interval of `k` bonds has gap at least
`1 - cos (π / (k+1))`. This follows directly from the braid relation, with
no reduction to a fixed particle sector. For the spin-half gap see
Koma–Nachtergaele (arXiv:cond-mat/9512120, Proposition 2, equation (3.1))
at the isotropic point.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open LinearMap Real Equiv ProjectionGeometry

namespace ManyBody.ExchangeChain

/-- Spin configurations on `N` sites index a basis of the full tensor product. -/
abbrev Space (N : ℕ) (X : Type*) := EuclideanSpace ℂ (Config (fun _ : ZMod N ↦ X))

variable {N : ℕ} {X : Type*}

/-- Permuting all spins by a permutation of the sites. -/
def permute (p : Perm (ZMod N)) : Space N X →ₗ[ℂ] Space N X where
  toFun v := WithLp.toLp 2 fun σ ↦ v (σ ∘ p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem permute_mul (p q : Perm (ZMod N)) (x : Space N X) :
    permute p (permute q x) = permute (p * q) x := rfl

/-- Exchange the spins at `i` and `i+1`. -/
def exchange (i : ZMod N) : Space N X →ₗ[ℂ] Space N X :=
  permute (swap i (i + 1))

theorem exchange_apply (i : ZMod N) (x : Space N X) (σ : ZMod N → X) :
    exchange i x σ = x (σ ∘ swap i (i + 1)) := rfl

theorem exchange_involutive (i : ZMod N) (x : Space N X) :
    exchange i (exchange i x) = x := by
  rw [exchange, permute_mul, swap_mul_self]
  rfl

theorem exchange_symmetric [NeZero N] (X : Type*) [Fintype X] (i : ZMod N) :
    (exchange (X := X) i).IsSymmetric := by
  intro x y
  let f (σ : ZMod N → X) := σ ∘ swap i (i + 1)
  have hf : Function.Involutive f := by
    intro σ
    funext j
    simp only [f, Function.comp_apply, swap_apply_self]
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp (hf.toPerm f)
    (fun σ ↦ ⟪x σ, exchange i y σ⟫_ℂ)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change ⟪x (f σ), y σ⟫_ℂ = ⟪x (f σ), y (f (f σ))⟫_ℂ
  rw [hf σ]

variable [NeZero N]

/-- The exchange ferromagnet bond, normalized to a projection. -/
def bond (X : Type*) [Fintype X] (i : ZMod N) : Space N X →ₗ[ℂ] Space N X :=
  antiProjection (exchange i)

theorem bond_projection (X : Type*) [Fintype X] (i : ZMod N) :
    (bond X i).IsSymmetricProjection :=
  isSymmetricProjection_antiProjection (exchange_symmetric X i) (exchange_involutive i)

omit [NeZero N] in
private theorem add_cast_ne (s : ZMod N) {i j : ℕ} (hi : i < N) (hj : j < N) (he : i ≠ j) :
    s + i ≠ s + j := by
  intro h
  have h' := congrArg ZMod.val (add_left_cancel h)
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h'
  exact he h'

omit [NeZero N] in
private theorem exchange_braid (hN : 3 ≤ N) (i : ZMod N) (x : Space N X) :
    exchange i (exchange (i + 1) (exchange i x)) =
      exchange (i + 1) (exchange i (exchange (i + 1) x)) := by
  have h1 : i ≠ i + 1 := by
    simpa using add_cast_ne i (by omega : 0 < N) (by omega : 1 < N) (by omega)
  have h2 : i ≠ i + 1 + 1 := by
    simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, ← add_assoc] using
      add_cast_ne i (by omega : 0 < N) (by omega : 1 + 1 < N) (by omega)
  have h3 : i + 1 ≠ i + 1 + 1 := by
    simpa using add_cast_ne (i + 1) (by omega : 0 < N) (by omega : 1 < N) (by omega)
  simp only [exchange, permute_mul, ← mul_assoc]
  rw [swap_mul_swap_mul_swap h1 h2, swap_comm i (i + 1), swap_comm (i + 1) (i + 1 + 1),
    swap_mul_swap_mul_swap h3.symm h2.symm, swap_comm]

theorem bond_commute (X : Type*) [Fintype X] (d : ℕ) (hd : 2 ≤ d) (hdN : d + 2 ≤ N)
    (i : ZMod N) (x : Space N X) :
    bond X i (bond X (i + (d : ZMod N)) x) = bond X (i + (d : ZMod N)) (bond X i x) := by
  let u (j : ℕ) := i + (j : ZMod N)
  have h : [u 0, u 1, u d, u (d + 1)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
      not_false_eq_true, and_true]
    unfold u
    repeat' first | constructor | apply add_cast_ne <;> omega
  simp only [u, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_add, ← add_assoc] at h
  have hc := (Perm.disjoint_swap_swap h).commute
  simp only [bond, antiProjection_apply, map_smul, map_sub, exchange, permute_mul, hc.eq]
  module

/-- **Local gap of the exchange chain.** The lower bound holds on the full spin space. -/
theorem window_gap (X : Type*) [Fintype X] {k : ℕ} (hk : 2 ≤ k) (hN : k + 1 ≤ N)
    (s : ZMod N) (x : Space N X) :
    (1 - cos (π / (k + 1))) * (⟪cyclicWindowSum (bond X) k s x, x⟫_ℂ).re ≤
      (⟪cyclicWindowSum (bond X) k s x, cyclicWindowSum (bond X) k s x⟫_ℂ).re := by
  rw [cyclicWindowSum_eq_sum_range]
  have h := quadraticForm_sum_projections_of_path_overlap
    (fun i : ℕ ↦ bond X (s + (i : ZMod N))) hk
    (fun _ _ ↦ bond_projection X _) (c := 1) (hfar := ?_) zero_le_one (hnear := ?_) x
  · rw [one_mul] at h
    exact h
  · intro i j hij hj y
    have hc := bond_commute X (j - i) (by omega) (by omega) (s + (i : ZMod N)) y
    rwa [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega : i ≤ j)] at hc
  · intro i _ y
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, neg_one_mul]
    exact antiProjection_overlap (exchange_symmetric X _) (exchange_symmetric X _)
      (exchange_involutive _) (exchange_involutive _) (exchange_braid (by omega) _) y

end ManyBody.ExchangeChain
