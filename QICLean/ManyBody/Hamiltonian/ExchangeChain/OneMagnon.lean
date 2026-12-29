/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ExchangeChain.LocalGap
public import QICLean.Analysis.Real.CycleLaplacianFourier
import Mathlib.Tactic.Ring

/-!
# One flipped spin on the exchange chain

In the basis with one spin changed from `a` to `b`, the exchange Hamiltonian
is the graph Laplacian divided by two. The first Fourier mode therefore gives
a positive eigenvalue tending to zero on long rings.
-/

@[expose] public section

noncomputable section

open LinearMap Equiv Finset

namespace ManyBody.ExchangeChain

variable {N : ℕ} [NeZero N] {X : Type*} [DecidableEq X]

/-- Replace the spin at `i` by `b` on the constant background `a`. -/
def flipped (a b : X) (i : ZMod N) (j : ZMod N) : X := if j = i then b else a

/-- Embed a scalar wave on the ring in the one-spin-flip sector. -/
def oneMagnon (a b : X) : (ZMod N → ℂ) →ₗ[ℂ] Space N X where
  toFun f := ∑ i, f i • PiLp.single 2 (flipped a b i) (1 : ℂ)
  map_add' f g := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

variable {a b : X}

theorem oneMagnon_apply (hab : a ≠ b) (f : ZMod N → ℂ) (i : ZMod N) :
    oneMagnon a b f (flipped a b i) = f i := by
  have hi : Function.Injective (flipped (N := N) a b) := by
    intro j k h
    by_contra hne
    have h' := congrFun h j
    simp [flipped, hne, hab.symm] at h'
  simp only [oneMagnon, coe_mk, AddHom.coe_mk, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    PiLp.single_apply, hi.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact Fintype.sum_ite_eq i f

theorem oneMagnon_ne_zero (hab : a ≠ b) {f : ZMod N → ℂ} {i : ZMod N} (hi : f i ≠ 0) :
    oneMagnon a b f ≠ 0 := by
  intro h
  apply hi
  rw [← oneMagnon_apply hab f i, h]
  rfl

private theorem exchange_flipped (a b : X) (i j : ZMod N) :
    exchange i (PiLp.single 2 (flipped a b j) (1 : ℂ)) =
      PiLp.single 2 (flipped a b (swap i (i + 1) j)) (1 : ℂ) := by
  refine PiLp.ext fun σ ↦ ?_
  rw [exchange_apply, PiLp.single_apply, PiLp.single_apply]
  apply if_congr _ rfl rfl
  have h (k : ZMod N) :
      flipped a b k ∘ swap i (i + 1) = flipped a b (swap i (i + 1) k) := by
    funext q
    simp only [Function.comp_apply, flipped, swap_apply_eq_iff]
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · rw [← h, ← he]
    funext q
    exact congrArg (fun p ↦ σ p) (swap_apply_self i (i + 1) q).symm
  rw [he, h, swap_apply_self]

theorem exchange_oneMagnon (a b : X) (i : ZMod N) (f : ZMod N → ℂ) :
    exchange i (oneMagnon a b f) = oneMagnon a b (f ∘ swap i (i + 1)) := by
  simp only [oneMagnon, coe_mk, AddHom.coe_mk, map_sum, map_smul, exchange_flipped]
  refine Fintype.sum_equiv (swap i (i + 1)) _ _ fun j ↦ ?_
  simp only [Function.comp_apply, swap_apply_self]

/-- The scalar operator obtained by restricting to a set of active bonds. -/
def laplacian (s : Finset (ZMod N)) (f : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  (if j ∈ s then (f j - f (j + 1)) / 2 else 0) +
    (if j - 1 ∈ s then (f j - f (j - 1)) / 2 else 0)

omit [NeZero N] in
private theorem edge_coeff (f : ZMod N → ℂ) (i j : ZMod N) :
    (1 / 2 : ℂ) * (f j - f (swap i (i + 1) j)) =
      (if i = j then (f j - f (j + 1)) / 2 else 0) +
      (if i = j - 1 then (f j - f (j - 1)) / 2 else 0) := by
  rcases eq_or_ne i j with rfl | h
  · rw [swap_apply_left, ite_eq_left rfl]
    split
    · next hi => rw [← hi]; ring
    · ring
  rw [ite_eq_right h]
  by_cases hi : i = j - 1
  · rw [ite_eq_left hi, show j = i + 1 from (eq_sub_iff_add_eq.mp hi).symm,
      swap_apply_right, add_sub_cancel_right]
    ring
  rw [ite_eq_right hi, swap_apply_of_ne_of_ne h.symm (fun he ↦ hi
    (eq_sub_iff_add_eq.mpr he.symm))]
  ring

variable [Fintype X]

/-- On the one-magnon sector every bond sum acts as a scalar Laplacian. -/
theorem sum_bond_oneMagnon (a b : X) (s : Finset (ZMod N)) (f : ZMod N → ℂ) :
    (∑ i ∈ s, bond X i) (oneMagnon a b f) = oneMagnon a b (laplacian s f) := by
  have he (i : ZMod N) : bond X i (oneMagnon a b f) =
      oneMagnon a b ((1 / 2 : ℂ) • (f - f ∘ swap i (i + 1))) := by
    rw [bond, antiProjection_apply, exchange_oneMagnon, map_smul, map_sub]
  rw [LinearMap.sum_apply, sum_congr rfl (fun i _ ↦ he i), ← map_sum]
  apply congrArg (oneMagnon a b)
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Function.comp_apply, smul_eq_mul,
    edge_coeff, sum_add_distrib, sum_ite_eq', laplacian]

omit [DecidableEq X] in
/-- A Fourier eigenvalue, positive on rings of at least two sites. -/
theorem cycle_eigenvector (hab : a ≠ b) :
    ∃ v : Space N X, v ≠ 0 ∧ (∑ i, bond X i) v = (ZMod.cycleFourierGap N : ℂ) • v := by
  classical
  let f : ZMod N → ℂ := ZMod.stdAddChar
  refine ⟨oneMagnon a b f, oneMagnon_ne_zero hab (i := 0) (by simp [f]), ?_⟩
  rw [sum_bond_oneMagnon, ← map_smul]
  apply congrArg (oneMagnon a b)
  funext j
  rw [Pi.smul_apply, smul_eq_mul]
  change _ = (ZMod.cycleFourierGap N : ℂ) * ZMod.stdAddChar j
  rw [← ZMod.cycleLaplacian_stdAddChar]
  simp only [laplacian, mem_univ, ite_true, ZMod.cycleLaplacian, f]
  ring

end ManyBody.ExchangeChain
