/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.ExchangeChain.LocalGap
public import QICLean.ManyBody.Sites.OneMagnon
public import QICLean.Analysis.Real.CycleLaplacianFourier
import Mathlib.Tactic.Ring

/-!
# One flipped spin on the exchange chain

Assign one amplitude to every configuration with a single spin different
from `a` at the given site. The existing qubit coefficient formula then works
in every local dimension. The first Fourier mode gives
a positive eigenvalue tending to zero on long rings.
-/

@[expose] public section

noncomputable section

open LinearMap Equiv Finset

namespace ManyBody.ExchangeChain

variable {N : ℕ} [NeZero N] {X : Type*}

/-- Record whether a site differs from the reference spin. -/
def marked (a x : X) : Fin 2 := by
  classical
  exact if x = a then 0 else 1

/-- A wave on the sites represented by equal amplitudes for all possible
choices of the flipped spin. -/
def oneMagnon (a : X) : (ZMod N → ℂ) →ₗ[ℂ] Space N X where
  toFun f := WithLp.toLp 2 fun σ ↦ SpinChain.oneMagnon f (marked a ∘ σ)
  map_add' f g := by
    refine PiLp.ext fun σ ↦ ?_
    change SpinChain.oneMagnon (f + g) (marked a ∘ σ) =
      SpinChain.oneMagnon f (marked a ∘ σ) + SpinChain.oneMagnon g (marked a ∘ σ)
    simp only [SpinChain.oneMagnon, Pi.add_apply, ite_add_zero, sum_add_distrib]
  map_smul' c f := PiLp.ext fun σ ↦ SpinChain.oneMagnon_smul c f (marked a ∘ σ)

variable {a b : X}

theorem oneMagnon_ne_zero (hab : a ≠ b) {f : ZMod N → ℂ} {i : ZMod N} (hi : f i ≠ 0) :
    oneMagnon a f ≠ 0 := by
  intro h
  let σ (j : ZMod N) := if j = i then b else a
  have hσ : marked a ∘ σ = SpinChain.singleDown i := by
    funext j
    by_cases hj : j = i <;> simp [σ, marked, SpinChain.singleDown, hj, hab.symm]
  have hz : SpinChain.oneMagnon f (marked a ∘ σ) = 0 :=
    congrArg (fun v : Space N X ↦ v σ) h
  rw [hσ, SpinChain.oneMagnon_singleDown] at hz
  exact hi hz

theorem exchange_oneMagnon (a : X) (i : ZMod N) (f : ZMod N → ℂ) :
    exchange i (oneMagnon a f) = oneMagnon a (f ∘ swap i (i + 1)) :=
  PiLp.ext fun σ ↦ SpinChain.oneMagnon_comp_swap f i (i + 1) (marked a ∘ σ)

/-- The scalar operator obtained by restricting to a set of active bonds. -/
def laplacian (s : Finset (ZMod N)) (f : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  (if j ∈ s then (f j - f (j + 1)) / 2 else 0) +
    (if j - 1 ∈ s then (f j - f (j - 1)) / 2 else 0)

variable [Fintype X]

/-- On the one-magnon sector every bond sum acts as a scalar Laplacian. -/
theorem sum_bond_oneMagnon (hN : 2 ≤ N) (a : X) (s : Finset (ZMod N)) (f : ZMod N → ℂ) :
    (∑ i ∈ s, bond X i) (oneMagnon a f) = oneMagnon a (laplacian s f) := by
  have he (i : ZMod N) : bond X i (oneMagnon a f) =
      oneMagnon a ((1 / 2 : ℂ) • (f - f ∘ swap i (i + 1))) := by
    rw [bond, antiProjection_apply, exchange_oneMagnon, map_smul, map_sub]
  rw [LinearMap.sum_apply, sum_congr rfl (fun i _ ↦ he i), ← map_sum]
  apply congrArg (oneMagnon a)
  funext j
  have h1 : (1 : ZMod N) ≠ 0 := by
    intro h
    have h' := ZMod.val_natCast_of_lt (by omega : 1 < N)
    rw [Nat.cast_one, h, ZMod.val_zero] at h'
    omega
  have heq (i : ZMod N) : Equiv.addRight 1 i ≠ i := by simpa using h1
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Function.comp_apply, smul_eq_mul]
  rw [← mul_sum]
  have hj := SpinChain.sum_sub_swap_eq_on s (Equiv.addRight 1) heq f j
  have hsym : (Equiv.addRight 1).symm j = j - 1 := by
    apply (Equiv.addRight 1).injective
    rw [Equiv.apply_symm_apply]
    exact (sub_add_cancel j 1).symm
  simp only [hsym, show ∀ i : ZMod N, Equiv.addRight 1 i = i + 1 from fun _ ↦ rfl] at hj
  rw [hj, laplacian]
  split_ifs <;> ring

/-- A Fourier eigenvalue, positive on rings of at least two sites. -/
theorem cycle_eigenvector (hN : 2 ≤ N) (hab : a ≠ b) :
    ∃ v : Space N X, v ≠ 0 ∧ (∑ i, bond X i) v = (ZMod.cycleFourierGap N : ℂ) • v := by
  let f : ZMod N → ℂ := ZMod.stdAddChar
  refine ⟨oneMagnon a f, oneMagnon_ne_zero hab (i := 0) (by simp [f]), ?_⟩
  rw [sum_bond_oneMagnon hN, ← map_smul]
  apply congrArg (oneMagnon a)
  funext j
  rw [Pi.smul_apply, smul_eq_mul]
  change _ = (ZMod.cycleFourierGap N : ℂ) * ZMod.stdAddChar j
  rw [← ZMod.cycleLaplacian_stdAddChar]
  simp only [laplacian, mem_univ, ite_true, ZMod.cycleLaplacian, f]
  ring

end ManyBody.ExchangeChain
