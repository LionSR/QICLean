/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ExactLength.Return
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Algebra.Order.Algebra

/-!
# Spanning the full algebra from a return on a subspace

Suppose a nonzero operator of rank `d` occurs at length `e` and some product
of length `r` preserves its row space with no rank loss. The rows span after
`r * (n * d - 1)` further letters. Padding on the right permits the last
`n - d` letters on the left to span the columns using words of unequal lengths.
-/

@[expose] public section

namespace Wielandt

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {S : Submodule F (End F V)} {P : End F V} {r e N k : ℕ}

private theorem mul_smul_submodule (S T : Submodule F (End F V)) (U : Submodule F V) :
    (S * T) • U = S • (T • U) :=
  Submodule.smul_assoc S T U

/-- A full power rules out common proper nonzero invariant subspaces. -/
theorem not_smul_le_of_pow_eq_top (hfull : S ^ N = ⊤)
    {U : Submodule F V} (hu : U ≠ ⊥) (ht : U ≠ ⊤) : ¬ S • U ≤ U := by
  intro h
  have hle (i : ℕ) : S ^ i • U ≤ U := by
    induction i with
    | zero => rw [pow_zero, Submodule.one_smul]
    | succ i ih =>
      rw [pow_succ', mul_smul_submodule]
      exact (Submodule.smul_mono le_rfl ih).trans h
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one F hx'
  apply ht
  apply top_unique
  intro y _
  have hm : φ.smulRight y ∈ S ^ N := by rw [hfull]; exact Submodule.mem_top
  have he : (φ.smulRight y) x ∈ U := hle N (Submodule.smul_mem_smul hm hx)
  rwa [LinearMap.smulRight_apply, hφ, one_smul] at he

variable [Module.Finite F V]

/-- If multiplication by a space containing the identity enlarges every proper
nonzero subspace, a `d`-dimensional subspace fills the ambient space in `n - d` steps. -/
theorem pow_smul_eq_top_of_growth (h1 : 1 ≤ S)
    (hg : ∀ U : Submodule F V, U ≠ ⊥ → U ≠ ⊤ → ¬ S • U ≤ U)
    {U : Submodule F V} (hu : U ≠ ⊥) :
    S ^ (finrank F V - finrank F U) • U = ⊤ := by
  let H (i : ℕ) := S ^ i • U
  have hle (i : ℕ) : U ≤ H i := by
    have hh := Submodule.smul_mono (pow_le_pow_left h1 i) (le_refl U)
    rwa [one_pow, Submodule.one_smul] at hh
  have hdim (i : ℕ) (hi : H i ≠ ⊤) : finrank F U + i ≤ finrank F (H i) := by
    induction i with
    | zero => simpa only [Nat.add_zero] using Submodule.finrank_mono (hle 0)
    | succ i ih =>
      have he : H (i + 1) = S • H i := by unfold H; rw [pow_succ', mul_smul_submodule]
      have hsub : H i ≤ H (i + 1) := by
        rw [he]
        simpa only [Submodule.one_smul] using Submodule.smul_mono h1 (le_refl (H i))
      have hn : H i ≠ ⊤ := fun h ↦ hi (top_unique (h ▸ hsub))
      have hb : H i ≠ ⊥ := fun h ↦ hu (bot_unique ((hle i).trans h.le))
      have hlt : H i < H (i + 1) := lt_of_le_not_ge hsub (he.symm ▸ hg (H i) hb hn)
      exact Nat.succ_le_of_lt ((ih hn).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt))
  by_contra h
  have hd := hdim _ h
  have hl := Submodule.finrank_lt h
  unfold H at hd
  omega

private theorem mul_range_postcomp_eq_top (T : Submodule F (End F V))
    (h : T • LinearMap.range P = ⊤) : T * LinearMap.range (postcomp V P) = ⊤ := by
  have hc : (⨆ X : T, LinearMap.range (X.val.comp P)) = ⊤ := by
    apply top_unique
    rw [← h]
    refine Submodule.smul_le.mpr ?_
    rintro X hX _ ⟨y, rfl⟩
    exact Submodule.mem_iSup_of_mem (p := fun X : T ↦ LinearMap.range (X.val.comp P))
      ⟨X, hX⟩ ⟨y, rfl⟩
  have hle : (⨆ X : T, LinearMap.range (postcomp V (X.val.comp P))) ≤
      T * LinearMap.range (postcomp V P) := by
    refine iSup_le ?_
    rintro X _ ⟨f, rfl⟩
    exact Submodule.mul_mem_mul X.property (LinearMap.mem_range_self (postcomp V P) f)
  apply top_unique
  intro g _
  exact hle ((mem_iSup_range_postcomp_iff (fun X : T ↦ X.val.comp P) g).mpr (le_top.trans hc.ge))

omit [Module.Finite F V] in
private theorem pad_left_le {H : Submodule F (End F V)}
    (h : ∀ i, e ≤ i → H ≤ S ^ i) (t : ℕ) (ht : e + t ≤ k) :
    (1 ⊔ S) ^ t * H ≤ S ^ k := by
  induction t generalizing k with
  | zero => rw [pow_zero, one_mul]; exact h k ht
  | succ t ih =>
    rw [pow_succ', mul_assoc, Submodule.sup_mul, one_mul]
    refine sup_le (ih (by omega)) ?_
    have hle := mul_le_mul' (le_refl S) (ih (k := k - 1) (by omega))
    rwa [← pow_succ', show k - 1 + 1 = k by omega] at hle

/-- An operator `P` with a return on its rows gives an exact bound in terms of its
rank, its length, and the return length. The letter space need not contain a unit. -/
theorem RowTransition.pow_eq_top (h : RowTransition S r P P) (hr : 0 < r)
    (hp : P ∈ S ^ e) (hne : P ≠ 0) (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hk : e + r * (finrank F V * finrank F (LinearMap.range P) - 1) +
      (finrank F V - finrank F (LinearMap.range P)) ≤ k) : S ^ k = ⊤ := by
  have hg (U : Submodule F V) (hu : U ≠ ⊥) (ht : U ≠ ⊤) : ¬ (1 ⊔ S) • U ≤ U :=
    fun hle ↦ not_smul_le_of_pow_eq_top hfull hu ht
      ((Submodule.smul_mono le_sup_right le_rfl).trans hle)
  have hu := pow_smul_eq_top_of_growth le_sup_left hg (mt LinearMap.range_eq_bot.mp hne)
  apply top_unique
  rw [← mul_range_postcomp_eq_top _ hu]
  refine pad_left_le ?_ _ hk
  intro i hi
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_assoc, pow_add]
  have hrow := map_pow_add_eq_range _ S hN hfull (h.map_pow_eq_range hr hne hN hfull) x
  rw [← hrow]
  rintro _ ⟨X, hX, rfl⟩
  exact Submodule.mul_mem_mul hp hX

end Wielandt

