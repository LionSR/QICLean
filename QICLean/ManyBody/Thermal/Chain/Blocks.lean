/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
import QICLean.ManyBody.Sites.Lattice.Chain

/-!
# Blocks of consecutive sites of a chain

An interaction of range `r` on a chain becomes an interaction between neighbouring blocks when the
sites are grouped into blocks of `r' ≥ r` consecutive sites, the site `x` lying in the block
`x / r'`.

## Main results

* `ManyBody.card_block_le`: a block has at most `r'` sites.
* `ManyBody.Interaction.sum_norm_smul_block_le`: the terms that meet a block.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset

namespace ManyBody

variable {L r' : ℕ}

/-- A block of `r'` consecutive sites of a chain has at most `r'` sites. -/
theorem card_block_le (hr' : 0 < r') (j : ℕ) : #{x : Fin L | x.val / r' = j} ≤ r' := by
  refine (card_le_card (t := interval L (j * r') (j * r' + r')) fun x hx ↦ ?_).trans
    ((card_interval_le _ _).trans (by omega))
  have h1 : x.val / r' = j := (mem_filter.1 hx).2
  rw [Nat.div_eq_iff hr'] at h1
  exact mem_interval.2 (by omega)

/-- Sites at distance at most `r'` lie in equal or neighbouring blocks. -/
theorem div_le_div_add_one {x y : ℕ} (hr' : 0 < r') (h : x ≤ y + r') : x / r' ≤ y / r' + 1 :=
  (Nat.div_le_div_right h).trans_eq (Nat.add_div_right _ hr')

/-- If the norms of the terms of `Ψ` that contain a site sum to at most `J`, then the norms of the
terms of `β Ψ` that meet a block of `r'` sites sum to at most `|β| r' J`. -/
theorem Interaction.sum_norm_smul_block_le {Y : Fin L → Type*} [∀ x, Fintype (Y x)]
    [∀ x, DecidableEq (Y x)] {κ : Type*} [Fintype κ] {T : κ → Finset (Fin L)}
    (Ψ : Interaction Y T) (hr' : 0 < r') (β : ℝ) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ x, ∑ k with x ∈ T k, ‖Ψ.term k‖ ≤ J) (j : ℕ) :
    ∑ k with ∃ x ∈ T k, x.val / r' = j, ‖(β • Ψ).term k‖ ≤ |β| * (r' * J) := by
  simp only [LocalInteraction.norm_smul_term]
  rw [← mul_sum]
  gcongr
  calc _ ≤ ∑ x : Fin L with x.val / r' = j, ∑ k with x ∈ T k, ‖Ψ.term k‖ := by
        simp only [sum_filter (s := (univ : Finset κ))]
        rw [sum_comm]
        refine sum_le_sum fun k _ ↦ ?_
        have h0 (x : Fin L) : 0 ≤ if x ∈ T k then ‖Ψ.term k‖ else 0 := by
          split_ifs <;> positivity
        split_ifs with hk
        · obtain ⟨x, hx, hxj⟩ := hk
          have h1 := single_le_sum (s := {x : Fin L | x.val / r' = j}) (fun x _ ↦ h0 x)
            (mem_filter.2 ⟨mem_univ x, hxj⟩)
          rwa [ite_eq_left hx] at h1
        · exact sum_nonneg fun x _ ↦ h0 x
    _ ≤ ∑ x : Fin L with x.val / r' = j, J := sum_le_sum fun x _ ↦ hJ x
    _ ≤ r' * J := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact card_block_le hr' j

end ManyBody
