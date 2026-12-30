/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.SectorResponse
public import QICLean.ManyBody.ChargeTransport.MovePacking

/-!
# Controlling collective responses by pair matchings

The norm of a field derivative of a many-site Hamiltonian is bounded
by a weighted matching on the graph of available moves. At first order
the ordinary site budget suffices at arbitrary arity.
-/

@[expose] public section

open Matrix GaussianFilter Equiv Finset Incidence
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ManyBody.Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ
variable {S Γ : Finset V} {A : Matrix (Config fun _ : V ↦ Bool) (Config fun _ : V ↦ Bool) ℂ}
  {f : V → ℝ} {m : ℝ} {π : Perm V}
variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {w : ι → ℝ} {b c : V → ℝ} {k : ℕ}
variable {B : ℝ} {I : Finset ι} {Φ : Interaction (fun _ : V ↦ Bool) T}

variable {α : Type*} [Finite α] {R : α → Finset V} {r : ℕ}

private theorem occupied_sdiff_subset {σ τ : V → Bool} (hs : ∀ x ∉ S, τ x = σ x) :
    occupied σ \ occupied τ ⊆ S := by
  intro x hx
  obtain ⟨ha, hb⟩ := mem_sdiff.mp hx
  by_contra hn
  exact hb (mem_filter.mpr ⟨mem_univ _, (hs x hn).trans (mem_filter.mp ha).2⟩)

/-- Use the worst site load over common occupation cuts. The exponent
is `k-1` even if different moves traverse different numbers of pairs. -/
theorem norm_hyperResponse_le_of_cut_load
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → ∃ a, R a = {x, y})
    (z : ι → ℂ) (hw : ∀ i, ‖Φ.term i - z i • 1‖ ≤ w i) (hb : 0 ≤ B)
    (hp : ∀ D x, ∑ i with x ∈ T i, w i * (cutMultiplicity D (T i) : ℝ) ^ (k - 1) ≤ B)
    (f : V → ℝ) (hk : 0 < k) :
    ‖(commutatorCLM (field f) ^ k) Φ.hamiltonian‖ ≤
      B * matchingValue R (fun a ↦ (R a).medianCost f ^ k) := by
  obtain ⟨σ, τ, hτ, he⟩ := exists_particle_moves hc f z hk
  have hs (i) := mem_particleSector.mp (hτ i)
  have hn (i) : 0 ≤ w i := (norm_nonneg _).trans (hw i)
  refine he.trans (le_trans (sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hw i) (by positivity)) ?_)
  exact sum_moves_le_of_cut_load (fun i ↦ (hs i).1.symm)
    (fun i ↦ occupied_sdiff_subset (hs i).2)
    (fun i ↦ occupied_sdiff_subset fun x hx ↦ ((hs i).2 x hx).symm) hr hb hn hk (hp _) f

/-- A site budget weighted by powers of half the arity. -/
theorem norm_hyperResponse_le_of_load
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → ∃ a, R a = {x, y})
    (z : ι → ℂ) (hw : ∀ i, ‖Φ.term i - z i • 1‖ ≤ w i) (hb : 0 ≤ B)
    (hp : ∀ x, ∑ i with x ∈ T i, w i * (↑((T i).card / 2) : ℝ) ^ (k - 1) ≤ B)
    (f : V → ℝ) (hk : 0 < k) :
    ‖(commutatorCLM (field f) ^ k) Φ.hamiltonian‖ ≤
      B * matchingValue R (fun a ↦ (R a).medianCost f ^ k) := by
  refine norm_hyperResponse_le_of_cut_load hc hr z hw hb (fun D x ↦ ?_) f hk
  refine le_trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
    ((norm_nonneg _).trans (hw i))) (hp x)
  have := two_mul_cutMultiplicity_le D (T i)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) _

/-- Common maximum arity `2r+1`, with the sharp universal loss
`r^(k-1)` relative to the matching reward. -/
theorem norm_hyperResponse_le
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → ∃ a, R a = {x, y})
    (ht : ∀ i, (T i).card ≤ 2 * r + 1) (hb : 0 ≤ B)
    (z : ι → ℂ) (hw : Packing T (fun _ ↦ B) (fun i ↦ ‖Φ.term i - z i • 1‖))
    (f : V → ℝ) (hk : 0 < k) :
    ‖(commutatorCLM (field f) ^ k) Φ.hamiltonian‖ ≤
      B * (r : ℝ) ^ (k - 1) * matchingValue R (fun a ↦ (R a).medianCost f ^ k) := by
  refine norm_hyperResponse_le_of_load hc hr z (fun _ ↦ le_rfl) (by positivity) (fun x ↦ ?_) f hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw.2 x) (pow_nonneg (Nat.cast_nonneg r) _))
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.1 i)
  have := ht i
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) _

/-- First-order transport has no arity loss on the graph of all
accessible pairs. -/
theorem norm_hyperCurrent_le
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → ∃ a, R a = {x, y})
    (hb : 0 ≤ B) (z : ι → ℂ) (hw : Packing T (fun _ ↦ B) (fun i ↦ ‖Φ.term i - z i • 1‖))
    (f : V → ℝ) :
    ‖field f * Φ.hamiltonian - Φ.hamiltonian * field f‖ ≤
      B * matchingValue R (fun a ↦ (R a).medianCost f) := by
  simpa only [pow_one, commutatorCLM_apply] using norm_hyperResponse_le_of_load hc hr
    z (fun _ ↦ le_rfl) hb (fun x ↦ by simpa using hw.2 x) f one_pos

end ManyBody.Wire
