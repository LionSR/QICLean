/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.GlobalResponse
public import QICLean.ManyBody.ChargeTransport.ActiveTerms
import QICLean.Analysis.Norm.MatrixMasks

/-!
# An occupation cut controls the entire Hamiltonian

In the norm bound one can discard every term monochromatic on a
single occupation cut. The cut is common to all terms and can be
chosen by maximizing a classical sum.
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
variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {w : ι → ℝ} {b c : V → ℝ} {k : ℕ}
variable {Φ : Interaction (fun _ : V ↦ Bool) T} {C : ℝ}

/-- Only terms active on the same configuration are charged together.
The symmetry assumption is imposed just on the sum. -/
theorem norm_hamiltonianResponse_le_of_cuts
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (hk : 0 < k) (z : ι → ℂ)
    (hb : ∀ Γ, ∑ i with 0 < cutMultiplicity Γ (T i),
      ‖Φ.term i - z i • 1‖ * (T i).medianCost f ^ k ≤ C) :
    ‖(commutatorCLM (field f) ^ k) Φ.hamiltonian‖ ≤ C := by
  classical
  let Ψ := Φ.symmetrize {Φ.hamiltonian}
  have he : Ψ.hamiltonian = Φ.hamiltonian := Φ.hamiltonian_symmetrize _ rfl
  have hq (i : ι) := onSite.observable.commute_symmetrize_singleton hc i
  let L (i : ι) := univ.filter (fun σ : V → Bool ↦ 0 < cutMultiplicity (occupied σ) (T i))
  let a (i : ι) := ‖Φ.term i - z i • 1‖ * (T i).medianCost f ^ k
  rw [← he, LocalInteraction.hamiltonian, map_sum]
  refine norm_sum_le_of_mask (L := L) (a := a) ?_ ?_ ?_ ?_
  · intro i _ σ τ h
    obtain ⟨hσ, hτ⟩ := cutMultiplicity_pos_of_response (Ψ.mem i) (hq i) hk h
    exact ⟨mem_filter.mpr ⟨mem_univ _, hσ⟩, mem_filter.mpr ⟨mem_univ _, hτ⟩⟩
  · intro i _
    have hl : Ψ.term i - z i • 1 ∈ supportedOperators Spins (T i) :=
      sub_mem (Ψ.mem i) (SMulMemClass.smul_mem _ (one_mem _))
    have hr := norm_field_commutator_pow_le hl
      ((hq i).sub_left ((Commute.one_left _).smul_left _)) f k
    rw [commutatorCLM_pow_sub _ ((Commute.one_right _).smul_right _) hk, mul_comm] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right (Φ.norm_symmetrize_sub_scalar_le _ i _)
      (pow_nonneg (medianCost_nonneg _ _) _))
  · refine le_trans ?_ (hb ∅)
    exact sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (medianCost_nonneg _ _) _)
  intro σ
  simpa only [L, mem_filter, mem_univ, true_and] using hb (occupied σ)

/-- A single cut accounts for at least the measured norm. -/
theorem exists_cut_of_response
    (hc : Commute Φ.hamiltonian (regionCharge occupation Finset.univ))
    (f : V → ℝ) (hk : 0 < k) :
    ∃ Γ, ‖(commutatorCLM (field f) ^ k) Φ.hamiltonian‖ ≤
      ∑ i with 0 < cutMultiplicity Γ (T i), ‖Φ.term i‖ * (T i).medianCost f ^ k := by
  classical
  obtain ⟨Γ, _, hΓ⟩ := exists_max_image univ (fun U ↦
    ∑ i with 0 < cutMultiplicity U (T i), ‖Φ.term i‖ * (T i).medianCost f ^ k)
    univ_nonempty
  exact ⟨Γ, norm_hamiltonianResponse_le_of_cuts hc hk (fun _ ↦ 0) fun U ↦ by
    simpa only [zero_smul, sub_zero] using hΓ U (mem_univ _)⟩

end ManyBody.Wire
