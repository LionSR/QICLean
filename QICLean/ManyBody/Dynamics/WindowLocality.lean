/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.WindowCurrent
public import QICLean.ManyBody.Dynamics.Propagation.BoundaryWeight

/-!
# Integrating currents with an open boundary

Each current can be evolved using only the terms inside a region
chosen for that current. The result preserves exact internal symmetries
and is supported strictly in the given region.
-/

@[expose] public section

open Matrix Real Telegraph
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ x, Fintype (X x)]
  [∀ x, DecidableEq (X x)] {ι : Type*} [Fintype ι] {T : ι → Finset V}
  {Φ : Interaction X T} {G : SimpleGraph V} {W : ℕ → ℝ} {S D : Finset V} {l R : ℕ}
  {A B P Q : Matrix (Config X) (Config X) ℂ} {M v τ : ℝ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

namespace Interaction

/-- The integrated current in the subsystem with open boundary. -/
noncomputable def localPrimitive (Φ : Interaction X T) (μ : Window τ) (D : Finset V) (A : Op) :
    Op := μ.integrated (Φ.restrict fun i ↦ T i ⊆ D).hamiltonian A

variable (μ : Window τ)

theorem localPrimitive_mem (Φ : Interaction X T) (hA : A ∈ supportedOperators X S) (hD : S ⊆ D) :
    Φ.localPrimitive μ D A ∈ supportedOperators X D :=
  μ.integrated_mem_starSubalgebra _ (hamiltonian_restrict_mem_supportedOperators Φ D)
    (supportedOperators_mono hD hA)

theorem commute_localPrimitive (hB : ∀ i, Commute (Φ.term i) B) (D : Finset V)
    (hA : Commute A B) : Commute (Φ.localPrimitive μ D A) B := by
  refine μ.commute_integrated ?_ hA
  rw [LocalInteraction.hamiltonian_restrict, LocalInteraction.partialHamiltonian]
  exact Commute.sum_left _ _ _ fun _ _ ↦ hB _

theorem isHermitian_localPrimitive (hH : ∀ i, (Φ.term i).IsHermitian)
    (D : Finset V) (hA : A.IsHermitian) : (Φ.localPrimitive μ D A).IsHermitian :=
  μ.isHermitian_integrated (Interaction.isHermitian_hamiltonian fun i ↦
    LocalInteraction.isHermitian_restrict_term (hH i)) hA

theorem norm_localPrimitive_le (hH : ∀ i, (Φ.term i).IsHermitian) (D : Finset V) (A : Op) :
    ‖Φ.localPrimitive μ D A‖ ≤ μ.avg (fun t ↦ |t|) * ‖A‖ :=
  μ.norm_integrated_le (Interaction.isHermitian_hamiltonian fun i ↦
    LocalInteraction.isHermitian_restrict_term (hH i)) A

/-- Localizing a primitive costs only the time integral of the propagation
bound. The boundary sum retains the exact depths of all source sites. -/
theorem norm_integrated_sub_localPrimitive_le (hH : ∀ i, (Φ.term i).IsHermitian)
    (hW : IsRadialWeight W) (hM : 0 ≤ M) (h : HasSiteMoment G T Φ.multiWeight W M)
    (hv : 0 < v) (hMv : 2 * M ≤ v) (hA : A ∈ supportedOperators X S) (hD : S ⊆ D) (R : ℕ) :
    ‖μ.integrated Φ.hamiltonian A - Φ.localPrimitive μ D A‖ ≤ boundaryWeight G W R S Dᶜ * ‖A‖ *
      (μ.avg (fun t ↦ exp (v * |t|) - 1) / v - μ.avg (fun t ↦ |t|)) := by
  have hp : 0 ≤ boundaryWeight G W R S Dᶜ := boundaryWeight_nonneg hW
  refine μ.norm_integrated_sub_le hv (by positivity) fun t ↦ ?_
  refine (norm_heisenberg_sub_restrict_le_boundaryWeight hH hW hM h hA hD R t).trans ?_
  rw [mul_comm (boundaryWeight _ _ _ _ _ * _), ← mul_assoc]
  gcongr

/-- Distance-only version for a collar of width `l`. -/
theorem norm_integrated_sub_localPrimitive_le_of_buffer (hH : ∀ i, (Φ.term i).IsHermitian)
    (hW : IsRadialWeight W) (hM : 0 ≤ M) (h : HasSiteMoment G T Φ.multiWeight W M)
    (hv : 0 < v) (hMv : 2 * M ≤ v) (hA : A ∈ supportedOperators X S)
    (hD : graphNeighborhood G S l ⊆ D) :
    ‖μ.integrated Φ.hamiltonian A - Φ.localPrimitive μ D A‖ ≤
      μ.avg (fun t ↦ exp (v * |t|) - 1) / W (l + 1) * (S.card * ‖A‖ / v) := by
  have hd : IsGraphSeparated G S Dᶜ l := fun _ hx _ hy ↦
    lt_edist_of_notMem_graphNeighborhood (fun hy' ↦ Finset.mem_compl.mp hy (hD hy')) hx
  have hn : 0 ≤ boundaryWeight G W (l + 1) S Dᶜ := boundaryWeight_nonneg hW
  have ht : 0 ≤ μ.avg (fun t ↦ |t|) := μ.avg_nonneg fun _ _ ↦ abs_nonneg _
  have hg : 0 ≤ μ.avg (fun t ↦ exp (v * |t|) - 1) :=
    μ.avg_nonneg fun _ _ ↦ sub_nonneg.mpr (one_le_exp (by positivity))
  refine (norm_integrated_sub_localPrimitive_le μ hH hW hM h hv hMv hA
    (subset_graphNeighborhood.trans hD) (l + 1)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ ht)
    (mul_nonneg hn (norm_nonneg _))).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hd.boundaryWeight_le hW l.lt_succ_self) (norm_nonneg A))
    (div_nonneg hg hv.le)).trans_eq ?_
  ring

end Interaction

end ManyBody
