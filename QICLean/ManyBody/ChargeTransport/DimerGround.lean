/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.DimerSpin
public import QICLean.ManyBody.Hamiltonian.DisjointProjectors
import QICLean.Spectral.Projection.KernelProjection

/-!
# The frustration-free dimer Hamiltonian

Put one triplet projector on each bond of an arbitrary perfect matching.
The model has a unique ground state, a unit gap and centered local
strength one, including the support-size weight.
-/

@[expose] public section

open Matrix Equiv Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace ManyBody.Dimer

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ

open Wire

variable {ι : Type*} [Fintype ι] {p q : ι → V}

/-- An oriented perfect matching, with each bond counted once. -/
structure IsCover (p q : ι → V) : Prop where
  /-- Two distinct endpoints. -/
  ne (i : ι) : p i ≠ q i
  /-- No shared sites. -/
  disjoint : Pairwise fun i j ↦ Disjoint ({p i, q i} : Finset V) {p j, q j}
  /-- No unused sites. -/
  cover : univ.biUnion (fun i ↦ ({p i, q i} : Finset V)) = univ

/-- Antiferromagnetic exchange normalized to cost one per triplet. -/
noncomputable def interaction (p q : ι → V) : Interaction Spins (fun i ↦ {p i, q i}) :=
  ⟨fun i ↦ 1 - singlet (p i) (q i), fun i ↦ sub_mem (one_mem _) (singlet_mem (p i) (q i))⟩

theorem hermitian (p q : ι → V) : (interaction p q).hamiltonian.IsHermitian :=
  Interaction.isHermitian_hamiltonian fun i ↦
    Matrix.isHermitian_one.sub (singlet_pos (p i) (q i)).isHermitian

theorem conserves (p q : ι → V) :
    Commute (interaction p q).hamiltonian (regionCharge spin univ) :=
  Commute.sum_left _ _ _ fun i _ ↦
    (Commute.one_left _).sub_left (singlet_conserves (p i) (q i))

/-- Every ground state at zero is a singlet on every bond. -/
theorem ground_singlet (p q : ι → V) (i : ι) :
    singlet (p i) (q i) * kernelProjection (interaction p q).hamiltonian =
      kernelProjection (interaction p q).hamiltonian := by
  have h := mul_kernelProjection_sum_eq_zero (A := (interaction p q).term)
    (fun j ↦ nonneg_iff_posSemidef.mp (isStarProjection_singlet (p j) (q j)).one_sub.nonneg) i
  change (1 - singlet (p i) (q i)) * kernelProjection (interaction p q).hamiltonian = 0 at h
  rw [sub_mul, one_mul] at h
  exact (sub_eq_zero.mp h).symm

namespace IsCover

variable (h : IsCover p q)

include h

theorem sum_pairs {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ v, f v = ∑ i, (f (p i) + f (q i)) := by
  rw [← h.cover, sum_biUnion (fun _ _ _ _ hij ↦ h.disjoint hij)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sum_pair (h.ne i)]

theorem card : Fintype.card V = 2 * Fintype.card ι := by
  simpa [mul_comm] using h.sum_pairs (fun _ ↦ (1 : ℕ))

/-- The centered strength through each site is one, including the
factor two for the two-site support. -/
theorem strength (x : V) :
    ∑ i ∈ univ.filter (fun i ↦ x ∈ ({p i, q i} : Finset V)),
      (({p i, q i} : Finset V).card : ℝ) * ‖(interaction p q).term i - (2 : ℂ)⁻¹ • 1‖ = 1 := by
  have hx := mem_univ x
  rw [← h.cover, mem_biUnion] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨hi, hxi⟩)]
  · change _ * ‖1 - singlet (p i) (q i) - (2 : ℂ)⁻¹ • 1‖ = _
    rw [norm_centered_triplet, card_pair (h.ne i)]
    norm_num
  intro j hj hji
  exact (disjoint_left.mp (h.disjoint hji) (mem_filter.mp hj).2 hxi).elim

/-- **Unique gapped ground state on every perfect matching.** -/
theorem ground :
    IsGapped (interaction p q).hamiltonian 0 1 ∧
      ∃ Ω : EuclideanSpace ℂ (Config Spins), ‖Ω‖ = 1 ∧
        groundSpace (interaction p q).hamiltonian 0 = Submodule.span ℂ {Ω} := by
  obtain ⟨hr, hg⟩ := disjoint_projector_ground (fun i ↦ isStarProjection_singlet (p i) (q i))
    (fun i ↦ singlet_mem (p i) (q i)) h.disjoint
  have hd : (1 : Op).trace = 4 ^ Fintype.card ι := by
    rw [trace_one, show Fintype.card (Config Spins) = 2 ^ Fintype.card V by
      rw [Fintype.card_pi]; simp, h.card, pow_mul]
    norm_num
  have hn : (1 : Op).trace ≠ 0 := hd.trans_ne (by positivity)
  refine ⟨hg (fun i ↦ (trace_singlet (h.ne i)).trans_ne (div_ne_zero hn (by norm_num))),
    exists_unit_ground_of_finrank_one ?_⟩
  have ht (i : ι) : (singlet (p i) (q i)).trace / (1 : Op).trace = 4⁻¹ := by
    rw [trace_singlet (h.ne i)]
    field_simp
  simp only [ht, prod_const, card_univ, inv_pow] at hr
  rw [hd, mul_inv_cancel₀ (by positivity :
    (4 : ℂ) ^ Fintype.card ι ≠ 0)] at hr
  exact_mod_cast hr

end IsCover

end ManyBody.Dimer
