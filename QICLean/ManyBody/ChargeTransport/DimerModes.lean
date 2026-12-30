/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.DimerGround
public import QICLean.ManyBody.ChargeTransport.StructureFactor
public import QICLean.ManyBody.ChargeTransport.AreaLaw
import QICLean.Spectral.Projection.KernelProjection
import QICLean.Analysis.Exponential.AlmostInvariantProjection

/-!
# Exact spin structure factors of dimer coverings

Every complex spin mode applied to the ground state is supported at
energy one. Its variance is the Dirichlet energy of its profile on the
matching. This saturates the gap bound for arbitrary profiles at once.
-/

@[expose] public section

open Matrix Equiv Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody.Dimer

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Spins" => fun _ : V ↦ Bool
local notation "Op" => Matrix (Config Spins) (Config Spins) ℂ

open Wire

variable {ι : Type*} [Fintype ι] {p q : ι → V}

local notation "K" => kernelProjection (LocalInteraction.hamiltonian (interaction p q))
local notation "S" => fun i ↦ singlet (p i) (q i)
local notation "B" => fun i ↦ spin (p i) * K

private theorem left_triplet (p q : ι → V) (i : ι) :
    singlet (p i) (q i) * (spin (p i) * kernelProjection (interaction p q).hamiltonian) = 0 := by
  rw [← ground_singlet p q i, ← mul_assoc, ← mul_assoc, mul_assoc (singlet _ _) (spin _),
    singlet_spin_singlet, zero_mul]

namespace IsCover

variable (h : IsCover p q)

include h

private theorem other_singlet {i j : ι} (hij : i ≠ j) : S i * B j = B j := by
  have hc := commute_of_mem_supportedOperators_of_disjoint (singlet_mem (p i) (q i))
    (charge.mem (p j)) (Disjoint.mono_right (singleton_subset_iff.mpr
      (mem_insert_self _ _)) (h.disjoint hij))
  rw [← mul_assoc, hc.eq, mul_assoc, ground_singlet]

private theorem triplet_orthogonal {i j : ι} (hij : i ≠ j) : (B i)ᴴ * B j = 0 := by
  have he := congrArg conjTranspose (left_triplet p q i)
  rw [conjTranspose_mul, (singlet_pos _ _).isHermitian.eq, conjTranspose_zero] at he
  rw [← h.other_singlet hij, ← mul_assoc, he, zero_mul]

theorem mode_expansion (f : V → ℂ) :
    chargeMode spin f * K = ∑ i, (f (p i) - f (q i)) • B i := by
  rw [chargeMode, h.sum_pairs, Finset.sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  have he : spin (q i) * K = -(spin (p i) * K) := by
    rw [← ground_singlet p q i, ← mul_assoc, spin_singlet, neg_mul, mul_assoc, ground_singlet]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, he, smul_neg, ← sub_eq_add_neg, sub_smul]

/-- The full spectral weight lies at energy one. -/
theorem mode_energy (f : V → ℂ) :
    (interaction p q).hamiltonian * (chargeMode spin f * K) = chargeMode spin f * K := by
  have hb (j : ι) : (interaction p q).hamiltonian * B j = B j := by
    change (∑ i, (1 - S i)) * B j = B j
    rw [Finset.sum_mul, sum_eq_single_of_mem j (mem_univ _)]
    · rw [sub_mul, one_mul, left_triplet, sub_zero]
    intro i _ hij
    rw [sub_mul, one_mul, h.other_singlet hij, sub_self]
  rw [h.mode_expansion, Finset.mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, hb]

/-- The entire two-point function is the graph Laplacian of the matching. -/
theorem mode_gram (f g : V → ℂ) :
    (chargeMode spin f * K)ᴴ * (chargeMode spin g * K) =
      (∑ i, star (f (p i) - f (q i)) * (g (p i) - g (q i))) • K := by
  have hb (i : ι) : (B i)ᴴ * B i = K := by
    rw [conjTranspose_mul, (charge.isHermitian _).eq, (kernelProjection_isHermitian _).eq,
      mul_assoc, ← mul_assoc (spin _), spin_sq, one_mul, kernelProjection_mul_kernelProjection]
  rw [h.mode_expansion, h.mode_expansion, conjTranspose_sum, Finset.sum_mul, Finset.sum_smul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, sum_eq_single_of_mem i (mem_univ _)]
  · rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, hb, smul_smul]
  intro j _ hji
  rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, h.triplet_orthogonal hji.symm,
    smul_zero, smul_zero]

variable {Ω : EuclideanSpace ℂ (Config fun _ : V ↦ Bool)} (hΩ : ‖Ω‖ = 1)
  (hline : groundSpace (interaction p q).hamiltonian 0 = Submodule.span ℂ {Ω})
include hΩ hline

/-- **Simultaneous equality for every complex profile.** -/
theorem variance (f : V → ℂ) :
    vectorVariance Ω (chargeMode spin f) = ∑ i, ‖f (p i) - f (q i)‖ ^ 2 := by
  have he := kernelProjection_eq_vecMulVec_of_groundSpace_eq_span (hermitian p q) hΩ hline
  rw [Complex.ofReal_zero, zero_smul, sub_zero] at he
  have hn : ‖K‖ = 1 := by
    rw [he, ← one_mul (vecMulVec _ _), norm_mul_vecMulVec_eq hΩ, map_one]
    exact hΩ
  have hz : K * (chargeMode spin f * K) = 0 := by
    rw [← h.mode_energy f, ← mul_assoc, kernelProjection_mul_self (hermitian p q), zero_mul]
  have ht (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [vectorVariance_eq_norm_block hΩ, ← he, mul_assoc, sub_mul, one_mul, hz, sub_zero,
    sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose, h.mode_gram]
  simp only [ht, ← Complex.ofReal_sum, Complex.coe_smul]
  rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- A cut pays exactly one per separated dimer. -/
theorem variance_cut (D : Finset V) :
    vectorVariance Ω (regionCharge spin D) =
      2 * cutMoment (fun i ↦ {p i, q i}) D
        (fun i ↦ ‖(interaction p q).term i - (2 : ℂ)⁻¹ • 1‖) 2 := by
  rw [← chargeMode_cutMode, h.variance hΩ hline, cutMoment_eq_sum _ _ _ (by decide : 0 < 2),
    Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  change _ = 2 * (‖1 - singlet (p i) (q i) - (2 : ℂ)⁻¹ • 1‖ * _)
  rw [norm_centered_triplet]
  have ho : ({p i, q i} : Finset V) \ D = ({p i, q i} : Finset V).filter (· ∉ D) := by
    ext; simp
  have hi : ({p i, q i} : Finset V) ∩ D = ({p i, q i} : Finset V).filter (· ∈ D) := by
    ext; simp
  rw [cutMultiplicity, ho, hi]
  by_cases hp : p i ∈ D <;> by_cases hq : q i ∈ D <;>
    norm_num [cutMode, hp, hq, Finset.filter_insert, Finset.filter_singleton, h.ne i]

/-- Exact structure factor, with the lattice sine and no small-angle
approximation. -/
theorem wave (θ : V → ℝ) :
    staticStructureFactor Ω spin θ =
      (∑ i, 4 * Real.sin ((θ (p i) - θ (q i)) / 2) ^ 2) / Fintype.card V := by
  rw [staticStructureFactor, chargeWave, h.variance hΩ hline]
  simp only [Complex.norm_phase_sub_phase_sq]

/-- **Equality for the chord bound** on any uniform phase difference. -/
theorem wave_uniform [Nonempty ι] (θ : V → ℝ) {b : ℝ}
    (hb : ∀ i, θ (q i) - θ (p i) = b) :
    staticStructureFactor Ω spin θ = 2 * Real.sin (b / 2) ^ 2 := by
  have he (i : ι) : θ (p i) - θ (q i) = -b := by rw [← hb i, neg_sub]
  rw [h.wave hΩ hline, h.card]
  simp only [he, neg_div, Real.sin_neg, neg_sq, sum_const, nsmul_eq_mul, card_univ, Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp
  ring

end IsCover

end ManyBody.Dimer
