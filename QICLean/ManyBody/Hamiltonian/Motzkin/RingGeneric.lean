/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Motzkin.RingCounterexample
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import QICLean.ManyBody.Hamiltonian.Motzkin.RingEntropy
import QICLean.ManyBody.Hamiltonian.ZeroModeStability

/-!
# Generic couplings

The discussion section of Karle, Serbyn and Michailidis, arXiv:2102.13633, conjectures area-law
zero modes "for generic local Hamiltonians with exponentially degenerate nullspace". The paper does
not define "generic". Its numerical evidence is for generic values of the two parameters of one
family of Hamiltonians. This file treats two readings.

* **Generic values of the coupling of a family.** A family of two-site operators depends
  continuously on a coupling `t ∈ [0, 1]`; the chiral operator, the inversion and the exponential
  lower bound for the nullspace are present for all `t`; the conclusion is asked for almost every
  `t`. This is false (`ManyBody.not_genericCouplingAreaLawZeroModeConjecture`): in the chiral
  Motzkin ring, all but countably many `t` have extensively entangled zero modes only.
* **Stability.** On each ring, the bound on the entropy of all zero modes holds for all matrices
  in a neighbourhood of the Hamiltonian (`Motzkin.eventually_ringChain_zeroMode`), in particular
  for all small local changes of the terms. The size of the neighbourhood may shrink with the
  length, and a changed Hamiltonian may have a smaller nullspace.

**What is not settled.** A third reading asks for almost every Hamiltonian in the space of all
Hamiltonians of a given range with the two symmetries, in a class where the symmetries force the
nullspace. Neither statement here decides it.
-/

@[expose] public section

open Matrix ManyBody Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace ManyBody

/-- **The conjecture for generic values of a coupling.** Let `h p t` be Hermitian operators on two
neighbouring sites of rings of lengths `L p`, continuous in the coupling `t`, with bounded norms for
`t ∈ [0, 1]`. Suppose that for every `t ∈ [0, 1]` the translation-invariant Hamiltonians have
nullspaces of dimension at least `2 ^ (c L p)`, a chiral operator `⊗ π` and an inversion as in
`ManyBody.RingAreaLawZeroModeConjecture`. Then for almost every `t ∈ [0, 1]` there are normalized
zero modes with uniformly bounded half-ring entropy. This is one reading of the statement for
generic local Hamiltonians in the discussion section of arXiv:2102.13633. -/
def GenericCouplingAreaLawZeroModeConjecture : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (L : ℕ → ℕ) [∀ p, NeZero (L p)]
    (h : ℕ → ℝ → Matrix (Fin 2 → A) (Fin 2 → A) ℂ) (J c : ℝ) (π ρ : Equiv.Perm A),
    StrictMono L → 0 < c → π * π = 1 → ρ * ρ = 1 →
    (∀ p, Continuous (h p)) → (∀ p t, (h p t).IsHermitian) →
    (∀ p, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h p t‖ ≤ J) →
    (∀ p, ∀ t ∈ Set.Icc (0 : ℝ) 1, (2 : ℝ) ^ (c * L p) ≤ Module.finrank ℂ
      (groundSpace (Interaction.translationInvariant (L p) (h p t)).hamiltonian 0)) →
    (∀ p t, (onSitePerm fun _ : Fin (L p) ↦ π).permMatrix ℂ *
        (Interaction.translationInvariant (L p) (h p t)).hamiltonian =
      -((Interaction.translationInvariant (L p) (h p t)).hamiltonian *
        (onSitePerm fun _ : Fin (L p) ↦ π).permMatrix ℂ)) →
    (∀ p t, Commute (((onSitePerm fun _ : Fin (L p) ↦ ρ) * reversal (L p) A).permMatrix ℂ)
      (Interaction.translationInvariant (L p) (h p t)).hamiltonian) →
    ∀ᵐ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∃ C : ℝ, ∀ p,
      ∃ Ψ ∈ groundSpace (Interaction.translationInvariant (L p) (h p t)).hamiltonian 0,
        ‖Ψ‖ = 1 ∧ regionEntropy Ψ (interval (L p) 0 (L p / 2)) ≤ C

end ManyBody

namespace Motzkin

/-- The two-site operator depends continuously on the field strength. -/
theorem continuous_ringMatrix (p : ℕ) : Continuous (ringMatrix p) := by
  refine continuous_matrix fun x y ↦ ?_
  have hfield (a : RingLabel) : Continuous fun t ↦ ringField p t a := by
    unfold ringField
    split_ifs <;> fun_prop
  have hdiag (a b : RingLabel) : Continuous fun t ↦ ringDiagonal p t a b := by
    have h1 := hfield a
    have h2 := hfield b
    unfold ringDiagonal changeEnergy
    fun_prop
  unfold ringMatrix fibred
  split_ifs
  · simp only [Matrix.add_apply, Matrix.smul_apply]
    exact continuous_const.add ((Complex.continuous_ofReal.comp (hdiag _ _)).smul continuous_const)
  · exact continuous_const

/-- **Extensive zero modes for all but countably many couplings.** There is a countable set of
exceptional field strengths outside of which, on every ring of `6 p + 1` sites, every normalized
zero mode has entropy at least `(k - 8) log 2` on the first `3 p` sites whenever `2 k + 1 ≤ p`. -/
theorem exists_countable_ringChain : ∃ S : Set ℝ, S.Countable ∧ ∀ t ∉ S, ∀ p k : ℕ, 2 * k + 1 ≤ p →
    ∀ Ψ ∈ groundSpace (ringChain p t).hamiltonian 0, ‖Ψ‖ = 1 →
      (k - 8 : ℝ) * Real.log 2 ≤ regionEntropy Ψ (interval (ringLength p) 0 (3 * p)) := by
  choose! F hF h using fun (p : ℕ) (hp : 1 ≤ p) ↦ exists_finite_ringChain_zeroMode hp
  refine ⟨⋃ p ∈ {p : ℕ | 1 ≤ p}, F p, Set.Countable.biUnion (Set.to_countable _) fun p hp ↦
    (hF p hp).countable, fun t ht p k hk Ψ hΨ hnorm ↦ ?_⟩
  have hp : 1 ≤ p := by omega
  have htp : t ∉ F p := fun h0 ↦ ht (Set.mem_biUnion (show p ∈ {p : ℕ | 1 ≤ p} from hp) h0)
  refine regionEntropy_ring_ge hk hnorm (h p hp t htp (WithLp.ofLp Ψ) ?_)
  have h2 := mem_groundSpace_iff_mulVec.mp hΨ
  rwa [Complex.ofReal_zero, zero_smul] at h2

/-- **Stability of the entropy bound.** For `2 k + 1 ≤ p` there is a field strength `t ∈ (0, 1)`
such that for all matrices in a neighbourhood of the Hamiltonian of the ring, every normalized zero
mode has entropy above `(k - 9) log 2` on the first `3 p` sites. -/
theorem eventually_ringChain_zeroMode {p k : ℕ} (hk : 2 * k + 1 ≤ p) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ H in 𝓝 (ringChain p t).hamiltonian,
      ∀ Ψ ∈ groundSpace H 0, ‖Ψ‖ = 1 →
        (k - 9 : ℝ) * Real.log 2 < regionEntropy Ψ (interval (ringLength p) 0 (3 * p)) := by
  obtain ⟨S, hS, h⟩ := exists_countable_ringChain
  obtain ⟨t, ht, htS⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ S := by
    by_contra hcon
    push Not at hcon
    have h1 := measure_mono (μ := volume) hcon
    rw [hS.measure_zero, Real.volume_Ioo] at h1
    norm_num at h1
  refine ⟨t, ht, eventually_forall_zeroMode_lt_regionEntropy fun Ψ hΨ hnorm ↦ ?_⟩
  have h1 := h t htS p k hk Ψ hΨ hnorm
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

end Motzkin

/-- **The conjecture fails for generic values of a coupling.** In the chiral Motzkin ring the
nullspace and the symmetries are present for every value of the coupling, and for all but countably
many values every zero mode has extensive entropy. This refutes one reading of the statement for
generic local Hamiltonians in arXiv:2102.13633. It does not decide the reading in which almost all
local Hamiltonians with the two symmetries are considered. -/
theorem ManyBody.not_genericCouplingAreaLawZeroModeConjecture :
    ¬ GenericCouplingAreaLawZeroModeConjecture := by
  intro h
  obtain ⟨J, hJ⟩ := Motzkin.exists_norm_ringMatrix_le
  obtain ⟨S, hS, hent⟩ := Motzkin.exists_countable_ringChain
  have hae := h Motzkin.RingSite (fun p ↦ Motzkin.ringLength (p + 1))
    (fun p ↦ Motzkin.ringMatrix (p + 1)) J 1 Motzkin.ringFlip Motzkin.ringReflect
    (fun p q hpq ↦ by change 6 * (p + 1) + 1 < 6 * (q + 1) + 1; omega) one_pos
    (Equiv.ext Motzkin.ringFlip.left_inv) (Equiv.ext Motzkin.ringReflect.left_inv)
    (fun p ↦ Motzkin.continuous_ringMatrix _) (fun p t ↦ Motzkin.isHermitian_ringMatrix t)
    (fun p t ht ↦ hJ _ t ht.1 ht.2)
    (fun p t _ ↦ by
      rw [one_mul, Real.rpow_natCast]
      exact_mod_cast Motzkin.two_pow_le_finrank_ringChain (p := p + 1) (by omega) t)
    (fun p t ↦ Motzkin.chiral_ringChain (p := p + 1) (by omega) t)
    (fun p t ↦ Motzkin.reflection_ringChain (p := p + 1) (by omega) t)
  have hS0 : ∀ᵐ t : ℝ, t ∉ S := measure_eq_zero_iff_ae_notMem.mp (hS.measure_zero volume)
  -- a good value of the coupling in the unit interval
  obtain ⟨t, ht, hC, htS⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, (∃ C : ℝ, ∀ p, ∃ Ψ ∈ groundSpace
      (Interaction.translationInvariant (Motzkin.ringLength (p + 1))
        (Motzkin.ringMatrix (p + 1) t)).hamiltonian 0, ‖Ψ‖ = 1 ∧ regionEntropy Ψ
          (interval (Motzkin.ringLength (p + 1)) 0 (Motzkin.ringLength (p + 1) / 2)) ≤ C) ∧
      t ∉ S := by
    have hne : (volume.restrict (Set.Icc (0 : ℝ) 1)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]; norm_num
    have : (ae (volume.restrict (Set.Icc (0 : ℝ) 1))).NeBot := ae_neBot.mpr hne
    obtain ⟨t, h1, h2, h3⟩ := Eventually.exists (f := ae (volume.restrict (Set.Icc (0 : ℝ) 1)))
      ((ae_restrict_mem measurableSet_Icc).and
        ((ae_restrict_of_ae hae).and (ae_restrict_of_ae hS0)))
    exact ⟨t, h1, h2 h1, h3⟩
  obtain ⟨C, hC⟩ := hC
  obtain ⟨k, hk⟩ := exists_nat_gt (C / Real.log 2 + 8)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Ψ, hΨ, hnorm, hS⟩ := hC (2 * k)
  rw [show Motzkin.ringLength (2 * k + 1) / 2 = 3 * (2 * k + 1) by
    rw [Motzkin.ringLength]; omega] at hS
  have h1 := hent t htS (2 * k + 1) k le_rfl Ψ hΨ hnorm
  have h2 : C / Real.log 2 < k - 8 := by linarith
  rw [div_lt_iff₀ hlog] at h2
  linarith
