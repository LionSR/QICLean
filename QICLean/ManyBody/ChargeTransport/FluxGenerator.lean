/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Fluctuations
public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.ManyBody.ChargeTransport.ConservedShells
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.DecayFunction.Perturbation
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Locality

/-!
# The generator of flux threading as an interaction

The operator `G = Q_{Γ₀} - K`, with `K` a local fluctuation operator, generates the threading of a
flux through the system. It is the Hamiltonian of an interaction whose terms are the on-site charges
and the shells of the operators in `K`, and this interaction has a stretched-exponential decay bound
that does not depend on the system. Its terms conserve the total charge.

## Main results

* `ManyBody.exists_interaction_regionCharge_sub_localFluctuation` — the generator is the Hamiltonian
  of a charge-conserving interaction with a decay bound.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, eq. `Hall G` and property (b) in the proof
  of Theorem `thm: hall`.
-/

@[expose] public section

open Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section Charge

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T}
  {q : V → Matrix (Config X) (Config X) ℂ}

/-- The currents of charge-conserving terms conserve the total charge. -/
theorem commute_chargeCurrent (hq : IsOnSiteCharge q) {i : ι}
    (hcons : Commute (Φ.term i) (regionCharge q Finset.univ)) (Γ : Finset V) :
    Commute (chargeCurrent Φ (regionCharge q) Γ i) (regionCharge q Finset.univ) := by
  have h := hq.commute_regionCharge Γ Finset.univ
  exact ((hcons.mul_left h).sub_left (h.mul_left hcons)).smul_left _

end Charge

universe uV uX uk

/-- **The generator of flux threading.** For a gap parameter `δ`, the constants of a uniformly local
interaction and a bound `m` on the on-site charges there are `C, c > 0` with the following property.
Let the terms of such an interaction `Φ` be Hermitian and conserve the total charge. For regions
`Γ` and `Γ₀`, a set `I` of terms and a cutoff `l`, the operator `Q_{Γ₀} - K`, with `K` the
local fluctuation operator of the terms in `I` and the region `Γ`, is the Hamiltonian of an
interaction with Hermitian terms of nonempty support that conserve the total charge, with the
decay bound `C` for the stretched-exponential decay function of rate `c` and exponent `1 / 2`. Its
terms are supported on every region that contains `Γ₀` and the neighbourhoods of radius `l` of the
supports of the terms in `I`. Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, eq. `Hall G`. -/
theorem exists_interaction_regionCharge_sub_localFluctuation {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ Kg m : ℝ) (kg : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : Interaction X T}
      {q : V → Matrix (Config X) (Config X) ℂ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      ∀ (Γ Γ₀ : Finset V) (I : Finset ι) (l : ℕ),
      ∃ (κ : Type (max uV uk)) (_ : Fintype κ) (S : κ → Finset V) (Ψ : Interaction X S),
        (∀ k, (S k).Nonempty) ∧ (∀ k, (Ψ.term k).IsHermitian) ∧
        (∀ k, Commute (Ψ.term k) (regionCharge q Finset.univ)) ∧
        HasDecayBound G S (fun k ↦ ‖Ψ.term k‖) (stretchedDecayFunction c (1 / 2) (kg + 2)) C ∧
        Ψ.hamiltonian = regionCharge q Γ₀ - localFluctuation G Φ (regionCharge q) Γ δ l I ∧
        ∀ D : Finset V, Γ₀ ⊆ D → (∀ i ∈ I, graphNeighborhood G (T i) l ⊆ D) →
          ∀ k, Ψ.term k ∈ supportedOperators X D := by
  obtain ⟨C₀, c, hC₀, hc, hloc⟩ :=
    exists_norm_spectralFlowGenerator_sub_graphNeighborhood_le.{uV, max uV uX, uk} le_rfl hδ
      R vR b₀ Kg kg
  set W : ℝ := ∫ t, |spectralFlowKernel 1 δ t| with hW
  have hW0 : 0 ≤ W := MeasureTheory.integral_nonneg fun t ↦ abs_nonneg _
  have hhalf : ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1) = 1 / 2 := by norm_num
  have hrate : (2 : ℝ) ^ (1 / 2 : ℝ) * (c / 4) < c := by
    calc (2 : ℝ) ^ (1 / 2 : ℝ) * (c / 4) ≤ 2 * (c / 4) := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
            (Real.rpow_one 2)
      _ < c := by linarith
  obtain ⟨C₁, hC₁, hdec⟩ := exists_hasDecayBound_graphNeighborhood.{uV, uk} Kg kg R
    (C₀ := W + 2 * C₀ * Real.exp c) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (by positivity : 0 ≤ c / 4) hrate
  refine ⟨|m| + C₁ * (2 * vR * |m| * |b₀|) + 1, c / 4, by positivity, by positivity, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ q hΦ hHerm hq hm hcons Γ Γ₀ I l
  classical
  have hH := Φ.isHermitian_hamiltonian hHerm
  -- the current of the terms in `I`, and zero for the others
  set J : ι → Matrix (Config X) (Config X) ℂ :=
    chargeCurrent (Φ.restrict (· ∈ I)) (regionCharge q) Γ with hJ
  have hJ0 (i : ι) (hi : i ∉ I) : J i = 0 := by
    simp [hJ, chargeCurrent, Interaction.restrict_term_of_neg hi]
  have hJcomm (i : ι) : Commute (J i) (regionCharge q Finset.univ) :=
    commute_chargeCurrent hq (Interaction.forall_restrict_term
      (P := fun B ↦ Commute B (regionCharge q Finset.univ)) (Commute.zero_left _) (hcons i)) Γ
  have hJn (i : ι) : ‖J i‖ ≤ 2 * vR * |m| * ‖Φ.term i‖ :=
    (norm_chargeCurrent_le hq (fun v ↦ (hm v).trans (le_abs_self m)) (abs_nonneg m) (hΦ.card_le i)
      Γ).trans (by gcongr; exact Interaction.norm_restrict_term_le Φ _ i)
  set A : ι → Matrix (Config X) (Config X) ℂ := fun i ↦
    spectralFlowGenerator 1 δ Φ.hamiltonian (J i) with hA
  have hA0 (i : ι) (hi : i ∉ I) : A i = 0 := by
    simp [hA, hJ0 i hi, spectralFlowGenerator, heisenbergEvolution]
  let Θ : Interaction X (fun v : V ↦ ({v} : Finset V)) := { term := q, mem := hq.mem }
  let Ψ₁ : Interaction X (fun k : ι × Fin (l + 1) ↦ graphNeighborhood G (T k.1) (k.2 : ℕ)) :=
    { term := fun k ↦ -regionShell G (T k.1) (A k.1) k.2
      mem := fun k ↦ neg_mem (regionShell_mem_supportedOperators _ _ _ _) }
  refine ⟨V ⊕ (ι × Fin (l + 1)), inferInstance, _, (Θ.restrict (· ∈ Γ₀)).append Ψ₁,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | k)
    · exact Finset.singleton_nonempty v
    · exact (hΦ.nonempty k.1).mono subset_graphNeighborhood
  · exact Interaction.forall_append_term
      (fun v ↦ Interaction.isHermitian_restrict_term (hq.isHermitian v))
      fun k ↦ (isHermitian_regionShell _ _ (isHermitian_spectralFlowGenerator 1 δ hH
        (isHermitian_chargeCurrent (fun i ↦ Interaction.isHermitian_restrict_term (hHerm i))
          (hq.isHermitian_regionCharge Γ) k.1)) k.2).neg
  · exact Interaction.forall_append_term (P := fun B ↦ Commute B (regionCharge q Finset.univ))
      (fun v ↦ Interaction.forall_restrict_term
        (P := fun B ↦ Commute B (regionCharge q Finset.univ)) (Commute.zero_left _)
        (Commute.sum_right _ _ _ fun w _ ↦ hq.commute v w))
      fun k ↦ (commute_regionShell_regionCharge hq G _ (commute_spectralFlowGenerator le_rfl hδ hH
        (Commute.sum_right _ _ _ fun i _ ↦ (hcons i).symm) (hJcomm k.1).symm).symm k.2).neg_left
  · have h1 : HasDecayBound G (fun v : V ↦ ({v} : Finset V))
        (fun v ↦ ‖(Θ.restrict (· ∈ Γ₀)).term v‖) (stretchedDecayFunction (c / 4) (1 / 2) (kg + 2))
        (|m| + 1) :=
      hasDecayBound_singleton (by positivity) (stretchedDecayFunction_nonneg _ _ _)
        (by simpa using (stretchedDecayFunction_natCast (c / 4) (1 / 2) (kg + 2) 0).ge) fun v ↦
        ((Interaction.norm_restrict_term_le Θ _ v).trans ((hm v).trans (le_abs_self m))).trans
          (le_add_of_nonneg_right zero_le_one)
    have h2 : HasDecayBound G (fun k : ι × Fin (l + 1) ↦ graphNeighborhood G (T k.1) (k.2 : ℕ))
        (fun k ↦ ‖Ψ₁.term k‖) (stretchedDecayFunction (c / 4) (1 / 2) (kg + 2))
        (C₁ * (2 * vR * |m| * |b₀|)) := by
      refine hdec G hΦ.card_sphere_le hΦ.edist_le (fun i ↦ 2 * vR * |m| * ‖Φ.term i‖) _
        (fun i ↦ by positivity) (fun x ↦ ?_) _ _ fun k ↦ ?_
      · rw [← Finset.mul_sum]
        gcongr
        exact (hΦ.sum_norm_le x).trans (le_abs_self b₀)
      · refine (norm_neg _).trans_le ((norm_regionShell_le (a := W * ‖J k.1‖) (K := ‖J k.1‖ * C₀)
          (by positivity) hc.le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          (norm_spectralFlowGenerator_le le_rfl hδ hH _) (fun r ↦ by
            have h := hloc G Φ hΦ hHerm (T k.1) (hΦ.card_le k.1) _
              (chargeCurrent_mem (Φ := Φ.restrict (· ∈ I)) hq Γ k.1) r
            rw [hhalf] at h
            exact h.trans_eq (mul_assoc _ _ _).symm) k.2).trans ?_)
        calc _ = ‖J k.1‖ * ((W + 2 * C₀ * Real.exp c) *
              Real.exp (-(c * ((k.2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)))) := by ring
          _ ≤ _ := by gcongr; exact hJn k.1
    convert h1.sumElim h2 using 1
    · ext k; cases k <;> rfl
    · ring
  · rw [Interaction.hamiltonian_append, Interaction.hamiltonian_restrict,
      Finset.filter_mem_eq_inter, Finset.univ_inter, sub_eq_add_neg]
    congr 1
    calc Ψ₁.hamiltonian = ∑ i, ∑ r : Fin (l + 1), -regionShell G (T i) (A i) r :=
          Fintype.sum_prod_type _
      _ = -∑ i, regionExpectation (graphNeighborhood G (T i) l) (A i) := by
          simp only [Finset.sum_neg_distrib, Fin.sum_univ_eq_sum_range, sum_regionShell]
      _ = _ := by
          rw [localFluctuation, ← Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
            rw [hA0 i hi, regionExpectation_zero]]
          refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
          simp only [hA, hJ, chargeCurrent, Interaction.restrict_term_of_pos hi]
  · intro D hΓ hI
    refine Interaction.forall_append_term (P := fun B ↦ B ∈ supportedOperators X D) (fun v ↦ ?_)
      fun k ↦ ?_
    · by_cases hv : v ∈ Γ₀
      · rw [Interaction.restrict_term_of_pos hv]
        exact supportedOperators_mono (Finset.singleton_subset_iff.mpr (hΓ hv)) (hq.mem v)
      · rw [Interaction.restrict_term_of_neg hv]
        exact zero_mem _
    · by_cases hi : k.1 ∈ I
      · exact supportedOperators_mono ((graphNeighborhood_mono G _
          (Nat.lt_succ_iff.mp k.2.isLt)).trans (hI _ hi)) (Ψ₁.mem k)
      · have h0 : Ψ₁.term k = 0 := by
          obtain ⟨i, r⟩ := k
          change -regionShell G (T i) (A i) r = 0
          rw [hA0 i hi]
          cases (r : ℕ) <;> simp [regionShell, regionExpectation_zero]
        rw [h0]
        exact zero_mem _

end ManyBody
