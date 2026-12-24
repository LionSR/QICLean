/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Fluctuations
public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.Analysis.FilterFunction.FlowKernel
import QICLean.ManyBody.ChargeTransport.ConservedShells
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.DecayFunction.Perturbation
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.ManyBody.Dynamics.InteractionOperations
import QICLean.ManyBody.Dynamics.RegionShell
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
    Commute (chargeCurrent Φ q Γ i) (regionCharge q Finset.univ) := by
  have h := hq.commute_regionCharge Γ Finset.univ
  exact ((hcons.mul_left h).sub_left (h.mul_left hcons)).smul_left _

end Charge

universe uV uX uk

/-- **The generator of flux threading.** For a gap parameter `δ`, the constants of a uniformly local
interaction and a bound `m` on the on-site charges there are `C, c > 0` with the following property.
Let the terms of such an interaction `Φ` be Hermitian and conserve the total charge. For regions
`Γ` and `Γ₀`, a set `I` of terms and a cutoff `l ≤ |V|`, the operator `Q_{Γ₀} - K`, with `K` the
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
      ∀ (Γ Γ₀ : Finset V) (I : Finset ι) {l : ℕ}, l ≤ Fintype.card V →
      ∃ (κ : Type (max uV uk)) (_ : Fintype κ) (S : κ → Finset V) (Ψ : Interaction X S),
        (∀ k, (S k).Nonempty) ∧ (∀ k, (Ψ.term k).IsHermitian) ∧
        (∀ k, Commute (Ψ.term k) (regionCharge q Finset.univ)) ∧
        HasDecayBound G S (fun k ↦ ‖Ψ.term k‖) (stretchedDecayFunction c (1 / 2) (kg + 2)) C ∧
        Ψ.hamiltonian = regionCharge q Γ₀ - localFluctuation G Φ q Γ δ l I ∧
        ∀ D : Finset V, Γ₀ ⊆ D → (∀ i ∈ I, graphNeighborhood G (T i) l ⊆ D) →
          ∀ k, Ψ.term k ∈ supportedOperators X D := by
  obtain ⟨C₀, c, hC₀, hc, hloc⟩ :=
    exists_norm_spectralFlowGenerator_sub_graphNeighborhood_le.{uV, uX, uk} le_rfl hδ R vR b₀ Kg kg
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
  intro V _ _ X _ _ ι _ T G Φ q hΦ hHerm hq hm hcons Γ Γ₀ I l hl
  classical
  have hH := Φ.isHermitian_hamiltonian hHerm
  set A : ι → Matrix (Config X) (Config X) ℂ := fun i ↦
    spectralFlowGenerator 1 δ Φ.hamiltonian (chargeCurrent Φ q Γ i) with hA
  have hAherm (i : ι) : (A i).IsHermitian :=
    isHermitian_spectralFlowGenerator 1 δ hH (isHermitian_chargeCurrent hHerm hq Γ i)
  have hAcomm (i : ι) : Commute (A i) (regionCharge q Finset.univ) :=
    (commute_spectralFlowGenerator le_rfl hδ hH
      (Commute.sum_right _ _ _ fun i _ ↦ (hcons i).symm)
      (commute_chargeCurrent hq (hcons i) Γ).symm).symm
  let Θ : Interaction X (fun v : V ↦ ({v} : Finset V)) := { term := q, mem := hq.mem }
  let Ψ₀ := shellInteraction G T A
  let Ψ₁ := (-1 : ℝ) • Ψ₀.restrict fun k ↦ k.1 ∈ I ∧ (k.2 : ℕ) ≤ l
  have hterm (P : Matrix (Config X) (Config X) ℂ → Prop) (h0 : P 0) (hP : ∀ B, P B → P (-B))
      (h : ∀ i ∈ I, ∀ r ≤ l, P (regionShell G (T i) (A i) r)) (k) : P (Ψ₁.term k) := by
    have h1 : Ψ₁.term k = -(Ψ₀.restrict fun k ↦ k.1 ∈ I ∧ (k.2 : ℕ) ≤ l).term k := by
      rw [Interaction.smul_term, neg_smul, one_smul]
    rw [h1]
    refine hP _ ?_
    rw [Interaction.restrict_term]
    split_ifs with hk
    · exact h _ hk.1 _ hk.2
    · exact h0
  refine ⟨V ⊕ (ι × Fin (Fintype.card V + 1)), inferInstance, _, (Θ.restrict (· ∈ Γ₀)).append Ψ₁,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | k)
    · exact Finset.singleton_nonempty v
    · obtain ⟨x, hx⟩ := hΦ.nonempty k.1
      exact ⟨x, subset_graphNeighborhood hx⟩
  · exact Interaction.forall_append_term
      (fun v ↦ Interaction.isHermitian_restrict_term (hq.isHermitian v))
      (hterm _ isHermitian_zero (fun B hB ↦ hB.neg) fun i _ r _ ↦
        isHermitian_regionShell _ _ (hAherm i) r)
  · refine Interaction.forall_append_term
      (P := fun B ↦ Commute B (regionCharge q Finset.univ)) (fun v ↦ ?_)
      (hterm (fun B ↦ Commute B (regionCharge q Finset.univ)) (Commute.zero_left _)
        (fun B hB ↦ hB.neg_left) fun i _ r _ ↦
        commute_regionShell_regionCharge hq G _ (hAcomm i) r)
    exact Interaction.forall_restrict_term
      (P := fun B ↦ Commute B (regionCharge q Finset.univ)) (Commute.zero_left _)
      (Commute.sum_right _ _ _ fun w _ ↦ hq.commute v w)
  · have h1 : HasDecayBound G (fun v : V ↦ ({v} : Finset V))
        (fun v ↦ ‖(Θ.restrict (· ∈ Γ₀)).term v‖) (stretchedDecayFunction (c / 4) (1 / 2) (kg + 2))
        (|m| + 1) := fun x y ↦ by
      have hF := stretchedDecayFunction_nonneg (c / 4) (1 / 2) (kg + 2) (G.edist x y)
      by_cases hxy : x = y
      · subst hxy
        have h2 : (Finset.univ.filter fun v : V ↦ x ∈ ({v} : Finset V) ∧ x ∈ ({v} : Finset V)) =
            {x} := by ext v; simp [eq_comm]
        rw [h2, Finset.sum_singleton, SimpleGraph.edist_self]
        have h3 : stretchedDecayFunction (c / 4) (1 / 2) (kg + 2) 0 = 1 := by
          have := stretchedDecayFunction_natCast (c / 4) (1 / 2) (kg + 2) 0
          simpa using this
        rw [h3, mul_one]
        exact (Interaction.norm_restrict_term_le Θ _ x).trans
          (((hm x).trans (le_abs_self m)).trans (by linarith))
      · rw [Finset.sum_eq_zero fun v hv ↦ ?_]
        · positivity
        · obtain ⟨-, h4, h5⟩ := Finset.mem_filter.mp hv
          rw [Finset.mem_singleton] at h4 h5
          exact absurd (h4.trans h5.symm) hxy
    have h2 : HasDecayBound G (fun k : ι × Fin (Fintype.card V + 1) ↦
        graphNeighborhood G (T k.1) (k.2 : ℕ)) (fun k ↦ ‖Ψ₁.term k‖)
        (stretchedDecayFunction (c / 4) (1 / 2) (kg + 2)) (C₁ * (2 * vR * |m| * |b₀|)) := by
      refine hdec G hΦ.card_sphere_le hΦ.edist_le (fun i ↦ 2 * vR * |m| * ‖Φ.term i‖) _
        (fun i ↦ by positivity) (fun x ↦ ?_) _ _ fun k ↦ ?_
      · rw [← Finset.mul_sum]
        gcongr
        exact (hΦ.sum_norm_le x).trans (le_abs_self b₀)
      · have hJ := norm_chargeCurrent_le (Φ := Φ) hq (fun v ↦ (hm v).trans (le_abs_self m))
          (abs_nonneg m) (hΦ.card_le k.1) Γ
        have h3 := norm_regionShell_le (G := G) (S := T k.1) (A := A k.1)
          (a := W * ‖chargeCurrent Φ q Γ k.1‖) (K := ‖chargeCurrent Φ q Γ k.1‖ * C₀)
          (by positivity) hc.le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          (norm_spectralFlowGenerator_le le_rfl hδ hH _) (fun r ↦ by
            have h := hloc G Φ hΦ hHerm (T k.1) (hΦ.card_le k.1) _
              (chargeCurrent_mem (Φ := Φ) hq Γ k.1) r
            rw [hhalf] at h
            exact h.trans_eq (mul_assoc _ _ _).symm) k.2
        calc ‖Ψ₁.term k‖ ≤ ‖regionShell G (T k.1) (A k.1) k.2‖ := by
              rw [Interaction.norm_smul_term, abs_neg, abs_one, one_mul]
              exact Interaction.norm_restrict_term_le Ψ₀ _ k
          _ ≤ _ := h3
          _ = ‖chargeCurrent Φ q Γ k.1‖ * ((W + 2 * C₀ * Real.exp c) *
              Real.exp (-(c * ((k.2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)))) := by ring
          _ ≤ _ := by gcongr
    have h3 := h1.sumElim h2
    convert h3 using 1
    · ext k; cases k <;> rfl
    · ring
  · rw [Interaction.hamiltonian_append, sub_eq_add_neg]
    congr 1
    · rw [Interaction.hamiltonian_restrict, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rfl
    · rw [Interaction.hamiltonian_smul, neg_smul, one_smul, LocalInteraction.hamiltonian,
        Fintype.sum_prod_type, localFluctuation]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ Finset.sum_eq_zero fun r _ ↦
        Interaction.restrict_term_of_neg fun h ↦ hi h.1]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      let f : ℕ → Matrix (Config X) (Config X) ℂ := fun r ↦
        if r ≤ l then regionShell G (T i) (A i) r else 0
      calc _ = ∑ r : Fin (Fintype.card V + 1), f r := Finset.sum_congr rfl fun r _ ↦ by
            by_cases hr : (r : ℕ) ≤ l <;> simp [f, hi, hr, Ψ₀, shellInteraction_term]
        _ = ∑ r ∈ Finset.range (Fintype.card V + 1), f r := Fin.sum_univ_eq_sum_range f _
        _ = ∑ r ∈ Finset.range (l + 1), f r :=
            (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl)) fun r _ hr ↦
              ite_eq_right fun h ↦ hr (Finset.mem_range.mpr (by omega))).symm
        _ = ∑ r ∈ Finset.range (l + 1), regionShell G (T i) (A i) r :=
            Finset.sum_congr rfl fun r hr ↦ ite_eq_left (by have := Finset.mem_range.mp hr; omega)
        _ = _ := sum_regionShell _ _ _ _
  · intro D hΓ hI
    refine Interaction.forall_append_term (P := fun B ↦ B ∈ supportedOperators X D) (fun v ↦ ?_)
      (hterm _ (zero_mem _) (fun B hB ↦ neg_mem hB) fun i hi r hr ↦
        supportedOperators_mono ((graphNeighborhood_mono G _ hr).trans (hI i hi))
          (regionShell_mem_supportedOperators _ _ _ r))
    by_cases hv : v ∈ Γ₀
    · rw [Interaction.restrict_term_of_pos hv]
      exact supportedOperators_mono (Finset.singleton_subset_iff.mpr (hΓ hv)) (hq.mem v)
    · rw [Interaction.restrict_term_of_neg hv]
      exact zero_mem _

end ManyBody
