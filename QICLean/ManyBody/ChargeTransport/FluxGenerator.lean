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
that does not depend on the system. Its terms conserve the total charge. The theorem is proved for a
net of observables with localizing expectations, so for spin systems and for lattice fermions with
even interactions.

## Main results

* `ManyBody.exists_localInteraction_regionCharge_sub_localFluctuation` — the generator is the
  Hamiltonian of a charge-conserving interaction with a decay bound.
* `ManyBody.exists_interaction_regionCharge_sub_localFluctuation` — the case of a spin system.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, eq. `Hall G` and property (b) in the proof
  of Theorem `thm: hall`.
-/

@[expose] public section

open Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV uX un uk

/-- **The generator of flux threading.** For a gap parameter `δ`, the constants of a uniformly local
interaction and a bound `m` on the on-site charges there are `C, c > 0` with the following property.
Let the terms of such an interaction `Φ` on an observable net with localizing expectations be
Hermitian and conserve the total charge. For regions `Γ` and `Γ₀`, a set `I` of terms and a cutoff
`l`, the operator `Q_{Γ₀} - K`, with `K` the local fluctuation operator of the terms in `I` and the
region `Γ`, is the Hamiltonian of an interaction with Hermitian terms of nonempty support that
conserve the total charge, with the decay bound `C` for the stretched-exponential decay function of
rate `c` and exponent `1 / 2`. Its terms are observables of every region that contains `Γ₀` and the
neighbourhoods of radius `l` of the supports of the terms in `I`. Bachmann, Bols, De Roeck and
Fraas, arXiv:1810.07351, eq. `Hall G`. -/
theorem exists_localInteraction_regionCharge_sub_localFluctuation {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ Kg m : ℝ) (kg : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {n : Type un}
      [Fintype n] [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
      {E : Finset V → Matrix n n ℂ → Matrix n n ℂ} [IsObservableNet 𝓡 𝓕]
      [IsLocalExpectation 𝓡 𝓕 E] {ι : Type uk} [Fintype ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : LocalInteraction 𝓡 T} {q : V → Matrix n n ℂ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsLocalCharge 𝓡 (onSiteCharge q) → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      ∀ (Γ Γ₀ : Finset V) (I : Finset ι) (l : ℕ),
      ∃ (κ : Type (max uV uk)) (_ : Fintype κ) (S : κ → Finset V) (Ψ : LocalInteraction 𝓡 S),
        (∀ k, (S k).Nonempty) ∧ (∀ k, (Ψ.term k).IsHermitian) ∧
        (∀ k, Commute (Ψ.term k) (regionCharge q Finset.univ)) ∧
        HasDecayBound G S (fun k ↦ ‖Ψ.term k‖) (stretchedDecayFunction c (1 / 2) (kg + 2)) C ∧
        Ψ.hamiltonian = regionCharge q Γ₀ - localFluctuation G Φ (regionCharge q) Γ δ l I ∧
        ∀ D : Finset V, Γ₀ ⊆ D → (∀ i ∈ I, graphNeighborhood G (T i) l ⊆ D) →
          ∀ k, Ψ.term k ∈ 𝓡 D := by
  obtain ⟨C₀, c, hC₀, hc, hloc⟩ :=
    exists_norm_spectralFlowGenerator_sub_graphNeighborhood_le.{uV, un, uk} le_rfl hδ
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
  set M : ℝ := 2 * 2 ^ vR * |m| with hM
  refine ⟨|m| + C₁ * (M * |b₀|) + 1, c / 4, by positivity, by positivity, ?_⟩
  intro V _ _ n _ _ 𝓡 𝓕 E _ _ ι _ T G Φ q hΦ hHerm hq hm hcons Γ Γ₀ I l
  classical
  have hH := LocalInteraction.isHermitian_hamiltonian hHerm
  have hu {D : Finset V} {B : Matrix n n ℂ} (hB : B ∈ 𝓡 D) : B ∈ 𝓡 Finset.univ :=
    IsLocalNet.mono (Finset.subset_univ D) hB
  have hqQ : regionCharge q = totalCharge (onSiteCharge q) :=
    funext fun D ↦ (totalCharge_onSiteCharge q D).symm
  have hqv (v : V) : q v = onSiteCharge q {v} := (onSiteCharge_singleton q v).symm
  have hqmem (v : V) : q v ∈ 𝓡 {v} := hqv v ▸ hq.mem {v}
  have hqcomm (v : V) : Commute (q v) (regionCharge q Finset.univ) :=
    Commute.sum_right _ _ _ fun w _ ↦ by rw [hqv v, hqv w]; exact hq.commute _ _
  have hQcomm (D : Finset V) : Commute (regionCharge q D) (regionCharge q Finset.univ) :=
    Commute.sum_left _ _ _ fun v _ ↦ hqcomm v
  have hR0 := hasChargeRange_onSiteCharge G q
  -- the current of the terms in `I`, and zero for the others
  set J : ι → Matrix n n ℂ := fun i ↦
    if i ∈ I then chargeCurrent Φ (regionCharge q) Γ i else 0 with hJ
  have hJmem (i : ι) : J i ∈ 𝓡 (T i) := by
    simp only [hJ, hqQ]
    split_ifs
    · simpa using chargeCurrent_totalCharge_mem (Φ := Φ) hq hR0 Γ i
    · exact zero_mem _
  have hJcomm (i : ι) : Commute (J i) (regionCharge q Finset.univ) := by
    simp only [hJ]
    split_ifs
    · exact (((hcons i).mul_left (hQcomm Γ)).sub_left ((hQcomm Γ).mul_left (hcons i))).smul_left _
    · exact Commute.zero_left _
  have hJh (i : ι) : (J i).IsHermitian := by
    simp only [hJ, hqQ]
    split_ifs
    · exact isHermitian_chargeCurrent hHerm (hq.isHermitian_totalCharge Γ) i
    · exact isHermitian_zero
  have hJn (i : ι) : ‖J i‖ ≤ M * ‖Φ.term i‖ := by
    simp only [hJ, hqQ]
    split_ifs
    · refine (norm_chargeCurrent_totalCharge_le (Φ := Φ) hq hR0 (norm_onSiteCharge_le hm) Γ
        i).trans ?_
      rw [graphNeighborhood_zero, hM]
      gcongr
      exacts [one_le_two, hΦ.card_le i]
    · rw [norm_zero]
      positivity
  set A : ι → Matrix n n ℂ := fun i ↦ spectralFlowGenerator 1 δ Φ.hamiltonian (J i) with hA
  have hA0 (i : ι) (hi : i ∉ I) : A i = 0 := by
    simp [hA, hJ, hi, spectralFlowGenerator, heisenbergEvolution]
  have hAmem (i : ι) : A i ∈ 𝓡 Finset.univ := spectralFlowGenerator_mem _ _ _
    (Φ.hamiltonian_mem inferInstance fun _ ↦ Finset.subset_univ _) (hu (hJmem i))
  let Ψ : LocalInteraction 𝓡 (Sum.elim (fun v : V ↦ ({v} : Finset V))
      fun k : ι × Fin (l + 1) ↦ graphNeighborhood G (T k.1) (k.2 : ℕ)) :=
    { term := Sum.elim (fun v ↦ if v ∈ Γ₀ then q v else 0)
        fun k ↦ -regionShell E G (T k.1) (A k.1) k.2
      mem
        | .inl v => by
          change (if v ∈ Γ₀ then q v else 0) ∈ 𝓡 {v}
          split_ifs
          exacts [hqmem v, zero_mem _]
        | .inr k => neg_mem (regionShell_mem G _ _ (hAmem k.1)) }
  refine ⟨V ⊕ (ι × Fin (l + 1)), inferInstance, _, Ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | k)
    · exact Finset.singleton_nonempty v
    · exact (hΦ.nonempty k.1).mono subset_graphNeighborhood
  · rintro (v | k)
    · change (if v ∈ Γ₀ then q v else 0).IsHermitian
      split_ifs
      exacts [hqv v ▸ hq.isHermitian {v}, isHermitian_zero]
    · exact (isHermitian_regionShell (𝓡 := 𝓡) _ _
        (isHermitian_spectralFlowGenerator 1 δ hH (hJh k.1)) k.2).neg
  · rintro (v | k)
    · change Commute (if v ∈ Γ₀ then q v else 0) _
      split_ifs
      exacts [hqcomm v, Commute.zero_left _]
    · exact (commute_regionShell_regionCharge (E := E) hq G _ (hAmem k.1)
        (commute_spectralFlowGenerator le_rfl hδ hH
          (Commute.sum_right _ _ _ fun i _ ↦ (hcons i).symm) (hJcomm k.1).symm).symm k.2).neg_left
  · have h1 : HasDecayBound G (fun v : V ↦ ({v} : Finset V)) (fun v ↦ ‖Ψ.term (.inl v)‖)
        (stretchedDecayFunction (c / 4) (1 / 2) (kg + 2)) (|m| + 1) :=
      hasDecayBound_singleton (by positivity) (stretchedDecayFunction_nonneg _ _ _)
        (by simpa using (stretchedDecayFunction_natCast (c / 4) (1 / 2) (kg + 2) 0).ge) fun v ↦ by
          change ‖if v ∈ Γ₀ then q v else 0‖ ≤ |m| + 1
          split_ifs
          · linarith [hm v, le_abs_self m]
          · rw [norm_zero]
            positivity
    have h2 : HasDecayBound G (fun k : ι × Fin (l + 1) ↦ graphNeighborhood G (T k.1) (k.2 : ℕ))
        (fun k ↦ ‖Ψ.term (.inr k)‖) (stretchedDecayFunction (c / 4) (1 / 2) (kg + 2))
        (C₁ * (M * |b₀|)) := by
      refine hdec G hΦ.card_sphere_le hΦ.edist_le (fun i ↦ M * ‖Φ.term i‖) _
        (fun i ↦ by positivity) (fun x ↦ ?_) _ _ fun k ↦ ?_
      · rw [← Finset.mul_sum]
        gcongr
        exact (hΦ.sum_norm_le x).trans (le_abs_self b₀)
      · refine (norm_neg _).trans_le ((norm_regionShell_le (𝓡 := 𝓡) (a := W * ‖J k.1‖)
          (K := ‖J k.1‖ * C₀) (by positivity) hc.le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          (norm_spectralFlowGenerator_le le_rfl hδ hH _) (fun r ↦ by
            have h := hloc G Φ hΦ hHerm (T k.1) (hΦ.card_le k.1) _ (hJmem k.1) r
            rw [hhalf] at h
            exact h.trans_eq (mul_assoc _ _ _).symm) k.2).trans ?_)
        calc _ = ‖J k.1‖ * ((W + 2 * C₀ * Real.exp c) *
              Real.exp (-(c * ((k.2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)))) := by ring
          _ ≤ _ := by gcongr; exact hJn k.1
    convert h1.sumElim h2 using 1
    · ext k; cases k <;> rfl
    · ring
  · have h1 : ∑ v, Ψ.term (.inl v) = regionCharge q Γ₀ := by
      simp [Ψ, regionCharge]
    have h2 : ∑ k, Ψ.term (.inr k) = -localFluctuation G Φ (regionCharge q) Γ δ l I := by
      calc _ = ∑ i, ∑ r : Fin (l + 1), -regionShell E G (T i) (A i) r := Fintype.sum_prod_type _
        _ = -∑ i, E (graphNeighborhood G (T i) l) (A i) := by
            simp only [Finset.sum_neg_distrib, Fin.sum_univ_eq_sum_range, sum_regionShell]
        _ = _ := by
            rw [localFluctuation, ← Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
              rw [hA0 i hi, (IsLocalExpectation.isLinearMap (region := 𝓡) _).map_zero]]
            refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
            simp only [hA, hJ, ite_eq_left hi]
    rw [LocalInteraction.hamiltonian, Fintype.sum_sum_type, h1, h2, sub_eq_add_neg]
  · rintro D hΓ hI (v | k)
    · change (if v ∈ Γ₀ then q v else 0) ∈ 𝓡 D
      split_ifs with hv
      · exact IsLocalNet.mono (Finset.singleton_subset_iff.mpr (hΓ hv)) (hqmem v)
      · exact zero_mem _
    · by_cases hi : k.1 ∈ I
      · exact IsLocalNet.mono ((graphNeighborhood_mono G _
          (Nat.lt_succ_iff.mp k.2.isLt)).trans (hI _ hi)) (Ψ.mem (.inr k))
      · obtain ⟨i, r⟩ := k
        have h0 (D : Finset V) : E D 0 = 0 :=
          (IsLocalExpectation.isLinearMap (region := 𝓡) D).map_zero
        change -regionShell E G (T i) (A i) r ∈ 𝓡 D
        rw [hA0 i hi]
        cases (r : ℕ) <;> simp [regionShell, h0]

/-- **The generator of flux threading for a spin system**: the case of
`exists_localInteraction_regionCharge_sub_localFluctuation` for the supported operators. Bachmann,
Bols, De Roeck and Fraas, arXiv:1810.07351, eq. `Hall G`. -/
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
  obtain ⟨C, c, hC, hc, h⟩ :=
    exists_localInteraction_regionCharge_sub_localFluctuation.{uV, max uV uX, uk} hδ R vR b₀ Kg m kg
  exact ⟨C, c, hC, hc, fun hΦ hHerm hq ↦ h hΦ hHerm hq.isLocalCharge⟩

end ManyBody
