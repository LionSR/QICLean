/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
public import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.FlowInteraction
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Unitary

/-!
# Quasi-local spectral flow along a gapped path

Let `H(s)`, `0 ≤ s ≤ 1`, be a continuously differentiable path of Hamiltonians of bounded range on
finite graphs, and let `P(s)` be a continuous family of spectral projections whose energies stay at
distance at least `δ` from the rest of the spectrum. Then `P(s) = U(s) P(0) U(s)ᴴ` with unitaries
`U(s)` that are quasi-local: `U(s)ᴴ A U(s)` is approximated on the neighbourhoods of the support of
`A` with a stretched-exponential error. The constants depend on `δ`, on the parameters of the
interactions and on the growth of the graph, and not on the number of sites. A matrix that commutes
with the whole path commutes with the flow.

The unitaries are the evolution of the interaction of
`ManyBody.exists_interaction_spectralFlowGenerator`, to which the propagation bound for interactions
with decaying tails applies.

## Main results

* `ManyBody.exists_quasilocal_spectralFlow` — the flow, its locality and its symmetry.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Theorem `thm:lrbpe`.
-/

public section

open Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV uX uk

/-- **Gapped ground states along a path are related by a quasi-local evolution.** Bachmann,
Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Theorem `thm:lrbpe`, on finite graphs. As in the
source, the norms of the terms of the derivative are bounded uniformly along the path before they
are summed over the terms at a site. The last clause says that symmetries of the path are symmetries
of the flow. -/
theorem exists_quasilocal_spectralFlow {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ) (b₀ b₁ Kg : ℝ) (kg : ℕ) :
    ∃ C c α : ℝ, 0 < C ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ Φ' : ℝ → Interaction X T) (β : ι → ℝ)
        (P : ℝ → Matrix (Config X) (Config X) ℂ),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, IsUniformlyLocal G (Φ s) R vR b₀ Kg kg ∧
          (∀ i, ((Φ s).term i).IsHermitian) ∧ (∀ i, ‖(Φ' s).term i‖ ≤ β i) ∧
          (∀ i, HasDerivWithinAt (fun s ↦ (Φ s).term i) ((Φ' s).term i) (Set.Icc 0 1) s) ∧
          IsSpectralPatch (Φ s).hamiltonian (P s) δ) →
        (∀ x, ∑ i with x ∈ T i, β i ≤ b₁) →
        (∀ i, ContinuousOn (fun s ↦ (Φ' s).term i) (Set.Icc 0 1)) →
        ContinuousOn P (Set.Icc 0 1) →
        ∃ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, U s ∈ unitaryGroup (Config X) ℂ ∧ P s = U s * P 0 * (U s)ᴴ ∧
            ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
              ‖(U s)ᴴ * A * U s -
                  regionExpectation (graphNeighborhood G S l) ((U s)ᴴ * A * U s)‖ ≤
                ‖A‖ * S.card * (C * Real.exp (-(c * (l : ℝ) ^ α)))) ∧
          ∀ Q : Matrix (Config X) (Config X) ℂ,
            (∀ s ∈ Set.Icc (0 : ℝ) 1, Commute Q (Φ s).hamiltonian) →
            ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute Q (U s) := by
  set α : ℝ := ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1) with hαdef
  have hα : 0 < α := kernelExponent_pos le_rfl
  have hα1 : α ≤ 1 := kernelExponent_le_one 1
  obtain ⟨C₁, c₁, hC₁, hc₁, hgen⟩ :=
    exists_interaction_spectralFlowGenerator.{uV, uX, uk} (p := 1) le_rfl hδ R vR b₀ Kg kg
  have hrate : (2 : ℝ) ^ α * (c₁ / 4) < c₁ := by
    have : (2 : ℝ) ^ α ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2)
    calc (2 : ℝ) ^ α * (c₁ / 4) ≤ 2 * (c₁ / 4) := by gcongr
      _ < c₁ := by linarith
  obtain ⟨C₂, hC₂, hdec⟩ := exists_hasDecayBound_graphNeighborhood.{uV, uk} Kg kg R hC₁.le hα hα1
    (by positivity : 0 ≤ c₁ / 4) hrate
  obtain ⟨C₃, hC₃, hloc⟩ := exists_norm_propagator_sub_regionExpectation_le.{uV, uX, uk} Kg kg
    (C₂ * |b₁|) (by positivity : 0 < c₁ / 4) hα hα1
  refine ⟨(C₂ * |b₁| + 1) * C₃, c₁ / 4, α, by positivity, by positivity, hα, hα1, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ Φ' β P hI hβ hΦ'c hPc
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hG := (hI 0 h0).1.card_sphere_le
  have hΦ'h (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (i : ι) : ((Φ' s).term i).IsHermitian := by
    have h := (hI s hs).2.2.2.1 i
    exact (uniqueDiffOn_Icc one_pos s hs).eq_deriv _
      (h.star.congr_of_mem (fun r hr ↦ ((hI r hr).2.1 i).eq.symm) hs) h
  have hH (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) : (Φ s).hamiltonian.IsHermitian :=
    Interaction.isHermitian_hamiltonian (hI s hs).2.1
  have hH' (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s ↦ (Φ s).hamiltonian) (Φ' s).hamiltonian (Set.Icc 0 1) s :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (hI s hs).2.2.2.1 i
  have hH'c : ContinuousOn (fun s ↦ (Φ' s).hamiltonian) (Set.Icc 0 1) :=
    Interaction.continuousOn_hamiltonian hΦ'c
  obtain ⟨U, hU0, hUu, hU, hPU⟩ := exists_spectralFlow (p := 1) le_rfl hδ hH hH' hH'c
    (fun s hs ↦ (hI s hs).2.2.2.2) hPc
  obtain ⟨Ω, hΩc, hΩ⟩ := hgen G Φ Φ' (Set.Icc 0 1)
    (fun s hs ↦ ⟨(hI s hs).1, (hI s hs).2.1, hΦ'h s hs⟩)
    (fun i s hs ↦ ((hI s hs).2.2.2.1 i).continuousWithinAt) hΦ'c
  let β' (k : ι × Fin (Fintype.card V + 1)) : ℝ :=
    β k.1 * (C₁ * Real.exp (-(c₁ * ((k.2 : ℕ) : ℝ) ^ α)))
  have hdecay := hdec G hG (hI 0 h0).1.edist_le β |b₁|
    (fun i ↦ (norm_nonneg _).trans ((hI 0 h0).2.2.1 i)) (fun x ↦ (hβ x).trans (le_abs_self _))
    (Fintype.card V + 1) β' fun _ ↦ le_rfl
  refine ⟨U, hU0, fun s hs ↦ ⟨hUu s hs, hPU s hs, fun S A hA l ↦ ?_⟩,
    fun Q hQ s hs ↦ commute_spectralFlow le_rfl hδ hH hH' hH'c hU0 hU hQ hs⟩
  refine (hloc G hG Ω β' (C₂ * |b₁|) (by positivity) le_rfl (fun t ht ↦ (hΩ t ht).1) hΩc
    (fun t ht k ↦ ((hΩ t ht).2.2 k).trans
      (mul_le_mul_of_nonneg_right ((hI t ht).2.2.1 k.1) (by positivity)))
    hdecay U hU0 (fun t ht ↦ ?_) S A hA l s hs).trans ?_
  · rw [(hΩ t ht).2.1]
    exact hU t ht
  · calc C₂ * |b₁| * ‖A‖ * S.card * (C₃ * Real.exp (-(c₁ / 4 * (l : ℝ) ^ α)))
        ≤ (C₂ * |b₁| + 1) * ‖A‖ * S.card * (C₃ * Real.exp (-(c₁ / 4 * (l : ℝ) ^ α))) := by
          gcongr; linarith
      _ = _ := by ring

end ManyBody
