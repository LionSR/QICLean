/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.Algebra.Kronecker.PiKronecker
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Locality
import QICLean.Spectral.Filter.FilterLocality
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Generator
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Dynamics.RegionShell

/-!
# The generator of the spectral flow as an interaction

Let `H = ∑ᵢ Φᵢ` and `K = ∑ᵢ Ψᵢ` be interactions of bounded range with the same supports `T i`.
The generator `D(H, K)` is the sum of the operators `Dᵢ = D(H, Ψᵢ)`, and each of them is a
telescoping sum of its region expectations onto the neighbourhoods of `T i`:
`Dᵢ = E_{T i}(Dᵢ) + ∑_{r ≥ 1} (E_{N_r(T i)}(Dᵢ) - E_{N_{r-1}(T i)}(Dᵢ))`.
The term of radius `r` is supported on `N_r(T i)` and has norm at most
`‖Ψᵢ‖ C e^{-c r^{p/(p+1)}}`. The sum is finite: at a radius equal to the number of sites the
neighbourhood is a union of connected components, and `Dᵢ` is supported there
(`ManyBody.shellInteraction`).

The source groups the terms by balls of a lattice; the family of supports here is indexed by the
terms of `Ψ` and the radius, and nothing is assumed about overlaps.

## Main results

* `ManyBody.exists_interaction_spectralFlowGenerator` — the generator along a path of interactions.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Section `sec:proof`, the
  interaction `Ψ_Λ`.
-/

@[expose] public section

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uV uX uk

/-- **The generator is a quasi-local interaction.** Bachmann, Michalakis, Nachtergaele and Sims,
arXiv:1102.0842, the interaction `Ψ_Λ` of Section `sec:proof`, for interactions of bounded range
along a path. The constants depend on the listed parameters only, and the terms are continuous in
the path parameter where the given ones are. A product of on-site unitaries that commutes with all
given terms commutes with the terms of the generator. -/
theorem exists_interaction_spectralFlowGenerator {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    (R vR : ℕ) (b₀ Kg : ℝ) (kg : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
      (G : SimpleGraph V) (Φ Ψ : ℝ → Interaction X T) (I : Set ℝ),
      (∀ s ∈ I, IsUniformlyLocal G (Φ s) R vR b₀ Kg kg ∧ (∀ i, ((Φ s).term i).IsHermitian) ∧
        ∀ i, ((Ψ s).term i).IsHermitian) →
      (∀ i, ContinuousOn (fun s ↦ (Φ s).term i) I) → (∀ i, ContinuousOn (fun s ↦ (Ψ s).term i) I) →
      ∃ Ω : ℝ → Interaction X (fun k : ι × Fin (Fintype.card V + 1) ↦
          graphNeighborhood G (T k.1) (k.2 : ℕ)),
        (∀ k, ContinuousOn (fun s ↦ (Ω s).term k) I) ∧ ∀ s ∈ I,
          (∀ k, ((Ω s).term k).IsHermitian) ∧
          (Ω s).hamiltonian = spectralFlowGenerator p δ (Φ s).hamiltonian (Ψ s).hamiltonian ∧
          (∀ k, ‖(Ω s).term k‖ ≤ ‖(Ψ s).term k.1‖ *
            (C * Real.exp (-(c * ((k.2 : ℕ) : ℝ) ^ ((p : ℝ) / (p + 1)))))) ∧
          ∀ w : (v : V) → Matrix (X v) (X v) ℂ, (∀ v, w v ∈ unitaryGroup (X v) ℂ) →
            (∀ i, Commute (piKronecker w) ((Φ s).term i)) →
            (∀ i, Commute (piKronecker w) ((Ψ s).term i)) →
            ∀ k, Commute (piKronecker w) ((Ω s).term k) := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    exists_norm_spectralFlowGenerator_sub_graphNeighborhood_le.{uV, uX, uk} hp hδ R vR b₀ Kg kg
  set α : ℝ := (p : ℝ) / (p + 1) with hαdef
  have hα : 0 < α := kernelExponent_pos hp
  have hα1 : α ≤ 1 := kernelExponent_le_one p
  set J := ∫ t, |spectralFlowKernel p δ t|
  have hJ : 0 ≤ J := integral_nonneg fun t ↦ abs_nonneg _
  refine ⟨J + 2 * C * Real.exp c, c, by positivity, hc, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ Ψ I hI hΦc hΨc
  let D (s : ℝ) (i : ι) : Matrix (Config X) (Config X) ℂ :=
    spectralFlowGenerator p δ (Φ s).hamiltonian ((Ψ s).term i)
  refine ⟨fun s ↦ shellInteraction G T (D s), fun k ↦ ?_, fun s hs ↦ ?_⟩
  · exact (continuous_regionShell G (T k.1) k.2).comp_continuousOn
      (continuousOn_spectralFlowGenerator hp hδ
        (fun s hs ↦ Interaction.isHermitian_hamiltonian (hI s hs).2.1)
        (continuousOn_finsetSum _ fun i _ ↦ hΦc i) (hΨc k.1))
  obtain ⟨hΦ, hΦh, hΨh⟩ := hI s hs
  have hH := Interaction.isHermitian_hamiltonian hΦh
  have hloc (i : ι) (l : ℕ) :
      ‖D s i - regionExpectation (graphNeighborhood G (T i) l) (D s i)‖ ≤
        ‖(Ψ s).term i‖ * C * Real.exp (-(c * (l : ℝ) ^ α)) :=
    (h G (Φ s) hΦ hΦh (T i) (hΦ.card_le i) _ ((Ψ s).mem i) l).trans_eq (mul_assoc _ _ _).symm
  refine ⟨fun k ↦ isHermitian_regionShell _ _ (isHermitian_spectralFlowGenerator p δ hH (hΨh _)) _,
    ?_, fun k ↦ ?_, fun w hw hwΦ hwΨ k ↦ commute_regionShell _ _ hw
      (commute_spectralFlowGenerator hp hδ hH (Commute.sum_right _ _ _ fun i _ ↦ hwΦ i)
        (hwΨ _)) _⟩
  · rw [hamiltonian_shellInteraction
      (fun _ ↦ ((hasRapidDecay_exp_rpow hc hα).const_mul _).tendsto_zero) hloc]
    exact (spectralFlowGenerator_sum hp hδ hH _ _).symm
  · refine (norm_regionShell_le (by positivity) hc.le hα hα1
      (norm_spectralFlowGenerator_le hp hδ hH _) (hloc k.1) k.2).trans_eq ?_
    ring

end ManyBody
