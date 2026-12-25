/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Sites.RegionExpectation
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.ManyBody.Hamiltonian.SpectralFlow.QuasiLocalFlow
import QICLean.ManyBody.Dynamics.CutPropagatorRing
import QICLean.ManyBody.Dynamics.CutPropagatorDecay
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization

/-!
# The spectral flow on a ring, cut at the ends of an arc

Let `H(s)`, `0 ≤ s ≤ 1`, be a continuously differentiable path of Hamiltonians of bounded range on
a ring, with spectral projections `P(s)` separated by at least `δ` from the rest of the spectrum.
The spectral flow `U(s)`, with `P(s) = U(s) P(0) U(s)ᴴ`, is up to a stretched-exponential error in
`l` a product `U_I U_{Iᶜ} K₁ K₂` of a unitary on an arc, a unitary on its complement and two
unitaries on the balls of radius `l` around the ends of the arc. The error does not depend on the
length of the ring. If a product of on-site unitaries commutes with every term of the path, it
commutes with all four factors: a symmetric gapped path acts on the two ends of an arc by
symmetric unitaries.

## Main results

* `ManyBody.exists_cut_spectralFlow_cycleGraph` — the flow, its locality, its symmetry and its
  factorization.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Theorem `thm:lrbpe`, for the flow
  and its locality.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

universe uX uk

/-- **The spectral flow on a ring factorizes at the ends of an arc.** The flow of
`ManyBody.exists_quasilocal_spectralFlow` on the cycle graph, for the arc from `a` to `a'` or its
complement, when the two arcs between `a` and `a'` have at least `2 l` inner sites each. The
conjugation `A ↦ U₀ A U₀ᴴ` by the factor `U₀ = U_I U_{Iᶜ}` is quasi-local. The constants depend on
`δ` and on the parameters of the interactions, and not on the length of the ring or on the arc. -/
theorem exists_cut_spectralFlow_cycleGraph {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ) (b₀ b₁ : ℝ) :
    ∃ C c α : ℝ, 0 < C ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ {N : ℕ} [NeZero N] {X : Fin N → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset (Fin N)}
        (Φ Φ' : ℝ → Interaction X T) (β : ι → ℝ) (P : ℝ → Matrix (Config X) (Config X) ℂ),
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          IsUniformlyLocal (SimpleGraph.cycleGraph N) (Φ s) R vR b₀ 2 0 ∧
          (∀ i, ((Φ s).term i).IsHermitian) ∧ (∀ i, ‖(Φ' s).term i‖ ≤ β i) ∧
          (∀ i, HasDerivWithinAt (fun s ↦ (Φ s).term i) ((Φ' s).term i) (Set.Icc 0 1) s) ∧
          IsSpectralPatch (Φ s).hamiltonian (P s) δ) →
        (∀ x, ∑ i with x ∈ T i, β i ≤ b₁) →
        (∀ i, ContinuousOn (fun s ↦ (Φ' s).term i) (Set.Icc 0 1)) →
        ContinuousOn P (Set.Icc 0 1) →
        ∃ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, U s ∈ unitaryGroup (Config X) ℂ ∧ P s = U s * P 0 * (U s)ᴴ ∧
            ∀ (S : Finset (Fin N)), ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
              ‖(U s)ᴴ * A * U s - regionExpectation
                  (graphNeighborhood (SimpleGraph.cycleGraph N) S l) ((U s)ᴴ * A * U s)‖ ≤
                ‖A‖ * S.card * (C * Real.exp (-(c * (l : ℝ) ^ α)))) ∧
          (∀ Q : Matrix (Config X) (Config X) ℂ,
            (∀ s ∈ Set.Icc (0 : ℝ) 1, Commute Q (Φ s).hamiltonian) →
            ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute Q (U s)) ∧
          ∀ (I : Finset (Fin N)) (a a' : Fin N) (l : ℕ),
            I = Finset.Icc a a' ∨ I = (Finset.Icc a a')ᶜ →
            a.val + 1 + 2 * l ≤ a'.val → a'.val + 1 + 2 * l ≤ a.val + N →
            ∃ UI UC K₁ K₂ : ℝ → Matrix (Config X) (Config X) ℂ,
              (∀ s ∈ Set.Icc (0 : ℝ) 1,
                (UI s ∈ unitaryGroup (Config X) ℂ ∧ UC s ∈ unitaryGroup (Config X) ℂ ∧
                  K₁ s ∈ unitaryGroup (Config X) ℂ ∧ K₂ s ∈ unitaryGroup (Config X) ℂ) ∧
                (UI s ∈ supportedOperators X I ∧ UC s ∈ supportedOperators X Iᶜ ∧
                  K₁ s ∈ supportedOperators X (graphBall (SimpleGraph.cycleGraph N) a l) ∧
                  K₂ s ∈ supportedOperators X (graphBall (SimpleGraph.cycleGraph N) a' l)) ∧
                ‖U s - UI s * UC s * (K₁ s * K₂ s)‖ ≤ C * Real.exp (-(c * (l : ℝ) ^ α)) ∧
                ∀ (S : Finset (Fin N)), ∀ A ∈ supportedOperators X S, ∀ m : ℕ,
                  ‖UI s * UC s * A * (UI s * UC s)ᴴ -
                      regionExpectation (graphNeighborhood (SimpleGraph.cycleGraph N) S m)
                        (UI s * UC s * A * (UI s * UC s)ᴴ)‖ ≤
                    ‖A‖ * S.card * (C * Real.exp (-(c * (m : ℝ) ^ α)))) ∧
              ∀ w : (v : Fin N) → Matrix (X v) (X v) ℂ, (∀ v, w v ∈ unitaryGroup (X v) ℂ) →
                (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, Commute (piKronecker w) ((Φ s).term i)) →
                ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute (piKronecker w) (UI s) ∧
                  Commute (piKronecker w) (UC s) ∧ Commute (piKronecker w) (K₁ s) ∧
                  Commute (piKronecker w) (K₂ s) := by
  obtain ⟨b, c, α, hb, hc, hα, hα1, hflow⟩ :=
    exists_interaction_spectralFlow.{0, uX, uk} hδ R vR b₀ b₁ 2 0
  have hrate : (2 : ℝ) ^ α * (c / 4) < c := by
    have : (2 : ℝ) ^ α ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2)
    calc (2 : ℝ) ^ α * (c / 4) ≤ 2 * (c / 4) := by gcongr
      _ < c := by linarith
  obtain ⟨C₁, hC₁, hloc⟩ :=
    exists_norm_propagator_sub_regionExpectation_le.{0, uX, uk} 2 0 b hc hα hα1
  obtain ⟨C₂, hC₂, hcut⟩ := exists_cut_factorization_cycleGraph.{uX, uk} b
    (by positivity : 0 ≤ c / 4) hrate hα hα1
  obtain ⟨C₃, hC₃, hconj⟩ :=
    exists_norm_cut_conj_sub_regionExpectation_le.{0, uX, uk} 2 0 b hc hα hα1
  refine ⟨b * C₁ + b * C₂ + b * C₃ + 1, c / 4, α, by positivity, by positivity, hα, hα1, ?_⟩
  intro N _ X _ _ ι _ T Φ Φ' β P hI hβ hΦ'c hPc
  obtain ⟨U, Ω, β', ⟨hU0, hU⟩, ⟨hΩc, hΩ, hdecay⟩, hsymm, hw⟩ :=
    hflow (SimpleGraph.cycleGraph N) Φ Φ' β P hI hβ hΦ'c hPc
  have hsphere := (hI 0 ⟨le_rfl, zero_le_one⟩).1.card_sphere_le
  have h₁ := mul_nonneg hb hC₁.le
  have h₂ := mul_nonneg hb hC₂.le
  have h₃ := mul_nonneg hb hC₃.le
  -- a localization bound with the constants of the interaction, in terms of the final ones
  have hweak {C' x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hC' : b * C' ≤ b * C₁ + b * C₂ + b * C₃ + 1)
      (m : ℕ) : b * x * y * (C' * Real.exp (-(c * (m : ℝ) ^ α))) ≤
        x * y * ((b * C₁ + b * C₂ + b * C₃ + 1) * Real.exp (-(c / 4 * (m : ℝ) ^ α))) := by
    calc b * x * y * (C' * Real.exp (-(c * (m : ℝ) ^ α)))
        = x * y * (b * C' * Real.exp (-(c * (m : ℝ) ^ α))) := by ring
      _ ≤ x * y * ((b * C₁ + b * C₂ + b * C₃ + 1) * Real.exp (-(c / 4 * (m : ℝ) ^ α))) := by
          gcongr
          linarith
  refine ⟨U, hU0, fun s hs ↦ ⟨(hU s hs).2.1, (hU s hs).2.2, fun S A hA l ↦ ?_⟩, hsymm,
    fun I a a' l hIa hl hl' ↦ ?_⟩
  · exact (hloc _ hsphere Ω β' b hb le_rfl (fun t ht k ↦ (hΩ t ht k).1) hΩc
      (fun t ht k ↦ (hΩ t ht k).2) hdecay U hU0 (fun t ht ↦ (hU t ht).1) S A hA l s hs).trans
      (hweak (norm_nonneg _) (Nat.cast_nonneg _) (by linarith) l)
  · obtain ⟨UI, UC, K₁, K₂, hK, hbd, hcomm⟩ := hcut Ω β' b hb le_rfl
      (fun t ht k ↦ (hΩ t ht k).1) hΩc (fun t ht k ↦ (hΩ t ht k).2) (by simpa using hdecay) U hU0
      (fun t ht ↦ (hU t ht).1) I a a' l hIa hl hl'
    refine ⟨UI, UC, K₁, K₂, fun s hs ↦ ⟨(hbd s hs).1, (hbd s hs).2.1, (hbd s hs).2.2.trans ?_,
      fun S A hA m ↦ (hconj _ hsphere Ω β' b hb le_rfl (fun t ht k ↦ (hΩ t ht k).1) hΩc
        (fun t ht k ↦ (hΩ t ht k).2) hdecay I _ _ _ _ UI UC K₁ K₂ hK S A hA m s hs).trans
        (hweak (norm_nonneg _) (Nat.cast_nonneg _) (by linarith) m)⟩,
      fun w hwu hΦw ↦ hcomm w hwu (hw w hwu hΦw)⟩
    rw [← mul_assoc]
    gcongr
    linarith

end ManyBody
