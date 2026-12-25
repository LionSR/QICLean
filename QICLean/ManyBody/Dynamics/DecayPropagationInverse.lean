/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.LocalExpectation
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.GraphBall
public import QICLean.ManyBody.Dynamics.Interaction
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# Locality of the inverse evolution

Let `U` be the propagator of a time-dependent interaction with stretched-exponential decay. The
conjugation `A ↦ U(t)ᴴ A U(t)` is quasi-local by
`ManyBody.exists_norm_propagator_sub_regionExpectation_le`. The inverse conjugation
`A ↦ U(t) A U(t)ᴴ` is quasi-local with the same constants: `U(t)ᴴ` is the value at time `1` of the
propagator `s ↦ U(t(1 - s)) U(t)ᴴ` of the interaction `-t Φ(t(1 - s))`, which has the same decay.

## Main results

* `ManyBody.exists_norm_inverse_propagator_sub_regionExpectation_le`

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Theorem `thm:lrbpe`; the source
  states the bound for `α_s` and uses it for the inverse.
-/

public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

private theorem mul_one_sub_mem_Icc {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    t * (1 - s) ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ht.1 (sub_nonneg.mpr hs.2),
    (mul_le_of_le_one_right ht.1 (by linarith [hs.1])).trans ht.2⟩

/-- The reversed propagator `s ↦ U(t(1 - s)) W` solves the equation of the generator
`-t G(t(1 - s))`. -/
theorem hasDerivWithinAt_reversed_propagator {n : Type*} [Fintype n]
    {G U : ℝ → Matrix n n ℂ} (W : Matrix n n ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hU : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • (G s * U s)) (Icc 0 1) s) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ U (t * (1 - s)) * W)
      (Complex.I • ((-t) • G (t * (1 - s)) * (U (t * (1 - s)) * W))) (Icc 0 1) s := by
  classical
  have hmaps : MapsTo (fun s : ℝ ↦ t * (1 - s)) (Icc 0 1) (Icc 0 1) := fun r hr ↦
    mul_one_sub_mem_Icc ht hr
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ t * (1 - s)) (-t) (Icc 0 1) s := by
    simpa using (((hasDerivAt_id s).const_sub 1).const_mul t).hasDerivWithinAt
  refine ((HasDerivWithinAt.scomp s (hU _ (hmaps hs)) h1 hmaps).mul_const W).congr_deriv ?_
  simp only [smul_mul_assoc, mul_assoc, smul_comm (-t) Complex.I]

universe uV un uk

/-- **Locality of the inverse flow.** The hypotheses and the bound are those of
`ManyBody.exists_norm_propagator_sub_regionExpectation_le`, for the conjugation
`A ↦ U(t) A U(t)ᴴ`. -/
theorem exists_norm_inverse_propagator_sub_regionExpectation_le (Kg : ℝ) (kg : ℕ) (b₁ : ℝ)
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {n : Type un}
      [Fintype n] [DecidableEq n] {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}
      {E : Finset V → Matrix n n ℂ → Matrix n n ℂ} [IsObservableNet 𝓡 𝓕]
      [IsLocalExpectation 𝓡 𝓕 E] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : ℝ → LocalInteraction 𝓡 T) (β : κ → ℝ) (b : ℝ), 0 ≤ b → b ≤ b₁ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) →
      HasDecayBound G T β (stretchedDecayFunction c α (kg + 2)) b →
      ∀ U : ℝ → Matrix n n ℂ, U 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t) →
      ∀ (S : Finset V), ∀ A ∈ 𝓡 S, ∀ (l : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖U t * A * (U t)ᴴ -
            E (graphNeighborhood G S l) (U t * A * (U t)ᴴ)‖ ≤
          b * ‖A‖ * S.card * (C * Real.exp (-(c * (l : ℝ) ^ α))) := by
  obtain ⟨C, hC, h⟩ := exists_norm_propagator_sub_regionExpectation_le.{uV, un, uk} Kg kg b₁ hc
    hα hα1
  refine ⟨C, hC, ?_⟩
  intro V _ _ n _ _ 𝓡 𝓕 E _ _ κ _ T G hG Φ β b hb0 hb₁ hHerm hcont hβ hb U hU0 hU S A hA l t ht
  have hUu : U t ∈ unitaryGroup n ℂ :=
    MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc
      (fun s hs ↦ LocalInteraction.isHermitian_hamiltonian (hHerm s hs)) hU0 hU ht
  have hmaps (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := mul_one_sub_mem_Icc ht hs
  have h1 := h G hG (fun s ↦ ⟨fun k ↦ (-t) • (Φ (t * (1 - s))).term k, fun k ↦ by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact (𝓡 (T k)).smul_mem ((Φ _).mem k) _⟩) β b hb0 hb₁
    (fun s hs k ↦ (hHerm _ (hmaps s hs) k).smul (IsSelfAdjoint.all (-t)))
    (fun k ↦ ((hcont k).comp (by fun_prop) hmaps).const_smul (-t))
    (fun s hs k ↦ by
      change ‖(-t) • (Φ (t * (1 - s))).term k‖ ≤ β k
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal, abs_neg,
        abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hβ _ (hmaps s hs) k))
    hb (fun s ↦ U (t * (1 - s)) * (U t)ᴴ)
    (by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hUu)
    (fun s hs ↦ by
      rw [LocalInteraction.hamiltonian, ← Finset.smul_sum]
      exact hasDerivWithinAt_reversed_propagator _ ht hU hs) S A hA l 1 ⟨zero_le_one, le_rfl⟩
  simpa [hU0] using h1

end ManyBody
