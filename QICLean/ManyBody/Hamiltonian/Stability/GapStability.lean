/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.ManyBody.Hamiltonian.Stability.Transformation
import QICLean.ManyBody.Hamiltonian.Stability.GapOfTransformation
import QICLean.Spectral.Filter.FilterLocality
import QICLean.ManyBody.Dynamics.RapidDecay

/-!
# Stability of the gap of a frustration-free Hamiltonian

Let `H₀` be the Hamiltonian of a uniformly local frustration-free interaction with positive
semidefinite terms and a gap `γ` above its ground space. Suppose that the ground spaces of the balls
have local topological quantum order with a rapidly decaying error, and that the Hamiltonians of the
balls have gaps that decrease at most polynomially in the radius. Then the gap is stable: a
perturbation `V` on balls whose terms have norm at most `J f r`, with `f` of stretched-exponential
decay and `J` below a threshold, leaves a patch of the spectrum of `H₀ + V` with as many states as
the ground space, of a width that tends to zero with the system size, and separated by `γ / 2` from
the rest of the spectrum. The threshold and the width do not depend on the system.

The proof combines the quasi-local transformation of the spectral flow with the relative bound of
the transformed perturbation.

**Scope restriction (decay of the perturbation):** Michalakis and Zwolak ask only that `f` decay
rapidly, and mention power laws; the theorem here assumes `f r ≤ C e^{-c r^α}` with `0 < α ≤ 1`. See
`docs/paper-gaps/mz11_perturbation_decay_rate.tex`.

## Main results

* `ManyBody.exists_gap_stability` — stability of the gap.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`.
* Bravyi and Hastings, arXiv:1001.4363.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace ManyBody

universe uV uX uk

/-- **Stability of the gap of a frustration-free Hamiltonian.** Let `Φ` be a frustration-free
interaction with a gap `γ` above its ground space, local topological quantum order and polynomially
bounded local gaps. Under every perturbation on balls with terms of norm at most `J f r`, `J ≤ J₀`,
the gap persists as a gap `γ / 2` above a patch `P` of the spectrum of the same dimension. The
energies of the patch are within `ε M` of `e`, where `M` is the linear size of the system and `ε M`
tends to zero. Neither `J₀` nor `ε` depends on the system. Michalakis and Zwolak, arXiv:1109.1588,
Theorem `thm:main_result`, for perturbations of stretched-exponential decay. -/
theorem exists_gap_stability (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ} (hγ : 0 < γ)
    (hg₀ : 0 < g₀) {Δ : ℕ → ℝ} (hΔ : HasRapidDecay Δ) {f : ℕ → ℝ} {Cf cf α : ℝ} (hcf : 0 < cf)
    (hα : 0 < α) (hα1 : α ≤ 1) (hf : HasStretchedDecay f Cf cf α) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (𝓝 0) ∧ ∃ M₀ : ℕ,
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).PosSemidef) → Φ.zeroSpace ≠ ⊥ →
        (γ : ℂ) • (1 - Φ.regionGroundProjection Finset.univ) ≤ Φ.hamiltonian →
        ∀ M ≥ M₀, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ kg → Φ.HasLocalTQO G Δ M →
        Φ.HasLocalGap G (fun r ↦ g₀ / ((r : ℝ) + 1) ^ m) M →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∃ (P : Matrix (Config X) (Config X) ℂ) (e : ℝ), IsStarProjection P ∧
          Commute (Φ.hamiltonian + Ψ.hamiltonian) P ∧
          P.trace = (Φ.regionGroundProjection Finset.univ).trace ∧
          ‖(Φ.hamiltonian + Ψ.hamiltonian - (e : ℂ) • 1) * P‖ ≤ ε M ∧
          ((e + γ / 2 : ℝ) : ℂ) • (1 - P) ≤ (Φ.hamiltonian + Ψ.hamiltonian) * (1 - P) := by
  have hα' : 0 < α * ((1 : ℕ) / ((1 : ℕ) + 1)) :=
    mul_pos hα (SpectralFilter.kernelExponent_pos le_rfl)
  obtain ⟨C, c, hC, hc, htrans⟩ := exists_quasilocal_transformation.{uV, uX, uk} le_rfl
    (half_pos hγ) R vR b₀ Kg kg Cf hcf hα hα1
  generalize α * ((1 : ℕ) / ((1 : ℕ) + 1)) = α' at hα' htrans
  have hF : HasRapidDecay fun r : ℕ ↦ C * Real.exp (-(c * (r : ℝ) ^ α')) :=
    HasStretchedDecay.hasRapidDecay (fun _ ↦ le_rfl) hc hα' fun r ↦ by positivity
  obtain ⟨J₀, hJ₀, ε, hε, M₀, hgap⟩ :=
    exists_gap_of_quasilocal_transformation.{uV, uX, uk} R vR b₀ Kg kg m hγ hg₀ hΔ hF
      fun r ↦ by positivity
  refine ⟨min J₀ 1, lt_min hJ₀ one_pos, ε, hε, M₀, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦp hΦ0 hΦγ M hM hV hTQO hLG N Ψ J hJ hJ1 hΨh hΨ
  refine hgap G Φ hΦ hΦp hΦ0 hΦγ M hM hV hTQO hLG Ψ.hamiltonian J
    (Interaction.isHermitian_hamiltonian hΨh) hJ (hJ1.trans (min_le_left _ _))
    fun s₀ hs₀ P hPc hP0 hP ↦ ?_
  have h := htrans hf hf0 G Φ hΦ (fun i ↦ (hΦp i).isHermitian) N Ψ J hJ
    (hJ1.trans (min_le_right _ _)) hΨh hΨ s₀ hs₀ P hPc hP
  rwa [hP0] at h

end ManyBody
