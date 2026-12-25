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
perturbation `V` on balls whose terms have norm at most `J f r`, with `f` decaying faster than every
power and `J` below a threshold, leaves a patch of the spectrum of `H₀ + V` with as many states as
the ground space, of a width that tends to zero with the system size, and separated by `γ / 2` from
the rest of the spectrum. The threshold and the width do not depend on the system.

The proof combines the quasi-local transformation of the spectral flow with the relative bound of
the transformed perturbation.

Michalakis and Zwolak remark before their theorem that power laws of a sufficiently high exponent
are allowed too. That remark is not covered: see `docs/paper-gaps/mz11_perturbation_decay_rate.tex`.

## Main results

* `ManyBody.exists_band_stability` — stability of the spectrum.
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

/-- **Stability of the spectrum of a frustration-free Hamiltonian.** Let `Φ` be a frustration-free
interaction with a gap `γ` above its ground space, local topological quantum order and polynomially
bounded local gaps. Under every perturbation on balls with terms of norm at most `J f r`, `J ≤ J₀`,
the `i`-th eigenvalue of the Hamiltonian becomes `e + λᵢ`, up to an error `J c₁ λᵢ + ε M`, where `M`
is the linear size of the system and `ε` decays rapidly, as `f` does. If `f` decays like a stretched
exponential with the exponent `α`, and the error of the local topological quantum order like one
with an exponent `β < α`, then so does `ε` with the exponent `β`. A patch `P` of the spectrum of the
dimension of the ground space, within `ε M` of `e`, is separated from the rest of the spectrum by
`γ / 2`. None of `J₀`, `c₁` and `ε` depends on the system. The statement on the patch is Michalakis
and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`; the statement on all eigenvalues is that of
Bravyi, Hastings and Michalakis, arXiv:1001.0344, Theorem `thm:main`, for Hamiltonians of commuting
terms. -/
theorem exists_band_stability (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ} (hγ : 0 < γ)
    (hg₀ : 0 < g₀) {Δ : ℕ → ℝ} (hΔ : HasRapidDecay Δ) {f : ℕ → ℝ} {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) (hα1 : α ≤ 1) (hf : HasRapidDecay f) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ ε : ℕ → ℝ, HasRapidDecay ε ∧
      (HasStretchedRate f α → HasStretchedRate Δ β → HasStretchedRate ε β) ∧ ∃ M₀ : ℕ,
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
          ((e + γ / 2 : ℝ) : ℂ) • (1 - P) ≤ (Φ.hamiltonian + Ψ.hamiltonian) * (1 - P) ∧
          ∀ (h₀ : Φ.hamiltonian.IsHermitian) (h : (Φ.hamiltonian + Ψ.hamiltonian).IsHermitian) i,
            |h.eigenvalues₀ i - (e + h₀.eigenvalues₀ i)| ≤
              J * c₁ * h₀.eigenvalues₀ i + ε M := by
  -- a rate `ρ` of `f` and an exponent `p` of the filter such that `ρ p / (p + 1)` exceeds `β` if
  -- `f` is a stretched exponential
  obtain ⟨ρ, p, hρ, hρ1, hp, hfρ, hρβ⟩ : ∃ (ρ : ℝ) (p : ℕ), 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1 ≤ p ∧
      HasDecayRate f ρ ∧ (HasStretchedRate f α → β ≤ ρ * (p / (p + 1))) := by
    by_cases h : HasStretchedRate f α
    · refine ⟨α, ⌈β / (α - β)⌉₊ + 1, (hβ.trans hβα).le, hα1, by omega,
        h.hasDecayRate (hβ.trans hβα), fun _ ↦ ?_⟩
      have h1 : β / (α - β) ≤ ((⌈β / (α - β)⌉₊ + 1 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      rw [div_le_iff₀ (sub_pos.mpr hβα)] at h1
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith
    · exact ⟨0, 1, le_rfl, zero_le_one, le_rfl, hf.hasDecayRate, fun h' ↦ absurd h' h⟩
  obtain ⟨F, hF, hF0, htrans⟩ := exists_quasilocal_transformation.{uV, uX, uk} hp (half_pos hγ) R vR
    b₀ Kg kg hρ hρ1 hfρ hf0
  obtain ⟨J₀, hJ₀, c₁, hc₁, ε, hε, hεr, M₀, hgap⟩ :=
    exists_gap_of_quasilocal_transformation.{uV, uX, uk} R vR b₀ Kg kg m hγ hg₀ hΔ hF.1 hF0
  refine ⟨min J₀ 1, lt_min hJ₀ one_pos, c₁, hc₁, ε, hε, fun h h' ↦
    hεr β hβ (hβα.le.trans hα1) h' ((hF.2 (hβ.trans_le (hρβ h))).of_le_exponent hβ (hρβ h)), M₀, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦp hΦ0 hΦγ M hM hV hTQO hLG N Ψ J hJ hJ1 hΨh hΨ
  refine hgap G Φ hΦ hΦp hΦ0 hΦγ M hM hV hTQO hLG Ψ.hamiltonian J
    (Interaction.isHermitian_hamiltonian hΨh) hJ (hJ1.trans (min_le_left _ _))
    fun s₀ hs₀ P hPc hP0 hP ↦ ?_
  have h := htrans G Φ hΦ (fun i ↦ (hΦp i).isHermitian) N Ψ J hJ
    (hJ1.trans (min_le_right _ _)) hΨh hΨ s₀ hs₀ P hPc hP
  rwa [hP0] at h

/-- **Stability of the gap of a frustration-free Hamiltonian.** Let `Φ` be a frustration-free
interaction with a gap `γ` above its ground space, local topological quantum order and polynomially
bounded local gaps. Under every perturbation on balls with terms of norm at most `J f r`, `J ≤ J₀`,
the gap persists as a gap `γ / 2` above a patch `P` of the spectrum of the same dimension. The
energies of the patch are within `ε M` of `e`, where `M` is the linear size of the system and `ε M`
tends to zero. Neither `J₀` nor `ε` depends on the system. Michalakis and Zwolak, arXiv:1109.1588,
Theorem `thm:main_result`. -/
theorem exists_gap_stability (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ} (hγ : 0 < γ)
    (hg₀ : 0 < g₀) {Δ : ℕ → ℝ} (hΔ : HasRapidDecay Δ) {f : ℕ → ℝ} (hf : HasRapidDecay f)
    (hf0 : ∀ r, 0 ≤ f r) :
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
  obtain ⟨J₀, hJ₀, _, -, ε, hε, -, M₀, h⟩ := exists_band_stability.{uV, uX, uk} R vR b₀ Kg kg m hγ
    hg₀ hΔ one_half_pos one_half_lt_one le_rfl hf hf0
  refine ⟨J₀, hJ₀, ε, hε.tendsto_zero, M₀, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ h1 h2 h3 h4 M hM h5 h6 h7 N Ψ J hJ hJ1 h8 h9
  obtain ⟨P, e, hP, hc, htr, h10, h11, -⟩ := h G Φ h1 h2 h3 h4 M hM h5 h6 h7 N Ψ J hJ hJ1 h8 h9
  exact ⟨P, e, hP, hc, htr, h10, h11⟩

end ManyBody
