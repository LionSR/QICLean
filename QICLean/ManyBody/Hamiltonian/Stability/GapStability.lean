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
import QICLean.ManyBody.Hamiltonian.Stability.OrderedTransformation
import QICLean.ManyBody.Hamiltonian.Stability.GapOfTransformation
import QICLean.Spectral.Filter.FilterLocality
import QICLean.ManyBody.Dynamics.PowerDecay

/-!
# Stability of the gap of a frustration-free Hamiltonian

Let `H₀` be the Hamiltonian of a uniformly local frustration-free interaction with positive
semidefinite terms and a gap `γ` above its ground space. Suppose that the ground spaces of the balls
have local topological quantum order with a decaying error, and that the Hamiltonians of the balls
have gaps that decrease at most like `(r + 1)^{-m}` in the radius `r`. Then the gap is stable: a
perturbation `V` on balls whose terms have norm at most `J f r`, with `f` decaying like a
sufficiently large power and `J` below a threshold, leaves a patch of the spectrum of `H₀ + V` with
as many states as the ground space, of a width that tends to zero with the system size, and
separated by `γ / 2` from the rest of the spectrum. The threshold and the width do not depend on
the system.

The proof combines the quasi-local transformation of the spectral flow with the relative bound of
the transformed perturbation.

The source assumes a rapid decay, in the sense of every power; this is the case of
`exists_gap_stability`. If the balls of radius `r` have at most of the order `(r + 1)^D` sites, the
proof here needs only an exponent greater than `D + m + 1` for `f` and greater than `2 (D + m)` for
the error of the topological order. For such a power the terms of the perturbation are switched on
in the order of their radii.

**Scope restriction (power laws):** a remark after the theorem of Michalakis and Zwolak asserts the
stability for perturbations that decay faster than `(r + 1)^{-(d + 2)}` in dimension `d`. This is
proved here if the local gaps decrease at most like `(r + 1)^{-1}`, that is for `m ≤ 1`. For `m > 1`
the power needed here is larger. See `docs/paper-gaps/mz11_perturbation_decay_rate.tex`.

## Main results

* `ManyBody.exists_band_stability_of_hasPowerDecay`,
  `ManyBody.exists_gap_stability_of_hasPowerDecay` — perturbations with power decay.
* `ManyBody.exists_band_stability`, `ManyBody.exists_gap_stability` — perturbations with rapid
  decay.
* `ManyBody.exists_symmetric_band_stability_of_hasPowerDecay`,
  `ManyBody.exists_symmetric_band_stability` — perturbations with on-site symmetries, under a
  condition on symmetric operators only.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`.
* Bravyi and Hastings, arXiv:1001.4363.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace ManyBody

universe uV uX uk

/-- The volume bound with the exponent of the spheres implies the one with the exponent of the
balls. -/
private theorem card_le_pow_succ {n kg M : ℕ} {Kg : ℝ} (h : (n : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ kg) :
    (n : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ (kg + 1) := by
  rw [pow_succ, ← mul_assoc]
  exact h.trans (le_mul_of_one_le_right (n.cast_nonneg.trans h) (by simp))

/-- **The transformation for every decay.** A path `H₀ + ∑_{u,r} χ_r(s) V_{u,r}` with a quasi-local
transformation whose profile `g` has every given exponent `ν < q - 1`. If `f` decays rapidly, the
path is `H₀ + s V`, and `g` keeps rapid decay and stretched-exponential rates. Otherwise the terms
are switched on in the order of their radii. -/
private theorem exists_path_transformation {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ Kg : ℝ) (kg : ℕ) {f : ℕ → ℝ} {q ν : ℝ} (hf : HasPowerDecay f q) (hf0 : ∀ r, 0 ≤ f r)
    (hq : (kg : ℝ) + 1 + 1 < q) (hν0 : 0 ≤ ν) (hν : ν < q - 1) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ∃ g : ℕ → ℝ, Antitone g ∧ (∀ r, 0 ≤ g r) ∧ HasPowerDecay g ν ∧
      (HasRapidDecay f → HasRapidDecay g) ∧
      (HasStretchedRate f α → HasStretchedRate g (α * (p / (p + 1)))) ∧
      ∃ χ : ℕ → ℝ → ℝ, (∀ r, Continuous (χ r)) ∧ (∀ r, χ r 0 = 0 ∧ χ r 1 = 1) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).IsHermitian) →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ 1 → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ P : ℝ → Matrix (Config X) (Config X) ℂ,
        ContinuousOn P (Set.Icc 0 s₀) →
        (∀ s ∈ Set.Icc (0 : ℝ) s₀,
          IsSpectralPatch (Φ.hamiltonian + ∑ k, (χ k.2 s : ℂ) • Ψ.term k) (P s) δ) →
        ∃ U ∈ unitaryGroup (Config X) ℂ, ∃ Y : V → Matrix (Config X) (Config X) ℂ,
          P s₀ = U * P 0 * Uᴴ ∧
          Uᴴ * (Φ.hamiltonian + ∑ k, (χ k.2 s₀ : ℂ) • Ψ.term k) * U = Φ.hamiltonian + ∑ u, Y u ∧
          (∀ M : Matrix (Config X) (Config X) ℂ, Commute M Φ.hamiltonian →
            (∀ k, Commute M (Ψ.term k)) → ∀ u, Commute M (Y u)) ∧
          ∀ u, (Y u).IsHermitian ∧ Commute (Y u) (P 0) ∧ ‖Y u‖ ≤ J * g 0 ∧
            ∀ r : ℕ, ‖Y u - regionExpectation (graphBall G u r) (Y u)‖ ≤ J * g r := by
  by_cases hr : HasRapidDecay f
  · obtain ⟨g, hga, hg0, hg, hgr, hgs, h⟩ := exists_quasilocal_transformation.{uV, uX, uk} hp hδ
      R vR b₀ Kg kg (hasRapidDecay_iff_forall_hasPowerDecay.mp hr (ν + 3 * ((kg : ℝ) + 1) + 2)) hf0
      (ν := ν) (by linarith) (by linarith [kg.cast_nonneg (α := ℝ)]) hα hα1
    refine ⟨g, hga, hg0, hg, hgr, hgs, fun _ s ↦ s, fun _ ↦ continuous_id, fun _ ↦ ⟨rfl, rfl⟩, ?_⟩
    simp only [← Finset.smul_sum]
    exact h
  · obtain ⟨C, hC, χ, hχc, hχ, h⟩ := exists_ordered_quasilocal_transformation.{uV, uX, uk} hδ R vR
      b₀ Kg kg hf hf0 hq hν
    refine ⟨fun r ↦ C / ((r : ℝ) + 1) ^ ν, fun r r' hr ↦ by beta_reduce; gcongr,
      fun r ↦ by positivity, ⟨C, fun r ↦ (abs_of_nonneg (by positivity)).le⟩, fun h ↦ absurd h hr,
      fun h ↦ absurd (h.hasRapidDecay hα) hr, χ, hχc, hχ, ?_⟩
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
    exact h

/-- **Stability of the spectrum under symmetric perturbations with power decay.** The conclusion of
`exists_band_stability_of_hasPowerDecay` holds for a Hamiltonian and a perturbation whose terms
commute with a set `𝒮` of products of on-site unitaries, if the ground spaces of the balls have
local topological quantum order for the operators that commute with `𝒮`. Michalakis and Zwolak,
arXiv:1109.1588, Section `sec:discussion`. The transformed perturbation has the same symmetries, and
so have its local approximations. -/
theorem exists_symmetric_band_stability_of_hasPowerDecay (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ)
    {γ g₀ : ℝ} (hγ : 0 < γ) (hg₀ : 0 < g₀) {Δ : ℕ → ℝ} {ω : ℝ} (hΔ : HasPowerDecay Δ ω)
    (hω : 2 * ((kg : ℝ) + 1 + m) < ω) {f : ℕ → ℝ} {q : ℝ} (hf : HasPowerDecay f q)
    (hq : (kg : ℝ) + 1 + m + 1 < q) (hf0 : ∀ r, 0 ≤ f r) {κ : ℝ}
    (hκq : κ + (kg + 1) < q - 1) (hκω : κ + (kg + 1) ≤ ω / 2)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ ε : ℕ → ℝ, HasPowerDecay ε κ ∧
      (HasRapidDecay Δ → HasRapidDecay f → HasRapidDecay ε) ∧
      (HasStretchedRate Δ β → HasStretchedRate f α → HasStretchedRate ε β) ∧ ∃ M₀ : ℕ,
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).PosSemidef) → Φ.zeroSpace ≠ ⊥ →
        (γ : ℂ) • (1 - Φ.regionGroundProjection Finset.univ) ≤ Φ.hamiltonian →
        ∀ M ≥ M₀, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ (kg + 1) →
        ∀ 𝒮 : Set ((v : V) → Matrix (X v) (X v) ℂ),
        (∀ w ∈ 𝒮, ∀ v, w v ∈ unitaryGroup (X v) ℂ) →
        (∀ w ∈ 𝒮, Commute (piKronecker w) Φ.hamiltonian) → Φ.HasSymmetricLocalTQO 𝒮 G Δ M →
        Φ.HasLocalGap G (fun r ↦ g₀ / ((r : ℝ) + 1) ^ m) M →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        (∀ w ∈ 𝒮, ∀ k, Commute (piKronecker w) (Ψ.term k)) →
        ∃ (P : Matrix (Config X) (Config X) ℂ) (e : ℝ), IsStarProjection P ∧
          Commute (Φ.hamiltonian + Ψ.hamiltonian) P ∧
          P.trace = (Φ.regionGroundProjection Finset.univ).trace ∧
          ‖(Φ.hamiltonian + Ψ.hamiltonian - (e : ℂ) • 1) * P‖ ≤ ε M ∧
          ((e + γ / 2 : ℝ) : ℂ) • (1 - P) ≤ (Φ.hamiltonian + Ψ.hamiltonian) * (1 - P) ∧
          ∀ (h₀ : Φ.hamiltonian.IsHermitian) (h : (Φ.hamiltonian + Ψ.hamiltonian).IsHermitian) i,
            |h.eigenvalues₀ i - (e + h₀.eigenvalues₀ i)| ≤
              J * c₁ * h₀.eigenvalues₀ i + ε M := by
  -- the exponent `α p / (p + 1)` of the spectral flow exceeds `β` for large `p`
  obtain ⟨p, hp, hpβ⟩ : ∃ p : ℕ, 1 ≤ p ∧ β ≤ α * (p / (p + 1)) := by
    refine ⟨⌈β / (α - β)⌉₊ + 1, by omega, ?_⟩
    have h1 : β / (α - β) ≤ ((⌈β / (α - β)⌉₊ + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ (sub_pos.mpr hβα)] at h1
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have hkg : (0 : ℝ) ≤ kg := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  -- the exponent of the transformed perturbation
  obtain ⟨ν, hν, hνq⟩ : ∃ ν, max (κ + (kg + 1)) ((kg : ℝ) + 1 + m) < ν ∧ ν < q - 1 :=
    exists_between (max_lt (by linarith) (by linarith))
  obtain ⟨hν1, hν2⟩ := max_lt_iff.mp hν
  obtain ⟨g, hga, hg0, hg, hgr, hgs, χ, hχc, hχ, htrans⟩ :=
    exists_path_transformation.{uV, uX, uk} hp (half_pos hγ) R vR b₀ Kg kg hf hf0 (by linarith)
      (by linarith) hνq (hβ.trans hβα) hα1
  obtain ⟨J₀, hJ₀, c₁, hc₁, ε, hε, hεr, hεs, M₀, hgap⟩ :=
    exists_gap_of_quasilocal_transformation.{uV, uX, uk} R vR b₀ Kg kg m hγ hg₀ hΔ hω hg hν2 hga
      hg0
  refine ⟨min J₀ 1, lt_min hJ₀ one_pos, c₁, hc₁, ε,
    hε.of_le (le_sub_iff_add_le.mpr (le_min hν1.le (by linarith))),
    fun h hf ↦ hεr h (hgr hf), fun h hf ↦
      hεs β hβ (hβα.le.trans hα1) h ((hgs hf).of_le_exponent hβ hpβ), M₀, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hΦ hΦp hΦ0 hΦγ M hM hV 𝒮 h𝒮 h𝒮Φ hTQO hLG N Ψ J hJ hJ1 hΨh hΨ h𝒮Ψ
  have hH1 : Φ.hamiltonian + ∑ k, (χ k.2 1 : ℂ) • Ψ.term k = Φ.hamiltonian + Ψ.hamiltonian := by
    simp [hχ, LocalInteraction.hamiltonian]
  rw [← hH1]
  refine hgap G Φ hΦ hΦp hΦ0 hΦγ M hM hV 𝒮 h𝒮 hTQO hLG
    (fun s ↦ Φ.hamiltonian + ∑ k, (χ k.2 s : ℂ) • Ψ.term k)
    (fun s ↦ (Interaction.isHermitian_hamiltonian fun i ↦ (hΦp i).isHermitian).add
      (isSelfAdjoint_sum _ fun k _ ↦
        ((hΨh k).smul (Complex.conj_ofReal _)).isSelfAdjoint).isHermitian)
    (continuous_const.add (continuous_finsetSum _ fun k _ ↦
      (Complex.continuous_ofReal.comp (hχc _)).smul continuous_const)) (by simp [hχ]) J hJ
    (hJ1.trans (min_le_left _ _)) fun s₀ hs₀ P hPc hP0 hP ↦ ?_
  obtain ⟨U, hU, Y, h1, h2, h3, h4⟩ := htrans G Φ hΦ (fun i ↦ (hΦp i).isHermitian) N Ψ J hJ
    (hJ1.trans (min_le_right _ _)) hΨh hΨ s₀ hs₀ P hPc hP
  rw [hP0] at h1 h4
  exact ⟨U, hU, Y, h1, h2, fun w hw ↦ h3 _ (h𝒮Φ w hw) (h𝒮Ψ w hw), h4⟩

/-- **Stability of the spectrum under perturbations with power decay.** Let `Φ` be a
frustration-free interaction with a gap `γ` above its ground space, local topological quantum order
with the error `Δ`, and local gaps at least `g₀ (r + 1)^{-m}`. Let the spheres of radius `d` have at
most `Kg (d + 1)^{kg}` sites, so that `D = kg + 1` bounds the growth of the balls. Let `f` decay
with an exponent `q > D + m + 1`, and `Δ` with an exponent `ω > 2 (D + m)`. Under
every perturbation on balls with terms of norm at most `J f r`, `J ≤ J₀`, the `i`-th eigenvalue of
the Hamiltonian becomes `e + λᵢ`, up to an error `J c₁ λᵢ + ε M`, where `M` is the linear size of
the system. A patch `P` of the spectrum of the dimension of the ground space, within `ε M` of `e`,
is separated from the rest of the spectrum by `γ / 2`. The function `ε` decays with every given
exponent `κ` such that `κ + D < q - 1` and `κ + D ≤ ω / 2`; the choice `κ = m` is always possible.
It decays rapidly if `f` and `Δ` do. If `f` decays like a stretched exponential with an exponent
`α`, and `Δ` with an exponent `β < α`, then `ε` decays like a stretched exponential with the
exponent `β`. None of `J₀`, `c₁` and `ε` depends on the system.

For the nearest-neighbour graph of the torus `(ℤ / L)^D` one takes `kg = D - 1` and `M = ⌊L / 4⌋`:
the spheres of radius `d` have at most `Kg (d + 1)^{D - 1}` sites and the volume is
`L^D ≤ Kg (M + 1)^D`, with a constant `Kg` that depends on `D` only. The condition on `f` is then
`q > D + m + 1` for the dimension `D`. Any fixed fraction of `L` can be the scale
`M`. The topological order involves balls of radius up to `2 M`, and `M = ⌊L / 4⌋` keeps this at
most `L / 2`.

This is Michalakis and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`, with an explicit power in
place of rapid decay. For `m ≤ 1` it contains the remark of the source on power laws, which asserts
the power `q > D + 2`; for `m > 1` see `docs/paper-gaps/mz11_perturbation_decay_rate.tex`. -/
theorem exists_band_stability_of_hasPowerDecay (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ}
    (hγ : 0 < γ) (hg₀ : 0 < g₀) {Δ : ℕ → ℝ} {ω : ℝ} (hΔ : HasPowerDecay Δ ω)
    (hω : 2 * ((kg : ℝ) + 1 + m) < ω) {f : ℕ → ℝ} {q : ℝ} (hf : HasPowerDecay f q)
    (hq : (kg : ℝ) + 1 + m + 1 < q) (hf0 : ∀ r, 0 ≤ f r) {κ : ℝ}
    (hκq : κ + (kg + 1) < q - 1) (hκω : κ + (kg + 1) ≤ ω / 2)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ ε : ℕ → ℝ, HasPowerDecay ε κ ∧
      (HasRapidDecay Δ → HasRapidDecay f → HasRapidDecay ε) ∧
      (HasStretchedRate Δ β → HasStretchedRate f α → HasStretchedRate ε β) ∧ ∃ M₀ : ℕ,
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).PosSemidef) → Φ.zeroSpace ≠ ⊥ →
        (γ : ℂ) • (1 - Φ.regionGroundProjection Finset.univ) ≤ Φ.hamiltonian →
        ∀ M ≥ M₀, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ (kg + 1) → Φ.HasLocalTQO G Δ M →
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
  obtain ⟨J₀, hJ₀, c₁, hc₁, ε, h1, h2, h3, M₀, h⟩ :=
    exists_symmetric_band_stability_of_hasPowerDecay.{uV, uX, uk} R vR b₀ Kg kg m hγ hg₀ hΔ hω hf hq
      hf0 hκq hκω hβ hβα hα1
  refine ⟨J₀, hJ₀, c₁, hc₁, ε, h1, h2, h3, M₀, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ h1 h2 h3 h4 M hM hV hTQO hLG N Ψ J hJ hJ1 h5 h6
  exact h G Φ h1 h2 h3 h4 M hM hV ∅ (by simp) (by simp) (hTQO.hasSymmetricLocalTQO ∅) hLG N Ψ J hJ
    hJ1 h5 h6 (by simp)

/-- **Stability of the spectrum under symmetric perturbations.** The conclusion of
`exists_band_stability` holds for a Hamiltonian and a perturbation whose terms commute with a set
`𝒮` of products of on-site unitaries, if the ground spaces of the balls have local topological
quantum order for the operators that commute with `𝒮`. Michalakis and Zwolak, arXiv:1109.1588,
Section `sec:discussion`. -/
theorem exists_symmetric_band_stability (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ} (hγ : 0 < γ)
    (hg₀ : 0 < g₀) {Δ : ℕ → ℝ} (hΔ : HasRapidDecay Δ) {f : ℕ → ℝ} (hf : HasRapidDecay f)
    (hf0 : ∀ r, 0 ≤ f r) {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ ε : ℕ → ℝ, HasRapidDecay ε ∧
      (HasStretchedRate Δ β → HasStretchedRate f α → HasStretchedRate ε β) ∧ ∃ M₀ : ℕ,
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).PosSemidef) → Φ.zeroSpace ≠ ⊥ →
        (γ : ℂ) • (1 - Φ.regionGroundProjection Finset.univ) ≤ Φ.hamiltonian →
        ∀ M ≥ M₀, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ kg →
        ∀ 𝒮 : Set ((v : V) → Matrix (X v) (X v) ℂ),
        (∀ w ∈ 𝒮, ∀ v, w v ∈ unitaryGroup (X v) ℂ) →
        (∀ w ∈ 𝒮, Commute (piKronecker w) Φ.hamiltonian) → Φ.HasSymmetricLocalTQO 𝒮 G Δ M →
        Φ.HasLocalGap G (fun r ↦ g₀ / ((r : ℝ) + 1) ^ m) M →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        (∀ w ∈ 𝒮, ∀ k, Commute (piKronecker w) (Ψ.term k)) →
        ∃ (P : Matrix (Config X) (Config X) ℂ) (e : ℝ), IsStarProjection P ∧
          Commute (Φ.hamiltonian + Ψ.hamiltonian) P ∧
          P.trace = (Φ.regionGroundProjection Finset.univ).trace ∧
          ‖(Φ.hamiltonian + Ψ.hamiltonian - (e : ℂ) • 1) * P‖ ≤ ε M ∧
          ((e + γ / 2 : ℝ) : ℂ) • (1 - P) ≤ (Φ.hamiltonian + Ψ.hamiltonian) * (1 - P) ∧
          ∀ (h₀ : Φ.hamiltonian.IsHermitian) (h : (Φ.hamiltonian + Ψ.hamiltonian).IsHermitian) i,
            |h.eigenvalues₀ i - (e + h₀.eigenvalues₀ i)| ≤
              J * c₁ * h₀.eigenvalues₀ i + ε M := by
  have h (p : ℝ) := hasRapidDecay_iff_forall_hasPowerDecay.mp hf p
  obtain ⟨J₀, hJ₀, c₁, hc₁, ε, -, hεr, hεs, M₀, hgap⟩ :=
    exists_symmetric_band_stability_of_hasPowerDecay.{uV, uX, uk} R vR b₀ Kg kg m hγ hg₀
      (hasRapidDecay_iff_forall_hasPowerDecay.mp hΔ (2 * ((kg : ℝ) + 1 + m) + 1)) (lt_add_one _)
      (h ((kg : ℝ) + 1 + m + 2)) (by linarith) hf0 (κ := 0)
      (by linarith [m.cast_nonneg (α := ℝ)])
      (by linarith [m.cast_nonneg (α := ℝ), kg.cast_nonneg (α := ℝ)]) hβ hβα hα1
  refine ⟨J₀, hJ₀, c₁, hc₁, ε, hεr hΔ hf, hεs, M₀, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ h1 h2 h3 h4 M hM hV
  exact hgap G Φ h1 h2 h3 h4 M hM (card_le_pow_succ hV)

/-- **Stability of the spectrum of a frustration-free Hamiltonian.** Let `Φ` be a frustration-free
interaction with a gap `γ` above its ground space, local topological quantum order and polynomially
bounded local gaps. Under every perturbation on balls with terms of norm at most `J f r`, `J ≤ J₀`,
the `i`-th eigenvalue of the Hamiltonian becomes `e + λᵢ`, up to an error `J c₁ λᵢ + ε M`, where `M`
is the linear size of the system and `ε` decays rapidly. If `f` decays like a stretched exponential
with an exponent `α`, and the error of the local topological quantum order with an exponent `β < α`,
then `ε` decays like a stretched exponential with the exponent `β`. A patch `P` of the spectrum of
the dimension of the ground space, within `ε M` of `e`, is separated from the rest of the spectrum
by `γ / 2`. None of `J₀`, `c₁` and `ε` depends on the system. The statement on the patch is
Michalakis and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`; the statement on all eigenvalues
is that of Bravyi, Hastings and Michalakis, arXiv:1001.0344, Theorem `thm:main`, for Hamiltonians of
commuting terms. -/
theorem exists_band_stability (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ} (hγ : 0 < γ)
    (hg₀ : 0 < g₀) {Δ : ℕ → ℝ} (hΔ : HasRapidDecay Δ) {f : ℕ → ℝ} (hf : HasRapidDecay f)
    (hf0 : ∀ r, 0 ≤ f r) {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ ε : ℕ → ℝ, HasRapidDecay ε ∧
      (HasStretchedRate Δ β → HasStretchedRate f α → HasStretchedRate ε β) ∧ ∃ M₀ : ℕ,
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
  obtain ⟨J₀, hJ₀, c₁, hc₁, ε, h1, h2, M₀, h⟩ :=
    exists_symmetric_band_stability.{uV, uX, uk} R vR b₀ Kg kg m hγ hg₀ hΔ hf hf0
      hβ hβα hα1
  refine ⟨J₀, hJ₀, c₁, hc₁, ε, h1, h2, M₀, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ h1 h2 h3 h4 M hM hV hTQO hLG N Ψ J hJ hJ1 h5 h6
  exact h G Φ h1 h2 h3 h4 M hM hV ∅ (by simp) (by simp) (hTQO.hasSymmetricLocalTQO ∅) hLG N Ψ J hJ
    hJ1 h5 h6 (by simp)

/-- **Stability of the gap under perturbations with power decay.** Let `Φ` be a frustration-free
interaction with a gap `γ` above its ground space, local topological quantum order with the error
`Δ`, and local gaps at least `g₀ (r + 1)^{-m}`. Let `f` decay with an exponent
`q > D + m + 1`, and `Δ` with an exponent `ω > 2 (D + m)`, where `D = kg + 1`. Under
every perturbation on balls with terms of norm at most `J f r`, `J ≤ J₀`, the gap persists as a gap
`γ / 2` above a patch `P` of the spectrum of the same dimension. The energies of the patch are
within `ε M` of `e`, where `M` is the linear size of the system and `ε M` tends to zero. Neither
`J₀` nor `ε` depends on the system. See `docs/paper-gaps/mz11_perturbation_decay_rate.tex` for the
comparison with the remark on power laws in Michalakis and Zwolak, arXiv:1109.1588. -/
theorem exists_gap_stability_of_hasPowerDecay (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ}
    (hγ : 0 < γ) (hg₀ : 0 < g₀) {Δ : ℕ → ℝ} {ω : ℝ} (hΔ : HasPowerDecay Δ ω)
    (hω : 2 * ((kg : ℝ) + 1 + m) < ω) {f : ℕ → ℝ} {q : ℝ} (hf : HasPowerDecay f q)
    (hq : (kg : ℝ) + 1 + m + 1 < q) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (𝓝 0) ∧ ∃ M₀ : ℕ,
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).PosSemidef) → Φ.zeroSpace ≠ ⊥ →
        (γ : ℂ) • (1 - Φ.regionGroundProjection Finset.univ) ≤ Φ.hamiltonian →
        ∀ M ≥ M₀, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ (kg + 1) → Φ.HasLocalTQO G Δ M →
        Φ.HasLocalGap G (fun r ↦ g₀ / ((r : ℝ) + 1) ^ m) M →
        ∀ (N : ℕ) (Ψ : Interaction X (fun k : V × Fin N ↦ graphBall G k.1 (k.2 : ℕ))) (J : ℝ),
        0 ≤ J → J ≤ J₀ → (∀ k, (Ψ.term k).IsHermitian) → (∀ k, ‖Ψ.term k‖ ≤ J * f k.2) →
        ∃ (P : Matrix (Config X) (Config X) ℂ) (e : ℝ), IsStarProjection P ∧
          Commute (Φ.hamiltonian + Ψ.hamiltonian) P ∧
          P.trace = (Φ.regionGroundProjection Finset.univ).trace ∧
          ‖(Φ.hamiltonian + Ψ.hamiltonian - (e : ℂ) • 1) * P‖ ≤ ε M ∧
          ((e + γ / 2 : ℝ) : ℂ) • (1 - P) ≤ (Φ.hamiltonian + Ψ.hamiltonian) * (1 - P) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ, 0 < κ ∧ κ < min (q - (kg + 2)) (ω / 2 - (kg + 1)) :=
    exists_between (lt_min (by linarith) (by linarith))
  obtain ⟨J₀, hJ₀, _, -, ε, hε, -, -, M₀, h⟩ :=
    exists_band_stability_of_hasPowerDecay.{uV, uX, uk} R vR b₀ Kg kg m hγ hg₀ hΔ hω hf hq hf0
      (κ := κ) (by linarith [min_le_left (q - (kg + 2)) (ω / 2 - (kg + 1))])
      (by linarith [min_le_right (q - (kg + 2)) (ω / 2 - (kg + 1))])
      one_half_pos one_half_lt_one le_rfl
  refine ⟨J₀, hJ₀, ε, hε.tendsto_zero hκ0, M₀, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ h1 h2 h3 h4 M hM h5 h6 h7 N Ψ J hJ hJ1 h8 h9
  obtain ⟨P, e, hP, hc, htr, h10, h11, -⟩ := h G Φ h1 h2 h3 h4 M hM h5 h6 h7 N Ψ J hJ hJ1 h8 h9
  exact ⟨P, e, hP, hc, htr, h10, h11⟩

/-- **Stability of the gap of a frustration-free Hamiltonian.** Let `Φ` be a frustration-free
interaction with a gap `γ` above its ground space, local topological quantum order and polynomially
bounded local gaps. Let `f` decay faster than every power. Under every perturbation on balls with
terms of norm at most `J f r`, `J ≤ J₀`, the gap persists as a gap `γ / 2` above a patch `P` of the
spectrum of the same dimension. The energies of the patch are within `ε M` of `e`, where `M` is the
linear size of the system and `ε M` tends to zero. Neither `J₀` nor `ε` depends on the system.
Michalakis and Zwolak, arXiv:1109.1588, Theorem `thm:main_result`. -/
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
  obtain ⟨J₀, hJ₀, ε, hε, M₀, hgap⟩ :=
    exists_gap_stability_of_hasPowerDecay.{uV, uX, uk} R vR b₀ Kg kg m hγ hg₀
      (hasRapidDecay_iff_forall_hasPowerDecay.mp hΔ _) (lt_add_one _)
      (hasRapidDecay_iff_forall_hasPowerDecay.mp hf ((kg : ℝ) + 1 + m + 2)) (by linarith)
      hf0
  refine ⟨J₀, hJ₀, ε, hε, M₀, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ h1 h2 h3 h4 M hM hV
  exact hgap G Φ h1 h2 h3 h4 M hM (card_le_pow_succ hV)

end ManyBody
