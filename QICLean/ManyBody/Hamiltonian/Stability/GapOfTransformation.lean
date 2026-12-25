/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.Stability.Defs
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.RegionExpectation
import QICLean.ManyBody.Hamiltonian.Stability.RelativeBound
import QICLean.ManyBody.Hamiltonian.Stability.Continuity
import QICLean.ManyBody.Hamiltonian.Stability.BlockDecomposition
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.Spectral.Projection.KernelProjection
import QICLean.ManyBody.Dynamics.PowerDecay
import QICLean.ManyBody.Dynamics.DyadicShell
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods

/-!
# The gap from a quasi-local transformation

The local block decomposition, relative boundedness and the continuity argument are combined here.
In the frame of the unitary the perturbation is a sum over the sites `u` of operators that commute
with the ground projection and are quasi-local about `u`. The block decomposition at every site
writes it as `W + D + e`. Relative boundedness gives `±W ≤ J S H₀`, where `S` depends on the decay
rates, the local gaps and the growth of the graph only, and `D` is at most the number of sites times
`2 J w(M / 2)`. Both bounds need only that the rate `w` of the block decomposition decays with an
exponent greater than `kg + 1 + m`, where `m` is the power with which the local gaps may close.

## Main results

* `ManyBody.exists_gap_of_quasilocal_transformation` — stability of the gap, given the
  transformation.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Sections `sec:perturbation`, `sec:relative_bound` and
  `sec:theorem`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace ManyBody

universe uV uX uk

/-- **Stability of the gap, given the transformation.** Suppose that, as long as the ground space of
the frustration-free Hamiltonian `H₀` continues along a continuous path `H(s)` of Hermitian matrices
with `H(0) = H₀` to a spectral patch with separation `γ / 2`, a unitary carries it to that patch and
`H(s)` to `H₀ + ∑_u Y u`. Here the Hermitian operator `Y u` commutes with the ground projection, has
norm at most `J g(0)`, and is localized on the balls `B_r(u)` up to `J g(r)`. Let the local gaps be
at least `g₀ (r + 1)^{-m}`, let `g` decay with an exponent `ν > kg + 1 + m`, and the error `Δ` of
the local topological quantum order with an exponent `ω > 2 (kg + 1 + m)`. Then, for `J ≤ J₀` and on
systems of scale `M ≥ M₀`, `H(1)` has a spectral projection of the rank of the ground projection
whose energies are within `ε M` of some `e`, and all other energies are at least `e + γ / 2`.
Moreover, the `i`-th eigenvalue of `H(1)` differs from `e + λᵢ(H₀)` by at most `J c₁ λᵢ(H₀) + ε M`.
The constants depend on the listed parameters only, and `kg + 1` is the exponent of the volume. The
function `ε` decays with the exponent `min ν (ω / 2) - (kg + 1)`; it decays rapidly, or like a
stretched exponential, if `Δ` and `g` do. Michalakis and Zwolak, arXiv:1109.1588, Sections
`sec:perturbation` to `sec:theorem`, after the construction of the unitary. -/
theorem exists_gap_of_quasilocal_transformation (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ}
    (hγ : 0 < γ) (hg₀ : 0 < g₀) {Δ g : ℕ → ℝ} {ω ν : ℝ} (hΔ : HasPowerDecay Δ ω)
    (hω : 2 * ((kg : ℝ) + 1 + m) < ω) (hg : HasPowerDecay g ν) (hν : (kg : ℝ) + 1 + m < ν)
    (hga : Antitone g) (hg0 : ∀ r, 0 ≤ g r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ ε : ℕ → ℝ, HasPowerDecay ε (min ν (ω / 2) - (kg + 1)) ∧
      (HasRapidDecay Δ → HasRapidDecay g → HasRapidDecay ε) ∧
      (∀ α, 0 < α → α ≤ 1 → HasStretchedRate Δ α → HasStretchedRate g α → HasStretchedRate ε α) ∧
      ∃ M₀ : ℕ,
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).PosSemidef) → Φ.zeroSpace ≠ ⊥ →
        (γ : ℂ) • (1 - Φ.regionGroundProjection Finset.univ) ≤ Φ.hamiltonian →
        ∀ M ≥ M₀, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ (kg + 1) →
        ∀ 𝒮 : Set ((v : V) → Matrix (X v) (X v) ℂ),
        (∀ w ∈ 𝒮, ∀ v, w v ∈ unitaryGroup (X v) ℂ) → Φ.HasSymmetricLocalTQO 𝒮 G Δ M →
        Φ.HasLocalGap G (fun r ↦ g₀ / ((r : ℝ) + 1) ^ m) M →
        ∀ H : ℝ → Matrix (Config X) (Config X) ℂ, (∀ s, (H s).IsHermitian) → Continuous H →
        H 0 = Φ.hamiltonian → ∀ J : ℝ, 0 ≤ J → J ≤ J₀ →
        (∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ P : ℝ → Matrix (Config X) (Config X) ℂ,
          ContinuousOn P (Set.Icc 0 s₀) → P 0 = Φ.regionGroundProjection Finset.univ →
          (∀ s ∈ Set.Icc (0 : ℝ) s₀, IsSpectralPatch (H s) (P s) (γ / 2)) →
          ∃ U ∈ unitaryGroup (Config X) ℂ, ∃ Y : V → Matrix (Config X) (Config X) ℂ,
            P s₀ = U * Φ.regionGroundProjection Finset.univ * Uᴴ ∧
            Uᴴ * H s₀ * U = Φ.hamiltonian + ∑ u, Y u ∧
            (∀ w ∈ 𝒮, ∀ u, Commute (piKronecker w) (Y u)) ∧
            ∀ u, (Y u).IsHermitian ∧ Commute (Y u) (Φ.regionGroundProjection Finset.univ) ∧
              ‖Y u‖ ≤ J * g 0 ∧
              ∀ r : ℕ, ‖Y u - regionExpectation (graphBall G u r) (Y u)‖ ≤ J * g r) →
        ∃ (P : Matrix (Config X) (Config X) ℂ) (e : ℝ), IsStarProjection P ∧
          Commute (H 1) P ∧
          P.trace = (Φ.regionGroundProjection Finset.univ).trace ∧
          ‖(H 1 - (e : ℂ) • 1) * P‖ ≤ ε M ∧
          ((e + γ / 2 : ℝ) : ℂ) • (1 - P) ≤ H 1 * (1 - P) ∧
          ∀ (h₀ : Φ.hamiltonian.IsHermitian) (h : (H 1).IsHermitian) i,
            |h.eigenvalues₀ i - (e + h₀.eigenvalues₀ i)| ≤ J * c₁ * h₀.eigenvalues₀ i + ε M := by
  have hkg : (0 : ℝ) ≤ kg := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  obtain ⟨E, hEa, hE0, hE1, hΔE, hE, hEr, hEs⟩ := hΔ.exists_antitone_majorant (by linarith)
  -- the rate of the block decomposition
  set μ := min ν (ω / 2)
  have hμ : (kg : ℝ) + 1 + m < μ := lt_min hν (by linarith)
  have hμω : 2 * μ ≤ ω := by linarith [min_le_right ν (ω / 2)]
  have hμ0 : 0 ≤ μ := by linarith
  set w := blockRate E g
  have hw : HasPowerDecay w μ := .blockRate hμ0 (hE.of_le hμω) (hg.of_le (min_le_left _ _))
  have hw0 := blockRate_nonneg hE0 hg0
  -- the constant of the relative bound
  obtain ⟨F, hF0, hF⟩ := hw.exists_sum_dyadicWeight_le hw0 (k := m + (kg + 1))
    (by push_cast; linarith)
  set S : ℝ := |Kg| / g₀ * F with hS
  have hS0 : 0 ≤ S := mul_nonneg (div_nonneg (abs_nonneg _) hg₀.le) hF0
  have hSsum (M : ℕ) : ∑ r ∈ Finset.range (M + 1),
      dyadicWeight w r / (g₀ / ((r : ℝ) + 1) ^ m) * (|Kg| * ((r : ℝ) + 1) ^ (kg + 1)) ≤ S := by
    calc _ = |Kg| / g₀ * ∑ r ∈ Finset.range (M + 1),
          ((r : ℝ) + 1) ^ (m + (kg + 1)) * dyadicWeight w r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [pow_add, div_div_eq_mul_div]
          ring
      _ ≤ S := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) hg₀.le)
          simpa using hF 0 (M + 1)
  set J₀ : ℝ := 1 / (3 * (S + 1)) with hJ₀
  have hJ₀0 : 0 < J₀ := by positivity
  have hJ₀S : J₀ * S ≤ 1 / 3 := by
    rw [hJ₀, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- the bound on the remainder
  set ε : ℕ → ℝ := fun M ↦ |Kg| * J₀ * (((M : ℝ) + 1) ^ (kg + 1) * (2 * w (M / 2))) with hε
  have hεp : HasPowerDecay ε (μ - (kg + 1)) := by
    simpa using (((hw.comp_of_le (φ := fun r ↦ r / 2) (K := 2) hμ0
      fun r ↦ by omega).const_mul 2).pow_mul (kg + 1)).const_mul (|Kg| * J₀)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((hεp.tendsto_zero (by linarith)).eventually
      (ge_mem_nhds (show (0 : ℝ) < γ / 13 by positivity)))
  refine ⟨J₀, hJ₀0, S, hS0, ε, hεp,
    fun hΔr hgr ↦ ((((hEr hΔr).blockRate hgr).half.const_mul 2).pow_mul (kg + 1)).const_mul _,
    fun α hα hα1 hΔα hgα ↦ (((((hEs α hα hΔα).blockRate hα hα1 hgα).comp_of_le hα hα1
      (φ := fun r ↦ r / 2) fun r ↦ by omega).const_mul 2).pow_mul hα hα1 (kg + 1)).const_mul _,
    M₀, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hloc hΦ hne hgap M hM hcard 𝒮 h𝒮 hTQO hLG H hH hHc hH0 J hJ hJJ₀ h
  have hHP : Φ.hamiltonian * Φ.regionGroundProjection Finset.univ = 0 := by
    rw [Interaction.regionGroundProjection_univ]
    exact mul_kernelProjection_self (Interaction.posSemidef_hamiltonian hΦ).isHermitian
  refine (exists_gap_of_transformation (Interaction.posSemidef_hamiltonian hΦ).isHermitian hH hHc
    hH0 hγ (Φ.isStarProjection_regionGroundProjection _) hHP hgap (c := J * S) (mul_nonneg hJ hS0)
    ((mul_le_mul_of_nonneg_right hJJ₀ hS0).trans hJ₀S) (hM₀ M hM) fun s₀ hs₀ P hPc hP0 hP ↦
    ?_).imp fun P h2 ↦ h2.imp fun e h3 ↦
      ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, fun _ _ ↦ h3.2.2.2.2.2⟩
  obtain ⟨U, hU, Y, hPU, hHU, hYs, hY⟩ := h s₀ hs₀ P hPc hP0 hP
  -- the block decomposition at every site
  choose W D e hW hDh hDn hsum using fun u ↦ exists_local_block_decomposition
    (fun r ↦ (le_abs_self _).trans (hΔE r)) hEa hE0 hE1 hga hg0 G Φ hΦ hne h𝒮 hTQO u hJ (hY u).1
    (fun w hw ↦ hYs w hw u) (hY u).2.1 (hY u).2.2.1 (hY u).2.2.2
  have hrel := relative_bound_of_mul_regionGroundProjection_eq_zero G hΦ hloc.nonempty hLG
    (fun r _ ↦ by positivity) (b := fun r ↦ |Kg| * ((r : ℝ) + 1) ^ (kg + 1))
    (fun u r _ ↦ card_graphBall_le_of_card_sphere_le hloc.card_sphere_le u r) W
    (fun u r hr ↦ (hW u r hr).2.1) (fun u r hr ↦ (hW u r hr).2.2.1)
    (fun u r hr ↦ (hW u r hr).2.2.2) (c := J * S) (by
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hSsum M) hJ)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring)
  refine ⟨U, hU, ∑ u, ∑ r ∈ Finset.range (M + 1), W u r, ∑ u, D u, ∑ u, e u, hPU, ?_, hrel.2,
    hrel.1, ?_⟩
  · rw [hHU, Finset.sum_congr rfl fun u _ ↦ hsum u, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Complex.ofReal_sum, Finset.sum_smul]
    simp only [add_assoc]
  · have hwM : 0 ≤ 2 * w (M / 2) := mul_nonneg zero_le_two (hw0 _)
    calc ‖∑ u, D u‖ ≤ ∑ _u : V, J * (2 * w (M / 2)) := norm_sum_le_of_le _ fun u _ ↦ hDn u
      _ = Fintype.card V * (J * (2 * w (M / 2))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (|Kg| * ((M : ℝ) + 1) ^ (kg + 1)) * (J₀ * (2 * w (M / 2))) :=
          mul_le_mul (hcard.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
            (mul_le_mul_of_nonneg_right hJJ₀ hwM) (mul_nonneg hJ hwM) (by positivity)
      _ = ε M := by simp only [hε]; ring

end ManyBody
