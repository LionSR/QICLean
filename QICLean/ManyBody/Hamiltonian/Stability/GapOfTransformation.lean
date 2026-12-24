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
import QICLean.ManyBody.Hamiltonian.Stability.RelativeBound
import QICLean.ManyBody.Hamiltonian.Stability.Continuity
import QICLean.ManyBody.Hamiltonian.Stability.BlockDecomposition
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.Spectral.Projection.KernelProjection
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods

/-!
# The gap from a quasi-local transformation

The local block decomposition, relative boundedness and the continuity argument are combined here.
In the frame of the unitary the perturbation is a sum over the sites `u` of operators that commute
with the ground projection and have rapidly decaying local parts. The block decomposition at every
site writes it as `W + D + e`. Relative boundedness gives `±W ≤ J S H₀`, where `S` depends on the
decay rates, the local gaps and the growth of the graph only, and `D` is at most the number of
sites times `J w(M)`, which is small because `w` decays faster than every power.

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
the frustration-free Hamiltonian `H₀` continues along `H₀ + s K` to a spectral patch with separation
`γ / 2`, a unitary carries it to that patch and `H₀ + s K` to `H₀ + ∑_u ∑_r Z_u(r)`. Here `Z_u(r)`
is supported on the ball of radius `r` about `u` and has norm at most `J f(r)`, and the sum over
`r` commutes with the ground projection for every `u`. Then, for `J ≤ J₀` and on systems of scale
`M ≥ M₀`, `H₀ + K` has a spectral projection of the rank of the ground projection whose energies are
within `ε M` of some `e`, and all other energies are at least `e + γ / 2`. Moreover, the `i`-th
eigenvalue of `H₀ + K` differs from `e + λᵢ(H₀)` by at most `J c₁ λᵢ(H₀) + ε M`. The constants
depend on the listed parameters only, and `ε` decays rapidly; it decays like a stretched exponential
if `Δ` and `f` do. Michalakis and Zwolak, arXiv:1109.1588, Sections `sec:perturbation` to
`sec:theorem`, after the construction of the unitary. -/
theorem exists_gap_of_quasilocal_transformation (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ}
    (hγ : 0 < γ) (hg₀ : 0 < g₀) {Δ f : ℕ → ℝ} (hΔ : HasRapidDecay Δ) (hf : HasRapidDecay f)
    (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ ε : ℕ → ℝ, HasRapidDecay ε ∧
      (∀ α, 0 < α → α ≤ 1 → HasStretchedRate Δ α → HasStretchedRate f α → HasStretchedRate ε α) ∧
      ∃ M₀ : ℕ,
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), IsUniformlyLocal G Φ R vR b₀ Kg kg →
        (∀ i, (Φ.term i).PosSemidef) → Φ.zeroSpace ≠ ⊥ →
        (γ : ℂ) • (1 - Φ.regionGroundProjection Finset.univ) ≤ Φ.hamiltonian →
        ∀ M ≥ M₀, (Fintype.card V : ℝ) ≤ Kg * ((M : ℝ) + 1) ^ kg → Φ.HasLocalTQO G Δ M →
        Φ.HasLocalGap G (fun r ↦ g₀ / ((r : ℝ) + 1) ^ m) M →
        ∀ (K : Matrix (Config X) (Config X) ℂ) (J : ℝ), K.IsHermitian → 0 ≤ J → J ≤ J₀ →
        (∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ P : ℝ → Matrix (Config X) (Config X) ℂ,
          ContinuousOn P (Set.Icc 0 s₀) → P 0 = Φ.regionGroundProjection Finset.univ →
          (∀ s ∈ Set.Icc (0 : ℝ) s₀,
            IsSpectralPatch (Φ.hamiltonian + (s : ℂ) • K) (P s) (γ / 2)) →
          ∃ U ∈ unitaryGroup (Config X) ℂ, ∃ (N : ℕ) (Z : V → ℕ → Matrix (Config X) (Config X) ℂ),
            P s₀ = U * Φ.regionGroundProjection Finset.univ * Uᴴ ∧
            Uᴴ * (Φ.hamiltonian + (s₀ : ℂ) • K) * U =
              Φ.hamiltonian + ∑ u, ∑ r ∈ Finset.range N, Z u r ∧
            ∀ u, (∀ r, Z u r ∈ supportedOperators X (graphBall G u r) ∧ (Z u r).IsHermitian ∧
              ‖Z u r‖ ≤ J * f r) ∧
              Commute (∑ r ∈ Finset.range N, Z u r) (Φ.regionGroundProjection Finset.univ)) →
        ∃ (P : Matrix (Config X) (Config X) ℂ) (e : ℝ), IsStarProjection P ∧
          Commute (Φ.hamiltonian + K) P ∧
          P.trace = (Φ.regionGroundProjection Finset.univ).trace ∧
          ‖(Φ.hamiltonian + K - (e : ℂ) • 1) * P‖ ≤ ε M ∧
          ((e + γ / 2 : ℝ) : ℂ) • (1 - P) ≤ (Φ.hamiltonian + K) * (1 - P) ∧
          ∀ (h₀ : Φ.hamiltonian.IsHermitian) (h : (Φ.hamiltonian + K).IsHermitian) i,
            |h.eigenvalues₀ i - (e + h₀.eigenvalues₀ i)| ≤ J * c₁ * h₀.eigenvalues₀ i + ε M := by
  obtain ⟨w, hw, hw0, hwr, hdec⟩ := exists_local_block_decomposition.{uV, uX, uk} hΔ hf hf0
  -- the constant of the relative bound
  obtain ⟨F, -, -, hF0, hFs, -⟩ := (hw.pow_mul (m + (kg + 1))).exists_antitone_tail
    fun r ↦ mul_nonneg (by positivity) (hw0 r)
  set S : ℝ := |Kg| / g₀ * F 0 with hS
  have hS0 : 0 ≤ S := mul_nonneg (div_nonneg (abs_nonneg _) hg₀.le) (hF0 0)
  have hSsum (M : ℕ) : ∑ r ∈ Finset.range (M + 1),
      w r / (g₀ / ((r : ℝ) + 1) ^ m) * (|Kg| * ((r : ℝ) + 1) ^ (kg + 1)) ≤ S := by
    calc _ = |Kg| / g₀ * ∑ r ∈ Finset.range (M + 1),
          ((r : ℝ) + 1) ^ (m + (kg + 1)) * w r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hr : ((r : ℝ) + 1) ^ m ≠ 0 := by positivity
          rw [pow_add, div_div_eq_mul_div]
          ring
      _ ≤ S := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) hg₀.le)
          rw [Finset.range_eq_Ico]
          exact hFs 0 (M + 1)
  set J₀ : ℝ := 1 / (3 * (S + 1)) with hJ₀
  have hJ₀0 : 0 < J₀ := by positivity
  have hJ₀S : J₀ * S ≤ 1 / 3 := by
    rw [hJ₀, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- the bound on the remainder
  set ε : ℕ → ℝ := fun M ↦ |Kg| * J₀ * (((M : ℝ) + 1) ^ kg * w M) with hε
  have hεr : HasRapidDecay ε := (hw.pow_mul kg).const_mul _
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (hεr.tendsto_zero.eventually (ge_mem_nhds (show (0 : ℝ) < γ / 13 by positivity)))
  refine ⟨J₀, hJ₀0, S, hS0, ε, hεr, fun α hα hα1 hΔα hfα ↦
    ((hwr α hα hα1 hΔα hfα).pow_mul hα hα1 kg).const_mul _, M₀, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ hloc hΦ hne hgap M hM hcard hTQO hLG K J hK hJ hJJ₀ h
  have hHP : Φ.hamiltonian * Φ.regionGroundProjection Finset.univ = 0 := by
    rw [Interaction.regionGroundProjection_univ]
    exact mul_kernelProjection_self (Interaction.posSemidef_hamiltonian hΦ).isHermitian
  refine (exists_gap_of_transformation (Interaction.posSemidef_hamiltonian hΦ).isHermitian hK hγ
    (Φ.isStarProjection_regionGroundProjection _) hHP hgap (c := J * S) (mul_nonneg hJ hS0)
    ((mul_le_mul_of_nonneg_right hJJ₀ hS0).trans hJ₀S) (hM₀ M hM) fun s₀ hs₀ P hPc hP0 hP ↦
    ?_).imp fun P h2 ↦ h2.imp fun e h3 ↦
      ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, fun _ _ ↦ h3.2.2.2.2.2⟩
  obtain ⟨U, hU, N, Z, hPU, hHU, hZ⟩ := h s₀ hs₀ P hPc hP0 hP
  -- the block decomposition at every site
  choose W D e hW hDh hDn hsum using fun u ↦ hdec G Φ hΦ hne M hTQO u N J hJ (Z u)
    (fun r ↦ ((hZ u).1 r).1) (fun r ↦ ((hZ u).1 r).2.1) (fun r ↦ ((hZ u).1 r).2.2) (hZ u).2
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
  · calc ‖∑ u, D u‖ ≤ ∑ _u : V, J * w M := norm_sum_le_of_le _ fun u _ ↦ hDn u
      _ = Fintype.card V * (J * w M) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (|Kg| * ((M : ℝ) + 1) ^ kg) * (J₀ * w M) :=
          mul_le_mul (hcard.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
            (mul_le_mul_of_nonneg_right hJJ₀ (hw0 M)) (mul_nonneg hJ (hw0 M)) (by positivity)
      _ = ε M := by simp only [hε]; ring

end ManyBody
