import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.ManyBody.Hamiltonian.SpectralFlow.FlowInteraction
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Unitary
import QICLean.ManyBody.Hamiltonian.Stability.BlockDecomposition
import QICLean.ManyBody.Hamiltonian.Stability.Continuity
import QICLean.ManyBody.Hamiltonian.Stability.RelativeBound

/-!
Target statements of the gap-stability plan (`README.md` in this directory). This file is outside
the library: every proof is `sorry`, and nothing may import it. A statement is removed from here when
its proof enters the library. Check it with
`lake env lean docs/implementation/gap_stability/Skeleton.lean`.
-/

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace ManyBody

/-! ## The Hamiltonian in the frame of the flow -/

section OneMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative of `U(s)ᴴ H(s) U(s)` along the flow is the transformed cutoff of `H'(s)`, because
`K + i [H, D(H, K)]` is the cutoff of `K`. It replaces the decomposition of MZ, Section
`sec:perturbation`, in which the terms of `H(s)` and of `H(0)` are compared. -/
theorem hasDerivWithinAt_conj_spectralFlow {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    {H H' U : ℝ → Matrix n n ℂ} (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U
      (Complex.I • (spectralFlowGenerator p δ (H s) (H' s) * U s)) (Set.Icc 0 1) s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ (U s)ᴴ * H s * U s)
      ((U s)ᴴ * filterIntegral p δ (H s) (H' s) * U s) (Set.Icc 0 1) s := sorry

/-- **The Hamiltonian in the frame of the flow.** For `H' = ∑ₖ Kₖ`,
`U(1)ᴴ H(1) U(1) = H(0) + ∑ₖ Xₖ` with `Xₖ = ∫₀¹ U(s)ᴴ F(H(s), Kₖ(s)) U(s) ds`, and every `Xₖ`
commutes with the initial spectral patch. -/
theorem conj_spectralFlow_eq_add_sum {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    {κ : Type*} [Fintype κ] {H P U : ℝ → Matrix n n ℂ} {K : κ → ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (∑ k, K k s) (Set.Icc 0 1) s)
    (hKc : ∀ k, ContinuousOn (K k) (Set.Icc 0 1))
    (hP : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralPatch (H s) (P s) δ)
    (hU0 : U 0 = 1) (hUu : ∀ s ∈ Set.Icc (0 : ℝ) 1, U s ∈ unitaryGroup n ℂ)
    (hU : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U
      (Complex.I • (spectralFlowGenerator p δ (H s) (∑ k, K k s) * U s)) (Set.Icc 0 1) s)
    (hPU : ∀ s ∈ Set.Icc (0 : ℝ) 1, P s = U s * P 0 * (U s)ᴴ) :
    (U 1)ᴴ * H 1 * U 1 =
        H 0 + ∑ k, ∫ s in (0 : ℝ)..1, (U s)ᴴ * filterIntegral p δ (H s) (K k s) * U s ∧
      ∀ k, Commute (∫ s in (0 : ℝ)..1, (U s)ᴴ * filterIntegral p δ (H s) (K k s) * U s) (P 0) :=
  sorry

end OneMatrix

universe uV uX uk

/-! ## Locality for Hamiltonians with decaying tails -/

/-- **Locality of the Heisenberg evolution at all times** for an interaction with a
stretched-exponential decay bound. -/
theorem exists_norm_heisenbergEvolution_sub_graphNeighborhood_le (Kg : ℝ) (kg : ℕ) (b₁ : ℝ)
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C v : ℝ, 0 < C ∧ 0 < v ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : Interaction X T) (b : ℝ), 0 ≤ b → b ≤ b₁ → (∀ k, (Φ.term k).IsHermitian) →
      HasDecayBound G T (fun k ↦ ‖Φ.term k‖) (stretchedDecayFunction c α (kg + 2)) b →
      ∀ S : Finset V, ∀ A ∈ supportedOperators X S, ∀ (l : ℕ) (t : ℝ),
        ‖heisenbergEvolution Φ.hamiltonian t A -
            regionExpectation (graphNeighborhood G S l)
              (heisenbergEvolution Φ.hamiltonian t A)‖ ≤
          ‖A‖ * S.card * C * Real.exp (v * |t| - c * (l : ℝ) ^ α) := sorry

/-- **Locality of the generator and of the cutoff** for an interaction with a stretched-exponential
decay bound. -/
theorem exists_norm_spectralFlowGenerator_sub_le_of_hasDecayBound {p : ℕ} (hp : 1 ≤ p) {δ : ℝ}
    (hδ : 0 < δ) (Kg : ℝ) (kg : ℕ) (b₁ : ℝ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C c' : ℝ, 0 < C ∧ 0 < c' ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : Interaction X T) (b : ℝ), 0 ≤ b → b ≤ b₁ → (∀ k, (Φ.term k).IsHermitian) →
      HasDecayBound G T (fun k ↦ ‖Φ.term k‖) (stretchedDecayFunction c α (kg + 2)) b →
      ∀ S : Finset V, ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
        ‖spectralFlowGenerator p δ Φ.hamiltonian A -
            regionExpectation (graphNeighborhood G S l)
              (spectralFlowGenerator p δ Φ.hamiltonian A)‖ ≤
          ‖A‖ * (S.card + 1) * (C * Real.exp (-(c' * (l : ℝ) ^ (α * (p / (p + 1)))))) ∧
        ‖filterIntegral p δ Φ.hamiltonian A -
            regionExpectation (graphNeighborhood G S l)
              (filterIntegral p δ Φ.hamiltonian A)‖ ≤
          ‖A‖ * (S.card + 1) * (C * Real.exp (-(c' * (l : ℝ) ^ (α * (p / (p + 1)))))) := sorry

/-! ## The gap from a quasi-local transformation -/

/-- **Stability of the gap, given the transformation.** MZ, Sections `sec:perturbation` to
`sec:theorem`, after the construction of the unitary: in the frame of the unitary the perturbation is
a sum over the sites `u` of operators that commute with the ground projection and have local parts
`Z u r` on the balls about `u` of size at most `J f r`. -/
theorem exists_gap_of_quasilocal_transformation (R vR : ℕ) (b₀ Kg : ℝ) (kg m : ℕ) {γ g₀ : ℝ}
    (hγ : 0 < γ) (hg₀ : 0 < g₀) {Δ f : ℕ → ℝ} (hΔ : HasRapidDecay Δ) (hf : HasRapidDecay f)
    (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (𝓝 0) ∧ ∃ M₀ : ℕ,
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
          ((e + γ / 2 : ℝ) : ℂ) • (1 - P) ≤ (Φ.hamiltonian + K) * (1 - P) := sorry

/-! ## The two theorems the packages are for -/

/-- **Milestone 1: gapped ground states along a path are related by a quasi-local evolution.**
BMNS, Theorem `thm:lrbpe`, on finite graphs. As in the source, the norms of the terms of the
derivative are bounded uniformly along the path before they are summed over the terms at a site. -/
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
          ∀ s ∈ Set.Icc (0 : ℝ) 1, U s ∈ unitaryGroup (Config X) ℂ ∧ P s = U s * P 0 * (U s)ᴴ ∧
            ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ l : ℕ,
              ‖(U s)ᴴ * A * U s -
                  regionExpectation (graphNeighborhood G S l) ((U s)ᴴ * A * U s)‖ ≤
                ‖A‖ * S.card * (C * Real.exp (-(c * (l : ℝ) ^ α))) := sorry

/-- **Milestone 2: stability of the gap of a frustration-free Hamiltonian.** From all packages.
MZ, Theorem `thm:main_result`, for perturbations with stretched-exponential decay. The projection
`P` is onto the low-energy patch, whose energies are within `ε M` of `e`. -/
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
          ((e + γ / 2 : ℝ) : ℂ) • (1 - P) ≤ (Φ.hamiltonian + Ψ.hamiltonian) * (1 - P) := sorry

end ManyBody
