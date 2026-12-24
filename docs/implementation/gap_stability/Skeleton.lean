import QICLean.Analysis.FilterFunction.Inversion
import QICLean.ManyBody.Dynamics.GraphLocalization
import QICLean.ManyBody.Hamiltonian.SpectralFlow.Defs
import QICLean.ManyBody.Hamiltonian.Stability.Defs

/-!
Target statements of the gap-stability plan (`README.md` in this directory). This file is outside
the library: every proof is `sorry`, and nothing may import it. A statement is removed from here when
its proof enters the library. Check it with
`lake env lean docs/implementation/gap_stability/Skeleton.lean`.
-/

open Matrix MeasureTheory SpectralFilter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

/-! ## Package A: the kernel and the flow of one matrix path -/

namespace SpectralFilter

theorem spectralFlowKernel_neg {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ≠ 0) :
    spectralFlowKernel p δ (-t) = -spectralFlowKernel p δ t := sorry

/-- BMNS, Lemma `lemma:Bigwdecay` (ii), for the present kernel. -/
theorem exists_abs_spectralFlowKernel_le_exp {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ,
      |spectralFlowKernel p δ t| ≤ C * Real.exp (-(c * |t| ^ ((p : ℝ) / (p + 1)))) := sorry

/-- The time integrations at the end of the proof of BMNS, Proposition `prop:main`. -/
theorem integral_spectralFlowKernel_mul_exp {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) {ω : ℝ}
    (hω : ω ≠ 0) :
    ∫ t : ℝ, (spectralFlowKernel p δ t : ℂ) * Complex.exp (t * ω * Complex.I) =
      (1 - spectralCutoff p δ ω) * (Complex.I / ω) := sorry

end SpectralFilter

namespace ManyBody

section OneMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative of a continuous family of spectral patches. BMNS, the display after
Proposition `prop:main`. -/
theorem hasDerivWithinAt_of_isSpectralPatch {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    {H H' P : ℝ → Matrix n n ℂ} (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hP : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralPatch (H s) (P s) δ)
    (hPc : ContinuousOn P (Set.Icc 0 1)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt P
      (Complex.I • (spectralFlowGenerator p δ (H s) (H' s) * P s -
        P s * spectralFlowGenerator p δ (H s) (H' s))) (Set.Icc 0 1) s := sorry

/-- **The spectral flow.** BMNS, Proposition `prop:main` and Corollary `cor:DW`. -/
theorem exists_spectralFlow {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    {H H' P : ℝ → Matrix n n ℂ} (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hH'c : ContinuousOn H' (Set.Icc 0 1))
    (hP : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralPatch (H s) (P s) δ)
    (hPc : ContinuousOn P (Set.Icc 0 1)) :
    ∃ U : ℝ → Matrix n n ℂ, U 0 = 1 ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, U s ∈ unitaryGroup n ℂ) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt U
        (Complex.I • (spectralFlowGenerator p δ (H s) (H' s) * U s)) (Set.Icc 0 1) s) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, P s = U s * P 0 * (U s)ᴴ := sorry

/-- The cutoff of an operator commutes with a spectral patch. MZ, Lemma `lemma:global` (ii). -/
theorem commute_spectralCutoffAverage {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ)
    {H P : Matrix n n ℂ} (hH : H.IsHermitian) (hP : IsSpectralPatch H P δ) (K : Matrix n n ℂ) :
    Commute (spectralCutoffAverage p δ H K) P := sorry

end OneMatrix

section Sites

universe uV uX uk

/-! ## Package B: locality of the filtered operators -/

/-- Locality of the generator from a propagation bound with velocity `v`. BMNS, the use of
Assumption `ass:unilrb` in Section `sec:lemma`. -/
theorem exists_norm_spectralFlowGenerator_sub_regionExpectation_le {p : ℕ} (hp : 1 ≤ p) {δ : ℝ}
    (hδ : 0 < δ) {v : ℝ} (hv : 0 < v) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {H : Matrix (Config X) (Config X) ℂ},
      H.IsHermitian → ∀ (A : Matrix (Config X) (Config X) ℂ) (D : Finset V) (K m : ℝ), 0 ≤ K →
      0 ≤ m →
      (∀ t : ℝ, ‖heisenbergEvolution H t A - regionExpectation D (heisenbergEvolution H t A)‖ ≤
        K * Real.exp (v * |t| - m)) →
      ‖spectralFlowGenerator p δ H A - regionExpectation D (spectralFlowGenerator p δ H A)‖ ≤
        (K + ‖A‖) * (C * Real.exp (-(c * m ^ ((p : ℝ) / (p + 1))))) := sorry

/-- The same bound for the cutoff average. MZ, Lemma `lemma:local`. -/
theorem exists_norm_spectralCutoffAverage_sub_regionExpectation_le {p : ℕ} (hp : 1 ≤ p) {δ : ℝ}
    (hδ : 0 < δ) {v : ℝ} (hv : 0 < v) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {H : Matrix (Config X) (Config X) ℂ},
      H.IsHermitian → ∀ (A : Matrix (Config X) (Config X) ℂ) (D : Finset V) (K m : ℝ), 0 ≤ K →
      0 ≤ m →
      (∀ t : ℝ, ‖heisenbergEvolution H t A - regionExpectation D (heisenbergEvolution H t A)‖ ≤
        K * Real.exp (v * |t| - m)) →
      ‖spectralCutoffAverage p δ H A - regionExpectation D (spectralCutoffAverage p δ H A)‖ ≤
        (K + ‖A‖) * (C * Real.exp (-(c * m ^ ((p : ℝ) / (p + 1))))) := sorry

/-- **The generator is a quasi-local interaction.** BMNS, the interaction `Ψ_Λ` of Section
`sec:proof`, for interactions of bounded range along a path. The constants depend on the listed
parameters only, and the terms are continuous in the path parameter where the given ones are. -/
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
          ∀ k, ‖(Ω s).term k‖ ≤ ‖(Ψ s).term k.1‖ *
            (C * Real.exp (-(c * ((k.2 : ℕ) : ℝ) ^ ((p : ℝ) / (p + 1))))) := sorry

/-! ## Package C: propagation for time-dependent interactions with decaying tails -/

/-- The stretched-exponential functions are decay functions, uniformly in the graph. -/
theorem exists_isDecayFunction_stretchedDecayFunction (Kg : ℝ) (kg : ℕ) :
    ∃ N C : ℝ, 0 < N ∧ 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ c α : ℝ, 0 ≤ c → 0 < α → α ≤ 1 →
        IsDecayFunction G (stretchedDecayFunction c α (kg + 2)) N C := sorry

section Propagation

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V}

/-- **Propagation bound for a time-dependent interaction.** BMNS, Theorem `thm:lrbtdints`. -/
theorem norm_commutator_propagator_le (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ : ℝ → Interaction X T) (β : κ → ℝ) {b : ℝ}
    (hHerm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1))
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) (hb : HasDecayBound G T β F b)
    (U : ℝ → Matrix (Config X) (Config X) ℂ) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t)
    {Y Z : Finset V} (hYZ : Disjoint Y Z) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X Y) (hB : B ∈ supportedOperators X Z) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t * B - B * ((U t)ᴴ * A * U t)‖ ≤
      2 * ‖A‖ * ‖B‖ * ((Real.exp (2 * b * C * t) - 1) / C) *
        ∑ x ∈ Y, ∑ y ∈ Z, F (G.edist x y) := sorry

/-- The same bound for the evolution of a time-independent interaction, at all times. -/
theorem norm_commutator_heisenbergEvolution_le (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ : Interaction X T) {b : ℝ}
    (hHerm : ∀ k, (Φ.term k).IsHermitian) (hb : HasDecayBound G T (fun k ↦ ‖Φ.term k‖) F b)
    {Y Z : Finset V} (hYZ : Disjoint Y Z) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X Y) (hB : B ∈ supportedOperators X Z) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * ‖A‖ * ‖B‖ * ((Real.exp (2 * b * C * |t|) - 1) / C) *
        ∑ x ∈ Y, ∑ y ∈ Z, F (G.edist x y) := sorry

end Propagation

/-- **Locality of the flow.** The evolution by a propagator with stretched-exponential decay moves an
operator on `S` into the neighbourhoods of `S`, up to a stretched-exponential error proportional
to the strength `b` of the interaction. BMNS, Theorem `thm:lrbpe`; MZ, Lemma `lemma:local`. -/
theorem exists_norm_propagator_sub_regionExpectation_le (Kg : ℝ) (kg : ℕ) (b₁ : ℝ) {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : ℝ → Interaction X T) (β : κ → ℝ) (b : ℝ), 0 ≤ b → b ≤ b₁ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) →
      HasDecayBound G T β (stretchedDecayFunction c α (kg + 2)) b →
      ∀ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t) →
      ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ (l : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(U t)ᴴ * A * U t -
            regionExpectation (graphNeighborhood G S l) ((U t)ᴴ * A * U t)‖ ≤
          b * ‖A‖ * S.card * (C * Real.exp (-(c * (l : ℝ) ^ α))) := sorry

/-! ## Package D: the algebra of the stability proof -/

section Stability

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι] {T : ι → Finset V}

/-- **Relative boundedness.** MZ, Proposition `prop:relative_bound`, on a finite graph. -/
theorem relative_bound_of_mul_regionGroundProjection_eq_zero (G : SimpleGraph V)
    {Φ : Interaction X T} (hΦ : ∀ i, (Φ.term i).PosSemidef) (hT : ∀ i, (T i).Nonempty)
    {g w b : ℕ → ℝ} {M : ℕ} (hgap : Φ.HasLocalGap G g M) (hg : ∀ r ≤ M, 0 < g r)
    (hb : ∀ u, ∀ r ≤ M, ((graphBall G u r).card : ℝ) ≤ b r)
    (W : V → ℕ → Matrix (Config X) (Config X) ℂ)
    (hWh : ∀ u, ∀ r ≤ M, (W u r).IsHermitian)
    (hWP : ∀ u, ∀ r ≤ M, W u r * Φ.regionGroundProjection (graphBall G u r) = 0)
    (hWn : ∀ u, ∀ r ≤ M, ‖W u r‖ ≤ w r) {c : ℝ}
    (hc : ∑ r ∈ Finset.range (M + 1), w r / g r * b r ≤ c) :
    ∑ u, ∑ r ∈ Finset.range (M + 1), W u r ≤ (c : ℂ) • Φ.hamiltonian ∧
      -((c : ℂ) • Φ.hamiltonian) ≤ ∑ u, ∑ r ∈ Finset.range (M + 1), W u r := sorry

end Stability

/-- **Local block decomposition.** An operator that commutes with the ground projection and has
rapidly decaying local parts is a sum of local operators annihilated by the local ground
projections, a small operator and a constant. MZ, Lemma `lemma:D_u` and the lemma after it. -/
theorem exists_local_block_decomposition {Δ f : ℕ → ℝ} (hΔ : HasRapidDecay Δ)
    (hf : HasRapidDecay f) (hf0 : ∀ r, 0 ≤ f r) :
    ∃ w : ℕ → ℝ, HasRapidDecay w ∧ (∀ r, 0 ≤ w r) ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ : Interaction X T), (∀ i, (Φ.term i).PosSemidef) →
        Φ.zeroSpace ≠ ⊥ → ∀ M : ℕ, Φ.HasLocalTQO G Δ M → ∀ (u : V) (N : ℕ) (J : ℝ), 0 ≤ J →
        ∀ Z : ℕ → Matrix (Config X) (Config X) ℂ,
        (∀ r, Z r ∈ supportedOperators X (graphBall G u r)) → (∀ r, (Z r).IsHermitian) →
        (∀ r, ‖Z r‖ ≤ J * f r) →
        Commute (∑ r ∈ Finset.range N, Z r) (Φ.regionGroundProjection Finset.univ) →
        ∃ (W : ℕ → Matrix (Config X) (Config X) ℂ) (D : Matrix (Config X) (Config X) ℂ) (e : ℝ),
          (∀ r ≤ M, W r ∈ supportedOperators X (graphBall G u r) ∧ (W r).IsHermitian ∧
            W r * Φ.regionGroundProjection (graphBall G u r) = 0 ∧ ‖W r‖ ≤ J * w r) ∧
          D.IsHermitian ∧ ‖D‖ ≤ J * w M ∧
          ∑ r ∈ Finset.range N, Z r =
            ∑ r ∈ Finset.range (M + 1), W r + D + (e : ℂ) • 1 := sorry

/-- **The continuity argument.** MZ, Section `sec:theorem`, with the transformation of
Proposition `prop:local_decomposition` as the hypothesis `h`. No sites are involved. -/
theorem exists_gap_of_transformation {n : Type*} [Fintype n] [DecidableEq n]
    {H₀ K P₀ : Matrix n n ℂ} (hH₀ : H₀.IsHermitian) (hK : K.IsHermitian) {γ : ℝ} (hγ : 0 < γ)
    (hP₀ : IsStarProjection P₀) (hHP : H₀ * P₀ = 0) (hgap : (γ : ℂ) • (1 - P₀) ≤ H₀) {c η : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 3) (hη0 : 0 ≤ η) (hη : η ≤ γ / 13)
    (h : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ P : ℝ → Matrix n n ℂ, ContinuousOn P (Set.Icc 0 s₀) →
      P 0 = P₀ → (∀ s ∈ Set.Icc (0 : ℝ) s₀, IsSpectralPatch (H₀ + (s : ℂ) • K) (P s) (γ / 2)) →
      ∃ U ∈ unitaryGroup n ℂ, ∃ (W D : Matrix n n ℂ) (e : ℝ), P s₀ = U * P₀ * Uᴴ ∧
        Uᴴ * (H₀ + (s₀ : ℂ) • K) * U = H₀ + W + D + (e : ℂ) • 1 ∧
        -((c : ℂ) • H₀) ≤ W ∧ W ≤ (c : ℂ) • H₀ ∧ ‖D‖ ≤ η) :
    ∃ (P : Matrix n n ℂ) (e : ℝ), IsStarProjection P ∧ Commute (H₀ + K) P ∧
      P.trace = P₀.trace ∧ ‖(H₀ + K - (e : ℂ) • 1) * P‖ ≤ η ∧
      ((e + γ / 2 : ℝ) : ℂ) • (1 - P) ≤ (H₀ + K) * (1 - P) := sorry

/-! ## The two theorems the packages are for -/

/-- **Milestone 1: gapped ground states along a path are related by a quasi-local evolution.**
From packages A, B and C. BMNS, Theorem `thm:lrbpe`, on finite graphs. -/
theorem exists_quasilocal_spectralFlow {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ) (b₀ b₁ Kg : ℝ) (kg : ℕ) :
    ∃ C c α : ℝ, 0 < C ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι] {T : ι → Finset V}
        (G : SimpleGraph V) (Φ Φ' : ℝ → Interaction X T) (P : ℝ → Matrix (Config X) (Config X) ℂ),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, IsUniformlyLocal G (Φ s) R vR b₀ Kg kg ∧
          IsUniformlyLocal G (Φ' s) R vR b₁ Kg kg ∧ (∀ i, ((Φ s).term i).IsHermitian) ∧
          (∀ i, HasDerivWithinAt (fun s ↦ (Φ s).term i) ((Φ' s).term i) (Set.Icc 0 1) s) ∧
          IsSpectralPatch (Φ s).hamiltonian (P s) δ) →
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

end Sites

end ManyBody
