/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Exponential.VectorVariance
public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.Dynamics.UniformlyLocal
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.ManyBody.ChargeTransport.PatchIndex
import QICLean.ManyBody.Hamiltonian.GroundPatch

/-!
# The index of charge transport in a unique gapped ground state

In the unique gapped ground state of a charge-conserving Hamiltonian of bounded range, exponential
clustering and local charge fluctuations hold automatically. The charge that an almost local unitary
operator moves through one boundary of a region is then close to an integer as soon as the ground
state is an approximate eigenvector of the unitary operator. This is the case of rank one of the
index theorem for low-energy patches.

## Main results

* `ManyBody.exists_int_norm_transportedCharge_sub_le_of_isGapped` — the index theorem for a unique
  gapped ground state on an arbitrary finite graph.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Section `sec: case of gapped`, Proposition
  `prop:Ks`, and Theorem `thm:main`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody

universe uV uX uk

/-- **The index theorem for a unique gapped ground state.** For a gap `δ`, the constants of a
uniformly local interaction and a bound `m` on the on-site charges there are `C, c > 0` with the
following property. Let `Ω` be the unique ground state, with a gap at least `δ`, of the Hamiltonian
of such an interaction with Hermitian terms, each conserving the total charge. Let `Q` be the charge
of a region `Γ`, and let every term be supported inside `Γ`, outside `Γ`, in `B₁` or in `B₂`. Let
`S₁` and `S₂` contain the `l`-neighbourhoods of `B₁` and `B₂` and be at distance at least `r ≥ 1`
from each other. Let `U` be a unitary operator such that

* conjugation by `U` maps the operators supported on the `l`-neighbourhood of `B_j` to operators
  supported on `S_j`, up to a relative error `ε_U`;
* `‖Uᴴ Q U - Q - T₁ - T₂‖ ≤ ε_T` with `T₁`, `T₂` Hermitian and supported on `S₁`, `S₂`, chosen such
  that `‖e^{2πi (Q + T₁)} - 1‖ ≤ ε_c`, and `‖T₁‖ ≤ M`;
* the variance of `U` in `Ω` is at most `ν²`.

Then `⟨Ω, T₁ Ω⟩` is within
`C (1 + M) (1 + |V|)² (ε_T + ε_c + ε_U + ν + e^{-c √l} + e^{-c r})` of an integer. Bachmann, Bols,
De Roeck and Fraas, arXiv:1810.07351, Proposition `prop:Ks` together with Theorem `thm:main`. -/
theorem exists_int_norm_transportedCharge_sub_le_of_isGapped {δ : ℝ} (hδ : 0 < δ) (R vR : ℕ)
    (b₀ Kg m : ℝ) (kg : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type uk} [Fintype ι]
      {T : ι → Finset V} {G : SimpleGraph V} {Φ : Interaction X T}
      {q : V → Matrix (Config X) (Config X) ℂ},
      IsUniformlyLocal G Φ R vR b₀ Kg kg → (∀ i, (Φ.term i).IsHermitian) →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ i, Commute (Φ.term i) (regionCharge q Finset.univ)) →
      ∀ {E : ℝ} {Ω : EuclideanSpace ℂ (Config X)}, ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E δ →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∀ {Γ B₁ B₂ S₁ S₂ : Finset V} {l r : ℕ},
      (∀ i, T i ⊆ Γ ∨ Disjoint (T i) Γ ∨ T i ⊆ B₁ ∨ T i ⊆ B₂) →
      graphNeighborhood G B₁ l ⊆ S₁ → graphNeighborhood G B₂ l ⊆ S₂ → 1 ≤ r →
      (∀ x ∈ S₁, ∀ y ∈ S₂, (r : ℕ∞) ≤ G.edist x y) →
      ∀ {U T₁ T₂ : Matrix (Config X) (Config X) ℂ} {M εT εc εU ν : ℝ},
      U ∈ unitaryGroup (Config X) ℂ → T₁.IsHermitian → T₂.IsHermitian →
      T₁ ∈ supportedOperators X S₁ → T₂ ∈ supportedOperators X S₂ → ‖T₁‖ ≤ M → 0 ≤ εU →
      (∀ A ∈ supportedOperators X (graphNeighborhood G B₁ l),
        ∃ A' ∈ supportedOperators X S₁, ‖Uᴴ * A * U - A'‖ ≤ εU * ‖A‖) →
      (∀ A ∈ supportedOperators X (graphNeighborhood G B₂ l),
        ∃ A' ∈ supportedOperators X S₂, ‖Uᴴ * A * U - A'‖ ≤ εU * ‖A‖) →
      ‖Uᴴ * regionCharge q Γ * U - regionCharge q Γ - T₁ - T₂‖ ≤ εT →
      ‖hermitianUnitaryPath (regionCharge q Γ + T₁) (2 * Real.pi) - 1‖ ≤ εc →
      0 ≤ ν → vectorVariance Ω U ≤ ν ^ 2 →
      ∃ k : ℤ, ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) T₁ Ω⟫_ℂ - k‖ ≤
        C * (1 + M) * (1 + Fintype.card V) ^ 2 *
          (εT + εc + εU + ν + Real.exp (-(c * √l)) + Real.exp (-(c * r))) := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    exists_int_norm_trace_transportedCharge_sub_le_of_isLowEnergyPatch_of_hasChargeRange.{uV, uX,
      uk} hδ (by rwa [mul_zero] : 2 * (0 : ℝ) < δ) R vR b₀ Kg |m| kg 0
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ q hΦ hHerm hq hm hcons E Ω hΩ hgap hline Γ B₁ B₂ S₁ S₂ l r hgeo hS₁
    hS₂ hr hdist U T₁ T₂ M εT εc εU ν hU hT₁ hT₂ hT₁S hT₂S hM hεU hU₁ hU₂ hT hc' hν hvar
  have hQ : totalCharge (onSiteCharge q) = regionCharge q := funext (totalCharge_onSiteCharge q)
  obtain ⟨k, hk⟩ := h hΦ hHerm hq.isLocalCharge (hasChargeRange_onSiteCharge _ q)
    (norm_onSiteCharge_le hm) (by rwa [hQ])
    (hgap.isLowEnergyPatch_vecMulVec (Φ.isHermitian_hamiltonian hHerm) hΩ hline)
    ((trace_vecMulVec_star_self hΩ).trans Nat.cast_one.symm) le_rfl
    (by simpa only [graphNeighborhood_zero] using hgeo) hS₁ hS₂ hr
    (by simpa only [graphNeighborhood_zero] using hdist) hU hT₁ hT₂ hT₁S hT₂S hM hεU hU₁ hU₂
    (hQ ▸ hT) (hQ ▸ hc')
    ((norm_commutator_vecMulVec_le hΩ hU hvar).trans_eq (by rw [Real.sqrt_sq hν]))
  rw [trace_vecMulVec_star_mul] at hk
  refine ⟨k, hk.trans ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hεT : 0 ≤ εT := (norm_nonneg _).trans hT
  have hεc : 0 ≤ εc := (norm_nonneg _).trans hc'
  calc _ ≤ C * (1 + M) * (1 + Fintype.card V) ^ 2 *
        (2 * (εT + εc + εU + ν + Real.exp (-(c * √l)) + Real.exp (-(c * r)))) := by
        simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
        gcongr
        linarith [Real.exp_pos (-(c * √l)), Real.exp_pos (-(c * r))]
    _ = _ := by ring

end ManyBody
