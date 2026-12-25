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
import QICLean.ManyBody.ChargeTransport.Fluctuations
import QICLean.ManyBody.ChargeTransport.Index
import QICLean.ManyBody.Hamiltonian.ExponentialClustering

/-!
# The index of charge transport in a unique gapped ground state

In the unique gapped ground state of a charge-conserving Hamiltonian of bounded range, exponential
clustering and local charge fluctuations hold automatically. The charge that an almost local unitary
operator moves through one boundary of a region is then close to an integer as soon as the ground
state is an approximate eigenvector of the unitary operator.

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
  obtain ⟨C₁, c₁, hC₁, hc₁, hfl⟩ :=
    exists_vectorVariance_sub_localFluctuation_le.{uV, uX, uk} hδ R vR b₀ Kg m kg
  obtain ⟨C₂, c₂, hC₂, hc₂, hcl⟩ := exists_norm_ground_correlation_le.{uV, uX, uk} hδ R vR b₀
  refine ⟨125 * (1 + C₁) * (1 + C₁ + C₂), min c₁ (c₂ / 2), by positivity, by positivity, ?_⟩
  intro V _ _ X _ _ ι _ T G Φ q hΦ hHerm hq hm hcons E Ω hΩ hgap hline Γ B₁ B₂ S₁ S₂ l r hgeo hS₁
    hS₂ hr hdist U T₁ T₂ M εT εc εU ν hU hT₁ hT₂ hT₁S hT₂S hM hεU hU₁ hU₂ hT hc hν hvar
  classical
  obtain ⟨hKn, hK⟩ := hfl hΦ hHerm hq hm hcons Γ l
  set I₁ : Finset ι := {i | T i ⊆ B₁}
  set I₂ : Finset ι := {i | T i ⊆ B₂ ∧ ¬ T i ⊆ B₁}
  have hI : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_filter]
    exact fun i _ h h' ↦ h'.2 h
  have hvarK := hK hΩ hgap hline hI fun i hi₁ hi₂ ↦ by
    simp only [I₁, I₂, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hi₁ hi₂
    rcases hgeo i with h | h | h | h
    exacts [Or.inl h, Or.inr h, absurd h hi₁, absurd (hi₂ h) hi₁]
  have hK₁S := localFluctuation_mem (G := G) (Φ := Φ) (Q := regionCharge q) (Γ := Γ) (δ := δ)
    (l := l) (I := I₁) (B := B₁) fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hK₂S := localFluctuation_mem (G := G) (Φ := Φ) (Q := regionCharge q) (Γ := Γ) (δ := δ)
    (l := l) (I := I₂) (B := B₂) fun i hi ↦ (Finset.mem_filter.mp hi).2.1
  obtain ⟨R₁, hR₁, hR₁n⟩ := hU₁ _ hK₁S
  obtain ⟨R₂, hR₂, hR₂n⟩ := hU₂ _ hK₂S
  have hS : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx hx' ↦ by
    have h := hdist x hx x hx'
    rw [SimpleGraph.edist_self, nonpos_iff_eq_zero, Nat.cast_eq_zero] at h
    omega
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  obtain ⟨k, hk⟩ := exists_int_norm_transportedCharge_sub_le hq hS hΩ hU hT₁ hT₂
    (isHermitian_localFluctuation hHerm (hq.isHermitian_regionCharge _))
    (isHermitian_localFluctuation hHerm (hq.isHermitian_regionCharge _)) hT₁S hT₂S
    (supportedOperators_mono hS₁ hK₁S) (supportedOperators_mono hS₂ hK₂S) hR₁ hR₂
    (M := M + C₁ * Fintype.card V) (hM.trans (le_add_of_nonneg_right (by positivity)))
    ((hKn I₁).trans (le_add_of_nonneg_left hM0))
    (hR₁n.trans (mul_le_mul_of_nonneg_left (hKn I₁) hεU))
    (hR₂n.trans (mul_le_mul_of_nonneg_left (hKn I₂) hεU)) hT hc hν hvar (by positivity) hvarK
    (fun A hA B hB ↦ hcl hΦ hHerm hΩ hgap hline hdist hA hB)
  refine ⟨k, hk.trans ?_⟩
  set N : ℝ := 1 + Fintype.card V with hN
  have hN1 : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  have hVN : (Fintype.card V : ℝ) ≤ N := by linarith
  have hSV : (S₁.card : ℝ) + 1 ≤ N := by
    have : (S₁.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ S₁
    linarith
  have hεT : 0 ≤ εT := (norm_nonneg _).trans hT
  have hεc : 0 ≤ εc := (norm_nonneg _).trans hc
  set c := min c₁ (c₂ / 2)
  have hsqrt : √(C₂ * (S₁.card + 1) * Real.exp (-(c₂ * r))) ≤
      (1 + C₂) * N * Real.exp (-(c * r)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : Real.exp (-(c₂ * r)) ≤ Real.exp (-(c * r)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right (min_le_right c₁ (c₂ / 2)) (Nat.cast_nonneg (α := ℝ) r)
      push_cast
      linarith
    have h2 : C₂ * (S₁.card + 1) ≤ ((1 + C₂) * N) ^ 2 := by
      have h3 : 1 ≤ (1 + C₂) * N := one_le_mul_of_one_le_of_one_le (by linarith) hN1
      calc C₂ * (S₁.card + 1) ≤ (1 + C₂) * N := by gcongr; linarith
        _ ≤ _ := le_self_pow₀ h3 two_ne_zero
    rw [mul_pow]
    gcongr
  have hexp : Real.exp (-(c₁ * √l)) ≤ Real.exp (-(c * √l)) := by
    gcongr
    exact min_le_left _ _
  have hsum : εT + εc + εU * (C₁ * Fintype.card V) + ν +
      C₁ * Fintype.card V * Real.exp (-(c₁ * √l)) +
      √(C₂ * (S₁.card + 1) * Real.exp (-(c₂ * r))) ≤ (1 + C₁ + C₂) * N *
        (εT + εc + εU + ν + Real.exp (-(c * √l)) + Real.exp (-(c * r))) := by
    have h1 : 1 ≤ (1 + C₁ + C₂) * N := one_le_mul_of_one_le_of_one_le (by linarith) hN1
    have h2 : C₁ * Fintype.card V ≤ (1 + C₁ + C₂) * N := by gcongr; linarith
    have h3 : (1 + C₂) * N ≤ (1 + C₁ + C₂) * N := by gcongr; linarith
    calc _ ≤ (1 + C₁ + C₂) * N * εT + (1 + C₁ + C₂) * N * εc + εU * ((1 + C₁ + C₂) * N) +
          (1 + C₁ + C₂) * N * ν + (1 + C₁ + C₂) * N * Real.exp (-(c * √l)) +
          (1 + C₁ + C₂) * N * Real.exp (-(c * r)) := by
          gcongr
          · exact le_mul_of_one_le_left hεT h1
          · exact le_mul_of_one_le_left hεc h1
          · exact le_mul_of_one_le_left hν h1
          · exact hsqrt.trans (by gcongr)
      _ = _ := by ring
  have hpre : 1 + (M + C₁ * Fintype.card V) ≤ (1 + C₁) * (1 + M) * N := by
    have h1 : 1 + M ≤ (1 + M) * N := le_mul_of_one_le_right (by linarith) hN1
    have h2 : C₁ * Fintype.card V ≤ C₁ * ((1 + M) * N) := by
      gcongr
      exact hVN.trans (le_mul_of_one_le_left (by linarith) (by linarith))
    linarith
  calc _ ≤ 125 * ((1 + C₁) * (1 + M) * N) * ((1 + C₁ + C₂) * N *
        (εT + εc + εU + ν + Real.exp (-(c * √l)) + Real.exp (-(c * r)))) := by gcongr
    _ = _ := by ring

end ManyBody
