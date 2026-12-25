/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.Charge
public import QICLean.ManyBody.ChargeTransport.Transport
public import QICLean.ManyBody.Dynamics.DecayFunction
import Mathlib.Analysis.Real.Pi.Bounds
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.TransportComposition
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import QICLean.ManyBody.ChargeTransport.Fluctuations
import QICLean.ManyBody.Dynamics.DecayFunction.Neighborhoods
import QICLean.ManyBody.Dynamics.RapidDecay

/-!
# Additivity of the index of charge transport

Two unitary operators `U₁` and `U₂` that move charge through the two parts of the boundary of a
region by `T₁`, `T₁'` and `T₂`, `T₂'` compose to a unitary operator `U₁ U₂` of the same kind, whose
transported charge at the first part is `U₂ᴴ T₁ U₂ + T₂`. If `U₂` almost commutes with a projection
`P`, the trace of this operator against `P` is the sum of the traces of `T₁` and `T₂`: the index is
additive.

## Main results

* `ManyBody.exists_hasRapidDecay_isChargeTransport_mul` — additivity of the index.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Proposition `Prop:Additivity`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {G : SimpleGraph V} {Q : Matrix (Config X) (Config X) ℂ}
  {Sm Sp : Finset V} {f : ℕ → ℝ} {ℓ : ℕ} {C : ℝ}
  {P U Tm Tp U₁ U₂ T₁ T₁' T₂ T₂' : Matrix (Config X) (Config X) ℂ}

/-- The region expectation of an evolved observable onto a neighbourhood of its support. -/
private theorem IsChargeTransport.norm_conj_sub_regionExpectation_le
    (h : IsChargeTransport G Q Sm Sp f ℓ C P U Tm Tp) {S S' : Finset V} {n : ℕ}
    (hS : graphNeighborhood G S n ⊆ S') {A : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X S) :
    ‖Uᴴ * A * U - regionExpectation S' (Uᴴ * A * U)‖ ≤ 2 * |f n| * ‖A‖ * S.card := by
  obtain ⟨A', hA', h'⟩ := h.exists_norm_conj_sub_le S A hA n
  refine (norm_sub_regionExpectation_le_two_mul_norm_sub S' _ A'
    (supportedOperators_mono hS hA')).trans ?_
  calc _ ≤ 2 * (|f n| * ‖A‖ * S.card) := by
        gcongr
        exact h'.trans (by gcongr; exact le_abs_self _)
    _ = _ := by ring

/-- The composition of two almost local unitary operators is almost local, if the balls of radius
`n` have at most `b` sites. -/
private theorem IsChargeTransport.exists_norm_mul_conj_sub_le
    (h₁ : IsChargeTransport G Q Sm Sp f ℓ C P U₁ T₁ T₁')
    (h₂ : IsChargeTransport G Q Sm Sp f ℓ C P U₂ T₂ T₂') (S : Finset V)
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X S) (n : ℕ) {b : ℝ}
    (hb : ∀ x, ((graphBall G x n).card : ℝ) ≤ b) :
    ∃ A' ∈ supportedOperators X (graphNeighborhood G S n),
      ‖(U₁ * U₂)ᴴ * A * (U₁ * U₂) - A'‖ ≤ 2 * (|f (n / 2)| + b * |f (n / 2)|) * ‖A‖ * S.card := by
  set S₁ := graphNeighborhood G S (n / 2) with hS₁
  set B := regionExpectation S₁ (U₁ᴴ * A * U₁) with hB
  have hB1 := h₁.norm_conj_sub_regionExpectation_le (S' := S₁) (n := n / 2) subset_rfl hA
  have hBn : ‖B‖ ≤ ‖A‖ :=
    (norm_regionExpectation_le _).trans
      (MatrixEvolution.norm_conjTranspose_mul_mul_eq h₁.mem_unitaryGroup h₁.mem_unitaryGroup A).le
  have hB2 := h₂.norm_conj_sub_regionExpectation_le
    (graphNeighborhood_graphNeighborhood_subset.trans
      (graphNeighborhood_mono G S (show n / 2 + n / 2 ≤ n by omega)))
    (regionExpectation_mem_supportedOperators S₁ (U₁ᴴ * A * U₁))
  refine ⟨_, regionExpectation_mem_supportedOperators _ (U₂ᴴ * B * U₂), ?_⟩
  have hsplit : (U₁ * U₂)ᴴ * A * (U₁ * U₂) -
      regionExpectation (graphNeighborhood G S n) (U₂ᴴ * B * U₂) =
      U₂ᴴ * (U₁ᴴ * A * U₁ - B) * U₂ + (U₂ᴴ * B * U₂ -
        regionExpectation (graphNeighborhood G S n) (U₂ᴴ * B * U₂)) := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq h₂.mem_unitaryGroup h₂.mem_unitaryGroup]
  have hcard : (S₁.card : ℝ) ≤ b * S.card := by
    calc (S₁.card : ℝ) ≤ ∑ x ∈ S, ((graphBall G x (n / 2)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, b := Finset.sum_le_sum fun x _ ↦
          (Nat.cast_le.mpr (Finset.card_le_card (graphBall_mono G x (Nat.div_le_self n 2)))).trans
            (hb x)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc _ ≤ 2 * |f (n / 2)| * ‖A‖ * S.card + 2 * |f (n / 2)| * ‖A‖ * (b * S.card) :=
        add_le_add hB1 (hB2.trans (by gcongr))
    _ = _ := by ring

/-- The charge transported through the second part of the boundary is bounded like the first one. -/
private theorem IsChargeTransport.norm_plus_le (h : IsChargeTransport G Q Sm Sp f ℓ C P U Tm Tp) :
    ‖Tp‖ ≤ 2 * ‖Q‖ + ‖Tm‖ + f ℓ := by
  have h3 : Tp = Uᴴ * Q * U - Q - Tm - (Uᴴ * Q * U - Q - Tm - Tp) := by abel
  rw [h3]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add_left (norm_sub_le _ _) _)) h.norm_conj_sub_le)).trans_eq ?_
  rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq h.mem_unitaryGroup h.mem_unitaryGroup]
  ring

/-- The normalization `e^{2πi(Q + T₋)} ≈ 1` of the transported charge of a product, where `T₋` is
the localization `E` of `U₂ᴴ T₁ U₂` plus `T₂`. The charge of the region splits into the `q_Z`
meeting the support `D` of `E` and the rest: the first part commutes with `T₂'` and the second with
the operators on `D`. -/
private theorem norm_hermitianUnitaryPath_mul_sub_one_le {q : Finset V →
    Matrix (Config X) (Config X) ℂ} (hq : IsLocalCharge (supportedOperators X) q) {Rq : ℕ}
    (hqR : HasChargeRange G q Rq) {Γ D : Finset V} (hSD : Sm ⊆ D)
    (hD : Disjoint (graphNeighborhood G D Rq) Sp)
    {E : Matrix (Config X) (Config X) ℂ}
    (h₁ : IsChargeTransport G (totalCharge q Γ) Sm Sp f ℓ C P U₁ T₁ T₁')
    (h₂ : IsChargeTransport G (totalCharge q Γ) Sm Sp f ℓ C P U₂ T₂ T₂') (hEh : E.IsHermitian)
    (hEm : E ∈ supportedOperators X D) {θ : ℝ} (hEl : ‖U₂ᴴ * T₁ * U₂ - E‖ ≤ θ) :
    ‖hermitianUnitaryPath (totalCharge q Γ + (E + T₂)) (2 * Real.pi) - 1‖ ≤
      |f ℓ| + |f ℓ| + 2 * Real.pi * (2 * |f ℓ| + θ) := by
  classical
  have hT₂m := supportedOperators_mono hSD h₂.minus_mem
  set Qm := ∑ Z ∈ Γ.powerset with ¬Disjoint Z D, q Z with hQm
  set Qp := ∑ Z ∈ Γ.powerset with Disjoint Z D, q Z with hQp
  have hQs : totalCharge q Γ = Qm + Qp := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hcomm {B : Matrix (Config X) (Config X) ℂ} (hB : B ∈ supportedOperators X D) :
      Commute B Qp ∧ Commute B T₂' :=
    ⟨Commute.sum_right _ _ _ fun Z hZ ↦ commute_of_mem_supportedOperators_of_disjoint hB
      (hq.mem Z) (Finset.mem_filter.mp hZ).2.symm,
      commute_of_mem_supportedOperators_of_disjoint hB h₂.plus_mem
        (hD.mono_left subset_graphNeighborhood)⟩
  have hQmT : Commute Qm T₂' := Commute.sum_left _ _ _ fun Z hZ ↦ by
    by_cases h0 : q Z = 0
    · rw [h0]
      exact Commute.zero_left _
    · exact commute_of_mem_supportedOperators_of_disjoint (supportedOperators_mono
        (hqR.subset_graphNeighborhood h0 (Finset.mem_filter.mp hZ).2) (hq.mem Z)) h₂.plus_mem hD
  have hone := hq.hermitianUnitaryPath_two_pi Γ
  have hs := h₂.norm_conj_sub_le
  have hx := h₂.norm_exp_sub_one_le
  have hx₁ := h₁.norm_exp_sub_one_le
  rw [hQs] at hone hs hx hx₁ ⊢
  exact norm_hermitianUnitaryPath_transport_add_sub_one_le h₂.mem_unitaryGroup
    (hq.isHermitian_sum _) (hq.isHermitian_sum _) h₁.isHermitian_minus hEh h₂.isHermitian_minus
    h₂.isHermitian_plus (hq.commute_sum _ _) hQmT (hcomm hT₂m).1 (hcomm hT₂m).2 (hcomm hEm).1
    (hcomm hEm).2 hone (hq.hermitianUnitaryPath_sum_two_pi _) (hs.trans (le_abs_self _)) hEl
    (hx.trans (le_abs_self _)) (hx₁.trans (le_abs_self _))

/-- The composition of two charge transports, for one system. The operators `E` and `E'` are
localizations of `U₂ᴴ T₁ U₂` and `U₂ᴴ T₁' U₂`, up to an error `θ` which also bounds the errors of
the two factors. -/
private theorem IsChargeTransport.mul (h₁ : IsChargeTransport G Q Sm Sp f ℓ C P U₁ T₁ T₁')
    (h₂ : IsChargeTransport G Q Sm Sp f ℓ C P U₂ T₂ T₂') {Sm' Sp' : Finset V} (hSm : Sm ⊆ Sm')
    (hSp : Sp ⊆ Sp') {θ : ℝ} (hfθ : f ℓ ≤ θ)
    (hE : ‖U₂ᴴ * T₁ * U₂ - regionExpectation Sm' (U₂ᴴ * T₁ * U₂)‖ ≤ θ)
    (hE' : ‖U₂ᴴ * T₁' * U₂ - regionExpectation Sp' (U₂ᴴ * T₁' * U₂)‖ ≤ θ) {g : ℕ → ℝ}
    (hg : 4 * θ ≤ g ℓ)
    (hloc : ∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
      ∃ A' ∈ supportedOperators X (graphNeighborhood G S n),
        ‖(U₁ * U₂)ᴴ * A * (U₁ * U₂) - A'‖ ≤ g n * ‖A‖ * S.card)
    (hexp : ‖hermitianUnitaryPath (Q + (regionExpectation Sm' (U₂ᴴ * T₁ * U₂) + T₂))
      (2 * Real.pi) - 1‖ ≤ g ℓ) :
    IsChargeTransport G Q Sm' Sp' g ℓ (2 * C) P (U₁ * U₂)
      (regionExpectation Sm' (U₂ᴴ * T₁ * U₂) + T₂)
      (regionExpectation Sp' (U₂ᴴ * T₁' * U₂) + T₂') where
  mem_unitaryGroup := mul_mem h₁.mem_unitaryGroup h₂.mem_unitaryGroup
  exists_norm_conj_sub_le := hloc
  isHermitian_minus := (isHermitian_regionExpectation
    (isHermitian_conjTranspose_mul_mul U₂ h₁.isHermitian_minus)).add h₂.isHermitian_minus
  isHermitian_plus := (isHermitian_regionExpectation
    (isHermitian_conjTranspose_mul_mul U₂ h₁.isHermitian_plus)).add h₂.isHermitian_plus
  minus_mem := add_mem (regionExpectation_mem_supportedOperators _ _)
    (supportedOperators_mono hSm h₂.minus_mem)
  plus_mem := add_mem (regionExpectation_mem_supportedOperators _ _)
    (supportedOperators_mono hSp h₂.plus_mem)
  norm_conj_sub_le := by
    set E := regionExpectation Sm' (U₂ᴴ * T₁ * U₂)
    set E' := regionExpectation Sp' (U₂ᴴ * T₁' * U₂)
    have h3 : (U₁ * U₂)ᴴ * Q * (U₁ * U₂) - Q - (E + T₂) - (E' + T₂') =
        U₂ᴴ * (U₁ᴴ * Q * U₁ - Q - T₁ - T₁') * U₂ + (U₂ᴴ * Q * U₂ - Q - T₂ - T₂') +
          (U₂ᴴ * T₁ * U₂ - E) + (U₂ᴴ * T₁' * U₂ - E') := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [h3]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      (norm_add_le _ _) hE)) hE').trans ?_)
    rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq h₂.mem_unitaryGroup h₂.mem_unitaryGroup]
    linarith [h₁.norm_conj_sub_le, h₂.norm_conj_sub_le]
  norm_exp_sub_one_le := hexp
  norm_minus_le := by
    have h3 := (norm_regionExpectation_le (D := Sm') (U₂ᴴ * T₁ * U₂)).trans
      (MatrixEvolution.norm_conjTranspose_mul_mul_eq h₂.mem_unitaryGroup h₂.mem_unitaryGroup T₁).le
    exact (norm_add_le _ _).trans (by linarith [h₁.norm_minus_le, h₂.norm_minus_le])
  norm_commutator_le := by
    have h3 : U₁ * U₂ * P - P * (U₁ * U₂) = U₁ * (U₂ * P - P * U₂) + (U₁ * P - P * U₁) * U₂ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ h₁.mem_unitaryGroup,
      CStarRing.norm_mul_mem_unitary _ h₂.mem_unitaryGroup]
    linarith [h₁.norm_commutator_le, h₂.norm_commutator_le, (norm_nonneg _).trans hE]

/-- The trace of a charge against `P` hardly changes under conjugation by `U`. -/
private theorem IsChargeTransport.norm_trace_mul_conj_sub_le
    (h : IsChargeTransport G Q Sm Sp f ℓ C P U Tm Tp) (hP : IsStarProjection P) {p : ℕ}
    (hp : P.trace = p) (T : Matrix (Config X) (Config X) ℂ) :
    ‖(P * (Uᴴ * T * U - T)).trace‖ ≤ 2 * p * f ℓ * ‖T‖ := by
  have h3 := norm_trace_mul_commutator_le hP hp h.norm_commutator_le (Uᴴ * T)
  rwa [← Matrix.mul_assoc U, show U * Uᴴ = 1 from mem_unitaryGroup_iff.mp h.mem_unitaryGroup,
    Matrix.one_mul, show ‖Uᴴ * T‖ = ‖T‖ from
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem h.mem_unitaryGroup)] at h3

universe uV uX

/-- **Additivity of the index.** Fix a function `f` of rapid decay, constants `C`, `D`, `K_g` and
`k_g`, a range `R_q` and a bound `m` on the norms of the charges `q_Z`. There is a function `g` of
rapid decay with the following property, for every `ℓ`, every finite graph with at most
`C (1 + ℓ)^D` sites whose spheres of radius `r` have at most `K_g (r + 1)^{k_g}` sites, every spin
system on it with local charges of range `R_q`, and every projection `P` of trace `p`. Let `Q` be
the charge of a region `Γ`, and let `S₋` and `S₊` be regions at distance at least `3 ℓ`. Let `U₁`
and `U₂` be unitary operators that almost commute with `P`, are almost local and transport the
charge `Q` by `T₁`, `T₁'` and `T₂`, `T₂'`, supported in `S₋` and `S₊`, with errors `f(ℓ)`, see
`IsChargeTransport`. Then `U₁ U₂` has the same properties, with errors `g(ℓ)`, for operators `T` and
`T'` supported in the `ℓ`-neighbourhoods of `S₋` and `S₊`, where `T` is within `g(ℓ)` of
`U₂ᴴ T₁ U₂ + T₂`; and `tr(P T)` is within `p g(ℓ)` of `tr(P T₁) + tr(P T₂)`. Bachmann, Bols, De
Roeck and Fraas, arXiv:2001.06458, Proposition `Prop:Additivity`, where `ℓ` is proportional to the
diameter of the graph.

The supports widen because `U₂` moves the support of `T₁`; the source works with supports up to
rapidly decaying tails. It writes the product as `U₂ U₁`, but computes with
`U₂ᴴ U₁ᴴ Q U₁ U₂`, which is the conjugation by `U₁ U₂`. No Hamiltonian enters: for a low-energy
patch `P` the three traces are close to integers by the index theorem
`exists_hasRapidDecay_trace_transportedCharge_of_hasChargeRange`.

**Scope restriction (spin systems):** the source treats spin systems and lattice fermions on the
same footing; this is the statement for spin systems, with the charges of Section `sec:charge`. See
`docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_isChargeTransport_mul {f : ℕ → ℝ} (hf : HasRapidDecay f)
    (C Kg m : ℝ) (D kg Rq : ℕ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {G : SimpleGraph V}
      {q : Finset V → Matrix (Config X) (Config X) ℂ} {Γ Sm Sp : Finset V} {ℓ p : ℕ}
      {P U₁ U₂ T₁ T₁' T₂ T₂' : Matrix (Config X) (Config X) ℂ},
      -- the geometry
      (∀ x (r : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = r).card : ℝ) ≤
        Kg * ((r : ℝ) + 1) ^ kg) →
      (Fintype.card V : ℝ) ≤ C * (1 + ℓ) ^ D →
      (∀ x ∈ Sm, ∀ y ∈ Sp, ((3 * ℓ : ℕ) : ℕ∞) ≤ G.edist x y) →
      -- the charges and the projection
      IsLocalCharge (supportedOperators X) q → HasChargeRange G q Rq → (∀ Z, ‖q Z‖ ≤ m) →
      IsStarProjection P → P.trace = p →
      -- the unitary operators
      IsChargeTransport G (totalCharge q Γ) Sm Sp f ℓ C P U₁ T₁ T₁' →
      IsChargeTransport G (totalCharge q Γ) Sm Sp f ℓ C P U₂ T₂ T₂' →
      ∃ T T' : Matrix (Config X) (Config X) ℂ,
        IsChargeTransport G (totalCharge q Γ) (graphNeighborhood G Sm ℓ) (graphNeighborhood G Sp ℓ)
          g ℓ (2 * C) P (U₁ * U₂) T T' ∧
        ‖T - (U₂ᴴ * T₁ * U₂ + T₂)‖ ≤ g ℓ ∧
        ‖(P * T).trace - ((P * T₁).trace + (P * T₂).trace)‖ ≤ p * g ℓ := by
  obtain ⟨K, hK⟩ := exists_nat_ge (|Kg| * ((Rq : ℝ) + 1) ^ (kg + 1))
  obtain ⟨F, hF0, hFb⟩ := hf.exists_nonneg_bound 0
  set N : ℕ → ℝ := fun ℓ ↦ (1 + |C|) * ((ℓ : ℝ) + 1) ^ D with hN
  have hN1 (ℓ : ℕ) : 1 ≤ N ℓ := one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg C])
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]))
  have hNmul {h : ℕ → ℝ} (hh : HasRapidDecay h) : HasRapidDecay fun ℓ ↦ N ℓ * h ℓ := by
    simpa only [hN, mul_assoc] using (hh.pow_mul D).const_mul (1 + |C|)
  -- `M N` bounds the transported charges, and `θ` the error of their localization
  set M : ℝ := 2 * (|m| * (1 + 2 ^ K)) + |C| + F + 1 with hM
  have hM1 : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  set θ : ℕ → ℝ := fun ℓ ↦ 2 * M * (N ℓ * (N ℓ * |f ℓ|)) with hθ
  set a : ℕ → ℝ := fun n ↦
    2 * (|f (n / 2)| + |Kg| * (((n : ℝ) + 1) ^ (kg + 1) * |f (n / 2)|)) with ha
  have ha0 (n : ℕ) : 0 ≤ a n := by positivity
  have hθ0 (n : ℕ) : 0 ≤ θ n := by have := hN1 n; positivity
  have hi0 (n : ℕ) : 0 ≤ if n < Rq + 1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  refine ⟨fun n ↦ a n + (22 * θ n + 2 * if n < Rq + 1 then 1 else 0),
    ((hf.half.abs.add ((hf.half.abs.pow_mul _).const_mul _)).const_mul 2).add
      ((((hNmul (hNmul hf.abs)).const_mul _).const_mul _).add ((hasRapidDecay_ite _).const_mul 2)),
    ?_⟩
  intro V _ _ X _ _ G q Γ Sm Sp ℓ p P U₁ U₂ T₁ T₁' T₂ T₂' hsphere hcard hdist hq hqR hm hP hp h₁ h₂
  have hball := card_graphBall_le_of_card_sphere_le hsphere
  have hN0 := zero_le_one.trans (hN1 ℓ)
  have hθℓ := hθ0 ℓ
  have haℓ := ha0 ℓ
  have hiℓ := hi0 ℓ
  have hVN : (Fintype.card V : ℝ) ≤ N ℓ := by
    refine hcard.trans ?_
    simp only [hN]
    rw [add_comm (1 : ℝ) ℓ]
    gcongr
    linarith [le_abs_self C]
  have hQn : ‖totalCharge q Γ‖ ≤ |m| * (1 + 2 ^ K) * N ℓ := by
    refine (hqR.norm_totalCharge_le (fun x ↦ by exact_mod_cast (hball x Rq).trans hK)
      (fun Z ↦ (hm Z).trans (le_abs_self m)) _).trans ?_
    rw [mul_assoc]
    gcongr
    nlinarith [hN1 ℓ, pow_pos (two_pos (α := ℝ)) K]
  have hfF : |f ℓ| ≤ F := by simpa using hFb ℓ
  have hT₁n : ‖T₁‖ ≤ |C| * N ℓ := h₁.norm_minus_le.trans (by gcongr; exact le_abs_self C)
  have hμ0 : 0 ≤ |m| * (1 + 2 ^ K) := by positivity
  have hT₁M : ‖T₁‖ ≤ M * N ℓ := hT₁n.trans (by gcongr; linarith)
  have hT₁M' : ‖T₁'‖ ≤ M * N ℓ := by
    refine h₁.norm_plus_le.trans ?_
    rw [hM]
    nlinarith [(le_abs_self (f ℓ)).trans hfF, hN1 ℓ]
  have hfN : 2 * |f ℓ| * (M * N ℓ) ≤ θ ℓ := by
    calc _ = 2 * M * (1 * (N ℓ * |f ℓ|)) := by ring
      _ ≤ _ := by simp only [hθ]; gcongr; exact hN1 ℓ
  have hfθ : 2 * |f ℓ| ≤ θ ℓ :=
    (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hM1 (hN1 ℓ))).trans hfN
  have hfℓ := le_abs_self (f ℓ)
  have hfℓ0 := abs_nonneg (f ℓ)
  have hloc {S : Finset V} {B : Matrix (Config X) (Config X) ℂ} (hB : B ∈ supportedOperators X S)
      (hBn : ‖B‖ ≤ M * N ℓ) :
      ‖U₂ᴴ * B * U₂ - regionExpectation (graphNeighborhood G S ℓ) (U₂ᴴ * B * U₂)‖ ≤ θ ℓ := by
    refine (h₂.norm_conj_sub_regionExpectation_le subset_rfl hB).trans ?_
    calc _ ≤ 2 * |f ℓ| * (M * N ℓ) * N ℓ := by
          gcongr
          exact (Nat.cast_le.mpr (Finset.card_le_univ S)).trans hVN
      _ = _ := by simp only [hθ]; ring
  have hE := hloc h₁.minus_mem hT₁M
  set E := regionExpectation (graphNeighborhood G Sm ℓ) (U₂ᴴ * T₁ * U₂)
  have hEh : E.IsHermitian :=
    isHermitian_regionExpectation (isHermitian_conjTranspose_mul_mul U₂ h₁.isHermitian_minus)
  have hdiff : ‖E + T₂ - (U₂ᴴ * T₁ * U₂ + T₂)‖ ≤ θ ℓ := by
    rwa [add_sub_add_right_eq_sub, norm_sub_rev]
  refine ⟨E + T₂, _, h₁.mul h₂ subset_graphNeighborhood subset_graphNeighborhood (θ := θ ℓ)
    (by linarith) hE (hloc h₁.plus_mem hT₁M') (by linarith) (fun S A hA n ↦ ?_) ?_,
    hdiff.trans (by beta_reduce; linarith), ?_⟩
  · obtain ⟨A', hA', h⟩ := h₁.exists_norm_mul_conj_sub_le h₂ S hA n (hball · n)
    refine ⟨A', hA', h.trans ?_⟩
    gcongr
    have := hθ0 n
    have := hi0 n
    simp only [ha]
    linarith
  · rcases Nat.lt_or_ge ℓ (Rq + 1) with hℓ | hℓ
    · refine (norm_sub_le _ _).trans ((add_le_add (CStarRing.norm_le_one_of_mem_unitary
        (SpectralFilter.hermitianUnitaryPath_mem_unitary ((hq.isHermitian_totalCharge _).add
          (hEh.add h₂.isHermitian_minus)) _)) (CStarRing.norm_le_one_of_mem_unitary
            (one_mem (unitaryGroup (Config X) ℂ)))).trans ?_)
      rw [ite_eq_left hℓ]
      linarith
    · refine (norm_hermitianUnitaryPath_mul_sub_one_le hq hqR subset_graphNeighborhood ?_ h₁ h₂ hEh
        (regionExpectation_mem_supportedOperators _ _) hE).trans ?_
      · refine Finset.disjoint_left.mpr fun y hy hy' ↦ ?_
        obtain ⟨x, hx, hxy⟩ :=
          mem_graphNeighborhood.mp (graphNeighborhood_graphNeighborhood_subset hy)
        have := Nat.cast_le.mp ((hdist x hx y hy').trans hxy)
        omega
      · nlinarith [Real.pi_lt_d2, Real.pi_pos]
  · -- the trace of the transported charge
    have h6 : (P * (E + T₂)).trace - ((P * T₁).trace + (P * T₂).trace) =
        (P * (E + T₂ - (U₂ᴴ * T₁ * U₂ + T₂))).trace + (P * (U₂ᴴ * T₁ * U₂ - T₁)).trace := by
      simp only [Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add]
      ring
    rw [h6]
    calc _ ≤ p * θ ℓ + 2 * p * |f ℓ| * (M * N ℓ) := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_trace_projection_mul_le hP hp _).trans
            (by gcongr)) ((h₂.norm_trace_mul_conj_sub_le hP hp T₁).trans (by gcongr)))
      _ ≤ p * (θ ℓ + θ ℓ) := by
          rw [mul_add, mul_comm 2 (p : ℝ), mul_assoc, mul_assoc]
          gcongr
          linarith
      _ ≤ _ := by gcongr; linarith

end ManyBody
