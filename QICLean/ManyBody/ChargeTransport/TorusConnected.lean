/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ConnectedTransport
public import QICLean.ManyBody.ChargeTransport.RapidTransport
public import QICLean.ManyBody.ChargeTransport.Torus
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.Propagation.Interval
import QICLean.ManyBody.ChargeTransport.TorusGapped
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Dynamics.DecayPropagation
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# Unitaries connected to the identity on the torus

Let `U` be the propagator of a family of interactions on the torus `ℤ_L^d`, depending continuously
on the time `s ∈ [0, 1]`, with a rapid pair bound at each instant and terms that
conserve the total charge. Then `U(t)` satisfies the locality hypotheses of the index theorem, and
the charge that it transports into the half torus is the sum of the charges transported by the
propagators of the terms inside the two strips, up to errors of rapid decay in the side length.
For a generator independent of time the propagators are exponentials.

## Main results

* `ManyBody.IsChargeDrive.torus` and `ManyBody.norm_regionTransport_le_rapid` give explicit
  results for rapid kernels with no bound on on-site terms. Below we recover the original
  uniform statements as corollaries.

* `ManyBody.exists_hasRapidDecay_propagatorTransport` — the locality of the propagator and the
  decomposition of the transported charge, for a generator depending on time.
* `ManyBody.exists_hasRapidDecay_regionTransport` — the same for a generator independent of time.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Proposition
  `prop:Nu if connected to 1`, and Corollary `cor: u connected` under a stretched-exponential
  decay bound.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section Decay

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V} {Ψ : Interaction X T}
  {G : SimpleGraph V} {β : κ → ℝ}

variable {c α b : ℝ} {k : ℕ}

/-- The terms with two sites at distance larger than `r` have total norm at most
`|V|² b e^{-c r^α}`. -/
theorem HasDecayBound.sum_of_lt_edist_le (hβ : ∀ i, 0 ≤ β i) (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hb : 0 ≤ b) (h : HasDecayBound G T β (stretchedDecayFunction c α k) b)
    {N : Finset κ} {r : ℕ} (hN : ∀ i ∈ N, ∃ x ∈ T i, ∃ y ∈ T i, (r : ℕ∞) ≤ G.edist x y) :
    ∑ i ∈ N, β i ≤ (Fintype.card V : ℝ) ^ 2 * b * Real.exp (-(c * (r : ℝ) ^ α)) := by
  classical
  have hF (x y : V) (hxy : (r : ℕ∞) ≤ G.edist x y) :
      stretchedDecayFunction c α k (G.edist x y) ≤ Real.exp (-(c * (r : ℝ) ^ α)) := by
    refine (stretchedDecayFunction_le_exp_mul hc hα k hxy).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le ?_)
    generalize G.edist x y = d
    induction d using ENat.recTopCoe with
    | top => simp
    | coe d =>
      refine (stretchedDecayFunction_le_inv_pow le_rfl d).trans ?_
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
  calc ∑ i ∈ N, β i
      ≤ ∑ i ∈ N, ∑ x, ∑ y,
          if (r : ℕ∞) ≤ G.edist x y ∧ x ∈ T i ∧ y ∈ T i then β i else 0 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨x, hx, y, hy, hxy⟩ := hN i hi
        have h0 (x y : V) : 0 ≤ if (r : ℕ∞) ≤ G.edist x y ∧ x ∈ T i ∧ y ∈ T i then β i
            else 0 := by split_ifs; exacts [hβ i, le_rfl]
        calc β i = if (r : ℕ∞) ≤ G.edist x y ∧ x ∈ T i ∧ y ∈ T i then β i else 0 :=
              (ite_eq_left ⟨hxy, hx, hy⟩).symm
          _ ≤ _ := Finset.single_le_sum (f := fun y ↦ if (r : ℕ∞) ≤ G.edist x y ∧ x ∈ T i ∧ y ∈ T i
              then β i else 0) (fun y _ ↦ h0 x y) (Finset.mem_univ y)
          _ ≤ _ := Finset.single_le_sum (f := fun x ↦ ∑ y, if (r : ℕ∞) ≤ G.edist x y ∧ x ∈ T i ∧
              y ∈ T i then β i else 0) (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ h0 x y)
              (Finset.mem_univ x)
    _ = ∑ x, ∑ y, ∑ i ∈ N,
          if (r : ℕ∞) ≤ G.edist x y ∧ x ∈ T i ∧ y ∈ T i then β i else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ ≤ ∑ _x : V, ∑ _y : V, b * Real.exp (-(c * (r : ℝ) ^ α)) := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hxy : (r : ℕ∞) ≤ G.edist x y
        · simp only [hxy, true_and]
          rw [← Finset.sum_filter]
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (Finset.subset_univ N)) fun _ _ _ ↦
              hβ _).trans ((h x y).trans ?_)
          exact mul_le_mul_of_nonneg_left (hF x y hxy) hb
        · simp only [hxy, false_and, ite_false, Finset.sum_const_zero]
          positivity
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- The norms of the terms with nonempty supports sum to at most `b |V|`. -/
theorem HasDecayBound.sum_le (hβ : ∀ i, 0 ≤ β i) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hT : ∀ i, (T i).Nonempty) (h : HasDecayBound G T β (stretchedDecayFunction c α k) b) :
    ∑ i, β i ≤ Fintype.card V * b := by
  classical
  calc ∑ i, β i ≤ ∑ i, ∑ x, if x ∈ T i then β i else 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact le_mul_of_one_le_left (hβ _) (by exact_mod_cast (hT i).card_pos)
    _ = ∑ x, ∑ i with x ∈ T i ∧ x ∈ T i, β i := by
        rw [Finset.sum_comm]
        simp only [and_self, Finset.sum_filter]
    _ ≤ ∑ _x : V, b := by
        refine Finset.sum_le_sum fun x _ ↦ (h x x).trans (mul_le_of_le_one_right hb ?_)
        rw [SimpleGraph.edist_self]
        exact (stretchedDecayFunction_le_inv_pow hc 0).trans (by simp)
    _ = _ := by simp

end Decay

section Strips

variable {d L : ℕ} [NeZero L] (j : Fin d)

/-- The strips of half width `L / 8` around the slices `0` and `L / 2` are disjoint. -/
theorem disjoint_torusStrip_div_eight (hL : 2 ≤ L) : Disjoint (torusStrip j 0 (L / 8))
    (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) :=
  Finset.disjoint_left.mpr fun x hx hy ↦ by
    have := le_natAbs_valMinAbs_sub_of_mem_torusStrip hx hy
    rw [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero] at this
    omega

theorem halfTorus_eq_empty (hL : ¬ 2 ≤ L) : halfTorus (L := L) j = ∅ := by
  have h0 : L / 2 = 0 := by omega
  simp [halfTorus, h0]

variable {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} {T : κ → Finset (Fin d → ZMod L)}
  {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ}

/-- A region of diameter at most `L / 64` lies in the strip of half width `L / 8` around a slice,
or it avoids the neighbourhood of radius `L / 64` of the strip of half width `2 (L / 64)`. -/
theorem subset_torusStrip_or_disjoint_graphNeighborhood {S : Finset (Fin d → ZMod L)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, (torusGraph d L).edist x y ≤ (L / 64 : ℕ)) (a : ZMod L) :
    S ⊆ torusStrip j a (L / 8) ∨
      Disjoint S (graphNeighborhood (torusGraph d L) (torusStrip j a (2 * (L / 64))) (L / 64)) := by
  by_cases h : Disjoint S
    (graphNeighborhood (torusGraph d L) (torusStrip j a (2 * (L / 64))) (L / 64))
  · exact .inr h
  · obtain ⟨x, hx, hxD⟩ := Finset.not_disjoint_iff.mp h
    refine .inl fun y hy ↦ torusStrip_subset (a := a) (b := a) (w := 2 * (L / 64) + L / 64 + L / 64)
      (by simp; omega) ?_
    exact graphNeighborhood_torusStrip_subset j a _ _ (mem_graphNeighborhood.mpr
      ⟨x, graphNeighborhood_torusStrip_subset j a _ _ hxD, hS x hx y hy⟩)

/-- A charge-conserving term of diameter at most `r` has no current through the boundary of
the half torus unless it lies in the strip of half width `2 r` around `0` or `L / 2`. -/
theorem chargeCurrent_eq_zero_or_subset_torusStrip (Φ : Interaction X T)
    (hq : IsOnSiteCharge q) {r : ℕ} {k : κ}
    (hcons : Commute (Φ.term k) (regionCharge q Finset.univ))
    (hk : ∀ x ∈ T k, ∀ y ∈ T k, (torusGraph d L).edist x y ≤ r) :
    chargeCurrent Φ (regionCharge q) (halfTorus j) k = 0 ∨
      T k ⊆ torusStrip j 0 (2 * r) ∨
      T k ⊆ torusStrip j ((L / 2 : ℕ) : ZMod L) (2 * r) := by
  rcases subset_halfTorus_or_subset_torusStrip j hk with h | h | h
  · exact .inl (chargeCurrent_eq_zero hq hcons (.inl h))
  · exact .inl (chargeCurrent_eq_zero hq hcons (.inr h))
  · exact .inr h

/-- Let `2 r ≤ L / 8`. Inside the strip of half width `L / 8` around `0` or `L / 2`, a
charge-conserving term of diameter at most `r` with a current lies in the strip of half width
`2 r`. -/
theorem chargeCurrent_eq_zero_or_subset_torusStrip_of_subset (Φ : Interaction X T)
    (hq : IsOnSiteCharge q) {r : ℕ} {k : κ}
    (hcons : Commute (Φ.term k) (regionCharge q Finset.univ))
    (hT : (T k).Nonempty)
    (hk : ∀ x ∈ T k, ∀ y ∈ T k, (torusGraph d L).edist x y ≤ r) {a : ZMod L}
    (hr : 2 * r ≤ L / 8) (ha : a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L))
    (hkW : T k ⊆ torusStrip j a (L / 8)) :
    chargeCurrent Φ (regionCharge q) (halfTorus j) k = 0 ∨
      T k ⊆ torusStrip j a (2 * r) := by
  have hsub (b : ZMod L) : torusStrip j b (2 * r) ⊆ torusStrip j b (L / 8) :=
    torusStrip_subset (by simpa using hr)
  by_cases hL : 2 ≤ L
  · obtain ⟨x, hx⟩ := hT
    have hdisj := Finset.disjoint_left.mp (disjoint_torusStrip_div_eight j hL)
    rcases chargeCurrent_eq_zero_or_subset_torusStrip j Φ hq hcons hk with h | h | h
    · exact .inl h
    · rcases ha with rfl | rfl
      · exact .inr h
      · exact absurd (hkW hx) (hdisj (hsub _ (h hx)))
    · rcases ha with rfl | rfl
      · exact absurd (hsub _ (h hx)) (hdisj (hkW hx))
      · exact .inr h
  · exact .inl (chargeCurrent_eq_zero hq hcons (.inr (by rw [halfTorus_eq_empty j hL]; simp)))

/-- The current through one boundary of the half torus, for terms of diameter at most `r` with
`2 r ≤ L / 8`: the terms in the strip of half width `L / 8` carry the same current as those in the
strip of half width `2 r`. -/
theorem sum_chargeCurrent_torusStrip [Fintype κ] (Φ : Interaction X T) (hq : IsOnSiteCharge q)
    {r : ℕ} (hcons : ∀ k, Commute (Φ.term k) (regionCharge q Finset.univ))
    (hT : ∀ k, (T k).Nonempty)
    (hk : ∀ k, ∀ x ∈ T k, ∀ y ∈ T k, (torusGraph d L).edist x y ≤ r) {a : ZMod L}
    (hr : 2 * r ≤ L / 8) (ha : a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L)) :
    ∑ k with T k ⊆ torusStrip j a (2 * r), chargeCurrent Φ (regionCharge q) (halfTorus j) k =
      ∑ k with T k ⊆ torusStrip j a (L / 8), chargeCurrent Φ (regionCharge q) (halfTorus j) k :=
  Finset.sum_subset (Finset.monotone_filter_right _ fun k _ h ↦
      h.trans (torusStrip_subset (by simpa using hr)))
    fun k h h' ↦ (chargeCurrent_eq_zero_or_subset_torusStrip_of_subset j Φ hq (hcons k) (hT k)
      (hk k) hr ha (Finset.mem_filter.mp h).2).resolve_right fun h1 ↦
        h' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)

end Strips

universe uV uX uk in
/-- **Locality of the flow between two times.** The propagator `U` of an interaction with a
stretched-exponential decay bound, between two times `r ≤ s` in `[0, 1]`, moves an operator on `S`
into the neighbourhood of radius `l` of `S` up to `b ‖A‖ |S| C e^{-c l^α}`. -/
theorem exists_norm_propagator_mul_sub_regionExpectation_le (Kg : ℝ) (kg : ℕ) (b₁ : ℝ)
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type uV} [Fintype V] [DecidableEq V] {X : V → Type uX}
      [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {κ : Type uk} [Fintype κ] {T : κ → Finset V}
      (G : SimpleGraph V),
      (∀ x (d : ℕ), ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤
        Kg * ((d : ℝ) + 1) ^ kg) →
      ∀ (Φ : ℝ → Interaction X T) (β : κ → ℝ) (b : ℝ), 0 ≤ b → b ≤ b₁ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) →
      HasDecayBound G T β (stretchedDecayFunction c α (kg + 2)) b →
      ∀ U : ℝ → Matrix (Config X) (Config X) ℂ, U 0 = 1 →
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t) →
      ∀ (S : Finset V), ∀ A ∈ supportedOperators X S, ∀ (l : ℕ) (r s : ℝ), r ∈ Icc (0 : ℝ) 1 →
        r ≤ s → s ≤ 1 →
        ‖(U s * (U r)ᴴ)ᴴ * A * (U s * (U r)ᴴ) -
            regionExpectation (graphNeighborhood G S l) ((U s * (U r)ᴴ)ᴴ * A * (U s * (U r)ᴴ))‖ ≤
          b * ‖A‖ * S.card * (C * Real.exp (-(c * (l : ℝ) ^ α))) := by
  obtain ⟨C, hC, hloc⟩ :=
      exists_norm_propagator_sub_regionExpectation_le.{uV, max uV uX, uk} Kg kg b₁
    hc hα hα1
  refine ⟨C, hC, ?_⟩
  intro V _ _ X _ _ κ _ T G hG Φ β b hb0 hb₁ hHerm hcont hβ hb U hU0 hU S A hA l r s hr hrs hs
  exact propagator_mul_of_local (P := fun Ψ ↦ ∀ k, ‖Ψ.term k‖ ≤ β k)
    (Q := fun _ Y ↦ ‖Yᴴ * A * Y - regionExpectation (graphNeighborhood G S l)
      (Yᴴ * A * Y)‖ ≤ b * ‖A‖ * S.card * (C * Real.exp (-(c * (l : ℝ) ^ α))))
    hHerm hcont hβ hU0 hU hr hrs hs fun Ψ hΨ hc' hβ' W hW₀ hW _ ht ↦
      hloc G hG Ψ β b hb0 hb₁ hΨ hc' hβ' hb W hW₀ hW S A hA l _ ht

private theorem combined_torus_bound {F : ℕ∞ → ℝ} {α : ℝ}
    (hF : HasStretchedRate (fun r : ℕ ↦ F r) α) (hα : 0 < α) (hα1 : α ≤ 1)
    (d : ℕ) (b₁ m C : ℝ) (hC : 0 ≤ C) :
    ∃ f : ℕ → ℝ, HasRapidDecay f ∧ (∀ n, 0 ≤ f n) ∧
      (∀ n, C * torusPropagation d F b₁ n ≤ f n) ∧
      ∀ n, C * torusTransport d F b₁ m n ≤ f n := by
  have h := hasStretchedRate_torusPropagation hF hα hα1 d b₁
  have h' := hasStretchedRate_torusTransport hF hα hα1 d b₁ m
  exact ⟨_, ((h.const_mul C).add (h'.const_mul C)).hasRapidDecay hα,
    fun _ ↦ add_nonneg (mul_nonneg hC (torusPropagation_nonneg ..))
      (mul_nonneg hC (torusTransport_nonneg ..)),
    fun _ ↦ le_add_of_nonneg_right (mul_nonneg hC (torusTransport_nonneg ..)),
    fun _ ↦ le_add_of_nonneg_left (mul_nonneg hC (torusPropagation_nonneg ..))⟩

/-- **Unitaries connected to the identity.** Fix the dimension, a stretched-exponential decay
function, and bounds `b₁` on the strength of the interaction and `m` on the on-site charges. There
is a function `f` of rapid decay such that the following holds for every side length `L`, every
direction and every family `Ψ(s)`, `s ∈ [0, 1]`, of interactions on the torus with these bounds,
continuous in `s`, with Hermitian terms of nonempty support that commute with the total charge.
Let `U` solve `∂_s U(s) = i G(s) U(s)`, `U(0) = 1`, for `G(s)` the Hamiltonian of `Ψ(s)`, and let
`U_a` solve the same equation with the terms inside the strip of half width `L / 8` around the
slice `a`, for `a = 0` and `a = L / 2`. For `t ∈ [0, 1]`

* `U(t)` is almost local: `‖U(t)* A U(t) - E (U(t)* A U(t))‖ ≤ f(n) ‖A‖ |S|` for `A` supported on
  `S` and the region expectation `E` onto the neighbourhood of radius `n` of `S`;
* `‖U(t)* Q U(t) - Q - T₀ - T_{L/2}‖ ≤ f(L)` for the charge `Q` of the half torus and the charges
  `T_a = U_a(t)* Q U_a(t) - Q` transported by the terms inside the two strips;
* the evolution of the current `J_a` through either boundary by `U_a(t)` is, up to `b f(L)`, its
  evolution by `U(t)`.

Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Proposition `prop:Nu if connected to 1`,
at the end time `t = 1`. The source writes the flow as `i ∂_s U = G(s) U`: this is the flow above
for the interactions `-Ψ(s)`, which have the same norms, supports and charge conservation.

For instantaneous rapid pair bounds use `IsChargeDrive.torus`. Corollary `cor: u connected`
allows terms of every diameter and asks only that `|Λ|⁻¹ ∑_{diam X ≥ R} ‖Φ_X(s)‖` decay faster
than any power of `R`; here the terms satisfy the stronger pairwise stretched-exponential bound.
See `docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_propagatorTransport (d : ℕ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hα1 : α ≤ 1) (b₁ m : ℝ) :
    ∃ f : ℕ → ℝ, HasRapidDecay f ∧ (∀ n, 0 ≤ f n) ∧ ∀ (L : ℕ) [NeZero L] (j : Fin d)
      {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {κ : Type*} [Fintype κ] {T : κ → Finset (Fin d → ZMod L)} (Ψ : ℝ → Interaction X T)
      (β : κ → ℝ) {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ} {b : ℝ},
      0 ≤ b → b ≤ b₁ → (∀ k, (T k).Nonempty) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ((Ψ s).term k).IsHermitian) →
      (∀ k, ContinuousOn (fun s ↦ (Ψ s).term k) (Icc 0 1)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ‖(Ψ s).term k‖ ≤ β k) →
      HasDecayBound (torusGraph d L) T β (stretchedDecayFunction c α (d + 2)) b →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ k, Commute ((Ψ s).term k) (regionCharge q Finset.univ)) →
      ∀ (U : ℝ → Matrix (Config X) (Config X) ℂ)
        (Ua : ZMod L → ℝ → Matrix (Config X) (Config X) ℂ), U 0 = 1 →
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt U (Complex.I • ((Ψ s).hamiltonian * U s)) (Icc 0 1) s) →
      (∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) → Ua a 0 = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (Ua a) (Complex.I •
          (((Ψ s).restrict fun k ↦ T k ⊆ torusStrip j a (L / 8)).hamiltonian * Ua a s))
          (Icc 0 1) s) →
      ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
        ‖(U t)ᴴ * A * U t - regionExpectation (graphNeighborhood (torusGraph d L) S n)
            ((U t)ᴴ * A * U t)‖ ≤ f n * ‖A‖ * S.card) ∧
      ‖(U t)ᴴ * regionCharge q (halfTorus j) * U t - regionCharge q (halfTorus j) -
          ((Ua 0 t)ᴴ * regionCharge q (halfTorus j) * Ua 0 t - regionCharge q (halfTorus j)) -
          ((Ua ((L / 2 : ℕ) : ZMod L) t)ᴴ * regionCharge q (halfTorus j) *
            Ua ((L / 2 : ℕ) : ZMod L) t - regionCharge q (halfTorus j))‖ ≤ f L ∧
      ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
        ‖(Ua a t)ᴴ * (∑ k with T k ⊆ torusStrip j a (L / 8),
              chargeCurrent (Ψ t) (regionCharge q) (halfTorus j) k) * Ua a t -
          (U t)ᴴ * (∑ k with T k ⊆ torusStrip j a (L / 8),
              chargeCurrent (Ψ t) (regionCharge q) (halfTorus j) k) * U t‖ ≤ b * f L := by
  let F := stretchedDecayFunction c α (d + 2)
  have hs : HasStretchedRate (fun n : ℕ ↦ F n) α :=
    hasStretchedRate_stretchedDecayFunction hc α (by positivity)
  have hF := hs.hasRapidDecay hα
  obtain ⟨f, hf, hf0, h₁, h₂⟩ := combined_torus_bound hs hα hα1 d b₁ m |b₁| (abs_nonneg _)
  refine ⟨f, hf, hf0, ?_⟩
  intro L _ j X _ _ κ _ T Ψ β q b hb0 hb₁ _ hHerm hcont hβ hb hq hm hcons U Ua hU0 hU hUa t ht
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDecayBound (torusGraph d L) T (Ψ s).multiWeight F b :=
    fun x y ↦ (Finset.sum_le_sum fun k _ ↦
      ((Ψ s).multiWeight_le k).trans (hβ s hs k)).trans (hb x y)
  have hΨ : IsChargeDrive Ψ q U := ⟨hq, hHerm, hcont, hcons, hU0, hU⟩
  obtain ⟨hA, hQ, hJ⟩ := hΨ.torus j hF (stretchedDecayFunction_top ..) hb0 hb₁ hm hd
    (Ua := Ua) (fun a ha ↦ ⟨(hUa a ha).1, (hUa a ha).2⟩) ht
  have hb' := hb₁.trans (le_abs_self _)
  have hL := torusTransport_nonneg d F b₁ m L
  refine ⟨fun S A hS n ↦ (hA S A hS n).trans ?_, hQ.trans ?_,
    fun a ha ↦ (hJ a ha).trans ?_⟩
  · rw [mul_right_comm, mul_right_comm b]
    have he := (mul_le_mul_of_nonneg_right hb' (torusPropagation_nonneg d F b₁ n)).trans (h₁ n)
    gcongr
  · exact (mul_le_mul_of_nonneg_right ((half_le_self hb0).trans hb') hL).trans (h₂ L)
  · rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hb' hL).trans (h₂ L)) hb0

/-- **Unitaries connected to the identity, for a generator independent of time.** Fix the
dimension, a stretched-exponential decay function, bounds `b₁` on the strength of the interaction,
`m` on the on-site charges and `τ` on the time. There is a function `f` of rapid decay such that the
following holds for every side length `L`, every direction and every interaction `Ψ` on the torus
with these bounds, with Hermitian terms of nonempty support that commute with the total charge. For
`|t| ≤ τ`

* the evolution `τ_t` is almost local: `‖τ_t(A) - E τ_t(A)‖ ≤ f(n) ‖A‖ |S|` for `A` supported on `S`
  and the region expectation `E` onto the neighbourhood of radius `n` of `S`;
* `‖τ_t(Q) - Q - T₋ - T₊‖ ≤ f(L)` for the charge `Q` of the half torus and the charges `T₋` and
  `T₊` transported by the terms inside the strips of half width `L / 8` around `0` and `L / 2`;
* the evolution of the current through either boundary is, up to `f(L)`, that generated by the terms
  inside the strip around it.

This is `exists_hasRapidDecay_propagatorTransport` for the constant family `-t Ψ` at the time `1`.
Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Proposition `prop:Nu if connected to 1`,
for a generator independent of time.

For general rapid pair kernels use `norm_regionTransport_le_rapid`.
The distinction from volume-averaged tail assumptions is discussed in
`docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_regionTransport (d : ℕ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hα1 : α ≤ 1) (b₁ m τ : ℝ) :
    ∃ f : ℕ → ℝ, HasRapidDecay f ∧ (∀ n, 0 ≤ f n) ∧ ∀ (L : ℕ) [NeZero L] (j : Fin d)
      {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {κ : Type*} [Fintype κ] {T : κ → Finset (Fin d → ZMod L)} {Ψ : Interaction X T}
      {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ} {b : ℝ},
      0 ≤ b → b ≤ b₁ → (∀ k, (T k).Nonempty) → (∀ k, (Ψ.term k).IsHermitian) →
      HasDecayBound (torusGraph d L) T (fun k ↦ ‖Ψ.term k‖)
        (stretchedDecayFunction c α (d + 2)) b →
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) →
      (∀ k, Commute (Ψ.term k) (regionCharge q Finset.univ)) → ∀ t : ℝ, |t| ≤ τ →
      (∀ S, ∀ A ∈ supportedOperators X S, ∀ n : ℕ,
        ‖heisenbergEvolution Ψ.hamiltonian t A -
          regionExpectation (graphNeighborhood (torusGraph d L) S n)
            (heisenbergEvolution Ψ.hamiltonian t A)‖ ≤ f n * ‖A‖ * S.card) ∧
      ‖heisenbergEvolution Ψ.hamiltonian t (regionCharge q (halfTorus j)) -
          regionCharge q (halfTorus j) -
          regionTransport Ψ q (halfTorus j) (torusStrip j 0 (L / 8)) t -
          regionTransport Ψ q (halfTorus j) (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) t‖ ≤ f L ∧
      ∀ a : ZMod L, a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L) →
        ‖heisenbergEvolution (Ψ.restrict fun k ↦ T k ⊆ torusStrip j a (L / 8)).hamiltonian t
            (∑ k with T k ⊆ torusStrip j a (L / 8),
              chargeCurrent Ψ (regionCharge q) (halfTorus j) k) -
          heisenbergEvolution Ψ.hamiltonian t
            (∑ k with T k ⊆ torusStrip j a (L / 8),
              chargeCurrent Ψ (regionCharge q) (halfTorus j) k)‖ ≤ f L := by
  let F := stretchedDecayFunction c α (d + 2)
  have hs : HasStretchedRate (fun n : ℕ ↦ F n) α :=
    hasStretchedRate_stretchedDecayFunction hc α (by positivity)
  have hF := hs.hasRapidDecay hα
  let B := |b₁| * |τ|
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨f, hf, hf0, h₁, h₂⟩ :=
    combined_torus_bound hs hα hα1 d B m ((|b₁| + 1) * B) (by positivity)
  refine ⟨f, hf, hf0, ?_⟩
  intro L _ j X _ _ κ _ T Ψ q b hb0 hb₁ _ hHerm hb hq hm hcons t ht
  have hbb := hb₁.trans (le_abs_self _)
  have hlen : b * |t| ≤ B :=
    mul_le_mul hbb (ht.trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
  have hle : b * |t| ≤ (|b₁| + 1) * B :=
    hlen.trans (le_mul_of_one_le_left hB (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨hA, hQ, hJ⟩ := norm_regionTransport_le_rapid j hF (stretchedDecayFunction_top ..)
    hb0 hlen hHerm (Interaction.hasDecayBound_multiWeight hb) hq hm hcons
  have hL := torusTransport_nonneg d F B m L
  refine ⟨fun S A hS n ↦ (hA S A hS n).trans ?_, hQ.trans ?_,
    fun a ha ↦ (hJ a ha).trans ?_⟩
  · rw [mul_right_comm, mul_right_comm (b * |t|)]
    have he := (mul_le_mul_of_nonneg_right hle (torusPropagation_nonneg d F B n)).trans (h₁ n)
    gcongr
  · exact (mul_le_mul_of_nonneg_right ((half_le_self (by positivity)).trans hle) hL).trans (h₂ L)
  · rw [sq, mul_assoc b b]
    have h := hbb.trans (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul h hlen (by positivity) (by positivity)) hL).trans (h₂ L)

end ManyBody
