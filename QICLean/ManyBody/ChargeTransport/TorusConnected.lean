/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ConnectedTransport
public import QICLean.ManyBody.ChargeTransport.Torus
public import QICLean.ManyBody.Dynamics.DecayFunction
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
on the time `s ∈ [0, 1]`, with a stretched-exponential decay bound uniform in `s` and terms that
conserve the total charge. Then `U(t)` satisfies the locality hypotheses of the index theorem, and
the charge that it transports into the half torus is the sum of the charges transported by the
propagators of the terms inside the two strips, up to errors of rapid decay in the side length.
For a generator independent of time the propagators are exponentials.

## Main results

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

/-- **The propagator between two times.** Let `U` be the propagator of a continuous Hermitian
generator `G` on `[0, 1]`. For `r ∈ [0, 1]` the propagator `W` of the generator
`u ↦ G (min (r + u) 1)` satisfies `W (s - r) = U s U(r)ᴴ` for `r ≤ s ≤ 1`. -/
theorem exists_propagator_shift {n : Type*} [Fintype n] [DecidableEq n] {G U : ℝ → Matrix n n ℂ}
    (hGc : ContinuousOn G (Icc 0 1)) (hG : ∀ t ∈ Icc (0 : ℝ) 1, (G t).IsHermitian) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (Complex.I • (G t * U t)) (Icc 0 1) t)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ W : ℝ → Matrix n n ℂ, W 0 = 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt W (Complex.I • (G (min (r + u) 1) * W u)) (Icc 0 1) u) ∧
      ∀ s ∈ Icc r 1, W (s - r) = U s * (U r)ᴴ := by
  have hmaps : MapsTo (fun u ↦ min (r + u) 1) (Icc (0 : ℝ) 1) (Icc 0 1) := fun u hu ↦
    ⟨le_min (by linarith [hr.1, hu.1]) zero_le_one, min_le_right _ _⟩
  have hGc' : ContinuousOn (fun u ↦ G (min (r + u) 1)) (Icc 0 1) :=
    hGc.comp (by fun_prop) hmaps
  obtain ⟨W, hW0, hW, -⟩ := MatrixEvolution.exists_unitary_solution_Icc zero_le_one hGc'
    fun u hu ↦ hG _ (hmaps hu)
  refine ⟨W, hW0, hW, fun s hs ↦ ?_⟩
  have hUr : U r * (U r)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem
      (MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc hG hU0 hU hr)
  have hsub : Icc 0 (1 - r) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith [hr.1])
  have h := MatrixEvolution.eq_of_hasDerivWithinAt_smul_Icc (T := 1 - r)
    (V := fun u ↦ U (r + u) * (U r)ᴴ) (hGc'.mono hsub) (by rw [hW0, add_zero, hUr])
    (fun u hu ↦ (hW u (hsub hu)).mono hsub) (fun u hu ↦ ?_)
    (⟨by linarith [hs.1], by linarith [hs.2]⟩ : s - r ∈ Icc 0 (1 - r))
  · simpa using h
  have hru : r + u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1, hu.1], by linarith [hu.2]⟩
  have h1 := (hU (r + u) hru).scomp u
    (((hasDerivAt_id' u).const_add r).hasDerivWithinAt (s := Icc 0 (1 - r)))
    fun v (hv : v ∈ Icc 0 (1 - r)) ↦
      (⟨by linarith [hr.1, hv.1], by linarith [hv.2]⟩ : r + v ∈ Icc (0 : ℝ) 1)
  refine (h1.mul_const (U r)ᴴ).congr_deriv ?_
  rw [one_smul, min_eq_left hru.2, smul_mul_assoc, mul_assoc]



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
  obtain ⟨W, hW0, hW, hWeq⟩ := exists_propagator_shift (G := fun s ↦ (Φ s).hamiltonian)
    (LocalInteraction.continuousOn_hamiltonian hcont)
    (fun s hs ↦ Interaction.isHermitian_hamiltonian (hHerm s hs)) hU0 hU hr
  have hmaps (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : min (r + u) 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (by linarith [hr.1, hu.1]) zero_le_one, min_le_right _ _⟩
  rw [← hWeq s ⟨hrs, hs⟩]
  exact hloc G hG (fun u ↦ Φ (min (r + u) 1)) β b hb0 hb₁ (fun u hu k ↦ hHerm _ (hmaps u hu) k)
    (fun k ↦ (hcont k).comp (by fun_prop) hmaps) (fun u hu k ↦ hβ _ (hmaps u hu) k) hb
    W hW0 hW S A hA l (s - r) ⟨by linarith, by linarith [hr.1]⟩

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

**Scope restriction (decay of the long-range terms):** Corollary `cor: u connected` of the source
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
  obtain ⟨C, hC, hloc⟩ := exists_norm_propagator_mul_sub_regionExpectation_le (2 ^ d) d b₁ hc hα hα1
  set P : ℕ → ℝ := fun L ↦ ((L : ℝ) + 1) ^ d with hP
  have hP1 (L : ℕ) : 1 ≤ P L := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
  set E : ℕ → ℝ := fun r ↦ Real.exp (-(c * (r : ℝ) ^ α)) with hE
  have hE0 (r : ℕ) : 0 < E r := Real.exp_pos _
  have hErapid : HasRapidDecay E := hasRapidDecay_exp_rpow hc hα
  set R : ℕ → ℝ := fun L ↦ P L ^ 4 * E (L / 64) with hR
  have hRrapid : HasRapidDecay R := ((hErapid.div_two_pow 6).pow_mul (d * 4)).mono fun L ↦
    le_of_eq (by simp only [hR, hP, ← pow_mul]; norm_num)
  have hR0 (L : ℕ) : 0 ≤ R L := by have := hE0 (L / 64); have := hP1 L; positivity
  set e' : ℕ → ℝ := fun L ↦ (4 * |m| * |b₁| ^ 2 * C + 4 * |m| * |b₁| + 4 * |m|) * R L with he'
  have he'0 (L : ℕ) : 0 ≤ e' L := by have := hR0 L; positivity
  set f : ℕ → ℝ := fun L ↦ |b₁| * C * E L + (|b₁| + 1) * (2 * e' L + 2 * |m| * R L) with hf
  have hf0 (L : ℕ) : 0 ≤ f L := by have := hR0 L; have := he'0 L; have := hE0 L; positivity
  have he'f (L : ℕ) : e' L ≤ f L := by
    have h1 : e' L ≤ (|b₁| + 1) * (2 * e' L + 2 * |m| * R L) := by
      nlinarith [abs_nonneg b₁, he'0 L, mul_nonneg (abs_nonneg m) (hR0 L)]
    have h2 : 0 ≤ |b₁| * C * E L := by have := hE0 L; positivity
    simp only [hf]
    linarith
  have hfrapid : HasRapidDecay f := by
    refine ((hErapid.const_mul (|b₁| * C)).add (hRrapid.const_mul
      ((|b₁| + 1) * (2 * (4 * |m| * |b₁| ^ 2 * C + 4 * |m| * |b₁| + 4 * |m|) + 2 * |m|)))).mono
        fun L ↦ le_of_eq ?_
    congr 1
    simp only [hf, he']
    ring
  refine ⟨f, hfrapid, hf0, ?_⟩
  intro L _ j X _ _ κ _ T Ψ β q b hb0 hb₁ hTne hHerm hcont hβ hb hq hm hcons U Ua hU0 hU hUa t ht
  classical
  have hsph := card_edist_eq_torusGraph_le (d := d) (L := L)
  have hcard (S : Finset (Fin d → ZMod L)) : (S.card : ℝ) ≤ P L := card_finset_torus_le S
  have hV : (Fintype.card (Fin d → ZMod L) : ℝ) ≤ P L := hcard Finset.univ
  have hbb : b ≤ |b₁| := hb₁.trans (le_abs_self _)
  have hP0 : 0 ≤ P L := zero_le_one.trans (hP1 L)
  have hE64 := hE0 (L / 64)
  have hβ0 (k : κ) : 0 ≤ β k := (norm_nonneg _).trans (hβ 0 ⟨le_rfl, zero_le_one⟩ k)
  have hQ : ‖regionCharge q (halfTorus j)‖ ≤ P L * |m| :=
    (norm_regionCharge_le (fun v ↦ (hm v).trans (le_abs_self m)) _).trans (by gcongr; exact hcard _)
  have hb' : HasDecayBound (torusGraph d L) T β
      (stretchedDecayFunction c α ((d + 2 : ℕ) : ℝ)) b := by exact_mod_cast hb
  -- the exceptional terms
  set N : Finset κ := {k | ∃ x ∈ T k, ∃ y ∈ T k, ((L / 64 : ℕ) : ℕ∞) ≤ (torusGraph d L).edist x y}
    with hN
  have hNsum (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∑ k ∈ N, ‖(Ψ s).term k‖ ≤ P L ^ 2 * b * E (L / 64) :=
    (Finset.sum_le_sum fun k _ ↦ hβ s hs k).trans ((hb'.sum_of_lt_edist_le hβ0 hc.le hα.le hb0
      fun k hk ↦ (Finset.mem_filter.mp hk).2).trans (by gcongr))
  have hsum (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∑ k, ‖(Ψ s).term k‖ ≤ P L * b :=
    (Finset.sum_le_sum fun k _ ↦ hβ s hs k).trans ((hb'.sum_le hβ0 hc.le hb0 hTne).trans
      (by gcongr))
  have hdiam (k : κ) (hk : k ∉ N) : ∀ x ∈ T k, ∀ y ∈ T k,
      (torusGraph d L).edist x y ≤ (L / 64 : ℕ) := fun x hx y hy ↦ by
    by_contra h
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, y, hy, (not_le.mp h).le⟩)
  -- the two-time evolutions inside a strip are local
  have hloc₂ (a : ZMod L) (ha : a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L))
      {B : Matrix (Config X) (Config X) ℂ}
      (hB : B ∈ supportedOperators X (torusStrip j a (2 * (L / 64)))) {r s : ℝ}
      (hr : r ∈ Icc (0 : ℝ) 1) (hrs : r ≤ s) (hs : s ≤ 1) :
      ‖(Ua a s * (Ua a r)ᴴ)ᴴ * B * (Ua a s * (Ua a r)ᴴ) -
        regionExpectation (graphNeighborhood (torusGraph d L) (torusStrip j a (2 * (L / 64)))
          (L / 64)) ((Ua a s * (Ua a r)ᴴ)ᴴ * B * (Ua a s * (Ua a r)ᴴ))‖ ≤
        b * ‖B‖ * P L * (C * E (L / 64)) := by
    set p : κ → Prop := fun k ↦ T k ⊆ torusStrip j a (L / 8)
    have hcontp (k : κ) : ContinuousOn (fun s ↦ ((Ψ s).restrict p).term k) (Icc 0 1) := by
      by_cases hk : p k
      · simpa only [LocalInteraction.restrict_term_of_pos hk] using hcont k
      · simpa only [LocalInteraction.restrict_term_of_neg hk] using continuousOn_const
    refine (hloc (torusGraph d L) hsph (fun s ↦ (Ψ s).restrict p) β b hb0 hb₁
      (fun s hs k ↦ LocalInteraction.isHermitian_restrict_term (hHerm s hs k)) hcontp
      (fun s hs k ↦ (LocalInteraction.norm_restrict_term_le _ p k).trans (hβ s hs k)) hb
      (Ua a) (hUa a ha).1 (hUa a ha).2 _ B hB (L / 64) r s hr hrs hs).trans ?_
    have := hcard (torusStrip j a (2 * (L / 64)))
    have := hC.le
    gcongr
  -- the evolution of the current through one boundary
  have hcurrent (a : ZMod L) (ha : a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L)) (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(Ua a s)ᴴ * (∑ k with T k ⊆ torusStrip j a (L / 8),
            chargeCurrent (Ψ s) (regionCharge q) (halfTorus j) k) * Ua a s -
        (U s)ᴴ * (∑ k with T k ⊆ torusStrip j a (L / 8),
            chargeCurrent (Ψ s) (regionCharge q) (halfTorus j) k) * U s‖ ≤ b * e' L := by
    have hθ0 : 0 ≤ b * P L * (C * E (L / 64)) := mul_nonneg (mul_nonneg hb0 hP0) (by positivity)
    have hη0 : 0 ≤ P L ^ 2 * b * E (L / 64) := mul_nonneg (mul_nonneg (by positivity) hb0) hE64.le
    have h1 := norm_propagator_sum_chargeCurrent_sub_le Ψ hHerm hq hNsum hsum
      (fun s hs k hk hkW ↦ chargeCurrent_eq_zero_or_subset_torusStrip_of_subset j (Ψ s) hq
        (hcons s hs k) (hTne k) (hdiam k hk) (by omega) ha hkW)
      (fun k hk ↦ subset_torusStrip_or_disjoint_graphNeighborhood j (hdiam k hk) a) hθ0 hU0
      (hUa a ha).1 hU (hUa a ha).2
      (fun A hA r s hr hrs hs ↦ (hloc₂ a ha hA hr hrs hs).trans_eq (by ring)) hs
    have hX0 : 0 ≤ P L * b * (P L * b * (b * P L * (C * E (L / 64))) + P L ^ 2 * b * E (L / 64)) :=
      mul_nonneg (mul_nonneg hP0 hb0) (add_nonneg (mul_nonneg (mul_nonneg hP0 hb0) hθ0) hη0)
    have hbb2 : b * b ≤ |b₁| ^ 2 := by rw [sq]; exact mul_le_mul hbb hbb hb0 (abs_nonneg _)
    have hP34 : P L ^ 3 ≤ P L ^ 4 := pow_le_pow_right₀ (hP1 L) (by norm_num)
    refine h1.trans ?_
    calc _ ≤ 4 * (P L * |m|) * (P L * b * (P L * b * (b * P L * (C * E (L / 64))) +
          P L ^ 2 * b * E (L / 64)) * s + P L ^ 2 * b * E (L / 64)) :=
          mul_le_mul_of_nonneg_right (by linarith [hQ])
            (add_nonneg (mul_nonneg hX0 hs.1) hη0)
      _ ≤ 4 * (P L * |m|) * (P L * b * (P L * b * (b * P L * (C * E (L / 64))) +
          P L ^ 2 * b * E (L / 64)) + P L ^ 2 * b * E (L / 64)) :=
          mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_of_le_one_right hX0 hs.2) _)
            (by positivity)
      _ = b * (4 * |m| * C * R L * (b * b)) + b * (4 * |m| * R L * b) +
          b * (4 * |m| * (P L ^ 3 * E (L / 64))) := by simp only [hR]; ring
      _ ≤ b * (4 * |m| * C * R L * |b₁| ^ 2) + b * (4 * |m| * R L * |b₁|) +
          b * (4 * |m| * (P L ^ 4 * E (L / 64))) := by
          gcongr
      _ = b * e' L := by simp only [he', hR]; ring
  have hfnn (n : ℕ) : 0 ≤ (|b₁| + 1) * (2 * e' n + 2 * |m| * R n) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg zero_le_two (he'0 n))
      (mul_nonneg (by positivity) (hR0 n)))
  refine ⟨fun S A hA n ↦ ?_, ?_,
    fun a ha ↦ (hcurrent a ha t ht).trans (mul_le_mul_of_nonneg_left (he'f L) hb0)⟩
  · have h := hloc (torusGraph d L) hsph Ψ β b hb0 hb₁ hHerm hcont hβ hb U hU0 hU S A hA n 0 t
      ⟨le_rfl, zero_le_one⟩ ht.1 ht.2
    rw [hU0, conjTranspose_one, mul_one] at h
    refine h.trans ?_
    have hbcf : b * C * E n ≤ f n := by
      have h2 : b * C * E n ≤ |b₁| * C * E n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbb hC.le) (hE0 n).le
      simp only [hf]
      linarith [hfnn n]
    calc _ = (b * C * E n) * ‖A‖ * S.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbcf (norm_nonneg _))
          (Nat.cast_nonneg _)
  · by_cases hL : 2 ≤ L
    · have hsub (a : ZMod L) : torusStrip j a (2 * (L / 64)) ⊆ torusStrip j a (L / 8) :=
        torusStrip_subset (by simp; omega)
      refine (norm_propagator_regionCharge_sub_le Ψ hHerm hq hNsum
        (disjoint_torusStrip_div_eight j hL)
        (fun s hs k hk ↦ (chargeCurrent_eq_zero_or_subset_torusStrip j (Ψ s) hq (hcons s hs k)
          (hdiam k hk)).imp_right (Or.imp (fun h ↦ h.trans (hsub _)) fun h ↦ h.trans (hsub _)))
        hU0 hU (hUa 0 (.inl rfl)).2 (hUa _ (.inr rfl)).2 (hUa 0 (.inl rfl)).1
        (hUa _ (.inr rfl)).1 (fun s hs ↦ hcurrent 0 (.inl rfl) s hs)
        (fun s hs ↦ hcurrent _ (.inr rfl) s hs) ht).trans ?_
      have hP34 : P L ^ 3 ≤ P L ^ 4 := pow_le_pow_right₀ (hP1 L) (by norm_num)
      have hη : 2 * ‖regionCharge q (halfTorus j)‖ * (P L ^ 2 * b * E (L / 64)) ≤
          b * (2 * |m| * R L) := by
        calc _ ≤ 2 * (P L * |m|) * (P L ^ 2 * b * E (L / 64)) :=
              mul_le_mul_of_nonneg_right (by linarith [hQ])
                (mul_nonneg (mul_nonneg (by positivity) hb0) hE64.le)
          _ = b * (2 * |m| * (P L ^ 3 * E (L / 64))) := by ring
          _ ≤ b * (2 * |m| * (P L ^ 4 * E (L / 64))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hP34 hE64.le) (by positivity)) hb0
      have hx0 : 0 ≤ 2 * (b * e' L) +
          2 * ‖regionCharge q (halfTorus j)‖ * (P L ^ 2 * b * E (L / 64)) :=
        add_nonneg (mul_nonneg zero_le_two (mul_nonneg hb0 (he'0 L)))
          (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hb0) hE64.le))
      have hnn : 0 ≤ 2 * e' L + 2 * |m| * R L :=
        add_nonneg (mul_nonneg zero_le_two (he'0 L)) (mul_nonneg (by positivity) (hR0 L))
      calc _ ≤ 2 * (b * e' L) +
            2 * ‖regionCharge q (halfTorus j)‖ * (P L ^ 2 * b * E (L / 64)) :=
            mul_le_of_le_one_right hx0 ht.2
        _ ≤ b * (2 * e' L + 2 * |m| * R L) := by linarith
        _ ≤ (|b₁| + 1) * (2 * e' L + 2 * |m| * R L) :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg b₁]) hnn
        _ ≤ f L := by
            have : 0 ≤ |b₁| * C * E L := by have := hE0 L; positivity
            simp only [hf]
            linarith
    · have hQ0 : regionCharge q (halfTorus (L := L) j) = 0 := by
        rw [halfTorus_eq_empty j hL, regionCharge, Finset.sum_empty]
      simp only [hQ0, mul_zero, zero_mul, sub_zero, norm_zero]
      exact hf0 L

/-- The propagator of the constant generator `-t M` at time `1` conjugates as the Heisenberg
evolution of `M` for the time `t`. -/
theorem conjTranspose_hermitianUnitaryPath_neg_smul_mul_mul {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℂ} (hM : M.IsHermitian) (t : ℝ) (A : Matrix n n ℂ) :
    (hermitianUnitaryPath ((-t) • M) 1)ᴴ * A * hermitianUnitaryPath ((-t) • M) 1 =
      heisenbergEvolution M t A := by
  have h : hermitianUnitaryPath ((-t) • M) 1 = hermitianUnitaryPath M (-t) := by
    simp only [hermitianUnitaryPath, one_smul, smul_comm (-t) Complex.I M]
  rw [h, SpectralFilter.hermitianUnitaryPath_conjTranspose hM, neg_neg, heisenbergEvolution]

/-- The exponential `s ↦ e^{isM}` solves `∂_s U = i M U`. -/
theorem hasDerivWithinAt_hermitianUnitaryPath {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (S : Set ℝ) (u : ℝ) :
    HasDerivWithinAt (hermitianUnitaryPath M) (Complex.I • (M * hermitianUnitaryPath M u)) S u := by
  have h : HasDerivAt (hermitianUnitaryPath M) ((Complex.I • M) * hermitianUnitaryPath M u) u :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • M) u
  exact h.hasDerivWithinAt.congr_deriv (smul_mul_assoc _ _ _)

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V}

/-- The terms of `c • Ψ` inside a region are `c` times those of `Ψ`. -/
theorem Interaction.hamiltonian_restrict_smul (Ψ : Interaction X T) (c : ℝ) (p : κ → Prop)
    [DecidablePred p] : ((c • Ψ).restrict p).hamiltonian = c • (Ψ.restrict p).hamiltonian := by
  simp only [LocalInteraction.hamiltonian_restrict, LocalInteraction.partialHamiltonian,
    LocalInteraction.smul_term, Finset.smul_sum]

omit [Fintype κ] in
/-- The current of a term of `c • Ψ` is `c` times that of `Ψ`. -/
theorem chargeCurrent_smul (Ψ : Interaction X T) (c : ℝ)
    (Q : Finset V → Matrix (Config X) (Config X) ℂ) (Γ : Finset V) (k : κ) :
    chargeCurrent (c • Ψ) Q Γ k = c • chargeCurrent Ψ Q Γ k := by
  simp only [chargeCurrent, LocalInteraction.smul_term, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    smul_comm c (-Complex.I)]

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

**Scope restriction (decay of the long-range terms):** as for
`exists_hasRapidDecay_propagatorTransport`, Corollary `cor: u connected` is covered only under a
pairwise stretched-exponential decay bound. See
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
  obtain ⟨f, hf, hf0, hmain⟩ := exists_hasRapidDecay_propagatorTransport d hc hα hα1 (b₁ * |τ|) m
  refine ⟨fun L ↦ (|b₁| + 1) * f L, hf.const_mul _, fun L ↦ mul_nonneg (by positivity) (hf0 L),
    ?_⟩
  intro L _ j X _ _ κ _ T Ψ q b hb0 hb₁ hTne hHerm hb hq hm hcons t ht
  classical
  have hle (L : ℕ) : f L ≤ (|b₁| + 1) * f L :=
    le_mul_of_one_le_left (hf0 L) (by linarith [abs_nonneg b₁])
  set K : ZMod L → Matrix (Config X) (Config X) ℂ :=
    fun a ↦ (Ψ.restrict fun k ↦ T k ⊆ torusStrip j a (L / 8)).hamiltonian with hK
  have hH := Ψ.isHermitian_hamiltonian hHerm
  have hKh (a : ZMod L) : (K a).IsHermitian := Interaction.isHermitian_hamiltonian fun k ↦
    LocalInteraction.isHermitian_restrict_term (hHerm k)
  have hdecay : HasDecayBound (torusGraph d L) T (fun k ↦ |t| * ‖Ψ.term k‖)
      (stretchedDecayFunction c α (d + 2)) (b * |t|) := fun x y ↦ by
    rw [← Finset.mul_sum, mul_comm b, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb x y) (abs_nonneg t)
  obtain ⟨h1, h2, h3⟩ := hmain L j (fun _ ↦ (-t) • Ψ) (fun k ↦ |t| * ‖Ψ.term k‖) (b := b * |t|)
    (mul_nonneg hb0 (abs_nonneg t))
    (mul_le_mul hb₁ (ht.trans (le_abs_self τ)) (abs_nonneg t) (hb0.trans hb₁)) hTne
    (fun _ _ k ↦ LocalInteraction.isHermitian_smul_term (-t) (hHerm k))
    (fun _ ↦ continuousOn_const)
    (fun _ _ k ↦ by rw [LocalInteraction.norm_smul_term, abs_neg]) hdecay hq hm
    (fun _ _ k ↦ by rw [LocalInteraction.smul_term]; exact (hcons k).smul_left _)
    (hermitianUnitaryPath ((-t) • Ψ.hamiltonian)) (fun a ↦ hermitianUnitaryPath ((-t) • K a))
    (hermitianUnitaryPath_zero _)
    (fun s _ ↦ by
      rw [LocalInteraction.hamiltonian_smul]
      exact hasDerivWithinAt_hermitianUnitaryPath _ _ s)
    (fun a _ ↦ ⟨hermitianUnitaryPath_zero _, fun s _ ↦ by
      rw [Interaction.hamiltonian_restrict_smul]
      exact hasDerivWithinAt_hermitianUnitaryPath _ _ s⟩) 1 ⟨zero_le_one, le_rfl⟩
  simp only [conjTranspose_hermitianUnitaryPath_neg_smul_mul_mul hH,
    conjTranspose_hermitianUnitaryPath_neg_smul_mul_mul (hKh _)] at h1 h2 h3
  refine ⟨fun S A hA n ↦ (h1 S A hA n).trans ?_, h2.trans (hle L), fun a ha ↦ ?_⟩
  · gcongr
    exact hle n
  have h := h3 a ha
  simp only [chargeCurrent_smul, ← Finset.smul_sum, heisenbergEvolution, mul_smul_comm,
    smul_mul_assoc, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg] at h
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [heisenbergEvolution, (hle L).trans' (hf0 L)]
  have ht' : 0 < |t| := abs_pos.mpr ht0
  have h4 : ‖heisenbergEvolution (K a) t (∑ k with T k ⊆ torusStrip j a (L / 8),
        chargeCurrent Ψ (regionCharge q) (halfTorus j) k) -
      heisenbergEvolution Ψ.hamiltonian t (∑ k with T k ⊆ torusStrip j a (L / 8),
        chargeCurrent Ψ (regionCharge q) (halfTorus j) k)‖ ≤ b * f L := by
    rw [mul_right_comm] at h
    exact le_of_mul_le_mul_left (by simpa only [heisenbergEvolution, mul_comm] using h) ht'
  refine h4.trans (mul_le_mul_of_nonneg_right ?_ (hf0 L))
  linarith [abs_nonneg b₁, le_abs_self b₁]

end ManyBody
