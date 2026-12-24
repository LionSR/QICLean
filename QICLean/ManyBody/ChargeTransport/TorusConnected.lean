/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.ConnectedTransport
public import QICLean.ManyBody.ChargeTransport.TorusGapped
public import QICLean.ManyBody.Dynamics.DecayFunction
import QICLean.ManyBody.Dynamics.DecayFunction.Stretched
import QICLean.ManyBody.Dynamics.DecayPropagationLocalization
import QICLean.ManyBody.Dynamics.RapidDecay

/-!
# Unitaries connected to the identity on the torus

For an interaction on the torus `ℤ_L^d` with a stretched-exponential decay bound, whose terms
conserve the total charge, the evolution for a bounded time satisfies the locality hypotheses of the
index theorem, and the charge that it transports into the half torus is the sum of the charges
transported by the terms inside the two strips, up to errors of rapid decay in the side length.

## Main results

* `ManyBody.IsUniformlyLocal.hasDecayBound` — an interaction of finite range has a decay bound.
* `ManyBody.exists_hasRapidDecay_regionTransport` — the locality of the evolution and the
  decomposition of the transported charge.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Proposition
  `prop:Nu if connected to 1` and Corollary `cor: u connected`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

section Decay

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V} {Ψ : Interaction X T}
  {G : SimpleGraph V}

/-- An interaction of finite range satisfies a decay bound for every stretched-exponential decay
function, with a strength that depends only on its constants. -/
theorem IsUniformlyLocal.hasDecayBound {R vR : ℕ} {b₀ Kg : ℝ} {kg : ℕ}
    (hΨ : IsUniformlyLocal G Ψ R vR b₀ Kg kg) (k : ℕ) :
    HasDecayBound G T (fun i ↦ ‖Ψ.term i‖) (stretchedDecayFunction 1 1 k)
      (|b₀| * (Real.exp R * ((R : ℝ) + 1) ^ k)) := by
  intro x y
  have hF := stretchedDecayFunction_nonneg 1 1 k (G.edist x y)
  by_cases h : ∃ i, x ∈ T i ∧ y ∈ T i
  · obtain ⟨i, hx, hy⟩ := h
    have hd := hΨ.edist_le i x hx y hy
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hd)
    have hnR : n ≤ R := by rw [← hn] at hd; exact_mod_cast hd
    have h1 : 1 ≤ Real.exp R * ((R : ℝ) + 1) ^ k *
        stretchedDecayFunction 1 1 k (G.edist x y) := by
      rw [← hn, stretchedDecayFunction_natCast, Real.rpow_one, one_mul, Real.exp_neg,
        inv_eq_one_div, div_div, mul_one_div, le_div_iff₀ (by positivity), one_mul]
      gcongr
    calc _ ≤ ∑ i with x ∈ T i, ‖Ψ.term i‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.monotone_filter_right _ fun _ _ h ↦ h.1) fun _ _ _ ↦ norm_nonneg _
      _ ≤ |b₀| * 1 := by rw [mul_one]; exact (hΨ.sum_norm_le x).trans (le_abs_self _)
      _ ≤ |b₀| * _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = _ := by ring
  · rw [Finset.sum_eq_zero fun i hi ↦ absurd ⟨i, (Finset.mem_filter.mp hi).2⟩ h]
    positivity

/-- A decay bound is inherited by restrictions of the interaction. -/
theorem HasDecayBound.restrict {F : ℕ∞ → ℝ} {b : ℝ}
    (h : HasDecayBound G T (fun k ↦ ‖Ψ.term k‖) F b) (p : κ → Prop) [DecidablePred p] :
    HasDecayBound G T (fun k ↦ ‖(Ψ.restrict p).term k‖) F b := fun x y ↦
  (Finset.sum_le_sum fun k _ ↦ Ψ.norm_restrict_term_le p k).trans (h x y)

variable {c α b : ℝ} {k : ℕ}

/-- The terms with two sites at distance larger than `r` have total norm at most
`|V|² b e^{-c r^α}`. -/
theorem HasDecayBound.sum_norm_term_of_lt_edist_le (hc : 0 ≤ c) (hα : 0 ≤ α) (hb : 0 ≤ b)
    (h : HasDecayBound G T (fun k ↦ ‖Ψ.term k‖) (stretchedDecayFunction c α k) b)
    {N : Finset κ} {r : ℕ} (hN : ∀ i ∈ N, ∃ x ∈ T i, ∃ y ∈ T i, (r : ℕ∞) ≤ G.edist x y) :
    ∑ i ∈ N, ‖Ψ.term i‖ ≤ (Fintype.card V : ℝ) ^ 2 * b * Real.exp (-(c * (r : ℝ) ^ α)) := by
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
  calc ∑ i ∈ N, ‖Ψ.term i‖
      ≤ ∑ i ∈ N, ∑ x, ∑ y,
          if (r : ℕ∞) ≤ G.edist x y ∧ x ∈ T i ∧ y ∈ T i then ‖Ψ.term i‖ else 0 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨x, hx, y, hy, hxy⟩ := hN i hi
        have h0 (x y : V) : 0 ≤ if (r : ℕ∞) ≤ G.edist x y ∧ x ∈ T i ∧ y ∈ T i then ‖Ψ.term i‖
            else 0 := by split_ifs <;> positivity
        calc ‖Ψ.term i‖ = if (r : ℕ∞) ≤ G.edist x y ∧ x ∈ T i ∧ y ∈ T i then ‖Ψ.term i‖ else 0 :=
              (ite_eq_left ⟨hxy, hx, hy⟩).symm
          _ ≤ _ := Finset.single_le_sum (f := fun y ↦ if (r : ℕ∞) ≤ G.edist x y ∧ x ∈ T i ∧ y ∈ T i
              then ‖Ψ.term i‖ else 0) (fun y _ ↦ h0 x y) (Finset.mem_univ y)
          _ ≤ _ := Finset.single_le_sum (f := fun x ↦ ∑ y, if (r : ℕ∞) ≤ G.edist x y ∧ x ∈ T i ∧
              y ∈ T i then ‖Ψ.term i‖ else 0) (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ h0 x y)
              (Finset.mem_univ x)
    _ = ∑ x, ∑ y, ∑ i ∈ N,
          if (r : ℕ∞) ≤ G.edist x y ∧ x ∈ T i ∧ y ∈ T i then ‖Ψ.term i‖ else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ ≤ ∑ _x : V, ∑ _y : V, b * Real.exp (-(c * (r : ℝ) ^ α)) := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hxy : (r : ℕ∞) ≤ G.edist x y
        · simp only [hxy, true_and]
          rw [← Finset.sum_filter]
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (Finset.subset_univ N)) fun _ _ _ ↦
              norm_nonneg _).trans ((h x y).trans ?_)
          exact mul_le_mul_of_nonneg_left (hF x y hxy) hb
        · simp only [hxy, false_and, ite_false, Finset.sum_const_zero]
          positivity
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- The norms of the terms with nonempty supports sum to at most `b |V|`. -/
theorem HasDecayBound.sum_norm_term_le (hc : 0 ≤ c) (hb : 0 ≤ b) (hT : ∀ i, (T i).Nonempty)
    (h : HasDecayBound G T (fun k ↦ ‖Ψ.term k‖) (stretchedDecayFunction c α k) b) :
    ∑ i, ‖Ψ.term i‖ ≤ Fintype.card V * b := by
  classical
  calc ∑ i, ‖Ψ.term i‖ ≤ ∑ i, ∑ x, if x ∈ T i then ‖Ψ.term i‖ else 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast (hT i).card_pos)
    _ = ∑ x, ∑ i with x ∈ T i ∧ x ∈ T i, ‖Ψ.term i‖ := by
        rw [Finset.sum_comm]
        simp only [and_self, Finset.sum_filter]
    _ ≤ ∑ _x : V, b := by
        refine Finset.sum_le_sum fun x _ ↦ (h x x).trans (mul_le_of_le_one_right hb ?_)
        rw [SimpleGraph.edist_self]
        exact (stretchedDecayFunction_le_inv_pow hc 0).trans (by simp)
    _ = _ := by simp

end Decay

/-- **Unitaries connected to the identity.** Fix the dimension, a stretched-exponential decay
function, bounds `b₁` on the strength of the interaction, `m` on the on-site charges and `τ` on the
time. There is a function `f` of rapid decay such that the following holds for every side length
`L`, every direction and every interaction `Ψ` on the torus with these bounds, with Hermitian terms
of nonempty support that commute with the total charge. For `|t| ≤ τ`

* the evolution `τ_t` is almost local: `‖τ_t(A) - E τ_t(A)‖ ≤ f(n) ‖A‖ |S|` for `A` supported on `S`
  and the region expectation `E` onto the neighbourhood of radius `n` of `S`;
* `‖τ_t(Q) - Q - T₋ - T₊‖ ≤ f(L)` for the charge `Q` of the half torus and the charges `T₋` and
  `T₊` transported by the terms inside the strips of half width `L / 8` around `0` and `L / 2`;
* the evolution of the current through either boundary is, up to `f(L)`, that generated by the terms
  inside the strip around it.

Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351, Proposition `prop:Nu if connected to 1`
and Corollary `cor: u connected`.

**Scope restriction (generator independent of time):** the source allows a generator `G(s)` that
depends on time. See `docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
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
            (∑ k with T k ⊆ torusStrip j a (L / 8), chargeCurrent Ψ q (halfTorus j) k) -
          heisenbergEvolution Ψ.hamiltonian t
            (∑ k with T k ⊆ torusStrip j a (L / 8), chargeCurrent Ψ q (halfTorus j) k)‖ ≤ f L := by
  obtain ⟨C, v, hC, hv, hloc⟩ :=
    exists_norm_heisenbergEvolution_sub_graphNeighborhood_le (2 ^ d) d b₁ hc hα hα1
  set P : ℕ → ℝ := fun L ↦ ((L : ℝ) + 1) ^ d with hP
  have hP1 (L : ℕ) : 1 ≤ P L := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
  set E : ℕ → ℝ := fun r ↦ Real.exp (-(c * (r : ℝ) ^ α)) with hE
  have hE0 (r : ℕ) : 0 < E r := Real.exp_pos _
  have hErapid : HasRapidDecay E :=
    HasStretchedDecay.hasRapidDecay (C := 1) (c := c) (α := α) (fun r ↦ by rw [one_mul]) hc hα
      fun _ ↦ (Real.exp_pos _).le
  -- the localization error, the exceptional terms and the error for the currents
  set θ : ℕ → ℝ := fun L ↦ P L * (C * Real.exp (v * |τ|)) * E (L / 64) with hθ
  set e : ℕ → ℝ := fun L ↦ 4 * (P L * |m|) * (P L * |b₁| * (P L * |b₁| * θ L +
    P L ^ 2 * |b₁| * E (L / 64)) * |τ| + P L ^ 2 * |b₁| * E (L / 64)) with he
  have hE64 : HasRapidDecay fun L ↦ E (L / 64) := by
    have h := hErapid.half.half.half.half.half.half
    refine h.mono fun r ↦ le_of_eq ?_
    simp only [Nat.div_div_eq_div_mul]
  have hθrapid : HasRapidDecay e := by
    have h := ((((hE64.pow_mul d).pow_mul d).pow_mul d).pow_mul d)
    refine ((h.const_mul (4 * |m| * |b₁| * |b₁| * (C * Real.exp (v * |τ|)) * |τ|)).add
      ((h.const_mul (4 * |m| * |b₁| * |b₁| * |τ|)).add
        (((hE64.pow_mul d).pow_mul d).pow_mul d |>.const_mul (4 * |m| * |b₁|)))).mono
          fun L ↦ le_of_eq ?_
    congr 1
    simp only [he, hθ, hP]
    ring
  have hθ0 (L : ℕ) : 0 ≤ θ L := by have := hP1 L; have := hE0 (L / 64); positivity
  have he0 (L : ℕ) : 0 ≤ e L := by
    have := hP1 L; have := hE0 (L / 64); have := hθ0 L; positivity
  set f : ℕ → ℝ := fun L ↦ C * Real.exp (v * |τ|) * E L + e L + (2 * e L + 2 * (P L * |m|) *
    (P L ^ 2 * |b₁| * E (L / 64))) * |τ| with hf
  have h2 (L : ℕ) : 0 ≤ (2 * e L + 2 * (P L * |m|) * (P L ^ 2 * |b₁| * E (L / 64))) * |τ| := by
    have := hP1 L; have := hE0 (L / 64); have := he0 L; positivity
  have h1 (L : ℕ) : 0 ≤ C * Real.exp (v * |τ|) * E L := by have := hE0 L; positivity
  refine ⟨f, ?_, fun L ↦ add_nonneg (add_nonneg (h1 L) (he0 L)) (h2 L), ?_⟩
  · refine (((hErapid.const_mul (C * Real.exp (v * |τ|))).add hθrapid).add
      ((hθrapid.const_mul (2 * |τ|)).add
        (((hE64.pow_mul d).pow_mul d).pow_mul d |>.const_mul (2 * |m| * |b₁| * |τ|)))).mono
          fun L ↦ le_of_eq ?_
    congr 1
    simp only [hf, hP]
    ring
  intro L _ j X _ _ κ _ T Ψ q b hb0 hb₁ hTne hHerm hb hq hm hcons
  classical
  have hsph := card_edist_eq_torusGraph_le (d := d) (L := L)
  have hcard (S : Finset (Fin d → ZMod L)) : (S.card : ℝ) ≤ P L := card_finset_torus_le S
  have hV : (Fintype.card (Fin d → ZMod L) : ℝ) ≤ P L := hcard Finset.univ
  have hbb : b ≤ |b₁| := hb₁.trans (le_abs_self _)
  have hP0 : 0 ≤ P L := zero_le_one.trans (hP1 L)
  have hE64' := hE0 (L / 64)
  have hQ : ‖regionCharge q (halfTorus j)‖ ≤ P L * |m| :=
    (norm_regionCharge_le (fun v ↦ (hm v).trans (le_abs_self m)) _).trans (by gcongr; exact hcard _)
  -- the exceptional terms
  set N : Finset κ := {k | ∃ x ∈ T k, ∃ y ∈ T k, ((L / 64 : ℕ) : ℕ∞) ≤ (torusGraph d L).edist x y}
    with hN
  have hNsum : ∑ k ∈ N, ‖Ψ.term k‖ ≤ P L ^ 2 * |b₁| * E (L / 64) :=
    (hb.sum_norm_term_of_lt_edist_le hc.le hα.le hb0 fun k hk ↦ (Finset.mem_filter.mp hk).2).trans
      (by gcongr)
  have hsum : ∑ k, ‖Ψ.term k‖ ≤ P L * |b₁| :=
    (hb.sum_norm_term_le hc.le hb0 hTne).trans (by gcongr)
  have hdiam (k : κ) (hk : k ∉ N) : ∀ x ∈ T k, ∀ y ∈ T k,
      (torusGraph d L).edist x y ≤ (L / 64 : ℕ) := fun x hx y hy ↦ by
    by_contra h
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, y, hy, (not_le.mp h).le⟩)
  -- terms in the strips
  have hdisj : 2 ≤ L → Disjoint (torusStrip j 0 (L / 8))
      (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) := fun hL ↦
    Finset.disjoint_left.mpr fun x hx hy ↦ by
      have := le_natAbs_valMinAbs_sub_of_mem_torusStrip hx hy
      rw [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero] at this
      omega
  have hempty : ¬ 2 ≤ L → halfTorus (L := L) j = ∅ := fun hL ↦ by
    have h0 : L / 2 = 0 := by omega
    simp [halfTorus, h0]
  have hsub (a : ZMod L) (w : ℕ) (hw : w ≤ L / 8) : torusStrip j a w ⊆ torusStrip j a (L / 8) :=
    torusStrip_subset (by simpa using hw)
  have hcur (k : κ) (hk : k ∉ N) : chargeCurrent Ψ q (halfTorus j) k = 0 ∨
      T k ⊆ torusStrip j 0 (2 * (L / 64)) ∨
      T k ⊆ torusStrip j ((L / 2 : ℕ) : ZMod L) (2 * (L / 64)) := by
    rcases subset_halfTorus_or_subset_torusStrip j (hdiam k hk) with h | h | h
    · exact .inl (chargeCurrent_eq_zero hq (hcons k) (.inl h))
    · exact .inl (chargeCurrent_eq_zero hq (hcons k) (.inr h))
    · exact .inr h
  have hcross (a : ZMod L) (ha : a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L)) (k : κ) (hk : k ∉ N)
      (hkW : T k ⊆ torusStrip j a (L / 8)) : chargeCurrent Ψ q (halfTorus j) k = 0 ∨
        T k ⊆ torusStrip j a (2 * (L / 64)) := by
    by_cases hL : 2 ≤ L
    · obtain ⟨x, hx⟩ := hTne k
      rcases hcur k hk with h | h | h
      · exact .inl h
      · rcases ha with rfl | rfl
        · exact .inr h
        · exact absurd (hkW hx)
            (Finset.disjoint_left.mp (hdisj hL) (hsub _ _ (by omega) (h hx)))
      · rcases ha with rfl | rfl
        · exact absurd (hsub _ _ (by omega) (h hx)) (Finset.disjoint_left.mp (hdisj hL) (hkW hx))
        · exact .inr h
    · exact .inl (chargeCurrent_eq_zero hq (hcons k) (.inr (by rw [hempty hL]; simp)))
  have hcurrent (a : ZMod L) (ha : a = 0 ∨ a = ((L / 2 : ℕ) : ZMod L)) (s : ℝ) (hs : |s| ≤ |τ|) :
      ‖heisenbergEvolution (Ψ.restrict fun k ↦ T k ⊆ torusStrip j a (L / 8)).hamiltonian s
          (∑ k with T k ⊆ torusStrip j a (L / 8), chargeCurrent Ψ q (halfTorus j) k) -
        heisenbergEvolution Ψ.hamiltonian s
          (∑ k with T k ⊆ torusStrip j a (L / 8), chargeCurrent Ψ q (halfTorus j) k)‖ ≤ e L := by
    refine (norm_heisenbergEvolution_sum_chargeCurrent_sub_le hHerm hq hNsum hsum
      (B := torusStrip j a (2 * (L / 64)))
      (D := graphNeighborhood (torusGraph d L) (torusStrip j a (2 * (L / 64))) (L / 64))
      (hcross a ha) (fun k hk ↦ ?_) (hθ0 L) (fun A hA s hs ↦ ?_) hs).trans ?_
    · by_cases h : Disjoint (T k)
        (graphNeighborhood (torusGraph d L) (torusStrip j a (2 * (L / 64))) (L / 64))
      · exact .inr h
      · obtain ⟨x, hx, hxD⟩ := Finset.not_disjoint_iff.mp h
        refine .inl fun y hy ↦ hsub a (2 * (L / 64) + L / 64 + L / 64) (by omega) ?_
        exact graphNeighborhood_torusStrip_subset j a _ _ (mem_graphNeighborhood.mpr
          ⟨x, graphNeighborhood_torusStrip_subset j a _ _ hxD, hdiam k hk x hx y hy⟩)
    · refine (hloc (torusGraph d L) hsph _ b hb0 hb₁
        (fun k ↦ Interaction.isHermitian_restrict_term (hHerm k)) (hb.restrict _) _ A hA
        (L / 64) s).trans ?_
      calc _ = ((torusStrip j a (2 * (L / 64))).card : ℝ) * (C * Real.exp (v * |s|)) *
            E (L / 64) * ‖A‖ := by
              rw [sub_eq_add_neg, Real.exp_add]
              ring
        _ ≤ P L * (C * Real.exp (v * |τ|)) * E (L / 64) * ‖A‖ := by
              gcongr
              exact hcard _
    · simp only [he]
      gcongr
  intro t ht
  replace ht : |t| ≤ |τ| := ht.trans (le_abs_self τ)
  have he_le : e L ≤ f L := by linarith [h1 L, h2 L]
  refine ⟨fun S A hA n ↦ ?_, ?_, fun a ha ↦ (hcurrent a ha t ht).trans he_le⟩
  · refine (hloc (torusGraph d L) hsph Ψ b hb0 hb₁ hHerm hb S A hA n t).trans ?_
    calc _ = C * Real.exp (v * |t|) * E n * ‖A‖ * S.card := by
            rw [sub_eq_add_neg, Real.exp_add]
            ring
      _ ≤ f n * ‖A‖ * S.card := by
            gcongr
            refine le_trans ?_ (by linarith [he0 n, h2 n] : C * Real.exp (v * |τ|) * E n ≤ f n)
            have := hE0 n
            gcongr
  · by_cases hL : 2 ≤ L
    · refine (norm_heisenbergEvolution_regionCharge_sub_le hHerm hq hNsum (hdisj hL)
        (fun k hk ↦ (hcur k hk).imp_right (Or.imp (fun h ↦ h.trans (hsub _ _ (by omega)))
          fun h ↦ h.trans (hsub _ _ (by omega))))
        (hcurrent 0 (.inl rfl)) (hcurrent _ (.inr rfl)) ht).trans ?_
      refine le_trans ?_ (by linarith [h1 L, he0 L] : (2 * e L + 2 * (P L * |m|) *
        (P L ^ 2 * |b₁| * E (L / 64))) * |τ| ≤ f L)
      have := he0 L
      gcongr
    · have hQ0 : regionCharge q (halfTorus (L := L) j) = 0 := by
        rw [hempty hL, regionCharge, Finset.sum_empty]
      simp only [regionTransport, hQ0, heisenbergEvolution, mul_zero, zero_mul, sub_zero, norm_zero]
      linarith [h1 L, he0 L, h2 L]

end ManyBody
