/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ChargeTransport.TorusGapped
import Mathlib.Analysis.Real.Pi.Bounds
import QICLean.Analysis.Exponential.AlmostInvariantProjection
import QICLean.Analysis.Exponential.MatrixFilter
import QICLean.Analysis.Exponential.TransportComposition
import QICLean.ManyBody.ChargeTransport.Fluctuations
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval

/-!
# Additivity of the index of charge transport

Two unitary operators `U₁` and `U₂` that move charge through the boundaries of the half torus by
`T₁,₋`, `T₁,₊` and `T₂,₋`, `T₂,₊` compose to a unitary operator `U₁ U₂` of the same kind, whose
transported charge at the first boundary is `U₂ᴴ T₁,₋ U₂ + T₂,₋`. If `U₂` almost commutes with a
projection `P`, the trace of this operator against `P` is the sum of the traces of `T₁,₋` and
`T₂,₋`: the index is additive.

## Main results

* `ManyBody.exists_hasRapidDecay_isTorusTransport_mul` — additivity of the index.

## References

* Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458, Proposition `Prop:Additivity`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {d L : ℕ} [NeZero L] {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ} {j : Fin d}
  {r : ℕ} {f : ℕ → ℝ} {C : ℝ} {P U Tm Tp : Matrix (Config X) (Config X) ℂ}

/-- The region expectation of an evolved observable onto a neighbourhood of its support. -/
private theorem IsTorusTransport.norm_conj_sub_regionExpectation_le
    (h : IsTorusTransport q j r f C P U Tm Tp) {S S' : Finset (Fin d → ZMod L)} {n : ℕ}
    (hS : graphNeighborhood (torusGraph d L) S n ⊆ S') {A : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X S) :
    ‖Uᴴ * A * U - regionExpectation S' (Uᴴ * A * U)‖ ≤ 2 * |f n| * ‖A‖ * S.card := by
  obtain ⟨A', hA', h'⟩ := h.exists_norm_conj_sub_le S A hA n
  refine (norm_sub_regionExpectation_le_two_mul_norm_sub S' _ A'
    (supportedOperators_mono hS hA')).trans ?_
  calc _ ≤ 2 * (|f n| * ‖A‖ * S.card) := by
        gcongr
        exact h'.trans (by gcongr; exact le_abs_self _)
    _ = _ := by ring

/-- The neighbourhoods of radius `n` in the torus grow polynomially. -/
private theorem card_graphNeighborhood_torusGraph_le (S : Finset (Fin d → ZMod L)) (n : ℕ) :
    ((graphNeighborhood (torusGraph d L) S n).card : ℝ) ≤ 2 ^ d * ((n : ℝ) + 1) ^ d * S.card := by
  have h : (graphNeighborhood (torusGraph d L) S n).card ≤ S.card * (2 * n + 1) ^ d :=
    Finset.card_biUnion_le_card_mul _ _ _ fun x _ ↦ card_graphBall_torusGraph_le x n
  calc _ ≤ ((S.card * (2 * n + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ S.card * (2 * ((n : ℝ) + 1)) ^ d := by
        push_cast
        gcongr
        linarith
    _ = _ := by rw [mul_pow]; ring

/-- The composition of two almost local unitary operators is almost local. -/
private theorem IsTorusTransport.exists_norm_mul_conj_sub_le {U₁ U₂ T₁ T₁' T₂ T₂' :
    Matrix (Config X) (Config X) ℂ} (h₁ : IsTorusTransport q j r f C P U₁ T₁ T₁')
    (h₂ : IsTorusTransport q j r f C P U₂ T₂ T₂') (S : Finset (Fin d → ZMod L))
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X S) (n : ℕ) :
    ∃ A' ∈ supportedOperators X (graphNeighborhood (torusGraph d L) S n),
      ‖(U₁ * U₂)ᴴ * A * (U₁ * U₂) - A'‖ ≤
        (2 * |f (n / 2)| + 2 * 2 ^ d * (((n : ℝ) + 1) ^ d * |f (n / 2)|)) * ‖A‖ * S.card := by
  set S₁ := graphNeighborhood (torusGraph d L) S (n / 2) with hS₁
  set B := regionExpectation S₁ (U₁ᴴ * A * U₁) with hB
  have hB1 := h₁.norm_conj_sub_regionExpectation_le (S' := S₁) (n := n / 2) subset_rfl hA
  have hBn : ‖B‖ ≤ ‖A‖ :=
    (norm_regionExpectation_le _).trans
      (MatrixEvolution.norm_conjTranspose_mul_mul_eq h₁.mem_unitaryGroup h₁.mem_unitaryGroup A).le
  have hsub : graphNeighborhood (torusGraph d L) S₁ (n / 2) ⊆
      graphNeighborhood (torusGraph d L) S n := fun z hz ↦ by
    obtain ⟨y, hy, hyz⟩ := mem_graphNeighborhood.mp hz
    obtain ⟨x, hx, hxy⟩ := mem_graphNeighborhood.mp hy
    refine mem_graphNeighborhood.mpr ⟨x, hx, SimpleGraph.edist_triangle.trans
      ((add_le_add hxy hyz).trans ?_)⟩
    exact_mod_cast (show n / 2 + n / 2 ≤ n by omega)
  have hB2 := h₂.norm_conj_sub_regionExpectation_le hsub
    (regionExpectation_mem_supportedOperators S₁ (U₁ᴴ * A * U₁))
  refine ⟨_, regionExpectation_mem_supportedOperators _ (U₂ᴴ * B * U₂), ?_⟩
  have hsplit : (U₁ * U₂)ᴴ * A * (U₁ * U₂) -
      regionExpectation (graphNeighborhood (torusGraph d L) S n) (U₂ᴴ * B * U₂) =
      U₂ᴴ * (U₁ᴴ * A * U₁ - B) * U₂ + (U₂ᴴ * B * U₂ -
        regionExpectation (graphNeighborhood (torusGraph d L) S n) (U₂ᴴ * B * U₂)) := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq h₂.mem_unitaryGroup h₂.mem_unitaryGroup]
  have hcard : (S₁.card : ℝ) ≤ 2 ^ d * ((n : ℝ) + 1) ^ d * S.card := by
    refine (card_graphNeighborhood_torusGraph_le S (n / 2)).trans ?_
    gcongr
    omega
  calc _ ≤ 2 * |f (n / 2)| * ‖A‖ * S.card +
        2 * |f (n / 2)| * ‖A‖ * (2 ^ d * ((n : ℝ) + 1) ^ d * S.card) := by
        refine add_le_add hB1 (hB2.trans ?_)
        gcongr
    _ = _ := by ring

private theorem IsTorusTransport.norm_minus_le_abs (h : IsTorusTransport q j r f C P U Tm Tp) :
    ‖Tm‖ ≤ |C| * ((L : ℝ) + 1) ^ d :=
  h.norm_minus_le.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (card_finset_torus_le Finset.univ) (abs_nonneg C)))

/-- The charge transported through the second boundary is bounded like the first one. -/
private theorem IsTorusTransport.norm_plus_le (h : IsTorusTransport q j r f C P U Tm Tp) {m : ℝ}
    (hm : ∀ v, ‖q v‖ ≤ m) :
    ‖Tp‖ ≤ (2 * |m| + |C| + 1 + |f L|) * ((L : ℝ) + 1) ^ d := by
  have hN1 : 1 ≤ ((L : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
  set Q := regionCharge q (halfTorus j) with hQ
  have hQn : ‖Q‖ ≤ |m| * ((L : ℝ) + 1) ^ d := by
    refine (norm_regionCharge_le (fun v ↦ (hm v).trans (le_abs_self m)) _).trans ?_
    rw [mul_comm]
    gcongr
    exact card_finset_torus_le _
  have h3 : Tp = Uᴴ * Q * U - Q - Tm - (Uᴴ * Q * U - Q - Tm - Tp) := by abel
  rw [h3]
  calc _ ≤ ‖Uᴴ * Q * U‖ + ‖Q‖ + ‖Tm‖ + f L :=
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add_left (norm_sub_le _ _) _)) h.norm_conj_sub_le)
    _ ≤ |m| * ((L : ℝ) + 1) ^ d + |m| * ((L : ℝ) + 1) ^ d + |C| * ((L : ℝ) + 1) ^ d +
        |f L| * ((L : ℝ) + 1) ^ d := by
        rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq h.mem_unitaryGroup h.mem_unitaryGroup]
        gcongr
        exacts [h.norm_minus_le_abs,
          (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hN1)]
    _ ≤ _ := by nlinarith

/-- The strips around the two boundaries are disjoint. -/
private theorem disjoint_torusStrip (j : Fin d) (hL : 2 ≤ L) :
    Disjoint (torusStrip j (0 : ZMod L) (L / 8)) (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) :=
  Finset.disjoint_left.mpr fun x hx hx' ↦ by
    have h := le_natAbs_valMinAbs_sub_of_mem_torusStrip hx hx'
    rw [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero] at h
    omega

/-- **Additivity of the index.** Fix the dimension of the torus, a function `f` of rapid decay, a
constant `C` and a bound `m` on the on-site charges. There is a function `g` of rapid decay such
that the following holds for every side length `L`, every direction `j`, every spin system on the
torus `ℤ_L^d` with an on-site charge and every projection `P` of trace `p`. Let `U₁` and `U₂` be
unitary operators that almost commute with `P`, are almost local and transport charge through the
two boundaries of the half torus by `T₁`, `T₁'` and `T₂`, `T₂'`, supported in the strips of half
width `L / 16`. Then `U₁ U₂` has the same properties for operators `T` and `T'` supported in the
strips of half width `L / 8`, where `T` is within `g(L)` of `U₂ᴴ T₁ U₂ + T₂`; and `tr(P T)` is
within `p g(L)` of `tr(P T₁) + tr(P T₂)`. Bachmann, Bols, De Roeck and Fraas, arXiv:2001.06458,
Proposition `Prop:Additivity`.

The strips widen because `U₂` moves the support of `T₁`; the source works with supports up to
rapidly decaying tails. No Hamiltonian enters: for a low-energy patch `P` the three traces are close
to integers by `exists_hasRapidDecay_trace_transportedCharge_torus`.

**Scope restriction (spin systems):** the source treats spin systems and lattice fermions on the
same footing; this is the statement for spin systems. See
`docs/paper-gaps/bbdf_charge_transport_spin_systems.tex`. -/
theorem exists_hasRapidDecay_isTorusTransport_mul (d : ℕ) {f : ℕ → ℝ} (hf : HasRapidDecay f)
    (C m : ℝ) :
    ∃ g : ℕ → ℝ, HasRapidDecay g ∧ ∀ (L : ℕ) [NeZero L] (j : Fin d)
      {X : (Fin d → ZMod L) → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {q : (Fin d → ZMod L) → Matrix (Config X) (Config X) ℂ} {p : ℕ}
      {P U₁ U₂ T₁ T₁' T₂ T₂' : Matrix (Config X) (Config X) ℂ},
      IsOnSiteCharge q → (∀ v, ‖q v‖ ≤ m) → IsStarProjection P → P.trace = p →
      IsTorusTransport q j (L / 16) f C P U₁ T₁ T₁' →
      IsTorusTransport q j (L / 16) f C P U₂ T₂ T₂' →
      ∃ T T' : Matrix (Config X) (Config X) ℂ,
        IsTorusTransport q j (L / 8) g (2 * C) P (U₁ * U₂) T T' ∧
        ‖T - (U₂ᴴ * T₁ * U₂ + T₂)‖ ≤ g L ∧
        ‖(P * T).trace - ((P * T₁).trace + (P * T₂).trace)‖ ≤ p * g L := by
  set M : ℝ := 2 * |m| + |C| + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  -- the error of the localization of the transported charges
  set θ : ℕ → ℝ := fun L ↦ 2 * |f (L / 2 ^ 4)| * ((M + |f L|) * ((L : ℝ) + 1) ^ d) *
    ((L : ℝ) + 1) ^ d with hθ
  have hθ0 (L : ℕ) : 0 ≤ θ L := by positivity
  obtain ⟨F, hF0, hFb⟩ := hf.exists_nonneg_bound 0
  have hθr : HasRapidDecay θ := by
    refine ((((hf.div_two_pow 4).pow_mul d).pow_mul d).const_mul (2 * (M + F))).mono fun L ↦ ?_
    have h1 : |f L| ≤ F := by simpa using hFb L
    have h2 : (0 : ℝ) ≤ ((L : ℝ) + 1) ^ d := by positivity
    simp only [abs_mul, abs_of_nonneg (hθ0 L), abs_of_nonneg h2, abs_two,
      abs_of_nonneg (add_nonneg hM0 hF0)]
    calc θ L ≤ 2 * |f (L / 2 ^ 4)| * ((M + F) * ((L : ℝ) + 1) ^ d) * ((L : ℝ) + 1) ^ d := by
          simp only [hθ]
          gcongr
      _ = _ := by ring
  set a : ℕ → ℝ := fun n ↦ 2 * |f (n / 2)| + 2 * 2 ^ d * (((n : ℝ) + 1) ^ d * |f (n / 2)|) with ha
  have ha0 (n : ℕ) : 0 ≤ a n := by positivity
  have har : HasRapidDecay a :=
    (hf.half.abs.const_mul 2).add ((hf.half.abs.pow_mul d).const_mul _)
  set e : ℕ → ℝ := fun L ↦ 16 * |f L| + 16 * θ L +
    (2 * (if L < 2 then 1 else 0) + 2 * |C| * (((L : ℝ) + 1) ^ d * |f L|)) with he
  have he0 (L : ℕ) : 0 ≤ 2 * (if L < 2 then (1 : ℝ) else 0) +
      2 * |C| * (((L : ℝ) + 1) ^ d * |f L|) := by
    have : (0 : ℝ) ≤ if L < 2 then 1 else 0 := by split_ifs <;> norm_num
    positivity
  have her : HasRapidDecay e := ((hf.abs.const_mul 16).add (hθr.const_mul 16)).add
    (((hasRapidDecay_ite 2).const_mul 2).add ((hf.abs.pow_mul d).const_mul _))
  refine ⟨fun L ↦ a L + e L, har.add her, ?_⟩
  intro L _ j X _ _ q p P U₁ U₂ T₁ T₁' T₂ T₂' hq hm hP hp h₁ h₂
  have hθL := hθ0 L
  have hfL := abs_nonneg (f L)
  have heL := he0 L
  have hle (x : ℝ) (hx : x ≤ e L) : x ≤ a L + e L := hx.trans (le_add_of_nonneg_left (ha0 L))
  have hsmall (x : ℝ) (hx : x ≤ 16 * |f L| + 16 * θ L) : x ≤ a L + e L :=
    hle x (hx.trans (le_add_of_nonneg_right heL))
  set Q := regionCharge q (halfTorus j) with hQ
  have hT₁n := h₁.norm_minus_le_abs
  have hT₁n' : ‖T₁'‖ ≤ (M + |f L|) * ((L : ℝ) + 1) ^ d := h₁.norm_plus_le hm
  have hT₁nM : ‖T₁‖ ≤ (M + |f L|) * ((L : ℝ) + 1) ^ d := hT₁n.trans (by
    gcongr
    rw [hM]
    linarith [abs_nonneg m])
  -- the localized charges
  have hloc (b : ZMod L) {B : Matrix (Config X) (Config X) ℂ}
      (hB : B ∈ supportedOperators X (torusStrip j b (L / 16)))
      (hBn : ‖B‖ ≤ (M + |f L|) * ((L : ℝ) + 1) ^ d) :
      ‖U₂ᴴ * B * U₂ - regionExpectation (torusStrip j b (L / 8)) (U₂ᴴ * B * U₂)‖ ≤ θ L := by
    refine (h₂.norm_conj_sub_regionExpectation_le (n := L / 2 ^ 4)
      ((graphNeighborhood_torusStrip_subset j b _ _).trans (torusStrip_subset (by
        rw [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero]; omega))) hB).trans ?_
    simp only [hθ]
    gcongr
    exact card_finset_torus_le _
  have hwide (b : ZMod L) : torusStrip j b (L / 16) ⊆ torusStrip j b (L / 8) :=
    torusStrip_subset (by rw [sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero]; omega)
  have hconjH {B : Matrix (Config X) (Config X) ℂ} (hB : B.IsHermitian) :
      (U₂ᴴ * B * U₂).IsHermitian := isHermitian_conjTranspose_mul_mul U₂ hB
  set E := regionExpectation (torusStrip j 0 (L / 8)) (U₂ᴴ * T₁ * U₂) with hE
  set E' := regionExpectation (torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8)) (U₂ᴴ * T₁' * U₂)
    with hE'
  have hEl : ‖U₂ᴴ * T₁ * U₂ - E‖ ≤ θ L := hloc _ h₁.minus_mem hT₁nM
  have hEl' : ‖U₂ᴴ * T₁' * U₂ - E'‖ ≤ θ L := hloc _ h₁.plus_mem hT₁n'
  have hEh : E.IsHermitian := isHermitian_regionExpectation (hconjH h₁.isHermitian_minus)
  have hEm : E ∈ supportedOperators X (torusStrip j 0 (L / 8)) :=
    regionExpectation_mem_supportedOperators _ _
  have hT₂m := supportedOperators_mono (hwide 0) h₂.minus_mem
  have hT₂m' := supportedOperators_mono (hwide _) h₂.plus_mem
  have hdiff : ‖E + T₂ - (U₂ᴴ * T₁ * U₂ + T₂)‖ ≤ θ L := by
    rw [add_sub_add_right_eq_sub, norm_sub_rev]
    exact hEl
  refine ⟨E + T₂, E' + T₂', ?_, hdiff.trans (hsmall _ (by linarith)), ?_⟩
  · refine
      { mem_unitaryGroup := mul_mem h₁.mem_unitaryGroup h₂.mem_unitaryGroup
        exists_norm_conj_sub_le := fun S A hA n ↦ ?_
        isHermitian_minus := hEh.add h₂.isHermitian_minus
        isHermitian_plus := (isHermitian_regionExpectation (hconjH h₁.isHermitian_plus)).add
          h₂.isHermitian_plus
        minus_mem := add_mem hEm hT₂m
        plus_mem := add_mem (regionExpectation_mem_supportedOperators _ _) hT₂m'
        norm_conj_sub_le := ?_
        norm_exp_sub_one_le := ?_
        norm_minus_le := ?_
        norm_commutator_le := ?_ }
    · obtain ⟨A', hA', h⟩ := h₁.exists_norm_mul_conj_sub_le h₂ S hA n
      refine ⟨A', hA', h.trans ?_⟩
      have h3 : 0 ≤ e n := by
        have := he0 n; have := hθ0 n
        positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right h3) (norm_nonneg A)) (Nat.cast_nonneg _)
    · have h3 : (U₁ * U₂)ᴴ * Q * (U₁ * U₂) - Q - (E + T₂) - (E' + T₂') =
          U₂ᴴ * (U₁ᴴ * Q * U₁ - Q - T₁ - T₁') * U₂ + (U₂ᴴ * Q * U₂ - Q - T₂ - T₂') +
            (U₂ᴴ * T₁ * U₂ - E) + (U₂ᴴ * T₁' * U₂ - E') := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
      rw [h3]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
        (norm_add_le _ _) hEl)) hEl').trans (hsmall _ ?_))
      rw [MatrixEvolution.norm_conjTranspose_mul_mul_eq h₂.mem_unitaryGroup h₂.mem_unitaryGroup]
      linarith [h₁.norm_conj_sub_le.trans (le_abs_self _),
        h₂.norm_conj_sub_le.trans (le_abs_self _)]
    · rw [← hQ]
      rcases Nat.lt_or_ge L 2 with hL | hL
      · refine hle _ ?_
        have h3 := (norm_sub_le (hermitianUnitaryPath (Q + (E + T₂)) (2 * Real.pi)) 1).trans
          (add_le_add (CStarRing.norm_le_one_of_mem_unitary
            (SpectralFilter.hermitianUnitaryPath_mem_unitary
              ((hq.isHermitian_regionCharge _).add (hEh.add h₂.isHermitian_minus)) _))
            (CStarRing.norm_le_one_of_mem_unitary (one_mem (unitaryGroup (Config X) ℂ))))
        refine h3.trans ?_
        simp only [he, ite_eq_left hL]
        have : 0 ≤ 2 * |C| * (((L : ℝ) + 1) ^ d * |f L|) := by positivity
        linarith
      -- the charge inside and outside the first strip
      set D := torusStrip j (0 : ZMod L) (L / 8) with hD
      set D' := torusStrip j ((L / 2 : ℕ) : ZMod L) (L / 8) with hD'
      have hDD : Disjoint D D' := disjoint_torusStrip j hL
      have hQs : Q = regionCharge q (halfTorus j ∩ D) + regionCharge q (halfTorus j \ D) := by
        rw [hQ, ← regionCharge_union q (Finset.disjoint_left.mpr fun v hv hv' ↦
          (Finset.mem_sdiff.mp hv').2 (Finset.mem_inter.mp hv).2),
          Finset.union_comm, Finset.sdiff_union_inter]
      have hcomm {B : Matrix (Config X) (Config X) ℂ} (hB : B ∈ supportedOperators X D) :
          Commute B (regionCharge q (halfTorus j \ D)) ∧ Commute B T₂' :=
        ⟨commute_of_mem_supportedOperators_of_disjoint hB (hq.regionCharge_mem _)
          Finset.disjoint_sdiff, commute_of_mem_supportedOperators_of_disjoint hB hT₂m' hDD⟩
      have hQmem : regionCharge q (halfTorus j ∩ D) ∈ supportedOperators X D :=
        supportedOperators_mono Finset.inter_subset_right (hq.regionCharge_mem _)
      have hone := hq.hermitianUnitaryPath_two_pi (halfTorus j)
      have hs := h₂.norm_conj_sub_le
      have hx := h₂.norm_exp_sub_one_le
      have hx₁ := h₁.norm_exp_sub_one_le
      rw [← hQ] at hone hs hx hx₁
      rw [hQs] at hone hs hx hx₁ ⊢
      refine (norm_hermitianUnitaryPath_transport_add_sub_one_le h₂.mem_unitaryGroup
        (hq.isHermitian_regionCharge _) (hq.isHermitian_regionCharge _) h₁.isHermitian_minus hEh
        h₂.isHermitian_minus h₂.isHermitian_plus (hcomm hQmem).1 (hcomm hQmem).2 (hcomm hT₂m).1
        (hcomm hT₂m).2 (hcomm hEm).1 (hcomm hEm).2 hone (hq.hermitianUnitaryPath_two_pi _)
        (hs.trans (le_abs_self _)) hEl (hx.trans (le_abs_self _))
        (hx₁.trans (le_abs_self _))).trans (hsmall _ ?_)
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    · refine (norm_add_le _ _).trans ?_
      have h3 : ‖E‖ ≤ ‖T₁‖ :=
        (norm_regionExpectation_le _).trans
          (MatrixEvolution.norm_conjTranspose_mul_mul_eq h₂.mem_unitaryGroup
            h₂.mem_unitaryGroup T₁).le
      linarith [h₁.norm_minus_le, h₂.norm_minus_le]
    · have h3 : U₁ * U₂ * P - P * (U₁ * U₂) =
          U₁ * (U₂ * P - P * U₂) + (U₁ * P - P * U₁) * U₂ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
      rw [h3]
      refine (norm_add_le _ _).trans (hsmall _ ?_)
      rw [CStarRing.norm_mem_unitary_mul _ h₁.mem_unitaryGroup,
        CStarRing.norm_mul_mem_unitary _ h₂.mem_unitaryGroup]
      linarith [h₁.norm_commutator_le.trans (le_abs_self _),
        h₂.norm_commutator_le.trans (le_abs_self _)]
  · -- the trace of the transported charge
    have h3 := norm_trace_mul_commutator_le hP hp (h₂.norm_commutator_le.trans (le_abs_self _))
      (U₂ᴴ * T₁)
    have h4 : U₂ * (U₂ᴴ * T₁) = T₁ := by
      rw [← Matrix.mul_assoc, show U₂ * U₂ᴴ = 1 from mem_unitaryGroup_iff.mp h₂.mem_unitaryGroup,
        Matrix.one_mul]
    have h5 : ‖U₂ᴴ * T₁‖ = ‖T₁‖ :=
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem h₂.mem_unitaryGroup)
    rw [h4, h5] at h3
    have h6 : (P * (E + T₂)).trace - ((P * T₁).trace + (P * T₂).trace) =
        (P * (E + T₂ - (U₂ᴴ * T₁ * U₂ + T₂))).trace + (P * (U₂ᴴ * T₁ * U₂ - T₁)).trace := by
      simp only [Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add]
      ring
    rw [h6]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_trace_projection_mul_le hP hp _).trans
      (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg p))) h3).trans ?_)
    calc _ ≤ p * θ L + 2 * p * |f L| * (|C| * ((L : ℝ) + 1) ^ d) := by gcongr
      _ = p * (θ L + 2 * |C| * (((L : ℝ) + 1) ^ d * |f L|)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (hle _ ?_) (Nat.cast_nonneg p)
          have : (0 : ℝ) ≤ if L < 2 then 1 else 0 := by split_ifs <;> norm_num
          simp only [he]
          linarith

end ManyBody
