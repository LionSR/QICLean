/-
Copyright (c) 2027 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.AlmostLocal.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import QICLean.Analysis.Calculus.IntegralDerivWithin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth chains of almost local observables

A chain of a family `S` of lattice systems assigns to every system `j`, every parameter `p`, every
time `s ∈ [0, 1]` and every site `x` of the system an observable `K j p s x` almost local at `x`.
It stands for the extensive operators `∑ₓ K j p s x`. The bounds are uniform in the system, the time
and the site, and grow at most polynomially in a weight `w p` of the parameter; the parameters are
the times of auxiliary evolutions that are integrated later.

A chain is smooth of order `k` when its derivatives in `s` of order at most `k` exist and are
chains. The derivatives may be required to vanish at a set `Z` of times. Smooth chains are closed
under sums, multiples, commutators with an extensive operator, and integrals against a function with
finite moments.

## Main definitions

* `ManyBody.LatticeSystem.IsLocalChain`, `ManyBody.LatticeSystem.IsSmoothChain`.
* `ManyBody.LatticeSystem.adChain` — the chain of a commutator `[∑ₓ Kₓ, ∑ₓ Lₓ]`.
* `ManyBody.LatticeSystem.integralChain` — the integral over the last parameter.

## References

* Bachmann, De Roeck and Fraas, arXiv:1705.02838, Section `sec: infinite volume setup`, where the
  classes of local Hamiltonians are defined by interactions, and Proposition `prop:HInverse`(iv).
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody.LatticeSystem

universe uJ uP uV un

variable {J : Type uJ}

/-- A family of observables, indexed by a system, a parameter, a time and a site. -/
abbrev Chain (S : J → LatticeSystem.{uV, un}) (P : Type uP) :=
  (j : J) → P → ℝ → (S j).V → (S j).Op

/-- A weight on the parameters: a continuous function with values at least one. -/
structure IsWeight {P : Type uP} [TopologicalSpace P] (w : P → ℝ) : Prop where
  continuous : Continuous w
  one_le : ∀ p, 1 ≤ w p

/-- **Uniformly almost local chains.** For every power `q`, the observable at the site `x` is almost
local with a constant `C w(p)^m` that depends on the parameter only through the weight. -/
structure IsLocalChain (S : J → LatticeSystem.{uV, un}) {P : Type uP} [TopologicalSpace P]
    (w : P → ℝ) (K : Chain S P) : Prop where
  /-- The uniform bounds. -/
  bound : ∀ q : ℕ, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ j p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
    (S j).IsLocalAt x q (C * w p ^ m) (K j p s x)
  /-- Joint continuity in the parameter and the time. -/
  continuousOn : ∀ j x, ContinuousOn (fun r : P × ℝ ↦ K j r.1 r.2 x) (univ ×ˢ Icc 0 1)

/-- **Smooth chains** of order `k`: the derivatives in `s` of order at most `k` are uniformly almost
local chains that vanish at the times in `Z`. -/
def IsSmoothChain (S : J → LatticeSystem.{uV, un}) {P : Type uP} [TopologicalSpace P] (Z : Set ℝ)
    (w : P → ℝ) : ℕ → Chain S P → Prop
  | 0, K => IsLocalChain S w K ∧ ∀ j p, ∀ s ∈ Z, ∀ x, K j p s x = 0
  | k + 1, K => (IsLocalChain S w K ∧ ∀ j p, ∀ s ∈ Z, ∀ x, K j p s x = 0) ∧
      ∃ K' : Chain S P, (∀ j p x, ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ K j p s x) (K' j p s x) (Icc 0 1) s) ∧ IsSmoothChain S Z w k K'

/-- The chain of the commutator `[∑ₓ Kₓ, ∑ₓ Lₓ]`, with the term `[Kₓ, ∑_y L_y]` at `x`. -/
noncomputable def adChain {S : J → LatticeSystem.{uV, un}} {P : Type uP} (K L : Chain S P) :
    Chain S P :=
  fun j p s x ↦ K j p s x * ∑ y, L j p s y - (∑ y, L j p s y) * K j p s x

/-- The integral of a chain over the last parameter against a function. -/
noncomputable def integralChain {S : J → LatticeSystem.{uV, un}} {P : Type uP} (f : ℝ → ℝ)
    (K : Chain S (P × ℝ)) : Chain S P :=
  fun j p s x ↦ ∫ t, f t • K j (p, t) s x

variable {S : J → LatticeSystem.{uV, un}} {P : Type uP} [TopologicalSpace P] {Z : Set ℝ}
  {w : P → ℝ} {k : ℕ} {K L : Chain S P}

omit [TopologicalSpace P] in
/-- The terms of the commutator chain sum to the commutator. -/
theorem sum_adChain (K L : Chain S P) (j : J) (p : P) (s : ℝ) :
    ∑ x, adChain K L j p s x =
      (∑ x, K j p s x) * (∑ x, L j p s x) - (∑ x, L j p s x) * ∑ x, K j p s x := by
  simp only [adChain, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

namespace IsSmoothChain

theorem isLocalChain (h : IsSmoothChain S Z w k K) : IsLocalChain S w K := by
  cases k with
  | zero => exact h.1
  | succ k => exact h.1.1

theorem eq_zero (h : IsSmoothChain S Z w k K) (j : J) (p : P) {s : ℝ} (hs : s ∈ Z) (x : (S j).V) :
    K j p s x = 0 := by
  cases k with
  | zero => exact h.2 j p s hs x
  | succ k => exact h.1.2 j p s hs x

theorem zero_order (h : IsSmoothChain S Z w k K) : IsSmoothChain S Z w 0 K :=
  ⟨h.isLocalChain, fun j p _ hs x ↦ h.eq_zero j p hs x⟩

theorem of_succ {K : Chain S P} (h : IsSmoothChain S Z w (k + 1) K) : IsSmoothChain S Z w k K := by
  induction k generalizing K with
  | zero => exact h.zero_order
  | succ k ih =>
    obtain ⟨h0, K', hK', h'⟩ := h
    exact ⟨h0, K', hK', ih h'⟩

theorem mono {k' : ℕ} (h : IsSmoothChain S Z w k K) (hk : k' ≤ k) : IsSmoothChain S Z w k' K := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

theorem of_subset {Z' : Set ℝ} {K : Chain S P} (h : IsSmoothChain S Z w k K) (hZ : Z' ⊆ Z) :
    IsSmoothChain S Z' w k K := by
  induction k generalizing K with
  | zero => exact ⟨h.1, fun j p s hs ↦ h.2 j p s (hZ hs)⟩
  | succ k ih =>
    obtain ⟨⟨h0, hz⟩, K', hK', h'⟩ := h
    exact ⟨⟨h0, fun j p s hs ↦ hz j p s (hZ hs)⟩, K', hK', ih h'⟩

end IsSmoothChain

/-- A power of the weight is at most a larger power. -/
theorem IsWeight.pow_le (hw : IsWeight w) (p : P) {m m' : ℕ} (h : m ≤ m') : w p ^ m ≤ w p ^ m' :=
  pow_le_pow_right₀ (hw.one_le p) h

theorem IsWeight.nonneg (hw : IsWeight w) (p : P) : 0 ≤ w p := zero_le_one.trans (hw.one_le p)

namespace IsLocalChain

theorem add (hw : IsWeight w) (hK : IsLocalChain S w K) (hL : IsLocalChain S w L) :
    IsLocalChain S w (fun j p s x ↦ K j p s x + L j p s x) := by
  refine ⟨fun q ↦ ?_, fun j x ↦ (hK.continuousOn j x).add (hL.continuousOn j x)⟩
  obtain ⟨C, m, hC, h⟩ := hK.bound q
  obtain ⟨C', m', hC', h'⟩ := hL.bound q
  refine ⟨C + C', m + m', by positivity, fun j p s hs x ↦
    ((h j p s hs x).add (h' j p s hs x)).mono_const ?_⟩
  rw [add_mul]
  gcongr
  · exact hw.one_le p
  · exact Nat.le_add_right _ _
  · exact hw.one_le p
  · exact Nat.le_add_left _ _

/-- A chain may be multiplied by a function of the system and the parameter with polynomial growth
in the weight. -/
theorem smul (hK : IsLocalChain S w K) {c : J → P → ℂ} {B : ℝ} {m₀ : ℕ} (hB : 0 ≤ B)
    (hc : ∀ j, Continuous (c j)) (hcb : ∀ j p, ‖c j p‖ ≤ B * w p ^ m₀) (hw : IsWeight w) :
    IsLocalChain S w (fun j p s x ↦ c j p • K j p s x) := by
  refine ⟨fun q ↦ ?_, fun j x ↦ ((hc j).comp continuous_fst).continuousOn.smul
    (hK.continuousOn j x)⟩
  obtain ⟨C, m, hC, h⟩ := hK.bound q
  refine ⟨B * C, m₀ + m, by positivity, fun j p s hs x ↦
    ((h j p s hs x).smul (c j p)).mono_const ?_⟩
  have hw0 := hw.nonneg p
  calc ‖c j p‖ * (C * w p ^ m) ≤ B * w p ^ m₀ * (C * w p ^ m) := by gcongr; exact hcb j p
    _ = _ := by rw [pow_add]; ring

/-- Substitution in the parameter. -/
theorem comp {P' : Type*} [TopologicalSpace P'] {w' : P' → ℝ} (hK : IsLocalChain S w K)
    (hw : IsWeight w) {φ : P' → P} (hφ : Continuous φ) {B : ℝ} {m₀ : ℕ} (hB : 0 ≤ B)
    (hφw : ∀ p, w (φ p) ≤ B * w' p ^ m₀) :
    IsLocalChain S w' (fun j p s x ↦ K j (φ p) s x) := by
  refine ⟨fun q ↦ ?_, fun j x ↦ (hK.continuousOn j x).comp
    (f := fun r : P' × ℝ ↦ (φ r.1, r.2)) (by fun_prop) fun r hr ↦ ⟨mem_univ _, hr.2⟩⟩
  obtain ⟨C, m, hC, h⟩ := hK.bound q
  refine ⟨C * B ^ m, m₀ * m, by positivity, fun j p s hs x ↦ (h j (φ p) s hs x).mono_const ?_⟩
  have h1 := pow_le_pow_left₀ (hw.nonneg (φ p)) (hφw p) m
  rw [mul_pow, ← pow_mul] at h1
  calc _ ≤ C * (B ^ m * w' p ^ (m₀ * m)) := by gcongr
    _ = _ := by ring

theorem continuousOn_sum (hK : IsLocalChain S w K) (j : J) :
    ContinuousOn (fun r : P × ℝ ↦ ∑ x, K j r.1 r.2 x) (univ ×ˢ Icc 0 1) :=
  continuousOn_finsetSum _ fun x _ ↦ hK.continuousOn j x

/-- **The commutator of two chains is a chain.** Bachmann, De Roeck and Fraas, arXiv:1705.02838,
Lemma `lem:IntComm`. -/
theorem ad {κ : ℝ} {D : ℕ} (hS : ∀ j, (S j).HasBallGrowth κ D)
    (hK : IsLocalChain S w K) (hL : IsLocalChain S w L) : IsLocalChain S w (adChain K L) := by
  refine ⟨fun q ↦ ?_, fun j x ↦ ((hK.continuousOn j x).mul (hL.continuousOn_sum j)).sub
    ((hL.continuousOn_sum j).mul (hK.continuousOn j x))⟩
  obtain ⟨C, m, hC, h⟩ := hK.bound (q + (D + 2))
  obtain ⟨C', m', hC', h'⟩ := hL.bound (q + (D + 2))
  refine ⟨16 * |κ| * 3 ^ (q + (D + 2)) * 2 ^ q * (C * C'), m + m', by positivity,
    fun j p s hs x ↦ ((h j p s hs x).commutator_sum (hS j) (h' j p s hs)).mono_const
      (le_of_eq ?_)⟩
  rw [pow_add]
  ring

end IsLocalChain

/-- The integral of almost local observables is almost local. -/
theorem IsLocalAt.integral {T : LatticeSystem.{uV, un}} {x : T.V} {q : ℕ} {A : ℝ → T.Op} {b : ℝ → ℝ}
    (hA : ∀ t, T.IsLocalAt x q (b t) (A t)) (hAi : Integrable A) (hb : Integrable b) :
    T.IsLocalAt x q (∫ t, b t) (∫ t, A t) := by
  refine ⟨?_, norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun t ↦ (hA t).norm_le),
    fun l ↦ ?_⟩
  · let V := Subalgebra.toSubmodule (T.region Finset.univ).toSubalgebra
    exact V.integral_mem_of_finiteDimensional fun t ↦ (hA t).mem
  · set E : T.Op →L[ℂ] T.Op :=
      ((T.expect_isLinearMap (graphBall T.graph x l)).mk' _).toContinuousLinearMap with hE
    have hEa (B : T.Op) : T.expect (graphBall T.graph x l) B = E B := rfl
    rw [hEa, ← E.integral_comp_comm hAi, ← integral_sub hAi (E.integrable_comp hAi),
      ← integral_div]
    exact norm_integral_le_of_norm_le (hb.div_const _)
      (Filter.Eventually.of_forall fun t ↦ (hA t).sub_le l)

/-- A function with finite moments of every order. -/
def HasMoments (f : ℝ → ℝ) : Prop := ∀ m : ℕ, Integrable fun t ↦ (1 + |t|) ^ m * f t

theorem HasMoments.integrable {f : ℝ → ℝ} (hf : HasMoments f) : Integrable f := by
  simpa using hf 0

theorem HasMoments.abs {f : ℝ → ℝ} (hf : HasMoments f) (m : ℕ) :
    Integrable fun t ↦ |f t| * (1 + |t|) ^ m := by
  refine (hf m).abs.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [abs_mul, mul_comm |f t|]
  rw [abs_of_nonneg (a := (1 + |t|) ^ m) (by positivity)]

/-- The weight of a parameter with an additional time. -/
def timeWeight (w : P → ℝ) (r : P × ℝ) : ℝ := w r.1 * (1 + |r.2|)

theorem IsWeight.timeWeight (hw : IsWeight w) : IsWeight (timeWeight w) where
  continuous := by
    have := hw.continuous
    unfold LatticeSystem.timeWeight
    fun_prop
  one_le r := one_le_mul_of_one_le_of_one_le (hw.one_le _) (by linarith [abs_nonneg r.2])

/-- The integrand of an integral chain is integrable. -/
theorem IsLocalChain.integrable {K : Chain S (P × ℝ)} (hK : IsLocalChain S (timeWeight w) K)
    {f : ℝ → ℝ} (hf : HasMoments f) (j : J) (p : P) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : (S j).V) :
    Integrable fun t ↦ f t • K j (p, t) s x := by
  obtain ⟨C, m, hC, h⟩ := hK.bound 0
  refine ((hf.abs m).const_mul (C * w p ^ m)).mono' (hf.integrable.aestronglyMeasurable.smul
    (Continuous.aestronglyMeasurable ?_)) (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact (hK.continuousOn j x).comp_continuous (f := fun t : ℝ ↦ ((p, t), s)) (by fun_prop)
      fun t ↦ ⟨mem_univ _, hs⟩
  · rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h j (p, t) s hs x).norm_le (abs_nonneg _)).trans
      (le_of_eq ?_)
    simp only [timeWeight, mul_pow]
    ring

/-- The integral of a chain against a function with finite moments is a chain. -/
theorem IsLocalChain.integral [FirstCountableTopology P] (hw : IsWeight w) {K : Chain S (P × ℝ)}
    (hK : IsLocalChain S (timeWeight w) K) {f : ℝ → ℝ} (hf : HasMoments f) :
    IsLocalChain S w (integralChain f K) := by
  refine ⟨fun q ↦ ?_, fun j x ↦ ?_⟩
  · obtain ⟨C, m, hC, h⟩ := hK.bound q
    refine ⟨C * ∫ t, |f t| * (1 + |t|) ^ m, m,
      mul_nonneg hC (integral_nonneg fun t ↦ by positivity), fun j p s hs x ↦ ?_⟩
    have h1 := IsLocalAt.integral (T := S j) (x := x) (q := q) (A := fun t ↦ f t • K j (p, t) s x)
      (b := fun t ↦ C * w p ^ m * (|f t| * (1 + |t|) ^ m)) (fun t ↦ ?_)
      (hK.integrable hf j p hs x) ((hf.abs m).const_mul _)
    · refine h1.mono_const (le_of_eq ?_)
      rw [integral_const_mul]
      ring
    · have h2 := (h j (p, t) s hs x).smul (f t : ℂ)
      rw [Complex.coe_smul] at h2
      refine h2.mono_const (le_of_eq ?_)
      simp only [timeWeight, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      ring
  · rintro ⟨p, s⟩ ⟨-, hs⟩
    obtain ⟨C, m, hC, h⟩ := hK.bound 0
    have hmem : ∀ᶠ r : P × ℝ in nhdsWithin (p, s) (univ ×ˢ Icc 0 1), r ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
      eventually_mem_nhdsWithin
    have hwc : ∀ᶠ r : P × ℝ in nhdsWithin (p, s) (univ ×ˢ Icc 0 1), w r.1 ≤ w p + 1 :=
      (((hw.continuous.comp continuous_fst).tendsto (p, s)).eventually_le_const
        (lt_add_one _)).filter_mono nhdsWithin_le_nhds
    refine continuousWithinAt_of_dominated
      (bound := fun t ↦ C * (w p + 1) ^ m * (|f t| * (1 + |t|) ^ m)) ?_ ?_
      ((hf.abs m).const_mul _) (Filter.Eventually.of_forall fun t ↦ ?_)
    · filter_upwards [hmem] with r hr
      exact (hK.integrable hf j r.1 hr.2 x).aestronglyMeasurable
    · filter_upwards [hmem, hwc] with r hr hrw
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := (h j (r.1, t) r.2 hr.2 x).norm_le
      have h0 := hw.nonneg r.1
      calc |f t| * ‖K j (r.1, t) r.2 x‖ ≤ |f t| * (C * (w r.1 * (1 + |t|)) ^ m) := by
            gcongr; exact h1
        _ ≤ |f t| * (C * ((w p + 1) * (1 + |t|)) ^ m) := by gcongr
        _ = _ := by rw [mul_pow]; ring
    · refine ContinuousWithinAt.const_smul (c := f t) ?_
      exact ContinuousWithinAt.comp (g := fun r : (P × ℝ) × ℝ ↦ K j r.1 r.2 x)
        (f := fun r : P × ℝ ↦ ((r.1, t), r.2)) (t := univ ×ˢ Icc 0 1) (x := (p, s))
        ((hK.continuousOn j x) ((p, t), s) ⟨mem_univ _, hs⟩)
        (Continuous.continuousWithinAt (by fun_prop)) fun r hr ↦ ⟨mem_univ _, hr.2⟩

namespace IsSmoothChain

theorem add (hw : IsWeight w) {K L : Chain S P} (hK : IsSmoothChain S Z w k K)
    (hL : IsSmoothChain S Z w k L) :
    IsSmoothChain S Z w k (fun j p s x ↦ K j p s x + L j p s x) := by
  have h0 : IsLocalChain S w (fun j p s x ↦ K j p s x + L j p s x) ∧
      ∀ j p, ∀ s ∈ Z, ∀ x, K j p s x + L j p s x = 0 :=
    ⟨hK.isLocalChain.add hw hL.isLocalChain, fun j p s hs x ↦ by
      rw [hK.eq_zero j p hs, hL.eq_zero j p hs, add_zero]⟩
  induction k generalizing K L with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨-, K', hK', hk⟩ := hK
    obtain ⟨-, L', hL', hl⟩ := hL
    exact ⟨h0, _, fun j p x s hs ↦ (hK' j p x s hs).add (hL' j p x s hs), ih hk hl
      ⟨hk.isLocalChain.add hw hl.isLocalChain, fun j p s hs x ↦ by
        rw [hk.eq_zero j p hs, hl.eq_zero j p hs, add_zero]⟩⟩

theorem smul (hw : IsWeight w) {K : Chain S P} (hK : IsSmoothChain S Z w k K) {c : J → P → ℂ}
    {B : ℝ} {m₀ : ℕ} (hB : 0 ≤ B) (hc : ∀ j, Continuous (c j))
    (hcb : ∀ j p, ‖c j p‖ ≤ B * w p ^ m₀) :
    IsSmoothChain S Z w k (fun j p s x ↦ c j p • K j p s x) := by
  induction k generalizing K with
  | zero => exact ⟨hK.1.smul hB hc hcb hw, fun j p s hs x ↦ by
      simp only [hK.2 j p s hs, smul_zero]⟩
  | succ k ih =>
    obtain ⟨⟨h0, hz⟩, K', hK', hk⟩ := hK
    exact ⟨⟨h0.smul hB hc hcb hw, fun j p s hs x ↦ by
      simp only [hz j p s hs, smul_zero]⟩, _,
      fun j p x s hs ↦ (hK' j p x s hs).const_smul (c j p), ih hk⟩

/-- Multiplication by a bounded function of the system. -/
theorem const_smul (hw : IsWeight w) (hK : IsSmoothChain S Z w k K) {c : J → ℂ} {B : ℝ}
    (hcb : ∀ j, ‖c j‖ ≤ B) : IsSmoothChain S Z w k (fun j p s x ↦ c j • K j p s x) :=
  hK.smul (B := |B|) (m₀ := 0) hw (abs_nonneg B) (fun _ ↦ continuous_const)
    fun j _ ↦ by simpa using (hcb j).trans (le_abs_self B)

theorem comp {P' : Type*} [TopologicalSpace P'] {w' : P' → ℝ} {K : Chain S P}
    (hK : IsSmoothChain S Z w k K) (hw : IsWeight w) {φ : P' → P} (hφ : Continuous φ) {B : ℝ}
    {m₀ : ℕ} (hB : 0 ≤ B) (hφw : ∀ p, w (φ p) ≤ B * w' p ^ m₀) :
    IsSmoothChain S Z w' k (fun j p s x ↦ K j (φ p) s x) := by
  induction k generalizing K with
  | zero => exact ⟨hK.1.comp hw hφ hB hφw, fun j p s hs x ↦ hK.2 j (φ p) s hs x⟩
  | succ k ih =>
    obtain ⟨⟨h0, hz⟩, K', hK', hk⟩ := hK
    exact ⟨⟨h0.comp hw hφ hB hφw, fun j p s hs x ↦ hz j (φ p) s hs x⟩, _,
      fun j p x s hs ↦ hK' j (φ p) x s hs, ih hk⟩

/-- **The commutator of two smooth chains is smooth.** It vanishes at the times at which one of the
chains vanishes. -/
theorem ad (hw : IsWeight w) {κ : ℝ} {D : ℕ} (hS : ∀ j, (S j).HasBallGrowth κ D) {Z₁ Z₂ : Set ℝ}
    (hZ : Z ⊆ Z₁ ∪ Z₂) {K L : Chain S P} (hK : IsSmoothChain S Z₁ w k K)
    (hL : IsSmoothChain S Z₂ w k L) : IsSmoothChain S Z w k (adChain K L) := by
  have h0 {K L : Chain S P} {k : ℕ} (hK : IsSmoothChain S Z₁ w k K)
      (hL : IsSmoothChain S Z₂ w k L) :
      IsLocalChain S w (adChain K L) ∧ ∀ j p, ∀ s ∈ Z, ∀ x, adChain K L j p s x = 0 := by
    refine ⟨hK.isLocalChain.ad hS hL.isLocalChain, fun j p s hs x ↦ ?_⟩
    rcases hZ hs with hs | hs
    · simp [adChain, hK.eq_zero j p hs]
    · simp [adChain, hL.eq_zero j p hs]
  induction k generalizing K L with
  | zero => exact h0 hK hL
  | succ k ih =>
    refine ⟨h0 hK hL, ?_⟩
    have hK0 := hK.of_succ
    have hL0 := hL.of_succ
    obtain ⟨-, K', hK', hk⟩ := hK
    obtain ⟨-, L', hL', hl⟩ := hL
    refine ⟨_, fun j p x s hs ↦ ?_, (ih hk hL0).add hw (ih hK0 hl)⟩
    have hLs : HasDerivWithinAt (fun s ↦ ∑ y, L j p s y) (∑ y, L' j p s y) (Icc 0 1) s :=
      HasDerivWithinAt.fun_sum fun y _ ↦ hL' j p y s hs
    refine (((hK' j p x s hs).mul hLs).sub (hLs.mul (hK' j p x s hs))).congr_deriv ?_
    simp only [adChain]
    abel

/-- **The integral of a smooth chain** against a function with finite moments is smooth. -/
theorem integral [FirstCountableTopology P] (hw : IsWeight w) {K : Chain S (P × ℝ)}
    (hK : IsSmoothChain S Z (timeWeight w) k K) {f : ℝ → ℝ} (hf : HasMoments f) :
    IsSmoothChain S Z w k (integralChain f K) := by
  have h0 {K : Chain S (P × ℝ)} {k : ℕ} (hK : IsSmoothChain S Z (timeWeight w) k K) :
      IsLocalChain S w (integralChain f K) ∧
        ∀ j p, ∀ s ∈ Z, ∀ x, integralChain f K j p s x = 0 :=
    ⟨hK.isLocalChain.integral hw hf, fun j p s hs x ↦ by
      simp [integralChain, fun t ↦ hK.eq_zero j (p, t) hs x]⟩
  induction k generalizing K with
  | zero => exact h0 hK
  | succ k ih =>
    refine ⟨h0 hK, ?_⟩
    have hKl := hK.isLocalChain
    obtain ⟨-, K', hK', hk⟩ := hK
    refine ⟨_, fun j p x s hs ↦ ?_, ih hk⟩
    obtain ⟨C, m, hC, h⟩ := hk.isLocalChain.bound 0
    refine hasDerivWithinAt_integral_of_dominated (convex_Icc 0 1)
      (b := fun t ↦ C * w p ^ m * (|f t| * (1 + |t|) ^ m))
      (fun s hs ↦ hKl.integrable hf j p hs x)
      (fun t s hs ↦ (hK' j (p, t) x s hs).const_smul (f t)) (fun t s hs ↦ ?_)
      ((hf.abs m).const_mul _) hs
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h j (p, t) s hs x).norm_le (abs_nonneg _)).trans
      (le_of_eq ?_)
    simp only [timeWeight, mul_pow]
    ring

end IsSmoothChain

end ManyBody.LatticeSystem
