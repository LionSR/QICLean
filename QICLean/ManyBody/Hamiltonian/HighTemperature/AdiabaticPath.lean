/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import QICLean.Analysis.Exponential.ProductFormula
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Hamiltonian.HighTemperature.Gap
public import QICLean.Spectral.Adiabatic.NearGround

/-!
# The adiabatic path at high temperature

Ge, Molnár and Cirac, arXiv:1508.00570v2, Supplemental Material, section on the non-commuting case.
Let `G^{nl}(t) = ∑_μ e^{tH} P_μ e^{-2tH} P_μ e^{tH}` be the parent Hamiltonian and `G^r(t)` its
truncation to the clusters of fewer than `r` terms. The ground state of `G^r(0) = ∑_μ P_μ` is
evolved along the path `G^r(st)`, `0 ≤ s ≤ 1`. The path `G^{nl}(st)` has a gap and the ground vector
`e^{-stH} v₀`; the truncated path stays near it, and its derivatives are bounded by the number of
clusters times an exponential of `r`. The adiabatic theorem gives the ground vector of `G^{nl}(t)`.

## Main results

* `ManyBody.HighTemperature.IsJet` — bounds for two derivatives, stable under products.
* `ManyBody.HighTemperature.exists_isJet_mobius` — the terms of the cluster expansion.
* `ManyBody.HighTemperature.exists_phase_norm_sub_le` — the adiabatic algorithm of the source.
-/

@[expose] public section

open Matrix Finset ClusterExpansion NormedSpace SimpleGraph
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace ManyBody.HighTemperature

local notation "J" => Set.Icc (0 : ℝ) 1

section Jet

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- `F` is twice continuously differentiable on `[0, 1]` with the derivatives `F₁` and `F₂`, and
`‖F‖ ≤ a`, `‖F₁‖ ≤ a c`, `‖F₂‖ ≤ a c²`. -/
structure IsJet (a c : ℝ) (F F₁ F₂ : ℝ → A) : Prop where
  deriv : ∀ s ∈ J, HasDerivWithinAt F (F₁ s) J s
  deriv2 : ∀ s ∈ J, HasDerivWithinAt F₁ (F₂ s) J s
  cont : ContinuousOn F₂ J
  bound : ∀ s ∈ J, ‖F s‖ ≤ a
  bound1 : ∀ s ∈ J, ‖F₁ s‖ ≤ a * c
  bound2 : ∀ s ∈ J, ‖F₂ s‖ ≤ a * c ^ 2

namespace IsJet

variable {a b c e : ℝ} {F F₁ F₂ G G₁ G₂ : ℝ → A}

theorem nonneg (h : IsJet a c F F₁ F₂) : 0 ≤ a :=
  (norm_nonneg _).trans (h.bound 0 ⟨le_rfl, zero_le_one⟩)

theorem const {x : A} (hx : ‖x‖ ≤ a) : IsJet a 0 (fun _ ↦ x) (fun _ ↦ 0) fun _ ↦ 0 where
  deriv _ _ := hasDerivWithinAt_const _ _ _
  deriv2 _ _ := hasDerivWithinAt_const _ _ _
  cont := continuousOn_const
  bound _ _ := hx
  bound1 _ _ := by simp
  bound2 _ _ := by simp

theorem mono (h : IsJet a c F F₁ F₂) (hc : 0 ≤ c) (hab : a ≤ b) (hce : c ≤ e) :
    IsJet b e F F₁ F₂ where
  deriv := h.deriv
  deriv2 := h.deriv2
  cont := h.cont
  bound s hs := (h.bound s hs).trans hab
  bound1 s hs := (h.bound1 s hs).trans (mul_le_mul hab hce hc (h.nonneg.trans hab))
  bound2 s hs := (h.bound2 s hs).trans
    (mul_le_mul hab (pow_le_pow_left₀ hc hce 2) (by positivity) (h.nonneg.trans hab))

/-- Products: the constants `a` multiply and the rates `c` add. -/
theorem mul (hF : IsJet a c F F₁ F₂) (hG : IsJet b e G G₁ G₂) :
    IsJet (a * b) (c + e) (fun s ↦ F s * G s) (fun s ↦ F₁ s * G s + F s * G₁ s)
      fun s ↦ F₂ s * G s + F₁ s * G₁ s + (F₁ s * G₁ s + F s * G₂ s) := by
  have ha := hF.nonneg
  have hb := hG.nonneg
  have hm {x y : A} {u v : ℝ} (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ v) : ‖x * y‖ ≤ u * v :=
    (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have hcF : ContinuousOn F J := fun s hs ↦ (hF.deriv s hs).continuousWithinAt
  have hcF₁ : ContinuousOn F₁ J := fun s hs ↦ (hF.deriv2 s hs).continuousWithinAt
  have hcG : ContinuousOn G J := fun s hs ↦ (hG.deriv s hs).continuousWithinAt
  have hcG₁ : ContinuousOn G₁ J := fun s hs ↦ (hG.deriv2 s hs).continuousWithinAt
  refine ⟨fun s hs ↦ (hF.deriv s hs).mul (hG.deriv s hs), fun s hs ↦
    ((hF.deriv2 s hs).mul (hG.deriv s hs)).add ((hF.deriv s hs).mul (hG.deriv2 s hs)),
    ((hF.cont.mul hcG).add (hcF₁.mul hcG₁)).add ((hcF₁.mul hcG₁).add (hcF.mul hG.cont)),
    fun s hs ↦ hm (hF.bound s hs) (hG.bound s hs), fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · refine (norm_add_le _ _).trans ((add_le_add (hm (hF.bound1 s hs) (hG.bound s hs))
      (hm (hF.bound s hs) (hG.bound1 s hs))).trans_eq (by ring))
  · have h1 := hm (hF.bound1 s hs) (hG.bound1 s hs)
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      (hm (hF.bound2 s hs) (hG.bound s hs)) h1)) ((norm_add_le _ _).trans (add_le_add h1
      (hm (hF.bound s hs) (hG.bound2 s hs))))).trans_eq (by ring))

/-- Finite sums. -/
theorem sum {ι : Type*} {t : Finset ι} {a : ι → ℝ} {F F₁ F₂ : ι → ℝ → A}
    (h : ∀ i ∈ t, IsJet (a i) c (F i) (F₁ i) (F₂ i)) :
    IsJet (∑ i ∈ t, a i) c (fun s ↦ ∑ i ∈ t, F i s) (fun s ↦ ∑ i ∈ t, F₁ i s)
      fun s ↦ ∑ i ∈ t, F₂ i s where
  deriv s hs := HasDerivWithinAt.fun_sum fun i hi ↦ (h i hi).deriv s hs
  deriv2 s hs := HasDerivWithinAt.fun_sum fun i hi ↦ (h i hi).deriv2 s hs
  cont := continuousOn_finsetSum _ fun i hi ↦ (h i hi).cont
  bound s hs := norm_sum_le_of_le _ fun i hi ↦ (h i hi).bound s hs
  bound1 s hs := by
    rw [sum_mul]; exact norm_sum_le_of_le _ fun i hi ↦ (h i hi).bound1 s hs
  bound2 s hs := by
    rw [sum_mul]; exact norm_sum_le_of_le _ fun i hi ↦ (h i hi).bound2 s hs

end IsJet

end Jet

section Exp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The jet of `e^{s c K}`. -/
theorem isJet_exp {K : Matrix n n ℂ} {m : ℝ} (hK : ‖K‖ ≤ m) (c : ℝ) :
    IsJet (Real.exp (|c| * m)) (|c| * m) (fun s : ℝ ↦ exp ((s * c) • K))
      (fun s ↦ exp ((s * c) • K) * (c • K)) fun s ↦ exp ((s * c) • K) * (c • K) * (c • K) := by
  have hm : 0 ≤ m := (norm_nonneg _).trans hK
  have hcK : ‖c • K‖ ≤ |c| * m := by
    rw [norm_smul, Real.norm_eq_abs]; gcongr
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ exp ((s * c) • K)) (exp ((s * c) • K) * (c • K)) s := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (c • K) s
    simpa only [smul_smul] using h
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM, map_one]; exact ContinuousLinearMap.norm_id_le
  have hb : ∀ s ∈ J, ‖exp ((s * c) • K)‖ ≤ Real.exp (|c| * m) := fun s hs ↦ by
    have h2 : ‖exp ((s * c) • K)‖ ≤ Real.exp ‖(s * c) • K‖ := by
      rcases isEmpty_or_nonempty n with hn | hn
      · rw [Subsingleton.elim (exp ((s * c) • K)) 0, norm_zero]; positivity
      · have : Nontrivial (Matrix n n ℂ) := inferInstance
        have : NormOneClass (Matrix n n ℂ) := ⟨CStarRing.norm_one⟩
        exact norm_exp_le_real_exp_norm _
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hcK
  have hm' {x : Matrix n n ℂ} {u : ℝ} (hx : ‖x‖ ≤ u) : ‖x * (c • K)‖ ≤ u * (|c| * m) :=
    (norm_mul_le _ _).trans (mul_le_mul hx hcK (norm_nonneg _) ((norm_nonneg _).trans hx))
  refine ⟨fun s _ ↦ (hd s).hasDerivWithinAt, fun s _ ↦ ((hd s).mul_const _).hasDerivWithinAt, ?_,
    hb, fun s hs ↦ hm' (hb s hs), fun s hs ↦ (hm' (hm' (hb s hs))).trans_eq (by ring)⟩
  exact ((continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt).mul
    continuous_const |>.mul continuous_const).continuousOn

end Exp

variable {V κ M : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {T : κ → Finset V} {B : M → Finset V}
  {Φ : Interaction X T} {P : Interaction X B}

/-- The jet of `s ↦ e^{stK} P e^{-2stK} P e^{stK}`. -/
theorem exists_isJet_partialTerm (hΦ : ∀ k, ‖Φ.term k‖ ≤ 1) (hP : ∀ μ, ‖P.term μ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (μ : M) (Ω : Finset κ) : ∃ F₁ F₂,
    IsJet (Real.exp (4 * t * #Ω)) (4 * t * #Ω) (fun s ↦ partialTerm Φ P (s * t) μ Ω) F₁ F₂ := by
  have hK : ‖∑ k ∈ Ω, Φ.term k‖ ≤ #Ω :=
    (norm_sum_le_of_le _ fun k _ ↦ hΦ k).trans_eq (by simp)
  have h1 := isJet_exp hK t
  have h2 := isJet_exp hK (-(2 * t))
  rw [abs_of_nonneg ht] at h1
  rw [abs_neg, abs_of_nonneg (by positivity)] at h2
  have hc := IsJet.const (hP μ)
  have h := (((h1.mul hc).mul h2).mul hc).mul h1
  have hexp : Real.exp (t * #Ω) * 1 * Real.exp (2 * t * #Ω) * 1 * Real.exp (t * #Ω) =
      Real.exp (4 * t * #Ω) := by
    rw [mul_one, mul_one, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hexp, show t * (#Ω : ℝ) + 0 + 2 * t * #Ω + 0 + t * #Ω = 4 * t * #Ω by ring] at h
  have hF : (fun s ↦ partialTerm Φ P (s * t) μ Ω) = fun s ↦ exp ((s * t) • ∑ k ∈ Ω, Φ.term k) *
      P.term μ * exp ((s * -(2 * t)) • ∑ k ∈ Ω, Φ.term k) * P.term μ *
        exp ((s * t) • ∑ k ∈ Ω, Φ.term k) := funext fun s ↦ by
    rw [partialTerm, sandwich, show -(2 * (s * t)) = s * -(2 * t) by ring]
  rw [hF]
  exact ⟨_, _, h⟩

variable [DecidableEq κ]

/-- The jets of the terms of the cluster expansion. -/
theorem exists_isJet_mobius (hΦ : ∀ k, ‖Φ.term k‖ ≤ 1) (hP : ∀ μ, ‖P.term μ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (μ : M) (Ω : Finset κ) : ∃ F₁ F₂,
    IsJet (2 ^ #Ω * Real.exp (4 * t * #Ω)) (4 * t * #Ω)
      (fun s ↦ mobius (partialTerm Φ P (s * t) μ) Ω) F₁ F₂ := by
  choose F₁ F₂ h using fun Θ ↦ exists_isJet_partialTerm hΦ hP ht μ Θ
  have h1 : ∀ Θ ∈ Ω.powerset, IsJet (Real.exp (4 * t * #Ω)) (4 * t * #Ω)
      (fun s ↦ (-1) ^ #(Ω \ Θ) * partialTerm Φ P (s * t) μ Θ)
      (fun s ↦ (-1) ^ #(Ω \ Θ) * F₁ Θ s) fun s ↦ (-1) ^ #(Ω \ Θ) * F₂ Θ s := by
    intro Θ hΘ
    have hc : (#Θ : ℝ) ≤ #Ω := by exact_mod_cast card_le_card (mem_powerset.mp hΘ)
    have hs : ∀ (k : ℕ) (x : Matrix (Config X) (Config X) ℂ), ‖(-1) ^ k * x‖ = ‖x‖ := fun k x ↦ by
      rcases neg_one_pow_eq_or (Matrix (Config X) (Config X) ℂ) k with h | h <;> simp [h]
    have h2 := (h Θ).mono (by positivity)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc (by positivity)))
      (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4 * t))
    exact ⟨fun s hs ↦ (h2.deriv s hs).const_mul _, fun s hs ↦ (h2.deriv2 s hs).const_mul _,
      continuousOn_const.mul h2.cont, fun s h3 ↦ (hs _ _).trans_le (h2.bound s h3),
      fun s h3 ↦ (hs _ _).trans_le (h2.bound1 s h3), fun s h3 ↦ (hs _ _).trans_le (h2.bound2 s h3)⟩
  have h2 := IsJet.sum h1
  rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
  exact ⟨_, _, h2⟩

theorem isHermitian_mobius_partialTerm (hΦ : ∀ k, (Φ.term k).IsHermitian)
    (hP : ∀ μ, (P.term μ).IsHermitian) (t : ℝ) (μ : M) (Ω : Finset κ) :
    (mobius (partialTerm Φ P t μ) Ω).IsHermitian := by
  refine isSelfAdjoint_sum _ fun Θ _ ↦ ?_
  have h := (partialTerm_posSemidef t hΦ hP μ Θ).isHermitian
  rcases neg_one_pow_eq_or (Matrix (Config X) (Config X) ℂ) #(Ω \ Θ) with h1 | h1
  · rw [h1, one_mul]; exact h
  · rw [h1, neg_one_mul]; exact h.neg

/-- At `t = 0` the terms of the cluster expansion annihilate the common zero vectors of the
projections. -/
theorem mobius_partialTerm_zero_mulVec {x : Config X → ℂ} (hx : ∀ μ, P.term μ *ᵥ x = 0) (μ : M)
    (Ω : Finset κ) : mobius (partialTerm Φ P 0 μ) Ω *ᵥ x = 0 := by
  rw [mobius, sum_mulVec]
  refine sum_eq_zero fun Θ _ ↦ ?_
  have h : partialTerm Φ P 0 μ Θ = P.term μ * P.term μ := by
    simp [partialTerm, sandwich]
  rw [h, ← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_zero, mulVec_zero]

/-- A bound for the size and for the rate of change of every truncated term, for `t ≤ 1`. -/
noncomputable def termBound (r : ℕ) : ℝ := 2 ^ r * Real.exp (4 * r)

theorem exists_isJet_cluster (hΦ : ∀ k, ‖Φ.term k‖ ≤ 1) (hP : ∀ μ, ‖P.term μ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (μ : M) {Ω : Finset κ} {r : ℕ} (hr : #Ω ≤ r) : ∃ F₁ F₂,
    IsJet (termBound r) (4 * r) (fun s ↦ mobius (partialTerm Φ P (s * t) μ) Ω) F₁ F₂ := by
  obtain ⟨F₁, F₂, h⟩ := exists_isJet_mobius hΦ hP ht μ Ω
  have hr' : (#Ω : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 4 * t * (#Ω : ℝ) ≤ 4 * r := by
    refine mul_le_mul (by linarith) hr' (by positivity) (by norm_num)
  exact ⟨F₁, F₂, h.mono (by positivity) (mul_le_mul (pow_le_pow_right₀ one_le_two hr)
    (Real.exp_le_exp.mpr h1) (by positivity) (by positivity)) h1⟩

variable [Fintype κ] [Fintype M] [DecidableEq M]

/-- The jet of the truncated parent Hamiltonian along the path. -/
theorem exists_isJet_truncatedHamiltonian (hΦ : ∀ k, ‖Φ.term k‖ ≤ 1) (hP : ∀ μ, ‖P.term μ‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {r : ℕ} {b : ℝ} (hb : #(clusters T B r) * termBound r ≤ b) :
    ∃ F₁ F₂, IsJet b (4 * r) (fun s ↦ truncatedHamiltonian Φ P (s * t) r) F₁ F₂ := by
  choose! F₁ F₂ h using fun z (hz : z ∈ clusters T B r) ↦
    exists_isJet_cluster hΦ hP ht ht1 z.1 (mem_clusters.mp hz).1.le
  refine ⟨_, _, ((?_ : IsJet (∑ _z ∈ clusters T B r, termBound r) (4 * r) _
    (fun s ↦ ∑ z ∈ clusters T B r, F₁ z s) fun s ↦ ∑ z ∈ clusters T B r, F₂ z s)).mono
      (by positivity) (by rwa [sum_const, nsmul_eq_mul]) le_rfl⟩
  simp_rw [← sum_clusters]
  exact IsJet.sum h

/-- The normalized vector `e^{-tH} v`. -/
noncomputable def filteredVector (Φ : Interaction X T) (t : ℝ) (v : EuclideanSpace ℂ (Config X)) :
    EuclideanSpace ℂ (Config X) :=
  ((‖toEuclideanCLM (𝕜 := ℂ) (exp ((-t) • Φ.hamiltonian)) v‖⁻¹ : ℝ) : ℂ) •
    toEuclideanCLM (𝕜 := ℂ) (exp ((-t) • Φ.hamiltonian)) v

/-- **The adiabatic algorithm at high temperature**, arXiv:1508.00570v2, Supplemental Material,
section on the non-commuting case: "Prepare adiabatically the ground state of `G^r(β)`". For every
bound `Δ` of the degree of the overlap graph there is `t₀ > 0` such that for `0 ≤ t ≤ t₀` the
evolution of `v₀` with `τ G^r(st)`, `0 ≤ s ≤ 1`, ends near the normalized vector `e^{-tH} v₀`. The
terms of `H` need not commute. Here `b` bounds the sum of the norms of the terms of `G^r`. -/
theorem exists_phase_norm_sub_le (Δ : ℕ) : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
    ∀ {V κ M : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
      [∀ v, DecidableEq (X v)] {T : κ → Finset V} {B : M → Finset V}
      [Fintype κ] [DecidableEq κ] [Fintype M] [DecidableEq M]
      (Φ : Interaction X T) (P : Interaction X B)
      (_ : ∀ k, (Φ.term k).IsHermitian) (_ : ∀ k, ‖Φ.term k‖ ≤ 1)
      (_ : ∀ μ, IsStarProjection (P.term μ)) (_ : ∀ μ ν, μ ≠ ν → Disjoint (B μ) (B ν))
      (_ : ∀ v, (graph T B).degree v ≤ Δ) {v₀ : EuclideanSpace ℂ (Config X)} (_ : ‖v₀‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ μ, P.term μ *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {v₀})
      {t : ℝ} (_ : 0 ≤ t) (_ : t ≤ t₀) {r : ℕ} {η b τ : ℝ}
      (_ : 2 * Fintype.card M * (1 / 2 : ℝ) ^ r ≤ η) (_ : η ≤ 1 / 32)
      (_ : #(clusters T B r) * termBound r ≤ b) (_ : 0 < τ)
      (_ : (4 * (8 * (b * (4 * r)) + 4 * (b * (4 * r) ^ 2)) + 448 * (b * (4 * r)) ^ 2) / τ +
        6 * η ≤ 1) {ψ : ℝ → EuclideanSpace ℂ (Config X)} (_ : ψ 0 = v₀)
      (_ : ∀ s ∈ J, HasDerivWithinAt ψ (-Complex.I • (τ : ℂ) •
        toEuclideanCLM (𝕜 := ℂ) (truncatedHamiltonian Φ P (s * t) r) (ψ s)) J s),
      ∃ θ : ℝ, ‖ψ 1 - Complex.exp (θ * Complex.I) • filteredVector Φ t v₀‖ ≤
        2 * ((4 * (8 * (b * (4 * r)) + 4 * (b * (4 * r) ^ 2)) +
          448 * (b * (4 * r)) ^ 2) / τ + 6 * η) := by
  obtain ⟨t₁, ht₁, hgap⟩ := exists_isGapped_parentHamiltonian Δ
  obtain ⟨t₂, ht₂, hy⟩ := exists_temperature Δ (c := 1 / 2) (by norm_num)
  refine ⟨min (min t₁ t₂) 1, by positivity, min_le_right _ _, ?_⟩
  intro V κ M _ _ X _ _ T B _ _ _ _ Φ P hΦ hΦ1 hP hB hΔ v₀ hv₀ hker t ht htt r η b τ hη hη1 hb hτ
    hsmall ψ hψ0 hψ
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have hP1 : ∀ μ, ‖P.term μ‖ ≤ 1 := fun μ ↦ (hP μ).norm_le
  have hPpos : ∀ μ, (P.term μ).PosSemidef := fun μ ↦ nonneg_iff_posSemidef.mp (hP μ).nonneg
  have hv0 : v₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv₀; exact zero_ne_one hv₀
  have hsum : ∀ x : Config X → ℂ, P.hamiltonian *ᵥ x = 0 ↔ ∀ μ, P.term μ *ᵥ x = 0 := fun x ↦
    Interaction.hamiltonian_mulVec_eq_zero_iff hPpos
  have hPv : ∀ μ, P.term μ *ᵥ v₀.ofLp = 0 := (hker v₀).mpr (Submodule.mem_span_singleton_self _)
  have hP0 : groundSpace P.hamiltonian 0 ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).mpr ⟨v₀, mem_groundSpace_iff_mulVec.mpr ?_, hv0⟩
    rw [Complex.ofReal_zero, zero_smul]
    exact (hsum _).mpr hPv
  have hst : ∀ s ∈ J, 0 ≤ s * t ∧ s * t ≤ t := fun s hs ↦
    ⟨mul_nonneg hs.1 ht, mul_le_of_le_one_left ht hs.2⟩
  -- the ground vectors of the parent Hamiltonian
  have hground : ∀ u, 0 ≤ u → u ≤ t → Adiabatic.IsGroundVector
      (toEuclideanCLM (𝕜 := ℂ) (parentHamiltonian Φ P u)) (1 / 2) (filteredVector Φ u v₀) := by
    intro u hu hut
    set w := toEuclideanCLM (𝕜 := ℂ) (exp ((-u) • Φ.hamiltonian)) v₀ with hw
    have hinv : exp (u • Φ.hamiltonian) * exp ((-u) • Φ.hamiltonian) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _),
        ← add_smul, add_neg_cancel, zero_smul, exp_zero]
    have hinv' : exp ((-u) • Φ.hamiltonian) * exp (u • Φ.hamiltonian) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _),
        ← add_smul, neg_add_cancel, zero_smul, exp_zero]
    have hw1 : exp (u • Φ.hamiltonian) *ᵥ w.ofLp = v₀.ofLp := by
      change exp (u • Φ.hamiltonian) *ᵥ (exp ((-u) • Φ.hamiltonian) *ᵥ v₀.ofLp) = _
      rw [mulVec_mulVec, hinv, one_mulVec]
    have hw0 : w ≠ 0 := fun h ↦ hv0 (WithLp.ofLp_injective 2 (by
      rw [← hw1, h]; exact mulVec_zero _))
    have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hn : ‖filteredVector Φ u v₀‖ = 1 := by
      rw [filteredVector, norm_smul, Complex.norm_real, norm_inv, norm_norm, ← hw,
        inv_mul_cancel₀ hwn]
    have hspan : groundSpace (parentHamiltonian Φ P u) 0 =
        Submodule.span ℂ {filteredVector Φ u v₀} := by
      have h1 : Submodule.span ℂ {filteredVector Φ u v₀} = Submodule.span ℂ {w} :=
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (Complex.ofReal_ne_zero.mpr
          (inv_ne_zero hwn))) w
      rw [h1]
      ext x
      rw [mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul]
      have h2 := sum_partialTerm_mulVec_eq_zero_iff u hΦ hPpos univ univ x.ofLp
      refine h2.trans (((hsum _).trans (hker (WithLp.toLp 2 (exp (u • Φ.hamiltonian) *ᵥ
        x.ofLp)))).trans ?_)
      rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, WithLp.ofLp_injective 2 ?_⟩
        have h3 := congrArg (fun z : EuclideanSpace ℂ (Config X) ↦
          exp ((-u) • Φ.hamiltonian) *ᵥ z.ofLp) hc
        simp only [WithLp.ofLp_smul, mulVec_smul, mulVec_mulVec, hinv', one_mulVec] at h3
        exact h3
      · rintro ⟨c, rfl⟩
        refine ⟨c, WithLp.ofLp_injective 2 ?_⟩
        simp only [WithLp.ofLp_smul, mulVec_smul, hw1]
    have hG : (parentHamiltonian Φ P u).PosSemidef := posSemidef_sum _ fun μ _ ↦
      partialTerm_posSemidef u hΦ (fun μ ↦ (hPpos μ).isHermitian) μ univ
    obtain ⟨-, h0, hpos⟩ := (isGapped_and_groundSpace_eq_span_iff (by norm_num) _).mpr
      ⟨hG.isHermitian, hn, hgap Φ P hΦ hΦ1 hP hB hΔ hP0 hu
        ((hut.trans htt).trans ((min_le_left _ _).trans (min_le_left _ _))), hspan⟩
    rw [Complex.ofReal_zero, zero_smul] at h0 hpos
    refine ⟨hn, h0, fun y hy ↦ ?_⟩
    set v := filteredVector Φ u v₀
    have h4 := hpos.re_dotProduct_nonneg y.ofLp
    have h5 : (parentHamiltonian Φ P u - 0 - ((1 / 2 : ℝ) : ℂ) •
        (1 - vecMulVec (fun x ↦ v x) (star fun x ↦ v x))) *ᵥ y.ofLp =
        (toEuclideanCLM (𝕜 := ℂ) (parentHamiltonian Φ P u) y - ((1 / 2 : ℝ) : ℂ) • y).ofLp := by
      have h6 : (star fun x ↦ v x) ⬝ᵥ y.ofLp = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hy
        exact hy
      rw [sub_zero, sub_mulVec, smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, h6]
      simp
    rw [h5, dotProduct_comm] at h4
    have h7 : (0 : ℝ) ≤ RCLike.re
        ⟪y, toEuclideanCLM (𝕜 := ℂ) (parentHamiltonian Φ P u) y - ((1 / 2 : ℝ) : ℂ) • y⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; exact h4
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, map_sub] at h7
    have h8 : RCLike.re (((1 / 2 : ℝ) : ℂ) * ((‖y‖ : ℝ) : ℂ) ^ 2) = 1 / 2 * ‖y‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]; exact Complex.ofReal_re _
    have h9 := (RCLike.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) y
      (toEuclideanCLM (𝕜 := ℂ) (parentHamiltonian Φ P u) y))
    have h10 : 1 / 2 * ‖y‖ ^ 2 ≤ ‖y‖ * ‖toEuclideanCLM (𝕜 := ℂ) (parentHamiltonian Φ P u) y‖ := by
      have h11 := h8.symm.le
      change _ ≤ RCLike.re (((1 / 2 : ℝ) : ℂ) * ((‖y‖ : ℂ)) ^ 2) at h11
      have h12 : (0 : ℝ) ≤ _ - RCLike.re (((1 / 2 : ℝ) : ℂ) * ((‖y‖ : ℂ)) ^ 2) := h7
      linarith
    rcases (norm_nonneg y).eq_or_lt with h11 | h11
    · rw [← h11, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_left ?_ h11
      linarith
  -- the truncated path
  obtain ⟨F₁, F₂, hF⟩ := exists_isJet_truncatedHamiltonian hΦ1 hP1 ht ht1 hb
  let L : Matrix (Config X) (Config X) ℂ →L[ℝ]
      (EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X)) :=
    LinearMap.mkContinuous ((toEuclideanCLM (n := Config X) (𝕜 := ℂ)).toLinearMap.restrictScalars ℝ)
      1 fun A ↦ by rw [one_mul]; exact le_rfl
  have hLn (A : Matrix (Config X) (Config X) ℂ) : ‖L A‖ = ‖A‖ := rfl
  have hherm : ∀ u, IsSelfAdjoint (truncatedHamiltonian Φ P u r) := fun u ↦
    isSelfAdjoint_sum _ fun μ _ ↦ isSelfAdjoint_sum _ fun Ω _ ↦
      isHermitian_mobius_partialTerm hΦ (fun μ ↦ (hPpos μ).isHermitian) u μ Ω
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have hnear : ∀ s ∈ J, ‖L (truncatedHamiltonian Φ P (s * t) r) -
      toEuclideanCLM (𝕜 := ℂ) (parentHamiltonian Φ P (s * t))‖ ≤ η := by
    intro s hs
    obtain ⟨h1, h2⟩ := hst s hs
    have hy1 := hy (s * t) h1 (h2.trans (htt.trans ((min_le_left _ _).trans (min_le_right _ _))))
    have hy0 : 0 ≤ (Δ : ℝ) ^ 2 * (Real.exp (4 * (s * t)) - 1) := mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
    have h3 := norm_parentHamiltonian_sub_truncated_le hΦ1 hP1 h1 hΔ (hy1.trans_lt (by norm_num)) r
    have h4 : L (truncatedHamiltonian Φ P (s * t) r) -
        toEuclideanCLM (𝕜 := ℂ) (parentHamiltonian Φ P (s * t)) =
        L (truncatedHamiltonian Φ P (s * t) r - parentHamiltonian Φ P (s * t)) :=
      (map_sub L _ _).symm
    rw [h4, hLn, norm_sub_rev]
    refine h3.trans (le_trans ?_ hη)
    set y := (Δ : ℝ) ^ 2 * (Real.exp (4 * (s * t)) - 1)
    have h5 : y ^ r / (1 - y) ≤ 2 * (1 / 2) ^ r := by
      rw [div_le_iff₀ (by linarith)]
      have h6 : y ^ r ≤ (1 / 2) ^ r := pow_le_pow_left₀ hy0 hy1 r
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) r]
    calc _ ≤ (Fintype.card M : ℝ) * (2 * (1 / 2) ^ r) := by gcongr
      _ = _ := by ring
  have hmain := Adiabatic.exists_phase_norm_sub_le_of_near
    (K := fun s ↦ toEuclideanCLM (𝕜 := ℂ) (parentHamiltonian Φ P (s * t)))
    (G := fun s ↦ L (truncatedHamiltonian Φ P (s * t) r)) (G₁ := fun s ↦ L (F₁ s))
    (G₂ := fun s ↦ L (F₂ s)) (v := fun s ↦ filteredVector Φ (s * t) v₀) (δ := 1 / 2) (η := η)
    (B₁ := b * (4 * r)) (B₂ := b * (4 * r) ^ 2)
    (fun s hs ↦ hground _ (hst s hs).1 (hst s hs).2) (by norm_num) (by linarith)
    (fun s _ ↦ (hherm _).map (toEuclideanCLM (n := Config X) (𝕜 := ℂ))) hnear
    (fun s hs ↦ L.hasFDerivAt.comp_hasDerivWithinAt s (hF.deriv s hs))
    (fun s hs ↦ L.hasFDerivAt.comp_hasDerivWithinAt s (hF.deriv2 s hs))
    (L.continuous.comp_continuousOn hF.cont)
    (fun s hs ↦ (hLn _).trans_le (hF.bound1 s hs)) (fun s hs ↦ (hLn _).trans_le (hF.bound2 s hs))
    hτ hv₀ ?_ hψ0 hψ ?_
  · have h1 : ((8 * (b * (4 * r)) + 4 * (b * (4 * r) ^ 2)) / (1 / 2 : ℝ) ^ 2 +
        56 * (b * (4 * r)) ^ 2 / (1 / 2 : ℝ) ^ 3) / τ + 3 * η / (1 / 2) =
        (4 * (8 * (b * (4 * r)) + 4 * (b * (4 * r) ^ 2)) + 448 * (b * (4 * r)) ^ 2) / τ +
          6 * η := by ring
    simpa only [h1, one_mul] using hmain
  · refine WithLp.ofLp_injective 2 ?_
    change truncatedHamiltonian Φ P (0 * t) r *ᵥ v₀.ofLp = 0
    rw [zero_mul, ← sum_clusters, sum_mulVec]
    exact sum_eq_zero fun z _ ↦ mobius_partialTerm_zero_mulVec hPv z.1 z.2
  · refine le_of_eq_of_le ?_ hsmall
    ring

end ManyBody.HighTemperature
