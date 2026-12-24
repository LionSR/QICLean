/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Entropy.GibbsMarkov.Defs
public import QICLean.ManyBody.Sites.Lattice.Chain
import QICLean.ManyBody.Thermal.Chain.Contraction
import QICLean.Init.EmptyIndex
import QICLean.Entropy.Relative.LiebTraceExponential
import QICLean.Analysis.TraceInequality.TraceMulBound
import QICLean.ManyBody.Thermal.GeneralizedCovariance

/-!
# Decay of correlations of a chain at every temperature

The connected correlations of the Gibbs state of a finite chain with interactions of finite range
decay exponentially with the distance, at every temperature, with constants that do not depend on
the length of the chain.

## Main results

* `ManyBody.Interaction.exists_norm_gibbs_covariance_chain_le`: the decay of correlations.

## References

* H. Araki, *Gibbs states of a one dimensional quantum lattice*, Commun. Math. Phys. 14 (1969).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexOrder
open Finset Matrix ManyBody.GlobalMarkov

namespace ManyBody.Interaction

/-- The correlation function of a Gibbs state in terms of the unnormalized exponential. -/
private theorem gibbs_covariance_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (β : ℝ)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (A B : Matrix n n ℂ) :
    (gibbsState β H * (A * B)).trace - (gibbsState β H * A).trace * (gibbsState β H * B).trace =
      ((NormedSpace.exp (-(β • H)) * (A * B)).trace * (NormedSpace.exp (-(β • H))).trace -
        (NormedSpace.exp (-(β • H)) * A).trace * (NormedSpace.exp (-(β • H)) * B).trace) /
          ((NormedSpace.exp (-(β • H))).trace.re : ℂ) ^ 2 := by
  have hY : (-(β • H)).IsHermitian := (hH.smul (IsSelfAdjoint.all β)).neg
  have hZ : 0 < (NormedSpace.exp (-(β • H))).trace.re :=
    (Complex.lt_def.1 hY.posDef_exp.trace_pos).1
  have hZ' := trace_exp_eq_ofReal_re hY
  have hZ0 := Complex.ofReal_ne_zero.2 hZ.ne'
  simp only [gibbsState, neg_smul, smul_mul_assoc, trace_smul, Complex.real_smul,
    Complex.ofReal_inv]
  set Z := (NormedSpace.exp (-(β • H))).trace.re
  rw [hZ']
  field_simp

/-- **Exponential decay of correlations of a chain at every temperature.** For all `β`, `J`, `r` and
`q` there are `c, ξ > 0` such that the following holds for every length `L`. Let an interaction on a
chain of `L` sites, each of dimension at most `q`, have Hermitian terms of range `r` whose norms, at
every site, sum to at most `J`, and let `ρ` be its Gibbs state at inverse temperature `β`. If `A` is
supported on the sites before `a` and `B` on the sites from `b` on, then
`|Tr(ρ A B) - Tr(ρ A) Tr(ρ B)| ≤ c ‖A‖ ‖B‖ e^{-(b-a)/ξ}`.

Araki, *Gibbs states of a one dimensional quantum lattice* (1969), proves exponential clustering for
the Gibbs state of the infinite chain with finite-range translation-invariant interactions. The
statement here is for finite chains, uniformly in the length, without translation invariance.
-/
theorem exists_norm_gibbs_covariance_chain_le (β : ℝ) {J : ℝ} (hJ0 : 0 ≤ J) (r q : ℕ) :
    ∃ c ξ : ℝ, 0 < c ∧ 0 < ξ ∧
      ∀ {L : ℕ} {Y : Fin L → Type*} [∀ x, Fintype (Y x)] [∀ x, DecidableEq (Y x)]
        {κ : Type*} [Fintype κ] {T : κ → Finset (Fin L)} (Ψ : Interaction Y T),
        (∀ x, Fintype.card (Y x) ≤ q) → (∀ k, (Ψ.term k).IsHermitian) →
        (∀ k, ∀ x ∈ T k, ∀ y ∈ T k, y.val ≤ x.val + r) →
        (∀ x, ∑ k with x ∈ T k, ‖Ψ.term k‖ ≤ J) →
        ∀ a b : ℕ, ∀ A ∈ supportedOperators Y (interval L 0 a),
        ∀ B ∈ supportedOperators Y (interval L b L),
          ‖(gibbsState β Ψ.hamiltonian * (A * B)).trace -
              (gibbsState β Ψ.hamiltonian * A).trace * (gibbsState β Ψ.hamiltonian * B).trace‖ ≤
            c * ‖A‖ * ‖B‖ * Real.exp (-((b - a : ℕ) / ξ)) := by
  classical
  set r' := max r 1
  have hr' : 0 < r' := by omega
  obtain ⟨c, ξ, hc, hξ, hmain⟩ := exists_norm_covariance_le (J := |β| * (r' * J))
    (D := max q 1 ^ r') (by positivity) (by positivity)
  have hr'' : (0 : ℝ) < r' := Nat.cast_pos.2 hr'
  refine ⟨(c + 2) * Real.exp (2 / ξ), r' * ξ, by positivity, by positivity, ?_⟩
  intro L Y _ _ κ _ T Ψ hq hΨ hT hJ a b A hA B hB
  rcases isEmpty_or_nonempty (Config Y) with h0 | h0
  · simp only [trace, univ_eq_empty, sum_empty, mul_zero, sub_zero, norm_zero]
    positivity
  have hH := Ψ.isHermitian_hamiltonian hΨ
  let pos : Fin L → ℕ := fun x ↦ x.val / r'
  have hfib (j : ℕ) : #{x : Fin L | pos x = j} ≤ r' := by
    refine (card_le_card (t := interval L (j * r') (j * r' + r')) fun x hx ↦ ?_).trans
      ((card_interval_le _ _).trans (by omega))
    have h1 : x.val / r' = j := (mem_filter.1 hx).2
    rw [Nat.div_eq_iff hr'] at h1
    exact mem_interval.2 (by omega)
  have hlay : (β • Ψ).IsLayered pos (|β| * (r' * J)) (max q 1 ^ r') := by
    refine ⟨fun k ↦ isHermitian_smul_term _ (hΨ k), fun k x hx y hy ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have h1 := hT k y hy x hx
      calc x.val / r' ≤ (y.val + r') / r' := Nat.div_le_div_right (by omega)
        _ = _ := Nat.add_div_right _ hr'
    · simp only [norm_smul_term]
      rw [← mul_sum]
      gcongr
      calc _ ≤ ∑ x with pos x = j, ∑ k with x ∈ T k, ‖Ψ.term k‖ := by
            simp only [sum_filter (s := (univ : Finset κ))]
            rw [sum_comm]
            refine sum_le_sum fun k _ ↦ ?_
            have h0 (x : Fin L) : 0 ≤ if x ∈ T k then ‖Ψ.term k‖ else 0 := by
              split_ifs <;> positivity
            split_ifs with hk
            · obtain ⟨x, hx, hxj⟩ := hk
              have h1 := single_le_sum (s := {x : Fin L | pos x = j}) (fun x _ ↦ h0 x)
                (mem_filter.2 ⟨mem_univ x, hxj⟩)
              rwa [ite_eq_left hx] at h1
            · exact sum_nonneg fun x _ ↦ h0 x
        _ ≤ ∑ x with pos x = j, J := sum_le_sum fun x _ ↦ hJ x
        _ ≤ r' * J := by
            rw [sum_const, nsmul_eq_mul]
            gcongr
            exact hfib j
    · calc _ ≤ ∏ x with pos x = j, max q 1 :=
            prod_le_prod fun x _ ↦ (hq x).trans (le_max_left _ _)
        _ = max q 1 ^ #{x : Fin L | pos x = j} := prod_const _
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (hfib j)
  -- the positions of the two regions
  set a' := (a + (r' - 1)) / r'
  set b' := b / r'
  have ha' : a ≤ r' * a' := by
    have h1 := Nat.div_add_mod (a + (r' - 1)) r'
    have h2 := Nat.mod_lt (a + (r' - 1)) hr'
    change a ≤ r' * ((a + (r' - 1)) / r')
    omega
  have ha'' : r' * a' ≤ a + (r' - 1) := Nat.mul_div_le _ _
  have hb' : r' * b' ≤ b := Nat.mul_div_le _ _
  have hb'' : b < r' * b' + r' := by
    have h1 := Nat.lt_mul_div_succ b hr'
    rwa [mul_add, mul_one] at h1
  have hAn := norm_nonneg A
  have hBn := norm_nonneg B
  by_cases hab : a' ≤ b'
  · have hA' : A ∈ supportedOperators Y (betweenRegion pos 0 a') :=
      supportedOperators_mono (fun x hx ↦ by
        have h1 := (mem_interval.1 hx).2
        exact mem_betweenRegion.2 ⟨Nat.zero_le _,
          (Nat.div_lt_iff_lt_mul hr').2 (by rw [mul_comm]; omega)⟩) hA
    have hB' : B ∈ supportedOperators Y (fromRegion pos b') :=
      supportedOperators_mono (fun x hx ↦ mem_fromRegion.2
        (Nat.div_le_div_right (mem_interval.1 hx).1)) hB
    have h1 := hmain hlay a' b' hab A hA' B hB'
    rw [hamiltonian_smul] at h1
    have hZ : 0 < (NormedSpace.exp (-(β • Ψ.hamiltonian))).trace.re :=
      (Complex.lt_def.1 (hH.smul (IsSelfAdjoint.all β)).neg.posDef_exp.trace_pos).1
    rw [gibbs_covariance_eq β hH, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hZ.le, div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have h2 : ((b - a : ℕ) : ℝ) ≤ r' * ((b' - a' : ℕ) + 2) := by
      have h3 : b - a ≤ r' * (b' - a' + 2) := by
        rw [mul_add, Nat.mul_sub]
        omega
      exact_mod_cast h3
    have h4 : Real.exp (-((b' - a' : ℕ) / ξ)) ≤
        Real.exp (2 / ξ) * Real.exp (-((b - a : ℕ) / (r' * ξ))) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h5 : ((b - a : ℕ) : ℝ) / (r' * ξ) ≤ ((b' - a' : ℕ) + 2) / ξ := by
        rw [div_le_div_iff₀ (by positivity) hξ]
        calc _ ≤ r' * ((b' - a' : ℕ) + 2) * ξ := by gcongr
          _ = _ := by ring
      rw [add_div] at h5
      linarith
    calc _ ≤ (c + 2) * ‖A‖ * ‖B‖ *
          (Real.exp (2 / ξ) * Real.exp (-((b - a : ℕ) / (r' * ξ)))) *
            (NormedSpace.exp (-(β • Ψ.hamiltonian))).trace.re ^ 2 := by
          gcongr
          linarith
      _ = _ := by ring
  · have h2 : ((b - a : ℕ) : ℝ) ≤ r' * 2 := by
      have h4 : r' * (b' + 1) ≤ r' * a' := Nat.mul_le_mul_left _ (by omega)
      have h3 : b - a ≤ r' * 2 := by
        rw [mul_add, mul_one] at h4
        omega
      exact_mod_cast h3
    have h3 : 1 ≤ Real.exp (2 / ξ) * Real.exp (-((b - a : ℕ) / (r' * ξ))) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h5 : ((b - a : ℕ) : ℝ) / (r' * ξ) ≤ 2 / ξ := by
        rw [div_le_div_iff₀ (by positivity) hξ]
        calc _ ≤ r' * 2 * ξ := by gcongr
          _ = _ := by ring
      linarith
    have hρ := gibbsState_posSemidef β hH
    have hb (M : Matrix (Config Y) (Config Y) ℂ) :
        ‖(gibbsState β Ψ.hamiltonian * M).trace‖ ≤ ‖M‖ := by
      have h4 := hρ.norm_trace_mul_le M
      rwa [gibbsState_trace β hH, Complex.one_re, one_mul] at h4
    calc _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((hb _).trans (norm_mul_le _ _)) ?_)
          rw [norm_mul]
          exact mul_le_mul (hb A) (hb B) (norm_nonneg _) hAn
      _ = 2 * ‖A‖ * ‖B‖ * 1 := by ring
      _ ≤ (c + 2) * ‖A‖ * ‖B‖ *
          (Real.exp (2 / ξ) * Real.exp (-((b - a : ℕ) / (r' * ξ)))) := by
          gcongr
          linarith
      _ = _ := by ring

end ManyBody.Interaction
