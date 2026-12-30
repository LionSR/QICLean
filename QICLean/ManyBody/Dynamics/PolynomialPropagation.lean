/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.RelativePropagation
public import QICLean.ManyBody.Dynamics.ObservableError.Shells
public import QICLean.ManyBody.Sites.GraphBall
import QICLean.Analysis.Real.FactorialCutoff
import Mathlib.Tactic.Positivity.Finset

/-!
# Polynomial growth of the influence of a local observable

To estimate the commutator with an extensive perturbation, remove the
interactions at each site of the observable in turn. Each removal changes
the evolution by a relative unitary localized around only **one** site.
This preserves linear dependence on the size of the observable, even for
an arbitrary union of scattered sites.

Only balls about these sites at multiples of a time-dependent radius
are needed. The graph need not be finite. Neither the perturbation nor
the observable has to be Hermitian.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*}

/-- At scale `r` the ball of radius `m r` about `x` has at most `W m^d`
sites for positive integers `m`. This also applies to infinite graphs. -/
def BallGrowthAt (G : SimpleGraph V) (x : V) (r d : ℕ) (W : ℝ) : Prop :=
  ∀ j : ℕ, ∃ L : Finset V, (∀ y, y ∈ L ↔ G.edist x y ≤ ↑((j + 1) * r)) ∧
    (L.card : ℝ) ≤ W * (j + 1 : ℝ) ^ d

namespace BallGrowthAt

variable {G : SimpleGraph V} {x : V} {r d : ℕ} {W : ℝ}

/-- On a finite lattice it suffices to count graph balls. -/
theorem of_card [Fintype V]
    (h : ∀ j : ℕ, ((graphBall G x ((j + 1) * r)).card : ℝ) ≤ W * (j + 1 : ℝ) ^ d) :
    BallGrowthAt G x r d W :=
  fun j ↦ ⟨_, fun _ ↦ mem_graphBall, h j⟩

/-- A standard volume-growth bound gives the coefficient at each scale. -/
theorem of_polynomial [Fintype V] {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h : ∀ ρ : ℕ, ((graphBall G x ρ).card : ℝ) ≤ C * (a * ρ + 1) ^ d) (r : ℕ) :
    BallGrowthAt G x r d (C * (a * r + 1) ^ d) := by
  apply of_card
  intro j
  refine (h _).trans ?_
  rw [mul_assoc, ← mul_pow]
  push_cast
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem nonneg (h : BallGrowthAt G x r d W) : 0 ≤ W := by
  obtain ⟨L, -, hL⟩ := h 0
  exact (Nat.cast_nonneg L.card).trans (by simpa using hL)

theorem mono (h : BallGrowthAt G x r d W) {W' : ℝ} (hw : W ≤ W') :
    BallGrowthAt G x r d W' := by
  intro j
  obtain ⟨L, hL, hcard⟩ := h j
  exact ⟨L, hL, hcard.trans (mul_le_mul_of_nonneg_right hw (by positivity))⟩

/-- Any smaller radius also satisfies the bound on a finite graph. -/
theorem card_graphBall_le [Fintype V] (h : BallGrowthAt G x r d W) {j ρ : ℕ}
    (hρ : ρ ≤ (j + 1) * r) : ((graphBall G x ρ).card : ℝ) ≤ W * (j + 1 : ℝ) ^ d := by
  obtain ⟨L, hL, hcard⟩ := h j
  exact (Nat.cast_le.mpr (Finset.card_le_card (show graphBall G x ρ ⊆ L from
    fun y hy ↦ (hL y).mpr ((mem_graphBall.mp hy).trans (Nat.cast_le.mpr hρ))))).trans hcard

/-- Count a neighbourhood from growth only at the measured sites. -/
theorem card_graphNeighborhood_le [Fintype V] [DecidableEq V] {S : Finset V}
    (h : ∀ x ∈ S, BallGrowthAt G x r d W) {j ρ : ℕ} (hρ : ρ ≤ (j + 1) * r) :
    ((graphNeighborhood G S ρ).card : ℝ) ≤ S.card * W * (j + 1 : ℝ) ^ d := by
  rw [graphNeighborhood]
  refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  exact (Finset.sum_le_sum fun x hx ↦ (h x hx).card_graphBall_le hρ).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc])

end BallGrowthAt

/-- At multiples of this many interaction ranges, the factorial tail
beats the polynomial ball count by a summable geometric factor. -/
noncomputable def propagationSteps (d : ℕ) (u : ℝ) : ℕ :=
  ⌈Real.exp 1 * u + d + 2⌉₊

theorem two_le_propagationSteps (d : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    2 ≤ propagationSteps d u := by
  have h : (2 : ℝ) ≤ Real.exp 1 * u + d + 2 :=
    le_add_of_nonneg_left (by positivity)
  exact_mod_cast h.trans (Nat.le_ceil _)

theorem propagationSteps_mono (d : ℕ) : Monotone (propagationSteps d) :=
  fun _ _ h ↦ Nat.ceil_mono (by gcongr)

theorem propagationSteps_le (d : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (propagationSteps d u : ℝ) ≤ Real.exp 1 * u + d + 3 := by
  refine (Nat.ceil_lt_add_one (show 0 ≤ Real.exp 1 * u + d + 2 by positivity)).le.trans_eq ?_
  ring

private theorem factorial_shell_le {u : ℝ} (hu : 0 ≤ u) (d : ℕ) {K : ℕ}
    (hK : propagationSteps d u ≤ K) (j : ℕ) :
    u ^ ((j + 1) * K) / ((j + 1) * K).factorial ≤
      Real.exp (-((d : ℝ) + 2) * (j + 1 : ℝ)) := by
  refine (Real.pow_div_factorial_le_exp_sub_log hu (Real.exp_pos 1) _).trans
    (Real.exp_le_exp.mpr ?_)
  rw [Real.log_exp]
  push_cast
  have hk : Real.exp 1 * u + d + 2 ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.mpr hK)
  have hj : 0 ≤ (j : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ (j : ℝ) + 1 by positivity),
    mul_nonneg hj (mul_nonneg (Real.exp_pos 1).le hu)]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Commutators with two intertwined observables differ in norm by
at most twice the observable norm times the commutator with the unitary. -/
theorem norm_commutator_le_of_intertwine {U B C : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) (hi : U * C = B * U) (M : Matrix n n ℂ) :
    ‖M * B - B * M‖ ≤ ‖M * C - C * M‖ + (‖B‖ + ‖C‖) * ‖M * U - U * M‖ := by
  have h : (M * B - B * M) * U = U * (M * C - C * M) +
      ((M * U - U * M) * C - B * (M * U - U * M)) := by
    simp only [mul_sub, sub_mul, mul_assoc, ← hi]
    rw [← mul_assoc B U M, ← hi, mul_assoc]
    abel
  rw [← CStarRing.norm_mul_mem_unitary (M * B - B * M) hU, h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (CStarRing.norm_mem_unitary_mul _ hU).le
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  ring

namespace CommBound

variable [DecidableEq V] {κ : Type*} [Fintype κ]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsLocalNet 𝓡] {T : κ → Finset V}
  {M : Matrix n n ℂ} {w : ℝ}
  (hM : CommBound 𝓡 M (fun Z ↦ w * Z.card)) (hw : 0 ≤ w)
  (G : SimpleGraph V) (Φ : LocalInteraction 𝓡 T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
  (R : ℕ) (hDiam : ∀ j, ∀ x ∈ T j, ∀ y ∈ T j, G.edist x y ≤ R)
  (v : ℕ) (hv : ∀ j, (T j).card ≤ v) {b : ℝ} (hb : 0 ≤ b)
  (hbudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b)
  (d : ℕ) {W : ℝ} (hW : 0 ≤ W) {t : ℝ} {K : ℕ} (hK : propagationSteps d (2 * v * b * |t|) ≤ K)

include hM hw hHerm hDiam hv hb hbudget hW hK

/-- Polynomial commutator bound on the unitary removing interactions
at one site. No bound on `‖M‖` enters. -/
theorem against_site_relativeUnitary {x : V} (hg : BallGrowthAt G x (K * R) d W) :
    let U := relativeUnitary Φ.hamiltonian (Φ.restrict (fun j ↦ x ∉ T j)).hamiltonian t
    ‖M * U - U * M‖ ≤ 5 / 2 * (w * W) := by
  choose L hL hc using hg
  have hm : Monotone L := by
    intro i j h y hy
    refine (hL j y).mpr (((hL i y).mp hy).trans ?_)
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))
  have hk : 2 ≤ K := (two_le_propagationSteps d (by positivity)).trans hK
  have ha (j : ℕ) := Φ.exists_relativeUnitary_site_approx G hHerm R hDiam v hv hb hbudget x
    (hk.trans (Nat.le_mul_of_pos_left K j.succ_pos)) (L j) (fun y hy ↦
      (hL j y).mpr (by rwa [← mul_assoc])) t
  choose P hp hu he using ha
  refine hM.against_shells hm d (mul_nonneg hw hW) (fun j ↦ ?_) P hp
    (CStarRing.norm_le_one_of_mem_unitary (hu 0)) fun j ↦
      (he j).trans (factorial_shell_le (by positivity) d hK j)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc j) hw

omit hW in
/-- **Growth of a commutator.** Only the terms that fail to commute
with `A` need to meet `S`. The initial commutator appears explicitly.
Sites with different volume bounds can be charged separately. -/
theorem against_evolution_of_commute {S : Finset V} {A : Matrix n n ℂ}
    (hA : ∀ j, Disjoint S (T j) → Commute A (Φ.term j))
    (vol : V → ℝ) (hg : ∀ x ∈ S, BallGrowthAt G x (K * R) d (vol x)) :
    ‖M * heisenbergEvolution Φ.hamiltonian t A - heisenbergEvolution Φ.hamiltonian t A * M‖ ≤
      ‖M * A - A * M‖ + 5 * ‖A‖ * w * ∑ x ∈ S, vol x := by
  induction S using Finset.induction_on generalizing Φ with
  | empty =>
    rw [heisenbergEvolution_of_commute (Φ.commute_hamiltonian fun j ↦ hA j (by simp))]
    simp
  | @insert x S hx ih =>
    let Ψ := Φ.restrict (fun j ↦ x ∉ T j)
    have hh (j : κ) : (Ψ.term j).IsHermitian :=
      LocalInteraction.isHermitian_restrict_term (hHerm j)
    have hc (j : κ) (hj : Disjoint S (T j)) : Commute A (Ψ.term j) := by
      by_cases hi : x ∈ T j
      · simp [Ψ, hi, Commute.zero_right]
      rw [show Ψ.term j = Φ.term j from LocalInteraction.restrict_term_of_pos hi]
      exact hA j (Finset.disjoint_insert_left.mpr ⟨hi, hj⟩)
    have hih := ih Ψ hh (fun y ↦ le_trans (Finset.sum_le_sum fun i _ ↦
      Φ.norm_restrict_term_le (fun j ↦ x ∉ T j) i) (hbudget y)) hc
      (fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))
    have hΦ := LocalInteraction.isHermitian_hamiltonian hHerm
    have hΨ := LocalInteraction.isHermitian_hamiltonian hh
    have hxg := hg x (Finset.mem_insert_self _ _)
    have hrel := hM.against_site_relativeUnitary hw G Φ hHerm R hDiam v hv hb hbudget d
      hxg.nonneg hK hxg
    refine (norm_commutator_le_of_intertwine (relativeUnitary_mem_unitary hΦ hΨ t)
      (relativeUnitary_mul_heisenbergEvolution _ _ _ A) M).trans ?_
    rw [norm_heisenbergEvolution hΦ, norm_heisenbergEvolution hΨ,
      Finset.sum_insert hx]
    refine (add_le_add hih (mul_le_mul_of_nonneg_left hrel (by positivity))).trans_eq ?_
    ring

omit hW in
/-- **Polynomial propagation of an extensive perturbation.** On a
lattice of dimension `d` the factor `W` can be chosen of order
`(1 + |t|)^d`. The estimate remains linear in the observable support
and uniform in the size of the full system. -/
theorem against_evolution_polynomial {S : Finset V} {A : Matrix n n ℂ}
    (hA : A ∈ 𝓡 S) (hg : ∀ x ∈ S, BallGrowthAt G x (K * R) d W) :
    ‖M * heisenbergEvolution Φ.hamiltonian t A - heisenbergEvolution Φ.hamiltonian t A * M‖ ≤
      2 * ‖A‖ * w * S.card * (1 + 5 / 2 * W) := by
  refine (hM.against_evolution_of_commute hw G Φ hHerm R hDiam v hv hb hbudget d hK
    (fun j hj ↦ IsLocalNet.commute_of_disjoint hj hA (Φ.mem j)) (fun _ ↦ W) hg).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (add_le_add (hM hA) le_rfl).trans_eq (by ring)

end CommBound
end ManyBody
