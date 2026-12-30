/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ObservableError.Step
import QICLean.Analysis.Calculus.PowerRemainder
import Mathlib.Tactic.Positivity.Finset

/-!
# Local observable errors for repeated sweeps

Follow the curve that turns one exact time step into one sweep. A local
commutator estimate on the generator defect can be tested against the
observable at the remaining exact time. The two growth factors then multiply
to the factor for the full time. The other sweeps are isometries.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody.LocalTerm

variable {V n : Type*} [DecidableEq V] [Fintype n] [DecidableEq n]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsLocalNet 𝓡]

variable {l : List (LocalTerm 𝓡)} {v : ℕ} {b : ℝ}
  (hHerm : ∀ p ∈ l, p.op.IsHermitian) (hv : ∀ p ∈ l, p.support.card ≤ v)
  (hb : 0 ≤ b) (hl : ∀ S, cost l S ≤ b * S.card)
  {S : Finset V} {A : Matrix n n ℂ} (hA : A ∈ 𝓡 S)

omit [DecidableEq V] [IsLocalNet 𝓡] in
private theorem sum_get {α : Type*} [AddCommMonoid α]
    (l : List (LocalTerm 𝓡)) (f : LocalTerm 𝓡 → α) :
    ∑ i, f (l.get i) = (l.map f).sum := by
  rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

include hHerm hv hl hA in
/-- The local commutator bound can be tested on a time-evolved operator
using only the support size and the site budget of the Hamiltonian. -/
theorem commBound_against_total {M : Matrix n n ℂ} {w : ℝ}
    (hM : CommBound 𝓡 M (fun Z ↦ w * Z.card)) (hw : 0 ≤ w) (t : ℝ) :
    ‖M * heisenbergEvolution (total l) t A - heisenbergEvolution (total l) t A * M‖ ≤
      2 * ‖A‖ * (w * S.card) * Real.exp (2 * (v * b) * |t|) := by
  let T (j : Fin l.length) := (l.get j).support
  let Φ : LocalInteraction 𝓡 T := ⟨fun j ↦ (l.get j).op, fun j ↦ (l.get j).mem⟩
  have hΦ : Φ.hamiltonian = total l := sum_get l op
  have hsum (x : V) : ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j),
      ‖Φ.term j‖ * (T j).card ≤ v * b := by
    have hx : ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b := by
      rw [Finset.sum_filter, show (∑ j, if x ∈ T j then ‖Φ.term j‖ else 0) =
          cost l {x} from ?_]
      · simpa using hl {x}
      rw [cost, ← sum_get l (incidence {x})]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [incidence, T, Φ, Finset.disjoint_singleton_right]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg v))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv _ (l.get_mem j)) (norm_nonneg _)
  rw [← hΦ]
  exact hM.against_evolution Φ (fun j ↦ hHerm _ (l.get_mem j)) hw hsum hA t

omit [DecidableEq V] [IsLocalNet 𝓡] in
include hHerm in
private theorem telescoping (δ : ℝ) (A : Matrix n n ℂ) (B : ℕ → Matrix n n ℂ)
    (hB : B 0 = A) (m : ℕ) (C : ℕ → ℝ) (hC : C 0 = 0)
    (h : ∀ k < m, ‖sweep l δ (B k) - B (k + 1)‖ ≤ C (k + 1) - C k) :
    ‖(unitaryStep l δ ^ m)ᴴ * A * unitaryStep l δ ^ m - B m‖ ≤ C m := by
  induction m with
  | zero => simp [hB, hC]
  | succ m ih =>
    let X := (unitaryStep l δ ^ m)ᴴ * A * unitaryStep l δ ^ m
    have hs : (unitaryStep l δ ^ (m + 1))ᴴ * A * unitaryStep l δ ^ (m + 1) =
        sweep l δ X := by
      rw [sweep_eq_conj hHerm]
      simp only [X, pow_succ, conjTranspose_mul, mul_assoc]
    rw [hs]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (sweep l δ (B m)) _).trans ?_
    rw [← sweep_sub, norm_sweep hHerm]
    exact (add_le_add (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) (h m m.lt_succ_self)).trans_eq
      (by ring)

omit [DecidableEq V] [IsLocalNet 𝓡] in
include hHerm in
private theorem isHermitian_total : (total l).IsHermitian := by
  induction l with
  | nil => exact isHermitian_zero
  | cons p l ih =>
    rw [total_cons]
    exact (hHerm p List.mem_cons_self).add (ih fun q hq ↦ hHerm q (List.mem_cons_of_mem _ hq))

include hHerm hA hl in
/-- Linear displacement bound, valid also for large time steps. -/
theorem norm_pow_step_sub_le_linear (δ : ℝ) (m : ℕ) :
    ‖(unitaryStep l δ ^ m)ᴴ * A * unitaryStep l δ ^ m -
        heisenbergEvolution (total l) (m * δ) A‖ ≤ 4 * ‖A‖ * S.card * b * (m * |δ|) := by
  have ha := telescoping hHerm δ A (fun _ ↦ A) rfl m
    (fun k ↦ k * (2 * ‖A‖ * |δ| * cost l S)) (by simp)
    (fun _ _ ↦ (norm_sweep_sub_self_le hHerm hA δ).trans_eq (by push_cast; ring))
  have ht := norm_heisenbergEvolution_sub_self_le (isHermitian_total hHerm) A (m * δ)
  rw [abs_mul, Nat.abs_cast] at ht
  have hc := ht.trans (mul_le_mul_of_nonneg_left (commBound_total l hA) (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ A _).trans ?_
  rw [norm_sub_rev A]
  have hcost := mul_le_mul_of_nonneg_left (hl S)
    (show 0 ≤ 4 * ‖A‖ * (m * |δ|) by positivity)
  linarith only [ha, hc, hcost]

omit [DecidableEq V] [IsLocalNet 𝓡] in
include hHerm in
/-- **Comparison principle for sweeps.** Integrate the commutator of
the generator defect against the observable at the remaining exact time.
The scalar bound `C` need only dominate the resulting increments, allowing
both a uniform estimate and geometric summation. -/
theorem norm_pow_step_sub_le_of_defect (A : Matrix n n ℂ) (δ : ℝ) (m q : ℕ)
    (C D : ℕ → ℝ) (hC : C 0 = 0)
    (hE : ∀ k < m, ∀ s r : ℝ, |s| ≤ |δ| → |s| + |r| = (k + 1 : ℕ) * |δ| →
      ‖(generator l s - total l) * heisenbergEvolution (total l) r A -
        heisenbergEvolution (total l) r A * (generator l s - total l)‖ ≤ D k * |s| ^ q)
    (hinc : ∀ k < m, D k * |δ| ^ (q + 1) / (q + 1 : ℝ) ≤ C (k + 1) - C k) :
    ‖(unitaryStep l δ ^ m)ᴴ * A * unitaryStep l δ ^ m -
        heisenbergEvolution (total l) (m * δ) A‖ ≤ C m := by
  refine telescoping hHerm δ A (fun k ↦ heisenbergEvolution (total l) (k * δ) A)
    (by simp [heisenbergEvolution_zero]) m C hC fun k hk ↦ ?_
  let T : ℝ := (k + 1 : ℕ) * δ
  have hT : T - δ = k * δ := by dsimp [T]; push_cast; ring
  have h := norm_sub_le_of_hasDerivAt_segment_pow (hasDerivAt_sweep_comparison l A T)
    q δ (C := D k) (fun u hu ↦ by
      rw [norm_sweep hHerm, norm_smul, Complex.norm_I, one_mul]
      refine hE k hk _ _ ?_ ?_
      · rw [abs_mul, abs_of_nonneg hu.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hu.2
      have hku : u ≤ ((k + 1 : ℕ) : ℝ) := hu.2.trans (by push_cast; simp)
      rw [show T - δ * u = (((k + 1 : ℕ) : ℝ) - u) * δ by dsimp [T]; ring,
        abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg (sub_nonneg.mpr hku)]
      ring)
  rw [hT, sub_zero, sweep_zero] at h
  exact h.trans (hinc k hk)

include hHerm hv hl hA in
/-- **Local error from a generator estimate.** Integrate a defect of
order `|s|^q` and sum the resulting geometric series. The scalar hypothesis
uses no division by the time step or the growth rate, so both may vanish. -/
theorem norm_pow_step_sub_le_of_commBound {δ d C : ℝ} {q : ℕ} (hd : 0 ≤ d)
    (hE : ∀ s, |s| ≤ |δ| → CommBound 𝓡 (generator l s - total l)
      (fun Z ↦ d * |s| ^ q * Real.exp (2 * (v * b) * |s|) * Z.card))
    (hC : 2 * d * |δ| ^ (q + 1) * Real.exp (2 * (v * b) * |δ|) ≤
      (q + 1 : ℝ) * C * (Real.exp (2 * (v * b) * |δ|) - 1)) (m : ℕ) :
    ‖(unitaryStep l δ ^ m)ᴴ * A * unitaryStep l δ ^ m -
        heisenbergEvolution (total l) (m * δ) A‖ ≤
      ‖A‖ * S.card * C * (Real.exp (2 * (v * b) * (m * |δ|)) - 1) := by
  let x := 2 * (v * b) * |δ|
  refine norm_pow_step_sub_le_of_defect hHerm A δ m q
    (fun k ↦ ‖A‖ * S.card * C * (Real.exp (2 * (v * b) * (k * |δ|)) - 1))
    (fun k ↦ 2 * ‖A‖ * S.card * d * Real.exp (2 * (v * b) * ((k + 1 : ℕ) * |δ|)))
    (by simp) ?_ fun k _ ↦ ?_
  · intro k _ s r hs htime
    refine (commBound_against_total hHerm hv hl hA (hE s hs) (by positivity) r).trans_eq ?_
    rw [← htime, mul_add, Real.exp_add]
    ring
  rw [div_le_iff₀ (by positivity : 0 < (q : ℝ) + 1)]
  have he : Real.exp (2 * (v * b) * (((k + 1 : ℕ) : ℝ) * |δ|)) =
      Real.exp (2 * (v * b) * (k * |δ|)) * Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [he]
  have hx := mul_le_mul_of_nonneg_left hC
    (show 0 ≤ ‖A‖ * S.card * Real.exp (2 * (v * b) * (k * |δ|)) by positivity)
  dsimp only [x]
  linarith only [hx]

end ManyBody.LocalTerm
