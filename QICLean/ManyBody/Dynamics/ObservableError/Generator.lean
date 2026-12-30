/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ObservableError.CommutatorGrowth
import QICLean.ManyBody.Dynamics.WeightedCommutator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The instantaneous generator of a sweep of local gates

Remove the total Hamiltonian and, for a symmetric sweep, the vanishing
linear term. The two remainders propagate by the same local unitary
recursion with different source terms. Their commutators are bounded by
the costs of the ordered pairs and triples. The argument never multiplies
a uniform error bound by the number of gates.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody.LocalTerm

variable {V n : Type*} [DecidableEq V] [Fintype n] [DecidableEq n]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsLocalNet 𝓡]

/-- A sum of local terms is controlled by its cost at each region. -/
theorem commBound_total (l : List (LocalTerm 𝓡)) : CommBound 𝓡 (total l) (cost l) := by
  induction l with
  | nil => exact CommBound.zero
  | cons p l ih =>
    have h : CommBound 𝓡 p.op (fun S ↦ incidence S p) := by
      intro S A hA
      by_cases hd : Disjoint p.support S
      · rw [(IsLocalNet.commute_of_disjoint hd p.mem hA).eq, sub_self, norm_zero]
        exact mul_nonneg (by positivity) (incidence_nonneg _ _)
      simpa only [incidence, ite_eq_right hd] using norm_commutator_le p.op A
    rw [total_cons, show cost (p :: l) = fun S ↦ incidence S p + cost l S from
      funext (cost_cons p l)]
    exact h.add ih

omit [IsLocalNet 𝓡] in
private theorem norm_total_le {S : Finset V} {l : List (LocalTerm 𝓡)}
    (h : ∀ q ∈ l, ¬Disjoint q.support S) : ‖total l‖ ≤ cost l S := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [total_cons, cost_cons, incidence, ite_eq_right (h _ List.mem_cons_self)]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (ih fun r hr ↦ h r (List.mem_cons_of_mem _ hr)))

private theorem commBound_transport {p : LocalTerm 𝓡} (hp : p.op.IsHermitian)
    (l : List (LocalTerm 𝓡)) (t : ℝ) :
    CommBound 𝓡 (heisenbergEvolution p.op t (total (l.map p.bracket)))
      (cost (l.map p.bracket)) := by
  intro S A hA
  by_cases hd : Disjoint p.support S
  · rw [norm_commutator_heisenbergEvolution_neg hp,
      heisenbergEvolution_of_commute (IsLocalNet.commute_of_disjoint hd p.mem hA).symm,
      norm_sub_rev]
    exact commBound_total _ hA
  refine (norm_commutator_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [norm_heisenbergEvolution hp]
  refine norm_total_le fun q hq ↦ ?_
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq
  exact fun h ↦ hd (Finset.disjoint_union_left.mp h).1

/-- A single gate acting on a sum. Commuting terms contribute exactly zero. -/
theorem commBound_displacement {p : LocalTerm 𝓡} (hp : p.op.IsHermitian)
    (l : List (LocalTerm 𝓡)) (t : ℝ) :
    CommBound 𝓡 (heisenbergEvolution p.op t (total l) - total l)
      (fun S ↦ |t| * cost (l.map p.bracket) S) := by
  have h := CommBound.sub_of_deriv (𝓡 := 𝓡) (W := cost (l.map p.bracket))
    (hasDerivAt_heisenbergEvolution_commutator p.op (total l)) 0 t (fun s ↦ by
      rw [heisenbergEvolution_smul_right, ← total_map_bracket]
      simpa only [pow_zero, mul_one, Complex.norm_I, one_mul] using
        (commBound_transport hp l s).smul Complex.I)
  simpa only [heisenbergEvolution_zero, Nat.cast_zero, zero_add, pow_one, div_one,
    mul_comm _ |t|] using h

/-- Subtract also the first derivative at zero. This estimate involves
only the double commutators with the gate. -/
theorem commBound_remainder {p : LocalTerm 𝓡} (hp : p.op.IsHermitian)
    (l : List (LocalTerm 𝓡)) (t : ℝ) :
    CommBound 𝓡 (heisenbergEvolution p.op t (total l) - total l -
      (t : ℂ) • Complex.I • total (l.map p.bracket))
      (fun S ↦ |t| ^ 2 / 2 * cost ((l.map p.bracket).map p.bracket) S) := by
  let P := total (l.map p.bracket)
  let f (s : ℝ) := heisenbergEvolution p.op s (total l) - (s : ℂ) • Complex.I • P
  have hd (s : ℝ) : HasDerivAt f
      (Complex.I • (heisenbergEvolution p.op s P - P)) s := by
    have hd' : HasDerivAt (fun u : ℝ ↦ (u : ℂ) • Complex.I • P) (Complex.I • P) s := by
      simpa only [← Complex.coe_smul, one_smul] using
        (hasDerivAt_id' s).smul_const (Complex.I • P)
    refine ((hasDerivAt_heisenbergEvolution_commutator p.op (total l) s).sub hd').congr_deriv ?_
    rw [heisenbergEvolution_smul_right, ← total_map_bracket, smul_sub]
  have h := CommBound.sub_of_deriv (𝓡 := 𝓡) (W := cost ((l.map p.bracket).map p.bracket))
    hd 1 t (fun s ↦ by
      simpa only [P, pow_one, Complex.norm_I, one_mul, mul_comm _ |s|] using
        (commBound_displacement hp (l.map p.bracket) s).smul Complex.I)
  rw [show f 0 = total l by simp [f, heisenbergEvolution_zero]] at h
  rw [sub_right_comm]
  exact h.mono fun S ↦ by push_cast; ring_nf; exact le_rfl

/-- Generator in the input frame of a product, with the first listed
conjugation acting first on an observable. -/
noncomputable def generator : List (LocalTerm 𝓡) → ℝ → Matrix n n ℂ
  | [], _ => 0
  | p :: l, t => p.op + heisenbergEvolution p.op (-t) (generator l t)

private noncomputable def linearRemainder (l : List (LocalTerm 𝓡)) (t : ℝ) :=
  generator l t - total l - ((-t : ℝ) : ℂ) • Complex.I • total (pairs l)

omit [IsLocalNet 𝓡] [DecidableEq V] in
private theorem generator_error_cons (p : LocalTerm 𝓡) (l : List (LocalTerm 𝓡)) (t : ℝ) :
    generator (p :: l) t - total (p :: l) =
      heisenbergEvolution p.op (-t) (generator l t - total l) +
        (heisenbergEvolution p.op (-t) (total l) - total l) := by
  rw [generator, total_cons, heisenbergEvolution_sub]
  abel

private theorem linearRemainder_cons (p : LocalTerm 𝓡) (l : List (LocalTerm 𝓡)) (t : ℝ) :
    linearRemainder (p :: l) t =
      heisenbergEvolution p.op (-t) (linearRemainder l t) +
        ((heisenbergEvolution p.op (-t) (total l) - total l -
            ((-t : ℝ) : ℂ) • Complex.I • total (l.map p.bracket)) +
          ((-t : ℝ) : ℂ) • Complex.I •
            (heisenbergEvolution p.op (-t) (total (pairs l)) - total (pairs l))) := by
  rw [linearRemainder, generator_error_cons, linearRemainder, pairs, total_append]
  simp only [heisenbergEvolution_sub, heisenbergEvolution_smul_right, smul_add, smul_sub]
  abel

/-! ### Accumulating the local errors -/

/-- The quantitative induction invariant charges only those gates already
processed. Their contribution is proportional to their cost at `S` and to
the *uniform* bound `w v` at an individual gate. -/
private theorem accumulate (E : List (LocalTerm 𝓡) → Matrix n n ℂ)
    (D : List (LocalTerm 𝓡) → Finset V → ℝ) (hE : E [] = 0) (hD : ∀ S, D [] S = 0)
    (t : ℝ) (hcons : ∀ p : LocalTerm 𝓡, p.op.IsHermitian → ∀ l : List (LocalTerm 𝓡),
      ∃ M, E (p :: l) = heisenbergEvolution p.op (-t) (E l) + M ∧
        CommBound 𝓡 M (fun S ↦ D (p :: l) S - D l S))
    (hmono : ∀ p l S, D l S ≤ D (p :: l) S)
    {l : List (LocalTerm 𝓡)} {v : ℕ} {b d w : ℝ}
    (hHerm : ∀ p ∈ l, p.op.IsHermitian)
    (hv : ∀ p ∈ l, p.support.card ≤ v)
    (hl : ∀ S, cost l S ≤ b * S.card) (hd : ∀ S, D l S ≤ d * S.card)
    (hw : 0 ≤ w) (hstep : d + 2 * |t| * b * (w * v) ≤ w) :
    CommBound 𝓡 (E l) (fun S ↦ w * S.card) := by
  have hbound (r : List (LocalTerm 𝓡))
      (hr : ∀ S, cost r S ≤ b * S.card) (hdr : ∀ S, D r S ≤ d * S.card) (S : Finset V) :
      D r S + 2 * |t| * cost r S * (w * v) ≤ w * S.card := by
    calc
      _ ≤ d * S.card + 2 * |t| * (b * S.card) * (w * v) := by
        gcongr
        · exact hdr S
        · exact hr S
      _ = (d + 2 * |t| * b * (w * v)) * S.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)
  refine CommBound.mono (W := fun S ↦ D l S + 2 * |t| * cost l S * (w * v)) ?_ (hbound l hl hd)
  induction l with
  | nil =>
    simp only [hE, hD, cost_nil, mul_zero, zero_mul, add_zero]
    exact CommBound.zero
  | cons p l ih =>
    have hp := hHerm p List.mem_cons_self
    have hl' (S : Finset V) : cost l S ≤ b * S.card := by
      specialize hl S
      rw [cost_cons] at hl
      exact (le_add_of_nonneg_left (incidence_nonneg S p)).trans hl
    have hd' (S : Finset V) := (hmono p l S).trans (hd S)
    have ht := ih (fun q hq ↦ hHerm q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ hv q (List.mem_cons_of_mem _ hq)) hl' hd'
    have hgate := (hbound l hl' hd' p.support).trans
      (mul_le_mul_of_nonneg_left (show (p.support.card : ℝ) ≤ v by
        exact_mod_cast hv p List.mem_cons_self) hw)
    obtain ⟨M, hM, hcost⟩ := hcons p hp l
    rw [hM]
    refine ((ht.evolve hp (-t)).add hcost).mono fun S ↦ ?_
    rw [abs_neg, cost_cons]
    have hx := mul_le_mul_of_nonneg_left hgate
      (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg t)) (incidence_nonneg S p))
    linarith only [hx]

variable {l : List (LocalTerm 𝓡)} {v : ℕ} {b w : ℝ}
  (hHerm : ∀ p ∈ l, p.op.IsHermitian) (hv : ∀ p ∈ l, p.support.card ≤ v)
  (hb : 0 ≤ b) (hl : ∀ S, cost l S ≤ b * S.card) (t : ℝ) (hw : 0 ≤ w)

include hHerm hv hb hl hw in
/-- First-order defect of the instantaneous generator. A single scalar
inequality controls a whole sweep in any order. -/
theorem commBound_generator
    (hstep : 2 * v * b ^ 2 * |t| + 2 * |t| * b * (w * v) ≤ w) :
    CommBound 𝓡 (generator l t - total l) (fun S ↦ w * S.card) := by
  refine accumulate (fun r ↦ generator r t - total r)
    (fun r S ↦ |t| * cost (pairs r) S) (by simp [generator]) (by simp [pairs])
    t ?_ ?_ hHerm hv hl ?_ hw hstep
  · intro p hp r
    refine ⟨_, generator_error_cons p r t, (commBound_displacement hp r (-t)).mono fun S ↦ ?_⟩
    rw [abs_neg, pairs, cost_append]
    exact le_of_eq (by ring)
  · intro p r S
    rw [pairs, cost_append]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (cost_nonneg _ _)) (abs_nonneg _)
  · intro S
    exact (mul_le_mul_of_nonneg_left (cost_pairs_le hv hb hl S) (abs_nonneg t)).trans_eq (by ring)

include hHerm hv hb hl hw in
/-- A symmetric sweep cancels the linear correction, leaving a quadratic
defect in the same local commutator norm. -/
theorem commBound_generator_symmetric (hsymm : l.reverse = l)
    (hstep : 12 * (v : ℝ) ^ 2 * b ^ 3 * |t| ^ 2 + 2 * |t| * b * (w * v) ≤ w) :
    CommBound 𝓡 (generator l t - total l) (fun S ↦ w * S.card) := by
  have hz : generator l t - total l = linearRemainder l t := by
    simp [linearRemainder, total_pairs_eq_zero_of_reverse hsymm]
  rw [hz]
  refine accumulate (fun r ↦ linearRemainder r t)
    (fun r S ↦ |t| ^ 2 * cost (triples r) S) (by simp [linearRemainder, generator, pairs])
    (by simp [triples]) t ?_ ?_ hHerm hv hl ?_ hw hstep
  · intro p hp r
    refine ⟨_, linearRemainder_cons p r t, ((commBound_remainder hp r (-t)).add
      (((commBound_displacement hp (pairs r) (-t)).smul Complex.I).smul
        ((-t : ℝ) : ℂ))).mono fun S ↦ ?_⟩
    simp only [abs_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul,
      triples, pairs, List.map_append, cost_append]
    linarith only [mul_nonneg (sq_nonneg |t|)
      (cost_nonneg ((r.map p.bracket).map p.bracket) S)]
  · intro p r S
    rw [triples, cost_append]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (cost_nonneg _ _)) (sq_nonneg _)
  · intro S
    exact (mul_le_mul_of_nonneg_left (cost_triples_le hv hb hl S) (sq_nonneg |t|)).trans_eq
      (by ring)

end ManyBody.LocalTerm
