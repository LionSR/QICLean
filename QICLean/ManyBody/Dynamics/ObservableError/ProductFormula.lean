/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.ObservableError.Cutoff
public import QICLean.Analysis.Exponential.HermitianProductFormula
import QICLean.Algebra.Combinatorics.GateIncidence

/-!
# Volume-independent Lie and Strang error for local observables

Let each interaction term involve at most `v` sites, and let the norms of
terms at each site sum to at most `b`. On an observable `A` on `S` the errors
of the full product formulas are at most

* `lieFactor ‖A‖ |S| b |t| (exp(2 v b |t|) - 1) / m` and
* `symmetricFactor ‖A‖ |S| v b² t² (exp(2 v b |t|) - 1) / m²`.

These operator-norm bounds hold for every permutation, both signs of time
and every positive step count. They use neither geometry nor a coloring.
The constants are below `49/15` and `81/8` respectively. Only the support
of the test observable enters, even if all gates of the system are applied.
-/

@[expose] public section

open Matrix ProductFormula
open scoped Matrix.Norms.L2Operator

namespace ManyBody.LocalInteraction

open LocalTerm

variable {V κ d : Type*} [Fintype d] [DecidableEq d]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix d d ℂ)} {T : κ → Finset V}
  (Φ : LocalInteraction 𝓡 T)

private def terms (l : List κ) : List (LocalTerm 𝓡) :=
  l.map fun i ↦ ⟨T i, Φ.term i, Φ.mem i⟩

private theorem forall_terms {P : LocalTerm 𝓡 → Prop}
    (h : ∀ i, P ⟨T i, Φ.term i, Φ.mem i⟩) (l : List κ) :
    ∀ p ∈ terms Φ l, P p := by
  intro p hp
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
  exact h j

variable [Fintype κ] {l : List κ} (hl : l.Perm Finset.univ.toList)

include hl in
private theorem total_terms : total (terms Φ l) = Φ.hamiltonian := by
  simpa only [total, terms, List.map_map, Function.comp_def, hamiltonian, gen] using
    gen_eq_sum Φ.term hl

variable [DecidableEq V] {b : ℝ}
  (hbudget : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ T i), ‖Φ.term i‖ ≤ b)

include hl hbudget in
private theorem cost_terms (S : Finset V) : cost (terms Φ l) S ≤ b * S.card := by
  have h := Finset.sum_filter_not_disjoint_le T (fun j ↦ norm_nonneg (Φ.term j)) hbudget S
  rw [Finset.sum_filter, ← gen_eq_sum _ hl] at h
  simp only [cost, terms, List.map_map, Function.comp_def, incidence]
  simpa only [gen, ite_not] using h

variable (hΦ : ∀ i, (Φ.term i).IsHermitian)
  (v : ℕ) (hv : ∀ i, (T i).card ≤ v)

include hΦ hv hbudget hl in
/-- Realize any Lie ordering as a sweep with the original incident
cost bound. The list is chosen once for all times and step counts. -/
theorem exists_lie_sweep :
    ∃ L : List (LocalTerm 𝓡), (∀ p ∈ L, p.op.IsHermitian) ∧
      (∀ p ∈ L, p.support.card ≤ v) ∧ (∀ Z, cost L Z ≤ b * Z.card) ∧
      total L = Φ.hamiltonian ∧
      ∀ (t : ℝ) (m : ℕ), lieEvolution Φ.term l t m = unitaryStep L (t / m) ^ m := by
  refine ⟨(terms Φ l).reverse, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.mem_reverse] using forall_terms Φ (P := fun p ↦ p.op.IsHermitian) hΦ l
  · simpa only [List.mem_reverse] using forall_terms Φ (P := fun p ↦ p.support.card ≤ v) hv l
  · intro Z
    rw [cost_reverse]
    exact cost_terms Φ hl hbudget Z
  · rw [total_reverse, total_terms Φ hl]
  · intro t m
    simp only [lieEvolution_eq, unitaryStep, terms, List.map_reverse, List.map_map,
      Function.comp_def, neg_div]

include hΦ hv hbudget hl in
/-- The symmetric product is a palindrome at half step size, with
twice the total generator and twice the incident cost. -/
theorem exists_strang_sweep :
    ∃ L : List (LocalTerm 𝓡), (∀ p ∈ L, p.op.IsHermitian) ∧
      (∀ p ∈ L, p.support.card ≤ v) ∧ (∀ Z, cost L Z ≤ 2 * b * Z.card) ∧
      L.reverse = L ∧ total L = ((2 : ℝ) : ℂ) • Φ.hamiltonian ∧
      ∀ (t : ℝ) (m : ℕ), strangEvolution Φ.term l t m = unitaryStep L (t / m / 2) ^ m := by
  let L := terms Φ l ++ (terms Φ l).reverse
  refine ⟨L, ?_, ?_, ?_, by simp [L], ?_, ?_⟩
  · simpa only [L, List.mem_append, List.mem_reverse, or_self] using
      forall_terms Φ (P := fun p ↦ p.op.IsHermitian) hΦ l
  · simpa only [L, List.mem_append, List.mem_reverse, or_self] using
      forall_terms Φ (P := fun p ↦ p.support.card ≤ v) hv l
  · intro Z
    rw [cost_append, cost_reverse, ← two_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost_terms Φ hl hbudget Z) zero_le_two
  · rw [total_append, total_reverse, total_terms Φ hl, Complex.ofReal_ofNat, two_smul]
  · intro t m
    simp only [strangEvolution_eq, unitaryStep, L, terms, List.map_append, List.prod_append,
      List.map_reverse, List.map_map, Function.comp_def, neg_div]

variable [IsLocalNet 𝓡] (hb : 0 ≤ b)
  {S : Finset V} {A : Matrix d d ℂ} (hA : A ∈ 𝓡 S)

include hΦ hv hb hbudget hl hA

/-- **First-order local observable error**, independent of the number
of terms and of their order. -/
theorem norm_lieEvolution_conj_sub_le_local (t : ℝ) {m : ℕ} (hm : 0 < m) :
    ‖(lieEvolution Φ.term l t m)ᴴ * A * lieEvolution Φ.term l t m -
        heisenbergEvolution Φ.hamiltonian t A‖ ≤
      lieFactor * ‖A‖ * S.card * b * |t| * (Real.exp (2 * v * b * |t|) - 1) / m := by
  obtain ⟨L, hH, hV, hB, ht, he⟩ := Φ.exists_lie_sweep hl hbudget hΦ v hv
  have h := norm_pow_step_sub_le hH hV hb hB hA (t / m) m
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [ht, mul_div_cancel₀ _ hm', abs_div, Nat.abs_cast, mul_div_cancel₀ _ hm', ← he] at h
  exact h.trans_eq (by rw [mul_assoc 2 (v : ℝ) b]; ring)

/-- **Second-order local observable error**, independent of the number
of terms and of their order. The bound is cubic in small time and quadratic
in the inverse step count, without a spatial truncation. -/
theorem norm_strangEvolution_conj_sub_le_local (t : ℝ) {m : ℕ} (hm : 0 < m) :
    ‖(strangEvolution Φ.term l t m)ᴴ * A * strangEvolution Φ.term l t m -
        heisenbergEvolution Φ.hamiltonian t A‖ ≤
      symmetricFactor * ‖A‖ * S.card * v * b ^ 2 * t ^ 2 *
        (Real.exp (2 * v * b * |t|) - 1) / m ^ 2 := by
  obtain ⟨L, hH, hV, hB, hsymm, ht, he⟩ := Φ.exists_strang_sweep hl hbudget hΦ v hv
  have h := norm_pow_step_sub_le_symmetric hH hV (by positivity : 0 ≤ 2 * b) hB hA
    hsymm (t / m / 2) m
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have htime : 2 * (m * (t / m / 2)) = t := by field_simp
  have hrate : 2 * (v * (2 * b)) * (m * |t / m / 2|) = 2 * v * b * |t| := by
    rw [abs_div, abs_div, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp
  rw [← he, ht, heisenbergEvolution_smul, htime, hrate] at h
  exact h.trans_eq (by ring)

end ManyBody.LocalInteraction
