/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
import QICLean.ManyBody.Dynamics.DecayPropagation
import QICLean.ManyBody.Dynamics.TruncatedEvolution

/-!
# Removing the long-range terms of an interaction

The Heisenberg evolution of an interaction is compared with that of the interaction without some of
its terms. By Duhamel's formula the difference is a sum of commutators of the removed terms with the
evolution of the remaining interaction. A removed term that meets a region `D` around the support of
the observable is bounded by its norm; the others are bounded by the propagation bound of the
remaining interaction. If the removed terms at one site have a total norm at most `ε`, the
difference is at most `ε |t|` times a factor that does not depend on the size of the system.

## Main results

* `ManyBody.norm_heisenbergEvolution_sub_restrict_le_of_weight`: any commutator bound by weights of
  the sites.
* `ManyBody.norm_heisenbergEvolution_sub_restrict_le`: the propagation bound of a decay function.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V}

/-- **Removing terms from an interaction, with weights of the sites.** Suppose that along the
evolution of the other terms the commutator of `A` with every removed term `h_k` is at most
`2 ‖A‖ ‖h_k‖ ∑_{y ∈ T k} w y`, and that the removed terms have a total norm at most `ε` at every
site. Then the two evolutions of `A` differ by at most `2 ‖A‖ ε |t| ∑_y w y`. -/
theorem norm_heisenbergEvolution_sub_restrict_le_of_weight (Φ : Interaction X T) (p : κ → Prop)
    [DecidablePred p] {ε : ℝ} (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (hε : ∀ y, ∑ k with y ∈ T k ∧ ¬ p k, ‖Φ.term k‖ ≤ ε) {w : V → ℝ} (hw0 : ∀ y, 0 ≤ w y)
    (A : Matrix (Config X) (Config X) ℂ) (t : ℝ)
    (hw : ∀ s ∈ Set.uIcc 0 t, ∀ k, ¬ p k →
      ‖heisenbergEvolution (Φ.restrict p).hamiltonian s A * Φ.term k -
        Φ.term k * heisenbergEvolution (Φ.restrict p).hamiltonian s A‖ ≤
      2 * ‖A‖ * ‖Φ.term k‖ * ∑ y ∈ T k, w y) :
    ‖heisenbergEvolution Φ.hamiltonian t A -
        heisenbergEvolution (Φ.restrict p).hamiltonian t A‖ ≤
      2 * ‖A‖ * ε * (∑ y, w y) * |t| := by
  have hdiff : (Φ.restrict p).hamiltonian - Φ.hamiltonian =
      ∑ k with ¬ p k, -Φ.term k := by
    rw [Interaction.hamiltonian_restrict, LocalInteraction.hamiltonian,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ p, Finset.sum_neg_distrib]
    exact sub_add_cancel_left _ _
  rw [norm_sub_rev]
  refine (norm_heisenbergEvolution_sub_le_of_sum_commutator_bound _ _
    (Interaction.isHermitian_hamiltonian hHerm) hdiff A t
    (fun k ↦ 2 * ‖A‖ * (‖Φ.term k‖ * ∑ y ∈ T k, w y)) fun k hk s hs ↦ ?_).trans ?_
  · rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_sub', norm_neg, ← mul_assoc (2 * ‖A‖)]
    exact hw s hs k (Finset.mem_filter.mp hk).2
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
  rw [← Finset.mul_sum, mul_assoc (2 * ‖A‖)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ = ∑ y, (∑ k with y ∈ T k ∧ ¬ p k, ‖Φ.term k‖) * w y := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm' fun k y ↦ by simp [and_comm]
    _ ≤ ∑ y, ε * w y := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_right (hε y) (hw0 y)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- **Removing terms from an interaction.** Let the terms without the property `p` have a total norm
at most `ε` at every site, and let the interaction of the other terms have an `F`-decay bound `b`.
For `A` supported on `S ⊆ D`, the two evolutions of `A` differ by at most
`2 ‖A‖ ε |t| (|D| + C⁻¹ (e^{2bC|t|} - 1) ∑_{x ∈ S} ∑_{y ∉ D} F(d(x, y)))`. -/
theorem norm_heisenbergEvolution_sub_restrict_le (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ : Interaction X T) (p : κ → Prop)
    [DecidablePred p] {b ε : ℝ} (hb0 : 0 ≤ b) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (hb : HasDecayBound G T (fun k ↦ ‖(Φ.restrict p).term k‖) F b)
    (hε : ∀ y, ∑ k with y ∈ T k ∧ ¬ p k, ‖Φ.term k‖ ≤ ε) {S D : Finset V} (hSD : S ⊆ D)
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X S) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A -
        heisenbergEvolution (Φ.restrict p).hamiltonian t A‖ ≤
      2 * ‖A‖ * ε * (D.card + (Real.exp (2 * b * C * |t|) - 1) / C *
        ∑ x ∈ S, ∑ y ∈ Dᶜ, F (G.edist x y)) * |t| := by
  set E := (Real.exp (2 * b * C * |t|) - 1) / C with hE
  have hE0 : 0 ≤ E :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hC.le
  have hrH (k : κ) : ((Φ.restrict p).term k).IsHermitian :=
    Interaction.forall_restrict_term isHermitian_zero (hHerm k)
  -- the weight of a site in a removed term
  set w : V → ℝ := fun y ↦ if y ∈ D then 1 else E * ∑ x ∈ S, F (G.edist x y) with hw
  have hw0 (y : V) : 0 ≤ w y := by
    simp only [hw]
    split_ifs
    exacts [zero_le_one, mul_nonneg hE0 (Finset.sum_nonneg fun _ _ ↦ hF.nonneg _)]
  have hterm (k : κ) (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
      ‖heisenbergEvolution (Φ.restrict p).hamiltonian s A * Φ.term k -
        Φ.term k * heisenbergEvolution (Φ.restrict p).hamiltonian s A‖ ≤
      2 * ‖A‖ * ‖Φ.term k‖ * ∑ y ∈ T k, w y := by
    have hst : |s| ≤ |t| := by simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc hs
    have hτ := norm_heisenbergEvolution (Interaction.isHermitian_hamiltonian hrH) s A
    by_cases hD : Disjoint D (T k)
    · refine (norm_commutator_heisenbergEvolution_le G hF hC (Φ.restrict p) hrH hb
        (hD.mono_left hSD) hA (Φ.mem k) s).trans ?_
      have h1 : ∑ y ∈ T k, w y = E * ∑ x ∈ S, ∑ y ∈ T k, F (G.edist x y) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.disjoint_right.mp hD hy)
      have h2 : 0 ≤ ∑ x ∈ S, ∑ y ∈ T k, F (G.edist x y) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hF.nonneg _
      rw [h1, hE]
      calc _ ≤ 2 * ‖A‖ * ‖Φ.term k‖ * ((Real.exp (2 * b * C * |t|) - 1) / C) *
            ∑ x ∈ S, ∑ y ∈ T k, F (G.edist x y) := by gcongr
        _ = _ := by ring
    · obtain ⟨y, hyD, hyT⟩ := Finset.not_disjoint_iff.mp hD
      have h1 : 1 ≤ ∑ y ∈ T k, w y :=
        (ite_eq_left hyD).ge.trans (Finset.single_le_sum (fun y _ ↦ hw0 y) hyT)
      calc _ ≤ ‖A‖ * ‖Φ.term k‖ + ‖Φ.term k‖ * ‖A‖ := by
            refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans_eq ?_)
              ((norm_mul_le _ _).trans_eq ?_)) <;> rw [hτ]
        _ = 2 * ‖A‖ * ‖Φ.term k‖ * 1 := by ring
        _ ≤ _ := by gcongr
  have hwsum : ∑ y, w y = D.card + E * ∑ x ∈ S, ∑ y ∈ Dᶜ, F (G.edist x y) := by
    rw [← Finset.sum_add_sum_compl D, Finset.sum_congr rfl fun y hy ↦ ite_eq_left hy,
      Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.mem_compl.mp hy), Finset.sum_const,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_comm]
  rw [← hwsum]
  exact norm_heisenbergEvolution_sub_restrict_le_of_weight Φ p hHerm hε hw0 A t
    fun s hs k _ ↦ hterm k s hs

end ManyBody
