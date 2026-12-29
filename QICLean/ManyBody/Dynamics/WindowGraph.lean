/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.CooperativeSignal
public import QICLean.ManyBody.Dynamics.Window
public import QICLean.ManyBody.Dynamics.CutPropagator
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Local window bounds on layered graphs

For every vertex, choose a core and a surrounding shell in its column.
The propagation rate depends on a core cover cost, the internal strength
incident to each site and two boundary sums. Count
crossing interactions separately, adding one new core per term and
suppressing the fast transverse charge at the rim. This avoids losses
from counting a whole neighboring column or all possible rim endpoints.

## Main results

* `ColumnBounds.budget` reduces an operator-valued condition to scalar sums.
* `ColumnBounds.comm_le` gives the resulting light cone.
* `full_width` handles narrower systems via cut capacities.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody.WeakLink.Window

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {X : V → Type*} [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]
  {W : Window V V} {G : LayeredGraph V E} {a : ℕ} {C D M R : ℝ}
  {i x y : V} {e : E} {s t T : ℝ}

local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- A window per vertex in its own column. Inside, the total strength
incident on any one site is at most D. Across the boundary, the sums
on longitudinal and transverse edges are bounded by M and R. -/
structure ColumnBounds (W : Window V V) (G : LayeredGraph V E) (a : ℕ)
    (C D M R : ℝ) : Prop where
  /-- One core centered at each site. -/
  center : ∀ i, i ∈ W.core i
  /-- Measure propagation from column a. -/
  position : ∀ i, W.level i = (G.col i : ℝ) - a
  /-- The enlarged support is in a single column. -/
  column : ∀ i, ∀ z ∈ W.shell i, G.col z = G.col i
  /-- An internal edge changes the radius by at most one step. -/
  radial : ∀ i e, G.col (G.src e) = G.col (G.dst e) →
    ∀ x ∈ G.pair e, ∀ y ∈ G.pair e, W.radius i x ≤ W.radius i y + 1
  /-- Cost to cover one enlarged support by cores. -/
  cover : ∀ i, W.Covered i (W.shell i) C
  /-- Room to transport a test before reaching the edge of the buffer. -/
  spare : 2 * C < Real.exp (W.penalty * (W.width / 2 : ℝ))
  /-- Internal strength per site. -/
  internal : ∀ i z, ∑ e ∈ insideTerms G.pair (W.shell i) with z ∈ G.pair e,
    G.weight e ≤ D
  /-- Edges to neighboring columns. -/
  along : ∀ i, ∑ e ∈ crossingTerms G.pair (W.shell i) with G.col (G.src e) ≠ G.col (G.dst e),
    G.weight e ≤ M
  /-- Edges leaving the support within the same column. -/
  rim : ∀ i, ∑ e ∈ crossingTerms G.pair (W.shell i) with G.col (G.src e) = G.col (G.dst e),
    G.weight e ≤ R

variable {H A B : Matrix (Config X) (Config X) ℂ}

private theorem cross_pair (he : e ∈ crossingTerms G.pair (W.shell i)) :
    ∃ x y, G.pair e = {x, y} ∧ x ∈ W.shell i ∧ y ∉ W.shell i ∧
      G.col x ≤ G.col y + 1 ∧
      (G.col (G.src e) = G.col (G.dst e) → G.col x = G.col y) := by
  have ho := G.order e
  have hr := G.range e
  rw [mem_crossingTerms] at he
  by_cases hx : G.src e ∈ W.shell i
  · refine ⟨_, _, rfl, hx, ?_, by omega, id⟩
    obtain ⟨z, hz, hn⟩ := he.2
    simp only [LayeredGraph.pair, Finset.mem_insert, Finset.mem_singleton] at hz
    grind
  refine ⟨G.dst e, G.src e, Finset.pair_comm _ _, ?_, hx, hr, Eq.symm⟩
  obtain ⟨z, hz, hn⟩ := he.1
  simp only [LayeredGraph.pair, Finset.mem_insert, Finset.mem_singleton] at hz
  grind

private theorem ColumnBounds.nonneg (h : W.ColumnBounds G a C D M R) (i : V) : 0 ≤ C := by
  obtain ⟨_, _, hc⟩ := h.cover i
  exact (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans hc

variable [Nonempty V]

private theorem ColumnBounds.edge (h : W.ColumnBounds G a C D M R)
    (he : e ∈ crossingTerms G.pair (W.shell i)) (hf : H ∈ supportedOperators X (G.pair e))
    (hn : ‖H‖ ≤ G.weight e) (ht : s ≤ (W.width / 2 : ℝ)) (hB : W.Test i s B) (A : Op) :
    let F := H * B - B * H
    let k := if G.col (G.src e) = G.col (G.dst e)
      then 8 * (C + 1) * Real.exp (-(W.width / 2 : ℝ)) else 4 * (C + 3)
    Real.exp (W.level i) * ‖A * F - F * A‖ ≤ k * G.weight e * W.gauge A := by
  obtain ⟨x, y, hp, hx, hy, hxy, hv⟩ := cross_pair he
  have h₁ : G.pair e ⊆ insert y (W.shell i) := by
    rw [hp]
    simp [Finset.insert_subset_iff, hx]
  have h₂ (z : V) (hz : z ∈ G.pair e) (h' : z ∈ W.shell i) : z = x := by
    rw [hp, Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.resolve_right (fun he ↦ hy (he ▸ h'))
  have hc := h.nonneg i
  have hm := (h.cover i).add_site (h.center y)
  have hb := hB.edge_le hf h₂ h₁ (Finset.subset_insert _ _) hm (by positivity) A
  refine hb.trans (mul_le_mul (mul_le_mul ?_ hn (norm_nonneg _) ?_) le_rfl
    (W.gauge_nonneg _) ?_)
  · split
    · rename_i hh
      have he : W.level i - W.level y = 0 := by
        rw [h.position, h.position, ← hv hh, h.column i x hx]; ring
      have hp' := h.radial i e hh y (by simp [hp]) x (by simp [hp])
      have hy' : W.width ≤ W.radius i x := by
        have hu : ¬W.radius i y < W.width + 1 := fun h' ↦
          hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        omega
      have hr : s - W.radius i x ≤ -(W.width / 2 : ℝ) := by
        have : (W.width : ℝ) ≤ W.radius i x := by exact_mod_cast hy'
        linarith
      rw [he, Real.exp_zero]
      exact (mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr)
          (by norm_num))) (by positivity : 0 ≤ 4 * (C + 1))).trans_eq (by ring)
    have he : W.level i - W.level y ≤ 1 := by
      rw [h.position, h.position, ← h.column i x hx, sub_sub_sub_cancel_right]
      exact sub_le_iff_le_add'.mpr (by exact_mod_cast hxy)
    have he' := (Real.exp_le_exp.mpr he).trans Real.exp_one_lt_three.le
    exact (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
      (by gcongr)
  · split <;> positivity
  have := G.nonneg e
  split <;> positivity

omit [Nonempty V] in
private theorem ColumnBounds.mass (h : W.ColumnBounds G a C D M R) (i : V) :
    let cost := fun e ↦ if G.col (G.src e) = G.col (G.dst e)
      then 8 * (C + 1) * Real.exp (-(W.width / 2 : ℝ)) else 4 * (C + 3)
    ∑ e ∈ crossingTerms G.pair (W.shell i), cost e * G.weight e ≤
      4 * (C + 3) * M + 8 * (C + 1) * Real.exp (-(W.width / 2 : ℝ)) * R := by
  have hc := h.nonneg i
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (h.along i)
    (by positivity : 0 ≤ 4 * (C + 3))) (mul_le_mul_of_nonneg_left (h.rim i)
      (by positivity : 0 ≤ 8 * (C + 1) * Real.exp (-(W.width / 2 : ℝ)))))
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : G.col (G.src e) = G.col (G.dst e) <;> simp [he]

omit [Nonempty V] in
private theorem ColumnBounds.localRate (h : W.ColumnBounds G a C D M R)
    (i : V) (Φ : Interaction X G.pair) (hΦ : ∀ e, ‖Φ.term e‖ ≤ G.weight e) :
    LocalRate (W.radius i) (8 * D) (Φ.partialHamiltonian (insideTerms G.pair (W.shell i))) := by
  refine LocalRate.of_sum _ G.pair Φ.term (fun e _ ↦ Φ.mem e) ?_ ?_
  · intro e he
    have hm := mem_insideTerms.mp he
    exact h.radial i e ((h.column i _ (hm (by simp [LayeredGraph.pair]))).trans
      (h.column i _ (hm (by simp [LayeredGraph.pair]))).symm)
  intro z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.internal i z) (by norm_num : (0:ℝ) ≤ 8))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ mul_le_mul ?_ (hΦ e) (norm_nonneg _) (by norm_num)
  have hc : (G.pair e).card ≤ 2 := Finset.card_le_two
  linarith [(show ((G.pair e).card : ℝ) ≤ 2 by exact_mod_cast hc)]

/-- Summing the contributions edge by edge requires only one extra
core for each interaction. The term leaving the buffer within a column
is charged at the suppressed rate, without an extra factor counting sites. -/
theorem ColumnBounds.budget (h : W.ColumnBounds G a C D M R) (hH : G.Allowed H) :
    W.Budget (8 * D) (4 * (C + 3) * M +
      8 * (C + 1) * Real.exp (-(W.width / 2 : ℝ)) * R) H := by
  refine ⟨hH.hermitian, fun i ↦ ?_⟩
  obtain ⟨F, rfl, hf⟩ := hH
  let Φ : Interaction X G.pair := ⟨F, fun e ↦ (hf e).2.1⟩
  have hΦ (e) : ‖Φ.term e‖ ≤ G.weight e := (hf e).2.2
  let K := Φ.partialHamiltonian (insideTerms G.pair (W.shell i))
  let O := Φ.partialHamiltonian (outsideTerms G.pair (W.shell i))
  let P := crossingTerms G.pair (W.shell i)
  refine ⟨K, LocalInteraction.isHermitian_partialHamiltonian (fun e _ ↦ (hf e).1),
    Φ.partialHamiltonian_mem (fun _ he ↦ mem_insideTerms.mp he),
    h.localRate i Φ hΦ, fun s hs B hB A ↦ ?_⟩
  have he : Φ.hamiltonian - K = O + Φ.partialHamiltonian P := by
    rw [sub_eq_iff_eq_add, add_comm _ K, ← add_assoc]
    exact (Φ.partialHamiltonian_inside_add_outside_add_crossing (W.shell i)).symm
  have ho : O ∈ supportedOperators X (W.shell i)ᶜ := Φ.partialHamiltonian_mem fun _ hm ↦
    Finset.subset_compl_iff_disjoint_right.mpr (mem_outsideTerms.mp hm).2
  have hp := (commute_of_mem_supportedOperators_of_disjoint ho hB.1 disjoint_compl_left).eq
  let Z := fun e ↦ Φ.term e * B - B * Φ.term e
  have hz : (Φ.hamiltonian - K) * B - B * (Φ.hamiltonian - K) = ∑ e ∈ P, Z e := by
    rw [he, add_mul, mul_add, hp, add_sub_add_left_eq_sub, LocalInteraction.partialHamiltonian,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  change ((∑ e, F e) - K) * B - B * ((∑ e, F e) - K) = ∑ e ∈ P, Z e at hz
  dsimp only
  rw [hz, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (h.mass i) (W.gauge_nonneg A)))
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun e he ↦ h.edge he (Φ.mem e) (hΦ e) hs.2 hB A

/-- Propagation in a layered graph from local incident strengths and
the two boundary sums of the chosen windows. No dimension factor occurs. -/
theorem ColumnBounds.comm_le (h : W.ColumnBounds G a C D M R) (hd : 0 < D)
    {U : ℝ → Op} (hu : PulseControl G.Allowed T U) (ht : t ∈ Icc (0 : ℝ) T)
    (ha : A ∈ supportedOperators X (left G.col (a + 1)))
    (hb : B ∈ supportedOperators X (W.core i)) :
    let rate := 24 * W.penalty * D + 4 * (C + 3) * M +
      8 * (C + 1) * Real.exp (-(W.width / 2 : ℝ)) * R
    ‖evolve U A t * B - B * evolve U A t‖ ≤ 2 * ‖A‖ * ‖B‖ *
      Real.exp (rate * t - ((G.col i : ℝ) - a)) := by
  have hw : W.Spare := fun j ↦ ⟨C, h.cover j, h.spare⟩
  have hA (j : V) (hj : 0 < W.level j) :
      A ∈ supportedOperators X (W.shell j)ᶜ := by
    refine supportedOperators_mono ?_ ha
    intro z hz
    apply Finset.mem_compl.mpr
    intro hz'
    have hlt : G.col z < a + 1 := (Finset.mem_filter.mp hz).2
    rw [h.position] at hj
    rw [h.column j _ hz'] at hlt
    exact (not_le_of_gt (sub_pos.mp hj)) (Nat.cast_le.mpr (Nat.le_of_lt_succ hlt))
  refine (control_comm_le hw (by positivity : 0 < 8 * D) ht hu
    (fun _ hH ↦ h.budget hH) hA hb).trans_eq ?_
  rw [h.position]
  congr 2
  ring

omit [Nonempty V] in
/-- A full-width fallback in narrow systems. Only the cuts between
the initial support and the receiver need the uniform bound J. -/
theorem full_width {J : ℝ} (hj : 0 < J)
    (hc : ∀ j ∈ Finset.Ioc a (G.col i), G.capacity j ≤ J)
    {U : ℝ → Op} (hu : PulseControl G.Allowed T U) (ht : t ∈ Icc (0 : ℝ) T)
    (ha : A ∈ supportedOperators X (left G.col (a + 1)))
    (hb : B ∈ supportedOperators X {i}) :
    ‖evolve U A t * B - B * evolve U A t‖ ≤ 2 * ‖A‖ * ‖B‖ *
      Real.exp (16 * Real.exp 1 * J * t - (G.col i - (a : ℝ))) := by
  have he := LayeredGraph.isEvolution hu (ht.1.trans ht.2)
  have hw (j : ℕ) (h : j ∈ Finset.Ioo a (G.col i + 1)) :
      0 ≤ J⁻¹ ∧ J⁻¹ ≤ J⁻¹ ∧ G.capacity j * J⁻¹ ≤ 1 := by
    obtain ⟨hl,hr⟩ := Finset.mem_Ioo.mp h
    exact ⟨by positivity, le_rfl, (mul_le_mul_of_nonneg_right
      (hc j (Finset.mem_Ioc.mpr ⟨hl, Nat.le_of_lt_succ hr⟩)) (inv_pos.mpr hj).le).trans_eq
      (mul_inv_cancel₀ hj.ne')⟩
  have hb' : B ∈ supportedOperators X (left G.col (G.col i + 1 - 1))ᶜ := by
    refine supportedOperators_mono (Finset.singleton_subset_iff.mpr ?_) hb
    simp [left]
  have h := (bounds_of_costs he G.capacity_nonneg zero_le_one
    (inv_pos.mpr hj) hw).comm_le he hu.start ht ha hb'
  rw [Finset.Ioo_add_one_right_eq_Ioc, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
    one_mul, mul_div_cancel_right₀ _ (inv_pos.mpr hj).ne'] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have h' : (G.col i : ℝ) - a ≤ ↑(G.col i - a) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : G.col i ≤ G.col i - a + a)
  rw [show t / (J⁻¹ / (16 * Real.exp 1)) = 16 * Real.exp 1 * J * t by field_simp]
  exact sub_le_sub_left h' _

end ManyBody.WeakLink.Window
