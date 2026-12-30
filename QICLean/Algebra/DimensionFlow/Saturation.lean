/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.DimensionFlow.Powers
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Exact saturation of all sufficiently large powers

For a fixed finite network and fixed input and output dimensions, the
multiplicative cut inequalities and equality of the total dimensions are
equivalent to exact routability on every sufficiently large power.

This is a statement about finite products, permutations, and their
rectangular product decompositions. The operational use requires the
receiver to undo a *joint* outcome-dependent permutation or unitary.

Compare Cui, Ji, Yu and Zeng, arXiv:1602.00401v1, Definitions 1 and 4,
whose regularisation takes an `n`th root. Here the whole dimension is
attained before taking roots. The scaling is `d e ^ n` on each fixed
edge, distinct from the common multiplier `n * d e` in Yu,
arXiv:2110.00905.
-/

@[expose] public section

open Finset Filter
namespace DimensionFlow

variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : E → V × V} {a b : V → ℕ+} {d w : E → ℕ+} {e : E} {p q : ℕ+}

private theorem exchange_large {r : ℕ+} (hp : p < q * r) (hq : q < p * r) :
    ∀ᶠ k : ℕ in atTop, Matrix.Exchange ((p : ℕ) ^ k) ((q : ℕ) ^ k) ((r : ℕ) ^ k) := by
  have step {p q : ℕ+} (hle : q ≤ p) (hlt : p < q * r) :
      ∀ᶠ k : ℕ in atTop, Matrix.Exchange ((p : ℕ) ^ k) ((q : ℕ) ^ k) ((r : ℕ) ^ k) := by
    rw [mul_comm] at hlt
    exact eventually_atTop.mpr ⟨_, fun _ hk ↦ Matrix.Exchange.pow_of_lt q.pos hle hlt hk⟩
  rcases le_total q p with h | h
  · exact step h hp
  exact (step h hq).mono fun _ hk ↦ hk.symm

private theorem restore_cost {l k : ℕ} (hw : w ≤ d ^ l) (e : E) :
    remove w e ^ k * Pi.mulSingle e (d e ^ ((l + 1) * k)) ≤ d ^ ((l + 1) * k) := by
  intro i
  by_cases hi : i = e
  · simp [remove, hi]
  simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne hi, mul_one, Pi.pow_apply]
  apply le_trans (pow_le_pow_left (show remove w e i ≤ d i ^ l from
    (remove_le w e i).trans (hw i)) k)
  rw [← pow_mul]
  exact pow_le_pow_right one_le (Nat.mul_le_mul_right _ (Nat.le_succ l))

/-- A route on the remaining edges supplies the two inputs of the deleted
edge. A single exchange restores the original auxiliary dimensions. -/
private theorem restore {l k : ℕ} (hw : w ≤ d ^ l)
    (hr : Route G (remove w e ^ k)
      ((a ^ (l + 2) * pair (G e) q p) ^ k) ((b ^ (l + 2) * pair (G e) p q) ^ k))
    (hu : Matrix.Exchange ((p : ℕ) ^ k) ((q : ℕ) ^ k) ((d e : ℕ) ^ ((l + 1) * k))) :
    Route G (d ^ ((l + 1) * k))
      (a ^ ((l + 2) * k) * pair (G e) (q ^ k) (p ^ k))
      (b ^ ((l + 2) * k) * pair (G e) (q ^ k) (p ^ k)) := by
  simp only [mul_pow, pair_pow, ← pow_mul] at hr
  have he := Route.exchange (G := G) (m := p ^ k) (n := q ^ k)
    (r := d e ^ ((l + 1) * k)) e hu
  exact (hr.seq (he.keep_left _)).mono (restore_cost hw e)

variable [Fintype V] [Fintype E]

omit [Fintype V] in
private theorem count_remove {l : ℕ} (hw : w ≤ d ^ l) (he : 1 < d e) :
    edgeCount (remove w e) < edgeCount d := by
  apply card_lt_card
  constructor
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have ht : 1 < d i ^ l := (mem_filter.mp hi).2.trans_le ((remove_le w e i).trans (hw i))
    by_contra! hle
    rw [le_antisymm hle one_le, one_pow] at ht
    exact lt_irrefl _ ht
  · intro hs
    have ht := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ e, he⟩))).2
    simp [remove] at ht

private theorem strict_step (h : Feasible G d a b) (hn : a ≠ b)
    (hs : ∀ S : Finset V, (∏ v ∈ S, a v) = (∏ v ∈ S, b v) * cut G d S →
      cut G d S = 1 ∧ ((∏ v ∈ S, a v) = 1 ∨ (∏ v ∈ Sᶜ, b v) = 1))
    (ih : ∀ {w : E → ℕ+} {c f : V → ℕ+}, edgeCount w < edgeCount d →
      Feasible G w c f → Routable G w c f) : Routable G d a b := by
  obtain ⟨x, i, hi, hP, ha, hb, hx, hy⟩ := h.linked_registers hn hs
  obtain ⟨l, w, u, hw, hu, hf⟩ := h.reserve hP
    (fun S hc ↦ (h.bound S).lt_of_ne fun he ↦ hc.ne' (hs S he).1)
  obtain ⟨p, q, hp, hq, hd, hr⟩ := hf.remove_edge i
  have hrec := ih (count_remove hw hi) hr
  have hsmall : w i < d i ^ (l + 1) := (hw i).trans_lt (pow_lt_pow_right hi (Nat.lt_succ_self l))
  have hperm := exchange_large (hp.trans_lt (mul_lt_mul_right hsmall _))
    (hq.trans_lt (mul_lt_mul_right hsmall _))
  obtain ⟨k, hk, hkr, hku⟩ := ((eventually_gt_atTop 0).and
    (Filter.Eventually.and hrec hperm)).exists
  rw [PNat.pow_coe, ← pow_mul] at hku
  have step := restore hw hkr hku
  simp only [Pi.pow_apply, prod_pow, hu, ← h.total, ← pow_add] at hd
  refine routable_of_buffer (m := (l + 2 + (l + 2) + u) * k)
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hk) step h.total ?_ ha hb ?_
  · rw [prod_pair, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), mul_comm, ← mul_pow,
      pow_mul]
    exact pow_dvd_pow_of_dvd hd _
  · intro v hv
    by_cases hv₁ : v = (G i).1
    · exact hv₁.symm ▸ hx
    by_cases hv₂ : v = (G i).2
    · exact hv₂.symm ▸ hy
    exact (hv (by simp [pair, hv₁, hv₂])).elim

private theorem routable_induction (i j : ℕ) (hi : edgeCount d ≤ i)
    (hj : ((∏ v, a v : ℕ+) : ℕ) ≤ j) (h : Feasible G d a b) : Routable G d a b := by
  induction i using Nat.strong_induction_on generalizing a b d j with
  | ind i outer =>
  induction j using Nat.strong_induction_on generalizing a b d with
  | ind j inner =>
  have fewer {w : E → ℕ+} {c f : V → ℕ+} (hw : edgeCount w < edgeCount d)
      (hf : Feasible G w c f) : Routable G w c f :=
    outer _ (hw.trans_le hi) _ le_rfl le_rfl hf
  by_cases he : a = b
  · subst b
    filter_upwards with k
    exact (Route.idle _).mono fun _ ↦ one_le
  by_cases hs : ∀ S : Finset V, (∏ v ∈ S, a v) = (∏ v ∈ S, b v) * cut G d S →
      cut G d S = 1 ∧ ((∏ v ∈ S, a v) = 1 ∨ (∏ v ∈ Sᶜ, b v) = 1)
  · exact strict_step h he hs fewer
  obtain ⟨S, hS⟩ := not_forall.mp hs
  obtain ⟨ht, hs⟩ := not_imp.mp hS
  have hl := h.restrict ht
  have hr := h.symm.restrict (h.compl_tight ht)
  rcases (one_le : 1 ≤ cut G d S).eq_or_lt with hc | hc
  · have ha : 1 < ∏ v ∈ S, a v := lt_of_le_of_ne one_le
      (fun h₁ ↦ hs ⟨hc.symm, Or.inl h₁.symm⟩)
    have hb : 1 < ∏ v ∈ Sᶜ, b v := lt_of_le_of_ne one_le
      (fun h₁ ↦ hs ⟨hc.symm, Or.inr h₁.symm⟩)
    have hbal := h.equal_of_trivial_cut S hc.symm
    have hleft : ∏ v, part S a v < ∏ v, a v := by
      rw [prod_part, inter_univ, hbal, h.total, ← S.prod_mul_prod_compl]
      exact lt_mul_of_one_lt_right' _ hb
    have hright : ∏ v, part Sᶜ b v < ∏ v, a v := by
      rw [prod_part, inter_univ, h.total, ← S.prod_mul_prod_compl, ← hbal]
      exact lt_mul_of_one_lt_left' _ ha
    have hsmall {T : Finset V} {c f : V → ℕ+}
        (hlt : ∏ v, c v < ∏ v, a v) (hf : Feasible G (inside G d T) c f) :
        Routable G (inside G d T) c f :=
      inner _ (Nat.lt_of_lt_of_le hlt hj)
        ((edgeCount_mono (inside_le G d T)).trans hi) le_rfl hf
    exact Routable.of_cut (hsmall hleft hl) (hsmall hright hr)
  · exact Routable.of_cut (fewer (edgeCount_inside_lt hc) hl)
      (fewer (edgeCount_inside_lt (by rwa [cut_compl])) hr)

/-- **Exact eventual routing.** Finitely many cut inequalities on one
copy suffice for exact changes of dimension at every large block length.
The comparison uses no common prime factor assumption on the capacities. -/
theorem Feasible.routable (h : Feasible G d a b) : Routable G d a b :=
  routable_induction _ _ le_rfl le_rfl h

/-- Necessary and sufficient conditions for routing on every sufficiently
large power. Necessity already follows from one nonzero block length. -/
theorem routable_iff : Routable G d a b ↔ Feasible G d a b := by
  refine ⟨fun h ↦ ?_, Feasible.routable⟩
  obtain ⟨k, hk, hr⟩ := ((eventually_gt_atTop 0).and h).exists
  exact hr.feasible_of_pow hk


variable {s t : V}

/-- The minimum product of edge dimensions separating two vertices. -/
def minCut (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) : ℕ+ :=
  ((univ.filter fun S : Finset V ↦ s ∈ S ∧ t ∉ S).image (cut G d)).min'
    ⟨cut G d {s}, mem_image.mpr ⟨{s}, by simp [hst.symm], rfl⟩⟩

omit [DecidableEq E] in
theorem minCut_spec (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    IsLeast {m | ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ cut G d S = m} (minCut G d hst) := by
  have h : minCut G d hst ∈ (univ.filter fun S : Finset V ↦ s ∈ S ∧ t ∉ S).image (cut G d) :=
    min'_mem _ _
  constructor
  · obtain ⟨S, hS, he⟩ := mem_image.mp h
    exact ⟨S, (mem_filter.mp hS).2.1, (mem_filter.mp hS).2.2, he⟩
  rintro _ ⟨S, hs, ht, rfl⟩
  exact min'_le _ _ (mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hs, ht⟩, rfl⟩)

omit [DecidableEq E] in
/-- Taking parallel identical copies preserves a minimizing cut. -/
theorem minCut_pow (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) (j : ℕ) :
    minCut G (d ^ j) hst = minCut G d hst ^ j := by
  have h := minCut_spec G d hst
  have k := minCut_spec G (d ^ j) hst
  apply le_antisymm
  · obtain ⟨S, hs, ht, he⟩ := h.1
    exact k.2 ⟨S, hs, ht, by rw [cut_pow, he]⟩
  obtain ⟨S, hs, ht, he⟩ := k.1
  rw [← he, cut_pow]
  exact pow_le_pow_left (h.2 ⟨S, hs, ht, rfl⟩) j

omit [DecidableEq E] in
theorem feasible_single_iff (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) (m : ℕ+) :
    Feasible G d (Pi.mulSingle s m) (Pi.mulSingle t m) ↔ m ≤ minCut G d hst := by
  have h := minCut_spec G d hst
  constructor
  · intro hf
    obtain ⟨S, hs, ht, he⟩ := h.1
    simpa [hs, ht, he] using hf.bound S
  intro hm
  refine ⟨by simp, fun S ↦ ?_⟩
  by_cases hs : s ∈ S
  · by_cases ht : t ∈ S
    · simp [hs, ht]
    simpa [hs, ht] using hm.trans (h.2 ⟨S, hs, ht, rfl⟩)
  simp [hs]

/-- **Exact eventual minimum cut.** At every sufficiently large block
length `j`, the greatest dimension transferable by a route between
two specified vertices is exactly the `j`th power of the minimum cut. -/
theorem eventually_isGreatest (G : E → V × V) (d : E → ℕ+) (hst : s ≠ t) :
    ∀ᶠ j : ℕ in atTop, IsGreatest
      {m : ℕ+ | Route G (d ^ j) (Pi.mulSingle s m) (Pi.mulSingle t m)}
      (minCut G d hst ^ j) := by
  have hr := ((feasible_single_iff G d hst _).mpr le_rfl).routable
  obtain ⟨S, hs, ht, he⟩ := (minCut_spec G d hst).1
  filter_upwards [hr] with j hj
  refine ⟨?_, ?_⟩
  · rw [← Pi.mulSingle_pow, ← Pi.mulSingle_pow] at hj
    exact hj
  intro m (hm : Route G (d ^ j) (Pi.mulSingle s m) (Pi.mulSingle t m))
  simpa [hs, ht, he] using hm.cut_le S

end DimensionFlow
