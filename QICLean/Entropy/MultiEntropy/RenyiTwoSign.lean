/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.RenyiTwoPerp

/-!
# The phase vanishes on the orthogonal configurations

Every configuration orthogonal to the kernel of the difference is `k + Σ_A D_A(d_A)` with
`δk = 0` and `d_A`, `Γ d_A` vanishing on the sites covered by `A`. The phase `Q` vanishes on each
summand, and the polar vanishes on every pair. The key count is that the number of copies `r` with
`A ∪ {a} ⊆ supp r` is odd only when `A ∪ {a}` is everything. A sum over the sites with this weight
is therefore either `0` or the whole product `d · Γ d'`. The latter appears twice, or is
`d · Γ d = 0`. Consequently the Gauss sum of `Q` is the number of orthogonal configurations.

## Main results

* `MultiEntropy.RenyiTwo.twoPhase_eq_zero_of_mem_perp` — `Q` vanishes on the orthogonal
  configurations.
* `MultiEntropy.RenyiTwo.sum_sgn_twoPhase` — `Σ_x (-1)^{Q(x)} = |{δk = 0}| ∏_A |Lsp A|`.
-/

@[expose] public section

open Finset Matrix ReplicaMobius
open scoped BigOperators

namespace MultiEntropy

namespace RenyiTwo

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (p : V → Fin (m + 1))

theorem zmod_two_mul_self (c : ZMod 2) : c * c = c := by revert c; decide

theorem cell_singleton (a : Fin m) (r : Fin m → ZMod 2) : cell {a} r = r a := by
  rcases ZMod.eq_zero_or_one (r a) with h | h <;> simp [cell, supp, h]

/-- The weight `w_A(u) = Σ_r [A ⊆ supp r] [party of u ∈ supp r]`. -/
def weight (A : Finset (Fin m)) (u : V) : ZMod 2 :=
  ∑ r, cell A r * (r ⬝ᵥ partyShift 2 (p u))

omit [Fintype V] [LinearOrder V] in
theorem union_singleton_eq_univ_iff {A : Finset (Fin m)} {a : Fin m} (ha : a ∉ A) :
    A ∪ {a} = univ ↔ (univ \ A).card ≤ 1 := by
  constructor
  · intro h
    refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_singleton a).le
    have : i ∈ A ∪ {a} := h ▸ Finset.mem_univ i
    rw [Finset.mem_sdiff] at hi
    simpa [hi.2] using this
  · intro h
    refine Finset.eq_univ_of_forall fun i ↦ ?_
    by_cases hi : i ∈ A
    · exact Finset.mem_union_left _ hi
    · have := Finset.card_le_one.mp h i (by simp [hi]) a (by simp [ha])
      simp [this]

omit [LinearOrder V] in
/-- **The weighted sum over the sites.** For `t` vanishing on the sites covered by `A`,
`Σ_u t(u) w_A(u)` is `Σ_u t(u)` or `0`, according to whether `A` misses at most one direction. -/
theorem sum_mul_weight {A : Finset (Fin m)} {t : V → ZMod 2} (ht : ∀ u, Covered p A u → t u = 0) :
    ∑ u, t u * weight p A u = (if (univ \ A).card ≤ 1 then 1 else 0) * ∑ u, t u := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hc : Covered p A u
  · simp [ht u hc]
  rcases partyShift_cases p u with ⟨hl, -⟩ | ⟨a, ha, he⟩
  · exact absurd (covered_of_last p hl) hc
  · have haA : a ∉ A := fun h ↦ hc ((covered_iff_of_castSucc p ha).mpr h)
    have hw : weight p A u = if A ∪ {a} = univ then 1 else 0 := by
      simp only [weight, he, dotProduct_single, mul_one, ← cell_singleton a, cell_mul_cell]
      exact sum_cell _
    rw [hw, mul_comm]
    simp only [union_singleton_eq_univ_iff haA]

omit [LinearOrder V] in
theorem adjApply_mul (c : ZMod 2) (d : V → ZMod 2) (u : V) :
    adjApply G (fun v ↦ c * d v) u = c * adjApply G d u := by
  simp only [adjApply, Finset.mul_sum, mul_ite, mul_zero]

omit [LinearOrder V] in
/-- The sum over the copies of `D_A(d)_r · Γ (c_B(r) d')`. -/
theorem sum_adjDot_piece (A B : Finset (Fin m)) (d d' : V → ZMod 2) :
    ∑ r, adjDot G (piece p A d r) (fun u ↦ cell B r * d' u) =
      ∑ u, d u * adjApply G d' u * weight p (A ∪ B) u := by
  simp only [adjDot_eq, adjApply_mul, piece, weight, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← cell_mul_cell]
  ring

theorem graphPhase_mul (c : ZMod 2) (d : V → ZMod 2) :
    graphPhase G (fun v ↦ c * d v) = c * graphPhase G d := by
  simp only [graphPhase, Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs
  · rw [show c * d u * (c * d v) = (c * c) * (d u * d v) by ring, zmod_two_mul_self]
  · rfl

omit [Fintype V] [LinearOrder V] in
theorem covered_univ (u : V) : Covered p (univ : Finset (Fin m)) u :=
  fun i _ ↦ Finset.mem_univ i

/-- **`Q` vanishes on a piece.** -/
theorem twoPhase_piece {A : Finset (Fin m)} (d : Lsp G p A) :
    twoPhase G p (piece p A d.val) = 0 := by
  have hd : ∀ u, Covered p A u → d.val u = 0 := fun u hu ↦ (d.property u hu).1
  rw [twoPhase_eq, Finset.sum_add_distrib]
  have hdiff (r : Fin m → ZMod 2) : diff p (piece p A d.val) r = fun u ↦ cell A r * d.val u :=
    funext fun u ↦ diff_piece p hd r u
  simp only [hdiff, graphPhase_mul, ← Finset.sum_mul, sum_cell, sum_adjDot_piece,
    Finset.union_self]
  have h1 : (if A = univ then (1 : ZMod 2) else 0) * graphPhase G d.val = 0 := by
    split_ifs with hA
    · subst hA
      rw [show d.val = 0 from funext fun u ↦ hd u (covered_univ p u), graphPhase_zero, mul_zero]
    · rw [zero_mul]
  rw [h1, zero_add, sum_mul_weight p (t := fun u ↦ d.val u * adjApply G d.val u)
    (fun u hu ↦ by simp [hd u hu])]
  rw [← adjDot_eq, adjDot_self, mul_zero]

/-- **The polar vanishes on two pieces.** -/
theorem polar_piece {A B : Finset (Fin m)} (d : Lsp G p A) (d' : Lsp G p B) :
    BinaryGaussSum.polar (twoPhase G p) (piece p A d.val) (piece p B d'.val) = 0 := by
  have hd : ∀ u, Covered p A u → d.val u = 0 := fun u hu ↦ (d.property u hu).1
  have hd' : ∀ u, Covered p B u → d'.val u = 0 := fun u hu ↦ (d'.property u hu).1
  have hdiff (r : Fin m → ZMod 2) : diff p (piece p A d.val) r = fun u ↦ cell A r * d.val u :=
    funext fun u ↦ diff_piece p hd r u
  have hdiff' (r : Fin m → ZMod 2) : diff p (piece p B d'.val) r = fun u ↦ cell B r * d'.val u :=
    funext fun u ↦ diff_piece p hd' r u
  -- the sites covered by `A ∪ B`
  have hcov (u : V) (hu : Covered p (A ∪ B) u) :
      d.val u * adjApply G d'.val u = 0 ∧ d'.val u * adjApply G d.val u = 0 := by
    rcases partyShift_cases p u with ⟨hl, -⟩ | ⟨a, ha, -⟩
    · simp [hd u (covered_of_last p hl), hd' u (covered_of_last p hl)]
    · rcases Finset.mem_union.mp ((covered_iff_of_castSucc p ha).mp hu) with h | h
      · have := d.property u ((covered_iff_of_castSucc p ha).mpr h)
        simp [this.1, this.2]
      · have := d'.property u ((covered_iff_of_castSucc p ha).mpr h)
        simp [this.1, this.2]
  rw [polar_twoPhase, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [hdiff, hdiff', sum_adjDot_piece]
  have h1 : ∑ r, adjDot G (fun u ↦ cell A r * d.val u) (fun u ↦ cell B r * d'.val u) = 0 := by
    have e (r : Fin m → ZMod 2) :
        adjDot G (fun u ↦ cell A r * d.val u) (fun u ↦ cell B r * d'.val u) =
        cell (A ∪ B) r * adjDot G d.val d'.val := by
      simp only [adjDot_eq, adjApply_mul, Finset.mul_sum, ← cell_mul_cell]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    simp only [e, ← Finset.sum_mul, sum_cell]
    split_ifs with hAB
    · rw [one_mul, adjDot_eq]
      exact Finset.sum_eq_zero fun u _ ↦ (hcov u (hAB ▸ covered_univ p u)).1
    · rw [zero_mul]
  rw [h1, zero_add, Finset.union_comm B A,
    sum_mul_weight p (t := fun u ↦ d.val u * adjApply G d'.val u) (fun u hu ↦ (hcov u hu).1),
    sum_mul_weight p (t := fun u ↦ d'.val u * adjApply G d.val u) (fun u hu ↦ (hcov u hu).2),
    ← mul_add, ← adjDot_eq, ← adjDot_eq, adjDot_comm G d'.val, CharTwo.add_self_eq_zero, mul_zero]

/-- A piece is orthogonal to the kernel of the difference. -/
theorem piece_mem_perp {A : Finset (Fin m)} (d : Lsp G p A) :
    piece p A d.val ∈ BinaryGaussSum.perp (twoPhase G p) (diffKer p) := by
  rw [mem_perp_iff]
  intro B u hu
  let dd : ∀ C : Finset (Fin m), Ihat p C := fun C ↦
    if h : C = A then ⟨d.val, fun u hu ↦ (d.property u (h ▸ hu)).1⟩ else ⟨0, fun _ _ ↦ rfl⟩
  have hsum :
      (0 : (Fin m → ZMod 2) → V → ZMod 2) + ∑ C, piece p C (dd C).val = piece p A d.val := by
    rw [zero_add, Finset.sum_eq_single A]
    · simp [dd]
    · intro C _ hC
      funext r v
      simp [dd, hC, piece]
    · simp
  have hc := coef_add_sum_piece p (diffKer p).zero_mem dd B
  rw [hsum] at hc
  have : coef p (piece p A d.val) B = (dd B).val := funext fun v ↦ hc v
  rw [this]
  by_cases hB : B = A
  · subst hB; simpa [dd] using (d.property u hu).2
  · simp [dd, hB, adjApply]

/-- **The phase vanishes on the orthogonal configurations.** -/
theorem twoPhase_eq_zero_of_mem_perp {x : (Fin m → ZMod 2) → V → ZMod 2}
    (hx : x ∈ BinaryGaussSum.perp (twoPhase G p) (diffKer p)) : twoPhase G p x = 0 := by
  have hQ := polar_twoPhase_add G p
  let y := perpEquiv G p ⟨x, hx⟩
  have hxy : x = y.fst.val + ∑ A, piece p A (y.snd A).val := by
    have := congrArg Subtype.val ((perpEquiv G p).symm_apply_apply ⟨x, hx⟩)
    exact this.symm
  have hS : twoPhase G p (∑ A, piece p A (y.snd A).val) = 0 :=
    BinaryGaussSum.eq_zero_sum _ hQ _ _ (fun A _ ↦ twoPhase_piece G p (y.snd A))
      (fun A _ B _ ↦ polar_piece G p (y.snd A) (y.2 B))
  have hk : BinaryGaussSum.polar (twoPhase G p) y.fst.val (∑ A, piece p A (y.snd A).val) = 0 := by
    rw [BinaryGaussSum.polar_comm]
    have hmem : ∑ A, piece p A (y.snd A).val ∈ BinaryGaussSum.perp (twoPhase G p) (diffKer p) := by
      have := (perpEquiv G p).symm (0, y.2)
      have h2 : ((perpEquiv G p).symm (0, y.snd)).val = ∑ A, piece p A (y.snd A).val := by
        simp [perpEquiv]
      exact h2 ▸ ((perpEquiv G p).symm (0, y.snd)).property
    exact (BinaryGaussSum.mem_perp _).mp hmem _ y.fst.property
  have e : twoPhase G p (y.fst.val + ∑ A, piece p A (y.snd A).val) =
      BinaryGaussSum.polar (twoPhase G p) y.fst.val (∑ A, piece p A (y.snd A).val) +
        twoPhase G p y.fst.val + twoPhase G p (∑ A, piece p A (y.snd A).val) := by
    simp only [BinaryGaussSum.polar]; ring
  rw [hxy, e, hk, hS, twoPhase_eq_zero_of_mem G p y.fst.property]
  simp

/-- **The Gauss sum of the phase.** -/
theorem sum_sgn_twoPhase :
    ∑ x, BinaryGaussSum.sgn (twoPhase G p x) =
      Nat.card (diffKer p) * ∏ A : Finset (Fin m), Nat.card (Lsp G p A) := by
  rw [BinaryGaussSum.sum_sgn_eq_card_perp _ (polar_twoPhase_add G p) (diffKer p)
    (fun _ hb ↦ twoPhase_eq_zero_of_mem G p hb) (fun _ hx ↦ twoPhase_eq_zero_of_mem_perp G p hx),
    natCard_perp]
  push_cast; rfl

end RenyiTwo

end MultiEntropy
