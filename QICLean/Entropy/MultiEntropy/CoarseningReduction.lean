/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.RenyiThree

/-!
# Rényi-3 multi-entropies of graph states through three-party coarsenings

For a graph state, the closed formula `MultiEntropy.multiEntropy_three_graphState` writes the
Rényi-3 multi-entropy of `q` parties as a sum over the characters `k` of ranks of cut matrices, and
the cut matrix of `k` depends only on the three classes of the labels `k_i`. The rank of a cut
matrix is recovered from the three-party multi-entropy of these classes and the two-party
multi-entropies of each class against the rest. Hence every Rényi-3 multi-entropy, and every linear
combination of them over coarsenings, is a combination of multi-entropies of at most three parties
with coefficients that depend only on the combination. This settles, for graph states and `n = 3`,
the collapse conjectured in arXiv:2607.06050 (line 99) for `q ≥ 5`, and the bound `min(n, q - 2)`
of arXiv:2612.15680 (proved there for Gaussian states).

For stabilizer states see
`StabilizerGraph.sum_multiEntropy_three_coarsenings_eq_of_isStabilizerState` in
`QICLean.Representation.StabilizerGraph.MultiEntropyStabilizer`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace MultiEntropy

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The cut matrix of a labelling of the qubits: the edges between qubits with different labels. -/
def cutBy (c : V → ZMod 3) : Matrix V V (ZMod 2) :=
  fun u v ↦ if G.Adj u v ∧ c u ≠ c v then 1 else 0

omit [Fintype V] [LinearOrder V] in
theorem cutBy_comp_congr (ℓ : V → ZMod 3) {φ ψ : ZMod 3 → ZMod 3}
    (h : ∀ x y, φ x = φ y ↔ ψ x = ψ y) :
    cutBy G (fun v ↦ φ (ℓ v)) = cutBy G (fun v ↦ ψ (ℓ v)) := by
  ext u v
  simp only [cutBy, ne_eq, h]

omit [Fintype V] [LinearOrder V] in
theorem cutBy_const (ℓ : V → ZMod 3) (t : ZMod 3) : cutBy G (fun v ↦ (fun _ ↦ t) (ℓ v)) = 0 := by
  ext u v; simp [cutBy]

/-- The relabelling `0 ↦ a`, `1 ↦ b`, `2 ↦ 0` of the three label classes. -/
def relabel (a b : ZMod 3) (x : ZMod 3) : ZMod 3 := if x = 0 then a else if x = 1 then b else 0

omit [Fintype V] [LinearOrder V] in
/-- **The identity behind the reduction.** For a labelling `ℓ` with values in `ZMod 3`, twice the
rank of its cut matrix plus the ranks of the cuts of the three label classes against the rest equals
the sum over the relabellings `(a, b, 0)` of the classes of the ranks of their cut matrices. -/
theorem two_mul_rank_cutBy_add (ℓ : V → ZMod 3) :
    2 * (cutBy G ℓ).rank +
      ∑ j : ZMod 3, ∑ t : ZMod 3, (cutBy G (fun v ↦ if ℓ v = j then t else 0)).rank =
      ∑ a : ZMod 3, ∑ b : ZMod 3,
        (cutBy G (fun v ↦ relabel a b (ℓ v))).rank := by
  have hs (F : ZMod 3 → ℕ) : ∑ x : ZMod 3, F x = F 0 + F 1 + F 2 := Fin.sum_univ_three F
  simp only [hs]
  -- every relabelling is one of five patterns
  set r := fun φ : ZMod 3 → ZMod 3 ↦ (cutBy G (fun v ↦ φ (ℓ v))).rank
  have hr (φ ψ : ZMod 3 → ZMod 3) (h : ∀ x y, φ x = φ y ↔ ψ x = ψ y) : r φ = r ψ := by
    simp only [r, cutBy_comp_congr G ℓ h]
  have h0 (t : ZMod 3) : r (fun _ ↦ t) = 0 := by
    have : cutBy G (fun v ↦ (fun _ ↦ t) (ℓ v)) = 0 := cutBy_const G ℓ t
    simp only [r, this, Matrix.rank_zero]
  have e1 : (cutBy G ℓ).rank = r id := rfl
  change 2 * r id + (r (fun x ↦ if x = 0 then 0 else 0) + r (fun x ↦ if x = 0 then 1 else 0) +
      r (fun x ↦ if x = 0 then 2 else 0) + (r (fun x ↦ if x = 1 then 0 else 0) +
      r (fun x ↦ if x = 1 then 1 else 0) + r (fun x ↦ if x = 1 then 2 else 0)) +
      (r (fun x ↦ if x = 2 then 0 else 0) + r (fun x ↦ if x = 2 then 1 else 0) +
      r (fun x ↦ if x = 2 then 2 else 0))) =
    r (relabel 0 0) + r (relabel 0 1) + r (relabel 0 2) +
      (r (relabel 1 0) + r (relabel 1 1) + r (relabel 1 2)) +
      (r (relabel 2 0) + r (relabel 2 1) + r (relabel 2 2))
  rw [hr (fun x ↦ if x = 0 then 0 else 0) (fun _ ↦ 0) (by decide),
    hr (fun x ↦ if x = 1 then 0 else 0) (fun _ ↦ 0) (by decide),
    hr (fun x ↦ if x = 2 then 0 else 0) (fun _ ↦ 0) (by decide),
    hr (fun x ↦ if x = 0 then 2 else 0) (fun x ↦ if x = 0 then 1 else 0) (by decide),
    hr (fun x ↦ if x = 1 then 2 else 0) (fun x ↦ if x = 1 then 1 else 0) (by decide),
    hr (fun x ↦ if x = 2 then 2 else 0) (fun x ↦ if x = 2 then 1 else 0) (by decide),
    hr (relabel 0 0) (fun _ ↦ 0) (by decide),
    hr (relabel 0 1) (fun x ↦ if x = 1 then 1 else 0) (by decide),
    hr (relabel 0 2) (fun x ↦ if x = 1 then 1 else 0) (by decide),
    hr (relabel 1 0) (fun x ↦ if x = 0 then 1 else 0) (by decide),
    hr (relabel 2 0) (fun x ↦ if x = 0 then 1 else 0) (by decide),
    hr (relabel 1 1) (fun x ↦ if x = 2 then 1 else 0) (by decide),
    hr (relabel 2 2) (fun x ↦ if x = 2 then 1 else 0) (by decide),
    hr (relabel 1 2) id (by decide), hr (relabel 2 1) id (by decide), h0]
  ring

variable {m : ℕ}

/-- The label `k·g_i ∈ ZMod 3` of party `i` for the character `k`. -/
def partyLabel (k : Fin m → ZMod 3) (i : Fin (m + 1)) : ZMod 3 :=
  CubeRootFourier.dot k (partyShift 3 i)

/-- The coarsening of the parties into the three classes of the labels of `k`. -/
def labelClass (k : Fin m → ZMod 3) (i : Fin (m + 1)) : Fin 3 :=
  ⟨(partyLabel k i).val, ZMod.val_lt _⟩

/-- The coarsening of the parties into the class `j` of the labels of `k` and the rest. -/
def labelIndicator (k : Fin m → ZMod 3) (j : ZMod 3) (i : Fin (m + 1)) : Fin 2 :=
  if partyLabel k i = j then 0 else 1

theorem partyLabel_three (k : Fin 2 → ZMod 3) (x : ZMod 3) :
    partyLabel k ⟨x.val, ZMod.val_lt x⟩ = relabel (k 0) (k 1) x := by
  revert k x; decide

theorem partyLabel_two (k : Fin 1 → ZMod 3) (j x : ZMod 3) :
    partyLabel k (if x = j then 0 else 1) = if x = j then k 0 else 0 := by
  revert k j x; decide

theorem sum_fin_two_pi {M : Type*} [AddCommMonoid M] (F : (Fin 2 → ZMod 3) → M) :
    ∑ k, F k = ∑ a : ZMod 3, ∑ b : ZMod 3, F ![a, b] := by
  rw [← (Fin.consEquiv fun _ ↦ ZMod 3).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← (Fin.consEquiv fun _ ↦ ZMod 3).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_unique]
  congr 1

theorem sum_fin_one_pi {M : Type*} [AddCommMonoid M] (F : (Fin 1 → ZMod 3) → M) :
    ∑ k, F k = ∑ t : ZMod 3, F ![t] := by
  rw [← (Fin.consEquiv fun _ ↦ ZMod 3).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_unique]
  congr 1

variable (p : V → Fin (m + 1))

/-- **The reduction to three-party coarsenings.** For a graph state of qubits distributed over
`q = m + 1` parties,
`S_3^{(q)} = (1 / (4 · 3^{q-2})) Σ_k (6 S_3^{(3)}(π_k) - 2 Σ_j S_3^{(2)}(π_{k,j}))`,
where `π_k` groups the parties into the three classes of the labels `k_i` and `π_{k,j}` separates
the class `j` from the rest. It is a consequence of the closed formula
`MultiEntropy.multiEntropy_three_graphState`. -/
theorem multiEntropy_three_eq_coarsenings :
    multiEntropy 3 (graphState G) p =
      1 / (3 : ℝ) ^ ((m : ℤ) - 1) / 4 *
        ∑ k, (6 * multiEntropy 3 (graphState G) (fun v ↦ labelClass k (p v)) -
          2 * ∑ j : ZMod 3, multiEntropy 3 (graphState G) (fun v ↦ labelIndicator k j (p v))) := by
  simp only [multiEntropy_three_graphState]
  have hk (k : Fin m → ZMod 3) :
      ((cutMatrix G p k).rank : ℝ) =
        6 * (1 / (3 : ℝ) ^ (((2 : ℕ) : ℤ) - 1) *
          ((∑ k' : Fin 2 → ZMod 3, (cutMatrix G (fun v ↦ labelClass k (p v)) k').rank : ℕ) : ℝ) /
            4) -
        2 * ∑ j : ZMod 3, (1 / (3 : ℝ) ^ (((1 : ℕ) : ℤ) - 1) *
          ((∑ k' : Fin 1 → ZMod 3,
            (cutMatrix G (fun v ↦ labelIndicator k j (p v)) k').rank : ℕ) : ℝ) / 4) := by
    have h3 (k' : Fin 2 → ZMod 3) : cutMatrix G (fun v ↦ labelClass k (p v)) k' =
        cutBy G (fun v ↦ relabel (k' 0) (k' 1) (partyLabel k (p v))) := by
      ext u v
      simp only [cutMatrix, cutBy, labelClass]
      simp only [show ∀ x : ZMod 3,
        CubeRootFourier.dot k' (partyShift 3 ⟨x.val, ZMod.val_lt x⟩) =
          relabel (k' 0) (k' 1) x from partyLabel_three k']
    have h2 (j : ZMod 3) (k' : Fin 1 → ZMod 3) :
        cutMatrix G (fun v ↦ labelIndicator k j (p v)) k' =
          cutBy G (fun v ↦ if partyLabel k (p v) = j then k' 0 else 0) := by
      ext u v
      simp only [cutMatrix, cutBy, labelIndicator]
      simp only [show ∀ x : ZMod 3,
        CubeRootFourier.dot k' (partyShift 3 (if x = j then 0 else 1)) =
          if x = j then k' 0 else 0 from fun x ↦ partyLabel_two k' j x]
    have hid : cutMatrix G p k = cutBy G (fun v ↦ partyLabel k (p v)) := rfl
    have key := two_mul_rank_cutBy_add G (fun v ↦ partyLabel k (p v))
    simp only [h3, h2, sum_fin_two_pi, sum_fin_one_pi, hid]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have key' : ((2 * (cutBy G fun v ↦ partyLabel k (p v)).rank +
        ∑ j : ZMod 3, ∑ t : ZMod 3,
          (cutBy G fun v ↦ if partyLabel k (p v) = j then t else 0).rank : ℕ) : ℝ) =
        ((∑ a : ZMod 3, ∑ b : ZMod 3,
          (cutBy G fun v ↦ relabel a b (partyLabel k (p v))).rank : ℕ) : ℝ) := by
      exact_mod_cast key
    push_cast at key' ⊢
    norm_num
    rw [← Finset.sum_div]
    linear_combination key' / 2
  simp only [Nat.cast_sum, hk]
  have hL (f : ZMod 3 → ℝ) : ∑ x, f x * Real.log 2 / 4 = (∑ x, f x / 4) * Real.log 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
  simp only [hL]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

omit [Fintype V] [LinearOrder V] in
/-- Regrouping a sum along a map into its fibers. -/
theorem sum_comp_eq_sum_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (φ : α → β) (F : β → ℝ) :
    ∑ a, F (φ a) = ∑ b, ((univ.filter fun a ↦ φ a = b).card : ℝ) * F b := by
  rw [← Finset.sum_fiberwise univ φ (fun a ↦ F (φ a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2], Finset.sum_const,
    nsmul_eq_mul]

/-- The coefficient of the three-party coarsening `g` in the reduction of the multi-entropy of the
coarsening `f`; it depends on neither the graph nor the distribution of the qubits. -/
noncomputable def coeffThree {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1))
    (g : Fin (n + 1) → Fin 3) : ℝ :=
  1 / (3 : ℝ) ^ ((m : ℤ) - 1) / 4 * 6 *
    ((univ.filter fun k : Fin m → ZMod 3 ↦ (fun i ↦ labelClass k (f i)) = g).card : ℝ)

/-- The coefficient of the two-party coarsening `h`. -/
noncomputable def coeffTwo {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1))
    (h : Fin (n + 1) → Fin 2) : ℝ :=
  1 / (3 : ℝ) ^ ((m : ℤ) - 1) / 4 * (-2) *
    ((univ.filter fun kj : (Fin m → ZMod 3) × ZMod 3 ↦
      (fun i ↦ labelIndicator kj.1 kj.2 (f i)) = h).card : ℝ)

/-- **Every Rényi-3 multi-entropy of a coarsening is a combination of three- and two-party
multi-entropies of coarsenings**, with coefficients that depend only on the coarsening. -/
theorem multiEntropy_three_coarsening_eq {n m : ℕ} (p : V → Fin (n + 1))
    (f : Fin (n + 1) → Fin (m + 1)) :
    multiEntropy 3 (graphState G) (fun v ↦ f (p v)) =
      ∑ g : Fin (n + 1) → Fin 3,
          coeffThree f g * multiEntropy 3 (graphState G) (fun v ↦ g (p v)) +
        ∑ h : Fin (n + 1) → Fin 2, coeffTwo f h *
          multiEntropy 3 (graphState G) (fun v ↦ h (p v)) := by
  classical
  rw [multiEntropy_three_eq_coarsenings G (fun v ↦ f (p v))]
  rw [Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have h3 := sum_comp_eq_sum_card (fun k : Fin m → ZMod 3 ↦ fun i ↦ labelClass k (f i))
    (fun g ↦ 1 / (3 : ℝ) ^ ((m : ℤ) - 1) / 4 * (6 * multiEntropy 3 (graphState G)
      (fun v ↦ g (p v))))
  have h2 := sum_comp_eq_sum_card
    (fun kj : (Fin m → ZMod 3) × ZMod 3 ↦ fun i ↦ labelIndicator kj.1 kj.2 (f i))
    (fun h ↦ 1 / (3 : ℝ) ^ ((m : ℤ) - 1) / 4 * (2 * multiEntropy 3 (graphState G)
      (fun v ↦ h (p v))))
  rw [Fintype.sum_prod_type] at h2
  simp only at h3 h2
  rw [h3, h2, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [coeffThree]; ring
  · refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [coeffTwo]; ring

/-- **Collapse at Rényi index 3.** Any linear combination of Rényi-3 multi-entropies of
coarsenings of the parties, in particular every genuine multi-entropy `GM_3^{(q)}` of the form
`Σ_τ c_τ S_3^{(|τ|)}[τ]` (arXiv:2612.15680, equation `eq:GMgeneral`), is, for graph states, a
combination of multi-entropies of coarsenings into at most three parties, with coefficients that
depend only on the combination. For `q ≥ 5` this is the collapse to at most `q - 2` parties
conjectured in arXiv:2607.06050 (line 99) at `n = 3`. It is a consequence of the closed formula
`MultiEntropy.multiEntropy_three_graphState`. -/
theorem sum_multiEntropy_three_coarsenings_eq {n : ℕ} {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (f : ∀ j, Fin (n + 1) → Fin (m j + 1)) (a : ι → ℝ) (p : V → Fin (n + 1)) :
    ∑ j, a j * multiEntropy 3 (graphState G) (fun v ↦ f j (p v)) =
      ∑ g : Fin (n + 1) → Fin 3, (∑ j, a j * coeffThree (f j) g) *
          multiEntropy 3 (graphState G) (fun v ↦ g (p v)) +
        ∑ h : Fin (n + 1) → Fin 2, (∑ j, a j * coeffTwo (f j) h) *
          multiEntropy 3 (graphState G) (fun v ↦ h (p v)) := by
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [multiEntropy_three_coarsening_eq G p (f j)]]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

end MultiEntropy
