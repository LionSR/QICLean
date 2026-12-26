/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.RenyiTwo
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The Rényi-2 replica contraction of a graph state as a rank

S. Akella and A. Gadde (arXiv:2610.27080, `eq:rank-partition-function`, lines 128–136) write the
replica contraction of a graph state as a Gauss sum over the "big graph" on the copies of the
qubits, with adjacency matrix `Γ_{(a,u),(b,v)} = γ_{uv} (δ_{ab} + δ_{σ_u(a) σ_v(b)})`. They prove
`Z_n^{(q)} = 2^{-r_G(n)/2}`, with `r_G(n)` the rank of this matrix over `F_2`, for odd `n`, and
write: "For even `n`, we do not have a proof, although numerical checks support the same result." We
prove it for `n = 2`, every graph and every number of parties.

The big-graph matrix is the polar form of the phase. The Gauss sum `G` is the number of
configurations orthogonal to the kernel of the difference (`RenyiTwoSign`). Its square is
`2^{|W|}` times the sum over the radical, and the radical is the kernel of the big-graph matrix
and lies in that orthogonal, where the phase vanishes. Hence `G² = 2^{|W|} 2^{|W| - r}` and
`Z_2 = 2^{-|W|} G = 2^{-r/2}`.

## Main definitions

* `MultiEntropy.RenyiTwo.bigGraph` — the big-graph matrix at `n = 2`.

## Main results

* `MultiEntropy.RenyiTwo.replicaContraction_two_graphState_eq_rank` —
  `Z_2^{(q)} = (1/√2)^{r_G(2)}`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace MultiEntropy

namespace RenyiTwo

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (p : V → Fin (m + 1))

/-- **The big graph** on the copies of the qubits (arXiv:2610.27080, lines 116–118) at `n = 2`:
`Γ_{(a,u),(b,v)} = γ_{uv} (δ_{ab} + δ_{a + e_u, b + e_v})`. -/
def bigGraph : Matrix ((Fin m → ZMod 2) × V) ((Fin m → ZMod 2) × V) (ZMod 2) :=
  fun x y ↦ if G.Adj x.snd y.snd then
    (if x.fst = y.fst then 1 else 0) +
      (if x.fst + partyShift 2 (p x.snd) = y.fst + partyShift 2 (p y.snd) then 1 else 0)
  else 0

/-- A configuration of the copies as a vector indexed by copies and qubits. -/
def flat (x : (Fin m → ZMod 2) → V → ZMod 2) : (Fin m → ZMod 2) × V → ZMod 2 :=
  fun y ↦ x y.fst y.snd

omit [Fintype V] [LinearOrder V] in
theorem flat_injective : Function.Injective (flat (V := V) (m := m)) :=
  fun _ _ h ↦ funext fun r ↦ funext fun v ↦ congrFun h (r, v)

/-- The polar of the phase in terms of the copies. -/
theorem polar_twoPhase_eq (x y : (Fin m → ZMod 2) → V → ZMod 2) :
    BinaryGaussSum.polar (twoPhase G p) x y =
      ∑ r, (adjDot G (x r) (y r) +
        adjDot G (fun v ↦ x (r + partyShift 2 (p v)) v)
          (fun v ↦ y (r + partyShift 2 (p v)) v)) := by
  simp only [BinaryGaussSum.polar, twoPhase, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 := graphPhase_add G (x r) (y r)
  have h2 := graphPhase_add G (fun v ↦ x (r + partyShift 2 (p v)) v)
    (fun v ↦ y (r + partyShift 2 (p v)) v)
  change graphPhase G (x r + y r) + graphPhase G ((fun v ↦ x (r + partyShift 2 (p v)) v) +
      fun v ↦ y (r + partyShift 2 (p v)) v) - _ - _ = _
  rw [h1, h2]
  simp only [adjDot]
  ring

theorem vec_add_self (c : Fin m → ZMod 2) : c + c = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (c i)

/-- Reindexing the pairs of copies with `r + a = s + b`. -/
theorem sum_sum_ite_add_eq (a b : Fin m → ZMod 2)
    (f : (Fin m → ZMod 2) → (Fin m → ZMod 2) → ZMod 2) :
    ∑ r, ∑ s, (if r + a = s + b then f r s else 0) = ∑ t, f (t + a) (t + b) := by
  have h (r : Fin m → ZMod 2) : (∑ s, if r + a = s + b then f r s else 0) = f r (r + a + b) := by
    rw [Finset.sum_eq_single (r + a + b)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rw [add_assoc (r + a), vec_add_self, add_zero]) h]
    · intro s _ hs
      refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hs
      rw [h, add_assoc, vec_add_self, add_zero]
    · simp
  simp only [h]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun r ↦ by
    simp only [Equiv.coe_addRight, add_assoc, vec_add_self, add_zero]

omit [LinearOrder V] in
theorem flat_dotProduct_bigGraph (x y : (Fin m → ZMod 2) → V → ZMod 2) :
    flat x ⬝ᵥ (bigGraph G p *ᵥ flat y) =
      (∑ r, ∑ u, ∑ v, if G.Adj u v then x r u * y r v else 0) +
        ∑ u, ∑ v, ∑ r, ∑ s, (if r + partyShift 2 (p u) = s + partyShift 2 (p v) then
          (if G.Adj u v then x r u * y s v else 0) else 0) := by
  have e1 : flat x ⬝ᵥ (bigGraph G p *ᵥ flat y) =
      ∑ r, ∑ u, ∑ s, ∑ v, ((if r = s then (if G.Adj u v then x r u * y s v else 0) else 0) +
        (if r + partyShift 2 (p u) = s + partyShift 2 (p v) then
          (if G.Adj u v then x r u * y s v else 0) else 0)) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum, bigGraph, flat]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  rw [e1]
  simp only [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      exact Finset.sum_eq_zero fun v _ ↦ by simp [Ne.symm hs]
    · simp
  · calc _ = ∑ r, ∑ u, ∑ v, ∑ s, (if r + partyShift 2 (p u) = s + partyShift 2 (p v) then
            (if G.Adj u v then x r u * y s v else 0) else (0 : ZMod 2)) :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ u, ∑ r, ∑ v, ∑ s, (if r + partyShift 2 (p u) = s + partyShift 2 (p v) then
            (if G.Adj u v then x r u * y s v else 0) else (0 : ZMod 2)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm

/-- **The big-graph matrix is the polar form of the phase.** -/
theorem polar_twoPhase_eq_bigGraph (x y : (Fin m → ZMod 2) → V → ZMod 2) :
    BinaryGaussSum.polar (twoPhase G p) x y = flat x ⬝ᵥ (bigGraph G p *ᵥ flat y) := by
  rw [polar_twoPhase_eq, flat_dotProduct_bigGraph, Finset.sum_add_distrib]
  congr 1
  have h (u v : V) : (∑ r, ∑ s, (if r + partyShift 2 (p u) = s + partyShift 2 (p v) then
      (if G.Adj u v then x r u * y s v else 0) else (0 : ZMod 2))) =
      ∑ t, if G.Adj u v then x (t + partyShift 2 (p u)) u * y (t + partyShift 2 (p v)) v
        else 0 :=
    sum_sum_ite_add_eq (partyShift 2 (p u)) (partyShift 2 (p v))
      (fun r s ↦ if G.Adj u v then x r u * y s v else 0)
  simp only [h, adjDot]
  calc _ = ∑ u, ∑ t, ∑ v, (if G.Adj u v then
          x (t + partyShift 2 (p u)) u * y (t + partyShift 2 (p v)) v else (0 : ZMod 2)) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm

theorem mem_radical_iff_bigGraph (z : (Fin m → ZMod 2) → V → ZMod 2) :
    z ∈ BinaryGaussSum.radical (twoPhase G p) ↔ bigGraph G p *ᵥ flat z = 0 := by
  rw [BinaryGaussSum.mem_radical_iff]
  constructor
  · intro h
    funext i
    have := h (fun r u ↦ if (r, u) = i then 1 else 0)
    rw [polar_twoPhase_eq_bigGraph] at this
    have hf : flat (V := V) (m := m) (fun r u ↦ if (r, u) = i then 1 else 0) = Pi.single i 1 := by
      funext j
      simp only [flat, Pi.single_apply, Prod.mk.eta]
    rw [hf, single_one_dotProduct] at this
    exact this
  · intro h x
    rw [polar_twoPhase_eq_bigGraph, h, dotProduct_zero]

/-- The radical of the phase has `2^{|W| - r}` elements, `r` the rank of the big graph. -/
theorem card_radical_twoPhase :
    (BinaryGaussSum.radical (twoPhase G p)).card =
      2 ^ (Fintype.card ((Fin m → ZMod 2) × V) - (bigGraph G p).rank) := by
  classical
  let K := LinearMap.ker (bigGraph G p).mulVecLin
  have hK : (BinaryGaussSum.radical (twoPhase G p)).card = Fintype.card K := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun z ↦ ⟨flat z.val, LinearMap.mem_ker.mpr (by
          rw [Matrix.mulVecLin_apply]; exact (mem_radical_iff_bigGraph G p z.val).mp z.property)⟩
        invFun := fun w ↦ ⟨fun r u ↦ w.val (r, u), by
          rw [mem_radical_iff_bigGraph]
          have := LinearMap.mem_ker.mp w.property
          rwa [Matrix.mulVecLin_apply] at this⟩
        left_inv := fun z ↦ rfl
        right_inv := fun w ↦ rfl }
  rw [hK, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  congr 1
  have h := LinearMap.finrank_range_add_finrank_ker (bigGraph G p).mulVecLin
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at h
  change (bigGraph G p).rank + Module.finrank (ZMod 2) K = _ at h
  omega

/-- **arXiv:2610.27080, `eq:rank-partition-function`, at `n = 2`:** the Rényi-2 replica contraction
of a graph state is `(1/√2)^{r_G(2)}`, with `r_G(2)` the rank over `F_2` of the big graph. The
source proves the formula for odd `n` and states it for even `n` on numerical evidence. -/
theorem replicaContraction_two_graphState_eq_rank :
    replicaContraction 2 (graphState G) p = ((√(1 / 2) : ℝ) ^ (bigGraph G p).rank : ℝ) := by
  classical
  set W := (Fin m → ZMod 2) → V → ZMod 2
  set S := ∑ x : W, BinaryGaussSum.sgn (twoPhase G p x) with hS
  -- the Gauss sum is the number of orthogonal configurations
  have hSperp : S = (BinaryGaussSum.perp (twoPhase G p) (diffKer p)).card :=
    BinaryGaussSum.sum_sgn_eq_card_perp _ (polar_twoPhase_add G p) (diffKer p)
      (fun _ hb ↦ twoPhase_eq_zero_of_mem G p hb) (fun _ hx ↦ twoPhase_eq_zero_of_mem_perp G p hx)
  -- its square counts the radical
  have hsq : S ^ 2 = Fintype.card W * (BinaryGaussSum.radical (twoPhase G p)).card := by
    rw [hS, BinaryGaussSum.sq_sum_sgn (Q := twoPhase G p) (polar_twoPhase_add G p)]
    congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzp : z ∈ BinaryGaussSum.perp (twoPhase G p) (diffKer p) := by
      rw [BinaryGaussSum.mem_perp]
      intro b _
      rw [BinaryGaussSum.polar_comm]
      exact (BinaryGaussSum.mem_radical_iff z).mp hz b
    rw [twoPhase_eq_zero_of_mem_perp G p hzp]; rfl
  set N := Fintype.card ((Fin m → ZMod 2) × V) with hN
  set r := (bigGraph G p).rank with hr
  have hrN : r ≤ N := rank_le_card_width _
  have hW : Fintype.card W = 2 ^ N := by
    simp only [W, N, Fintype.card_fun, ZMod.card, Fintype.card_prod, ← pow_mul, mul_comm]
  rw [card_radical_twoPhase, hW, ← hN, ← hr] at hsq
  have hSpos : (0 : ℝ) ≤ S := by rw [hSperp]; positivity
  have hsqR : (S : ℝ) ^ 2 = 2 ^ N * 2 ^ (N - r) := by exact_mod_cast hsq
  -- `S = 2^N (1/√2)^r`
  have key : (2 : ℝ) ^ N * 2 ^ (N - r) = (2 ^ N * (√(1 / 2) : ℝ) ^ r) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r 2, pow_mul (√(1 / 2) : ℝ) 2 r,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h2 : (2 : ℝ) ^ (N * 2) = 2 ^ N * 2 ^ (N - r) * 2 ^ r := by
      rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
    rw [h2, mul_assoc (2 ^ N * 2 ^ (N - r)), ← mul_pow]
    norm_num
  have hS2 : (S : ℝ) = 2 ^ N * (√(1 / 2) : ℝ) ^ r :=
    (sq_eq_sq₀ hSpos (by positivity)).mp (hsqR.trans key)
  rw [replicaContraction_graphState]
  change _ * ∑ x : W, bitSign (twoPhase G p x) = _
  simp only [bitSign_eq_sgn']
  rw [← Int.cast_sum, ← hS, show ((S : ℤ) : ℂ) = ((S : ℝ) : ℂ) by push_cast; rfl, hS2]
  push_cast
  have hcard : Fintype.card V * 2 ^ m = N := by
    simp [N, Fintype.card_prod, mul_comm]
  rw [hcard, ← mul_assoc, ← mul_pow]
  norm_num

end RenyiTwo

end MultiEntropy
