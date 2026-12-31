/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.GraphStateReplica
public import QICLean.Entropy.MultiEntropy.BinaryGaussSum
public import QICLean.Entropy.MultiEntropy.CubeRootFourier
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod

/-!
# The polar form of the replica phase of a graph state

The replica contraction of a graph state is the Gauss sum of the phase
`f(x) = Σ_r (φ(x_r) + φ(v ↦ x_{r + g_{p(v)}}(v)))`, where `φ` is the phase of the graph state. Its
polar is the bilinear form of a circulant block matrix on `V × (ZMod 3)^m` with blocks
`A_{uv} ([δ = 0] + [δ = g_{p(v)} - g_{p(u)}])`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace MultiEntropy

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The complex sign of a bit is the image of the integer sign used by the binary Gauss sums. -/
theorem bitSign_eq_sgn (t : ZMod 2) : bitSign t = ((BinaryGaussSum.sgn t : ℤ) : ℂ) := by
  rcases ZMod.eq_zero_or_one t with rfl | rfl <;> simp [BinaryGaussSum.sgn]

/-- The polar of the phase of a graph state. -/
theorem graphPhase_add (a b : V → ZMod 2) :
    graphPhase G (a + b) = graphPhase G a + graphPhase G b +
      ∑ u, ∑ v, if G.Adj u v then a u * b v else 0 := by
  have hsplit : (∑ u, ∑ v, if G.Adj u v then a u * b v else 0) =
      (∑ u, ∑ v, if u < v ∧ G.Adj u v then a u * b v else 0) +
        ∑ u, ∑ v, if u < v ∧ G.Adj u v then b u * a v else 0 := by
    have e2 : (∑ u, ∑ v, if u < v ∧ G.Adj u v then b u * a v else 0) =
        ∑ u, ∑ v, if v < u ∧ G.Adj u v then a u * b v else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [G.adj_comm v u, mul_comm (b v)]
    rw [e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt]
  rw [hsplit, graphPhase, graphPhase, graphPhase]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs
  · simp only [Pi.add_apply]; ring
  · simp

variable {m : ℕ} (p : V → Fin (m + 1))

/-- The phase of the replica contraction of a graph state with three replicas per direction. -/
def replicaPhase (x : (Fin m → ZMod 3) → V → ZMod 2) : ZMod 2 :=
  ∑ r, (graphPhase G (x r) + graphPhase G (fun v ↦ x (r + partyShift 3 (p v)) v))

/-- The blocks `A_{uv} ([δ = 0] + [δ = g_{p(v)} - g_{p(u)}])` of the polar. -/
def replicaBlock (u v : V) (δ : Fin m → ZMod 3) : ZMod 2 :=
  if G.Adj u v then
    (if δ = 0 then 1 else 0) + (if δ = partyShift 3 (p v) - partyShift 3 (p u) then 1 else 0)
  else 0

/-- **The polar of the replica phase** is the bilinear form of a circulant block matrix. -/
theorem polar_replicaPhase (x y : (Fin m → ZMod 3) → V → ZMod 2) :
    BinaryGaussSum.polar (replicaPhase G p) x y =
      ∑ a : V × (Fin m → ZMod 3), ∑ b : V × (Fin m → ZMod 3),
        x a.2 a.1 * CubeRootFourier.circ (replicaBlock G p) a b * y b.2 b.1 := by
  have hl : BinaryGaussSum.polar (replicaPhase G p) x y =
      ∑ u, ∑ v, if G.Adj u v then ∑ r, (x r u * y r v +
        x (r + partyShift 3 (p u)) u * y (r + partyShift 3 (p v)) v) else 0 := by
    have key (r : Fin m → ZMod 3) :
        graphPhase G ((x + y) r) + graphPhase G (fun v ↦ (x + y) (r + partyShift 3 (p v)) v) -
          (graphPhase G (x r) + graphPhase G (fun v ↦ x (r + partyShift 3 (p v)) v)) -
          (graphPhase G (y r) + graphPhase G (fun v ↦ y (r + partyShift 3 (p v)) v)) =
        ∑ u, ∑ v, if G.Adj u v then (x r u * y r v +
          x (r + partyShift 3 (p u)) u * y (r + partyShift 3 (p v)) v) else 0 := by
      have h1 := graphPhase_add G (x r) (y r)
      have h2 := graphPhase_add G (fun v ↦ x (r + partyShift 3 (p v)) v)
        (fun v ↦ y (r + partyShift 3 (p v)) v)
      rw [show (x + y) r = x r + y r from rfl,
        show (fun v ↦ (x + y) (r + partyShift 3 (p v)) v) =
          (fun v ↦ x (r + partyShift 3 (p v)) v) + (fun v ↦ y (r + partyShift 3 (p v)) v)
          from rfl, h1, h2]
      have h3 : (∑ u, ∑ v, if G.Adj u v then (x r u * y r v +
          x (r + partyShift 3 (p u)) u * y (r + partyShift 3 (p v)) v) else 0) =
          (∑ u, ∑ v, if G.Adj u v then x r u * y r v else 0) +
            ∑ u, ∑ v, if G.Adj u v then
              x (r + partyShift 3 (p u)) u * y (r + partyShift 3 (p v)) v else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> simp
      rw [h3]
      ring
    simp only [BinaryGaussSum.polar, replicaPhase, ← Finset.sum_sub_distrib, key]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  rw [hl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [CubeRootFourier.circ, replicaBlock]
  split_ifs with hA
  · simp only [mul_add, add_mul, ite_mul, mul_ite, mul_one, zero_mul, mul_zero,
      Finset.sum_add_distrib, sub_eq_zero]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_ite_eq]; simp
    · rw [Finset.sum_comm]
      have e (ρ : Fin m → ZMod 3) : (∑ ρ', if ρ' - ρ = partyShift 3 (p v) - partyShift 3 (p u)
          then x ρ u * y ρ' v else 0) =
          x ρ u * y (ρ + (partyShift 3 (p v) - partyShift 3 (p u))) v := by
        rw [Finset.sum_eq_single (ρ + (partyShift 3 (p v) - partyShift 3 (p u)))]
        · simp
        · intro ρ' _ h
          rw [ite_eq_right_iff.mpr (fun h2 ↦ absurd (by rw [← h2]; abel) h)]
        · simp
      simp only [e]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (partyShift 3 (p u))) _)
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Equiv.coe_addRight]
      rw [show r + partyShift 3 (p u) + (partyShift 3 (p v) - partyShift 3 (p u)) =
        r + partyShift 3 (p v) by abel]
  · simp

/-- The polar is additive in the second argument. -/
theorem polar_replicaPhase_add (x y z : (Fin m → ZMod 3) → V → ZMod 2) :
    BinaryGaussSum.polar (replicaPhase G p) x (y + z) =
      BinaryGaussSum.polar (replicaPhase G p) x y +
        BinaryGaussSum.polar (replicaPhase G p) x z := by
  simp only [polar_replicaPhase, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The radical of the polar is the kernel of the circulant matrix. -/
theorem mem_radical_replicaPhase (y : (Fin m → ZMod 3) → V → ZMod 2) :
    y ∈ BinaryGaussSum.radical (replicaPhase G p) ↔
      CubeRootFourier.circ (replicaBlock G p) *ᵥ (fun a ↦ y a.2 a.1) = 0 := by
  rw [BinaryGaussSum.mem_radical_iff]
  constructor
  · intro h
    funext a₀
    have h1 := h (fun ρ u ↦ if (u, ρ) = a₀ then 1 else 0)
    rw [polar_replicaPhase] at h1
    rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [ha]) (by simp)] at h1
    simpa [mulVec, dotProduct, mul_comm, mul_assoc] using h1
  · intro h x
    rw [polar_replicaPhase]
    have h2 (a : V × (Fin m → ZMod 3)) :
        ∑ b, x a.2 a.1 * CubeRootFourier.circ (replicaBlock G p) a b * y b.2 b.1 = 0 := by
      have := congrFun h a
      simp only [mulVec, dotProduct, Pi.zero_apply] at this
      simp only [mul_assoc, ← Finset.mul_sum, this, mul_zero]
    exact Finset.sum_eq_zero fun a _ ↦ h2 a

/-- **The size of the radical.** -/
theorem card_radical_replicaPhase :
    (BinaryGaussSum.radical (replicaPhase G p)).card =
      2 ^ (Fintype.card V * 3 ^ m - (CubeRootFourier.circ (replicaBlock G p)).rank) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set L := CubeRootFourier.circ (replicaBlock G p)
  have e : {y // y ∈ BinaryGaussSum.radical (replicaPhase G p)} ≃ LinearMap.ker L.mulVecLin :=
    { toFun := fun y ↦ ⟨fun a ↦ y.val a.2 a.1, by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        exact (mem_radical_replicaPhase G p y.val).mp y.property⟩
      invFun := fun w ↦ ⟨fun ρ u ↦ w.val (u, ρ), by
        rw [mem_radical_replicaPhase]
        exact LinearMap.mem_ker.mp w.property⟩
      left_inv := fun y ↦ rfl
      right_inv := fun w ↦ rfl }
  rw [← Nat.card_eq_finsetCard, Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod]
  congr 1
  have h := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  omega

end MultiEntropy
