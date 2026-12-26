/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.MultiEntropy.GraphStatePolar
public import Mathlib.GroupTheory.PGroup
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The Rényi-3 multi-entropy of graph states

For a graph state on `N` qubits distributed over `q = m + 1` parties, the replica contraction at
Rényi index `3` is a binary Gauss sum. The translations of the copies form a `3`-group, so the Gauss
sum is `2^N` modulo `3` and does not vanish; its square is `2^{2a - r}`, `a = N · 3^m`, where `r` is
the rank of the circulant matrix of the polar. Over the field with four elements this rank splits
into the ranks of the Fourier blocks, which are the ranks of cut matrices of the graph. This proves
the formula `S_3^{(q)} = (log 2 / (4 · 3^{q-2})) Σ_k r_k` behind the reduction of `GM_3^{(4)}` in
arXiv:2607.06050.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace MultiEntropy

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {m : ℕ} (p : V → Fin (m + 1))

/-- The phase is invariant under a common translation of the copies. -/
theorem replicaPhase_translate (x : (Fin m → ZMod 3) → V → ZMod 2) (d : Fin m → ZMod 3) :
    replicaPhase G p (fun r ↦ x (r + d)) = replicaPhase G p x := by
  simp only [replicaPhase]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight d)
    (fun r ↦ graphPhase G (x r) + graphPhase G fun v ↦ x (r + partyShift 3 (p v)) v))
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Equiv.coe_addRight, add_right_comm r d]

/-- The translations of the copies act on a level set of the phase. -/
instance levelAction (c : ZMod 2) :
    MulAction (Multiplicative (Fin m → ZMod 3)) {x // replicaPhase G p x = c} where
  smul g x := ⟨fun r ↦ x.val (r + Multiplicative.toAdd g),
    (replicaPhase_translate G p x.val _).trans x.property⟩
  one_smul x := by
    apply Subtype.ext
    funext r
    change x.val (r + Multiplicative.toAdd 1) = x.val r
    simp
  mul_smul g h x := by
    apply Subtype.ext
    funext r
    change x.val (r + Multiplicative.toAdd (g * h)) =
      x.val (r + Multiplicative.toAdd g + Multiplicative.toAdd h)
    rw [toAdd_mul, add_assoc]

/-- The phase vanishes on configurations that are the same on every copy. -/
theorem replicaPhase_const (a : V → ZMod 2) : replicaPhase G p (fun _ ↦ a) = 0 := by
  simp only [replicaPhase]
  exact Finset.sum_eq_zero fun r _ ↦ CharTwo.add_self_eq_zero _

theorem isPGroup_copies : IsPGroup 3 (Multiplicative (Fin m → ZMod 3)) :=
  IsPGroup.of_card (n := m) (by
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_multiplicative, ZMod.card])

theorem eq_const_of_mem_fixedPoints {c : ZMod 2} {x : {x // replicaPhase G p x = c}}
    (hx : x ∈ MulAction.fixedPoints (Multiplicative (Fin m → ZMod 3)) _) (r : Fin m → ZMod 3) :
    x.val r = x.val 0 := by
  have h := congrArg (fun y : {x // replicaPhase G p x = c} ↦ y.val 0) (hx (Multiplicative.ofAdd r))
  change x.val (0 + Multiplicative.toAdd (Multiplicative.ofAdd r)) = x.val 0 at h
  simpa using h

/-- **The Gauss sum of the replica phase modulo three.** -/
theorem sum_sgn_replicaPhase_modEq :
    ∑ x, BinaryGaussSum.sgn (replicaPhase G p x) ≡ 2 ^ Fintype.card V [ZMOD 3] := by
  classical
  have hP := isPGroup_copies (m := m)
  have h0 := hP.card_modEq_card_fixedPoints {x // replicaPhase G p x = 0}
  have h1 := hP.card_modEq_card_fixedPoints {x // replicaPhase G p x = 1}
  have hf1 : Nat.card (MulAction.fixedPoints (Multiplicative (Fin m → ZMod 3))
      {x // replicaPhase G p x = 1}) = 0 := by
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    have hc : x.val = fun _ ↦ x.val 0 := funext (eq_const_of_mem_fixedPoints G p hx)
    have := x.property
    rw [hc, replicaPhase_const] at this
    exact zero_ne_one this
  have hf0 : Nat.card (MulAction.fixedPoints (Multiplicative (Fin m → ZMod 3))
      {x // replicaPhase G p x = 0}) = 2 ^ Fintype.card V := by
    have e : MulAction.fixedPoints (Multiplicative (Fin m → ZMod 3))
        {x // replicaPhase G p x = 0} ≃ (V → ZMod 2) :=
      { toFun := fun x ↦ x.val.val 0
        invFun := fun a ↦ ⟨⟨fun _ ↦ a, replicaPhase_const G p a⟩, fun g ↦ rfl⟩
        left_inv := fun x ↦ by
          apply Subtype.ext; apply Subtype.ext
          funext r
          exact (eq_const_of_mem_fixedPoints G p x.property r).symm
        right_inv := fun a ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  rw [hf0] at h0
  rw [hf1] at h1
  have hsplit : ∑ x, BinaryGaussSum.sgn (replicaPhase G p x) =
      (Nat.card {x // replicaPhase G p x = 0} : ℤ) - Nat.card {x // replicaPhase G p x = 1} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter,
      Finset.sum_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h2 (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide
    rcases h2 (replicaPhase G p x) with h | h <;> simp [h, BinaryGaussSum.sgn]
  rw [hsplit]
  have a0 := Int.natCast_modEq_iff.mpr h0
  have a1 := Int.natCast_modEq_iff.mpr h1
  push_cast at a0 a1
  simpa using a0.sub a1

theorem sum_sgn_replicaPhase_ne_zero : ∑ x, BinaryGaussSum.sgn (replicaPhase G p x) ≠ 0 := by
  intro h
  have h1 := sum_sgn_replicaPhase_modEq G p
  rw [h] at h1
  have h2 : (2 : ℤ) ^ Fintype.card V ≡ (-1) ^ Fintype.card V [ZMOD 3] := Int.ModEq.pow _ (by decide)
  have h3 := (h1.trans h2).symm
  rcases neg_one_pow_eq_or ℤ (Fintype.card V) with h4 | h4 <;> rw [h4] at h3 <;>
    exact absurd h3 (by decide)

/-- The cut matrix of the graph: the edges between qubits whose parties have different labels
`k_i` (the last party has label `0`). -/
def cutMatrix (k : Fin m → ZMod 3) : Matrix V V (ZMod 2) :=
  fun u v ↦ if G.Adj u v ∧ CubeRootFourier.dot k (partyShift 3 (p u)) ≠
    CubeRootFourier.dot k (partyShift 3 (p v)) then 1 else 0

/-- The field with four elements has a primitive cube root of unity. -/
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem charP_galoisField : CharP (GaloisField 2 2) 2 := by
  rw [← Algebra.charP_iff (ZMod 2) (GaloisField 2 2) 2]; exact ZMod.charP 2

theorem exists_cube_root : ∃ ω : GaloisField 2 2, ω ^ 3 = 1 ∧ ω ≠ 1 := by
  classical
  let := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]; norm_num
  obtain ⟨ω, hω0, hω1⟩ : ∃ ω : GaloisField 2 2, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset (GaloisField 2 2)) ⊆ {0, 1} := fun x _ ↦ by
      by_cases hx : x = 0
      · simp [hx]
      · simp [h x hx]
    have := Finset.card_le_card this
    rw [Finset.card_univ, hcard] at this
    have h2 : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    omega
  refine ⟨ω, ?_, hω1⟩
  have := FiniteField.pow_card_sub_one_eq_one ω hω0
  rwa [hcard] at this

section CubeRoot

variable {K : Type*} [Field K] [CharP K 2] {ω : K}

theorem one_add_cpow (hω : ω ^ 3 = 1) (hω1 : ω ≠ 1) {d : ZMod 3} (hd : d ≠ 0) :
    1 + CubeRootFourier.cpow ω d = CubeRootFourier.cpow ω (-d) := by
  have h2 : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω1)
  have htwo : (2 : K) = 0 := CharTwo.two_eq_zero
  have hc : d = 1 ∨ d = 2 := by revert d; decide
  rcases hc with rfl | rfl
  · rw [show -(1 : ZMod 3) = 2 from rfl]
    simp only [CubeRootFourier.cpow, show (1 : ZMod 3).val = 1 from rfl,
      show (2 : ZMod 3).val = 2 from rfl]
    linear_combination h2 - ω ^ 2 * htwo
  · rw [show -(2 : ZMod 3) = 1 from rfl]
    simp only [CubeRootFourier.cpow, show (1 : ZMod 3).val = 1 from rfl,
      show (2 : ZMod 3).val = 2 from rfl]
    linear_combination h2 - ω * htwo

end CubeRoot

omit [Fintype V] in
theorem dot_sub (k a b : Fin m → ZMod 3) :
    CubeRootFourier.dot k (a - b) = CubeRootFourier.dot k a - CubeRootFourier.dot k b := by
  simp only [CubeRootFourier.dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [Fintype V] in
theorem dot_neg_left (k a : Fin m → ZMod 3) :
    CubeRootFourier.dot (-k) a = -CubeRootFourier.dot k a := by
  simp only [CubeRootFourier.dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

omit [Fintype V] in
/-- **The rank of the polar** is the sum over the characters of the ranks of the cut matrices. -/
theorem rank_circ_replicaBlock [Finite V] :
    (CubeRootFourier.circ (replicaBlock G p)).rank = ∑ k, (cutMatrix G p k).rank := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨ω, hω, hω1⟩ := exists_cube_root
  have := charP_galoisField
  rw [← Matrix.rank_map_algebraMap (L := GaloisField 2 2)]
  have hmap : (CubeRootFourier.circ (replicaBlock G p)).map
      (algebraMap (ZMod 2) (GaloisField 2 2)) = CubeRootFourier.circ
        (fun u v δ ↦ algebraMap (ZMod 2) (GaloisField 2 2) (replicaBlock G p u v δ)) := by
    ext a b; rfl
  rw [hmap, CubeRootFourier.rank_circ hω hω1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.rank_map_algebraMap (L := GaloisField 2 2) (cutMatrix G p k)]
  set t : V → ZMod 3 := fun u ↦ CubeRootFourier.dot (-k) (partyShift 3 (p u))
  have hD : diagonal (fun u ↦ CubeRootFourier.cpow ω (-t u)) *
      diagonal (fun u ↦ CubeRootFourier.cpow ω (t u)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext u
    exact CubeRootFourier.cpow_neg_mul_cpow hω (t u)
  have hD' : diagonal (fun u ↦ CubeRootFourier.cpow ω (-t u)) *
      diagonal (fun u ↦ CubeRootFourier.cpow ω (t u)) = 1 := hD
  have hblock : CubeRootFourier.fourierBlock ω
      (fun u v δ ↦ algebraMap (ZMod 2) (GaloisField 2 2) (replicaBlock G p u v δ)) k =
      diagonal (fun u ↦ CubeRootFourier.cpow ω (t u)) *
        (cutMatrix G p k).map (algebraMap (ZMod 2) (GaloisField 2 2)) *
        diagonal (fun u ↦ CubeRootFourier.cpow ω (-t u)) := by
    ext u v
    rw [mul_diagonal, diagonal_mul, Matrix.map_apply]
    simp only [CubeRootFourier.fourierBlock, replicaBlock, cutMatrix]
    have hlab : (CubeRootFourier.dot k (partyShift 3 (p u)) ≠
        CubeRootFourier.dot k (partyShift 3 (p v))) ↔ t u ≠ t v := by
      simp only [t, dot_neg_left, ne_eq, neg_inj]
    by_cases hA : G.Adj u v
    · simp only [hA, true_and, ite_true, hlab, map_add, apply_ite (algebraMap _ _), map_one,
        map_zero, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ]
      have h0 : CubeRootFourier.chr ω (-k) 0 = 1 := by
        simp [CubeRootFourier.chr, CubeRootFourier.dot, CubeRootFourier.cpow_zero]
      have hd : CubeRootFourier.chr ω (-k) (partyShift 3 (p v) - partyShift 3 (p u)) =
          CubeRootFourier.cpow ω (t v - t u) := by
        simp only [CubeRootFourier.chr, dot_sub, t]
      rw [h0, hd]
      by_cases ht : t u = t v
      · rw [ht, sub_self, CubeRootFourier.cpow_zero]
        simp [CharTwo.add_self_eq_zero]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
          one_add_cpow hω hω1 (sub_ne_zero.mpr (Ne.symm ht)), neg_sub, sub_eq_add_neg,
          CubeRootFourier.cpow_add hω]
        ring
    · simp [hA]
  rw [hblock, Matrix.rank_mul_mul_eq_of_mul_eq_one hD hD']

theorem bitSign_eq_sgn (t : ZMod 2) : bitSign t = ((BinaryGaussSum.sgn t : ℤ) : ℂ) := by
  have h (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  rcases h t with rfl | rfl <;> simp [BinaryGaussSum.sgn]

/-- The square of the Gauss sum of the replica phase. -/
theorem sq_sum_sgn_replicaPhase :
    (∑ x, BinaryGaussSum.sgn (replicaPhase G p x)) ^ 2 =
      2 ^ (Fintype.card V * 3 ^ m) *
        2 ^ (Fintype.card V * 3 ^ m - (CubeRootFourier.circ (replicaBlock G p)).rank) := by
  classical
  have hQ := polar_replicaPhase_add G p
  have h := BinaryGaussSum.sq_sum_sgn hQ
  rw [BinaryGaussSum.sum_radical_sgn hQ] at h
  split_ifs at h with hR
  · rw [h, card_radical_replicaPhase]
    push_cast
    congr 1
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, ← pow_mul, mul_comm]
    push_cast; ring
  · rw [mul_zero] at h
    exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) (sum_sgn_replicaPhase_ne_zero G p)

/-- **The Rényi-3 multi-entropy of a graph state.** For a graph state on `N` qubits distributed
over `q = m + 1` parties, `S_3^{(q)} = (log 2 / (4 · 3^{q-2})) Σ_k r_k`, summed over
`k ∈ (ZMod 3)^m`, where `r_k` is the rank over `ZMod 2` of the adjacency matrix restricted to the
edges between qubits whose parties have different labels `k`. -/
theorem multiEntropy_three_graphState :
    multiEntropy 3 (graphState G) p =
      1 / (3 : ℝ) ^ ((m : ℤ) - 1) * (∑ k, (cutMatrix G p k).rank : ℕ) * Real.log 2 / 4 := by
  classical
  set a := Fintype.card V * 3 ^ m with ha
  set r := (CubeRootFourier.circ (replicaBlock G p)).rank with hr
  set Gs := ∑ x, BinaryGaussSum.sgn (replicaPhase G p x) with hGs
  have hra : r ≤ a := by
    refine (Matrix.rank_le_card_width _).trans ?_
    simp [a, Fintype.card_prod]
  have hZ : (replicaContraction 3 (graphState G) p).re = (1 / 2) ^ a * (Gs : ℝ) := by
    rw [replicaContraction_graphState]
    simp only [bitSign_eq_sgn]
    rw [← Int.cast_sum]
    change ((1 / 2 : ℂ) ^ a * ((Gs : ℤ) : ℂ)).re = _
    rw [show ((Gs : ℤ) : ℂ) = ((Gs : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) ^ a = (((1 / 2 : ℝ) ^ a : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hZ1 : (replicaContraction 1 (graphState G) p).re = 1 := by
    rw [replicaContraction_one_graphState]; simp
  have hsq : (Gs : ℝ) ^ 2 = 2 ^ (2 * a - r) := by
    have := sq_sum_sgn_replicaPhase G p
    rw [← hGs, ← hr] at this
    have h2 : ((Gs ^ 2 : ℤ) : ℝ) = ((2 ^ a * 2 ^ (a - r) : ℤ) : ℝ) := by rw [this]
    push_cast at h2
    rw [h2, ← pow_add]
    congr 1; omega
  have hG0 : (Gs : ℝ) ≠ 0 := by exact_mod_cast sum_sgn_replicaPhase_ne_zero G p
  have hlogG : Real.log (Gs : ℝ) = (2 * a - r : ℕ) / 2 * Real.log 2 := by
    have := congrArg Real.log hsq
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this ⊢
    linarith
  have hrank := rank_circ_replicaBlock G p
  rw [multiEntropy, hZ, hZ1, one_pow, div_one, Real.log_mul (by positivity) hG0, Real.log_pow,
    hlogG, ← hrank, ← hr]
  have hc : ((2 * a - r : ℕ) : ℝ) = 2 * a - r := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc, one_div (2 : ℝ), Real.log_inv]
  norm_num
  ring

end MultiEntropy
