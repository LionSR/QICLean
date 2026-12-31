/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerEntropy.CentralPair
public import QICLean.Representation.StabilizerEntropy.GaugeInvariant
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# A noncommutative gauge theory with negative stabilizer entropy gap

Let `G` be the group of order `2^(2n+1)` of the triples `(c, a, b)`, with `c` in `ℤ₂` and `a`, `b`
in `ℤ₂ⁿ`, and the product `(c, a, b)(c', a', b') = (c + c' + a · b', a + a', b + b')`. For the
graph with one vertex and one loop the gauge transformations act by conjugation. The conjugacy
classes are the two central elements and the `4ⁿ - 1` pairs `{(0, a, b), (1, a, b)}` with `(a, b)
≠ 0`, so that the gauge-invariant subspace has dimension `4ⁿ + 1`.

With the labelling of `G` by the group `ℤ₂ × ℤ₂ⁿ × ℤ₂ⁿ` through these coordinates, the stabilizer
entropy gap is `-M (M - 2) (M - 7) / ((M + 1) (M + 2) (M + 3) (M + 4))`, where `M = 4ⁿ`. It is
negative for every `n ≥ 2`; the first example is a group of order `32`. For `n = 1`, the dihedral
group of order `8`, it is `1 / 70`. The noncommutativity of the gauge group therefore does not
imply that the gap is positive, and the hypothesis of odd order in
`GaugeGraph.stabilizerEntropyGap_pos` cannot be dropped.

arXiv:2601.15842 argues that "non-abelian gauge theories should be more complex to simulate" and
leaves it to further work to prove this. With the stabilizer entropy gap as the measure, the
present example has the opposite sign.

## Main results

* `StabilizerEntropy.stabilizerEntropyGap_loop_eq`: the value of the gap.
* `StabilizerEntropy.stabilizerEntropyGap_loop_neg`: it is negative for `n ≥ 2`.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators ComplexOrder

namespace StabilizerEntropy

/-- The pairs `(a, b)` of vectors of `ℤ₂ⁿ`. -/
abbrev PhaseSpace (n : ℕ) : Type := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- The group of the triples `(c, a, b)` with the product
`(c, a, b)(c', a', b') = (c + c' + a · b', a + a', b + b')`. -/
@[ext] structure Extraspecial (n : ℕ) where
  /-- The central coordinate. -/
  c : ZMod 2
  /-- The coordinates `(a, b)`. -/
  v : PhaseSpace n

namespace Extraspecial

variable {n : ℕ}

instance : Mul (Extraspecial n) := ⟨fun g h ↦ ⟨g.c + h.c + g.v.1 ⬝ᵥ h.v.2, g.v + h.v⟩⟩
instance : One (Extraspecial n) := ⟨⟨0, 0⟩⟩
instance : Inv (Extraspecial n) := ⟨fun g ↦ ⟨-g.c + g.v.1 ⬝ᵥ g.v.2, -g.v⟩⟩

theorem mul_c (g h : Extraspecial n) : (g * h).c = g.c + h.c + g.v.1 ⬝ᵥ h.v.2 := rfl
theorem mul_v (g h : Extraspecial n) : (g * h).v = g.v + h.v := rfl

instance : Group (Extraspecial n) :=
  Group.ofLeftAxioms
    (fun g h k ↦ by
      ext1
      · simp only [mul_c, mul_v, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
        ring
      · simp only [mul_v, add_assoc])
    (fun g ↦ by
      ext1
      · change 0 + g.c + (0 : Fin n → ZMod 2) ⬝ᵥ g.v.2 = g.c
        simp
      · exact zero_add g.v)
    (fun g ↦ by
      ext1
      · change -g.c + g.v.1 ⬝ᵥ g.v.2 + g.c + (-g.v.1) ⬝ᵥ g.v.2 = 0
        rw [neg_dotProduct]
        ring
      · exact neg_add_cancel g.v)

/-- The coordinates of the group. -/
def coord (n : ℕ) : Extraspecial n ≃ ZMod 2 × PhaseSpace n where
  toFun g := (g.c, g.v)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Extraspecial n) := Fintype.ofEquiv _ (coord n).symm

theorem card : Fintype.card (Extraspecial n) = 2 ^ (2 * n + 1) := by
  rw [Fintype.card_congr (coord n)]
  simp [Fintype.card_prod, ZMod.card]
  ring

/-- For `n ≥ 1` the group is not commutative. -/
theorem exists_mul_ne_mul (hn : 0 < n) : ∃ g h : Extraspecial n, g * h ≠ h * g := by
  let i : Fin n := ⟨0, hn⟩
  refine ⟨⟨0, (Pi.single i 1, 0)⟩, ⟨0, (0, Pi.single i 1)⟩, fun h ↦ ?_⟩
  have h1 := congrArg c h
  simp [mul_c] at h1

/-- Two elements are conjugate if and only if their noncentral coordinates agree and, when these
vanish, the central coordinates agree. -/
theorem exists_conj_iff (g g' : Extraspecial n) :
    (∃ h : Extraspecial n, h * g * h⁻¹ = g') ↔ g.v = g'.v ∧ (g.v = 0 → g.c = g'.c) := by
  have h0 (h : Extraspecial n) : h * g * h⁻¹ = g' ↔
      g.v = g'.v ∧ h.v.1 ⬝ᵥ g.v.2 + g.c = g'.c + g'.v.1 ⬝ᵥ h.v.2 := by
    rw [mul_inv_eq_iff_eq_mul, Extraspecial.ext_iff, mul_c, mul_c, mul_v, mul_v, and_comm]
    refine and_congr ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · exact add_left_cancel (h1.trans (add_comm _ _))
    · rw [h1, add_comm]
    · linear_combination h1
    · linear_combination h1
  simp only [h0]
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨h1, fun h3 ↦ ?_⟩
    have h4 : g'.v = 0 := h1 ▸ h3
    simpa [h3, h4] using h2
  · rintro ⟨h1, h2⟩
    by_cases h3 : g.v = 0
    · refine ⟨1, h1, ?_⟩
      have h4 : g'.v = 0 := h1 ▸ h3
      simp [h3, h4, h2 h3]
    · have h4 : g.v.1 ≠ 0 ∨ g.v.2 ≠ 0 := by
        by_contra! h5
        exact h3 (Prod.ext h5.1 h5.2)
      have hone (z : ZMod 2) (hz : z ≠ 0) : z = 1 := by
        fin_cases z
        · exact absurd rfl hz
        · rfl
      rcases h4 with h4 | h4
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp h4
        refine ⟨⟨0, (0, Pi.single i (g.c - g'.c))⟩, h1, ?_⟩
        simp only [zero_dotProduct, zero_add, dotProduct_single, ← h1]
        rw [hone _ hi]
        ring
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp h4
        refine ⟨⟨0, (Pi.single i (g'.c - g.c), 0)⟩, h1, ?_⟩
        simp only [single_dotProduct, dotProduct_zero, add_zero]
        rw [hone _ hi]
        ring

end Extraspecial

/-! ### One vertex and one loop -/

/-- The graph with one vertex and one loop. -/
def loopGraph : GaugeGraph Unit Unit := ⟨fun _ ↦ (), fun _ ↦ ()⟩

/-- The labelling of the configurations by the coordinates of the group. -/
def loopLabelling (n : ℕ) : loopGraph.Config (Extraspecial n) ≃ ZMod 2 × PhaseSpace n :=
  (show (Unit → Extraspecial n) ≃ Extraspecial n from Equiv.funUnique Unit _).trans
    (Extraspecial.coord n)

variable {n : ℕ}

theorem orbitOf_loop_eq_iff (x y : ZMod 2 × PhaseSpace n) :
    loopGraph.orbitOf (loopLabelling n) x = loopGraph.orbitOf (loopLabelling n) y ↔
      x.2 = y.2 ∧ (x.2 = 0 → x.1 = y.1) := by
  have h := Extraspecial.exists_conj_iff ((Extraspecial.coord n).symm y)
    ((Extraspecial.coord n).symm x)
  rw [GaugeGraph.orbitOf_eq_iff]
  refine Iff.trans ⟨?_, ?_⟩ (h.trans ⟨?_, ?_⟩)
  · rintro ⟨k, hk⟩
    exact ⟨k (), congrFun hk ()⟩
  · rintro ⟨k, hk⟩
    exact ⟨fun _ ↦ k, funext fun _ ↦ hk⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, fun h3 ↦ (h2 (h1.trans h3)).symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, fun h3 ↦ (h2 (h1.trans h3)).symm⟩

/-- The projection onto the class functions is the projection of
`StabilizerEntropy.centralPairIsometry`. -/
theorem loop_projection_eq [Fintype (loopGraph.OrbitSpace (Extraspecial n))]
    [DecidableEq (loopGraph.OrbitSpace (Extraspecial n))] :
    loopGraph.gaugeIsometry (loopLabelling n) * (loopGraph.gaugeIsometry (loopLabelling n))ᴴ =
      centralPairIsometry (PhaseSpace n) * (centralPairIsometry (PhaseSpace n))ᴴ := by
  ext ⟨c, z⟩ ⟨c', z'⟩
  have hcard : blockCard (loopGraph.orbitOf (loopLabelling n))
      (loopGraph.orbitOf (loopLabelling n) (c, z)) = if z = 0 then 1 else 2 := by
    rw [blockCard]
    simp only [orbitOf_loop_eq_iff]
    by_cases hz : z = 0
    · rw [ite_eq_left hz, Finset.card_eq_one]
      refine ⟨(c, z), ?_⟩
      ext ⟨d, w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2 (h1.trans hz), h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun _ ↦ h1⟩
    · rw [ite_eq_right hz]
      have h1 : (Finset.univ.filter fun x : ZMod 2 × PhaseSpace n ↦
          x.2 = z ∧ (x.2 = 0 → x.1 = c)) = Finset.univ ×ˢ {z} := by
        ext ⟨d, w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h0 ↦ absurd (h.symm.trans h0) hz⟩⟩
      rw [h1, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_univ, ZMod.card]
  rw [GaugeGraph.gaugeIsometry, blockIsometry_mul_conjTranspose, hcard,
    centralPairIsometry_mul_conjTranspose]
  simp only [orbitOf_loop_eq_iff, bitSign_mul_eq_ite]
  by_cases hz : z = 0
  · by_cases hz' : z' = 0
    · by_cases hc : c = c' <;> simp [hz, hz', hc]
      norm_num
    · simp [hz, hz', Ne.symm hz']
  · by_cases hzz : z = z'
    · have hz' : z' ≠ 0 := hzz ▸ hz
      simp [hzz, hz']
    · simp [hz, hzz]

theorem phaseSpace_add_self (y : PhaseSpace n) : y + y = 0 := by
  ext i <;> exact CharTwo.add_self_eq_zero _

theorem card_phaseSpace : Fintype.card (PhaseSpace n) = 4 ^ n := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← mul_pow]
  norm_num

/-- The number of conjugacy classes is `4ⁿ + 1`. -/
theorem card_orbitSpace_loop [Fintype (loopGraph.OrbitSpace (Extraspecial n))] :
    Fintype.card (loopGraph.OrbitSpace (Extraspecial n)) = 4 ^ n + 1 := by
  classical
  have h1 := congrArg Matrix.trace (loop_projection_eq (n := n))
  rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm (centralPairIsometry _),
    centralPairIsometry_conjTranspose_mul_self, GaugeGraph.gaugeIsometry,
    blockIsometry_conjTranspose_mul_self (loopGraph.orbitOf_surjective _), trace_one, trace_one,
    Fintype.card_option] at h1
  rw [card_phaseSpace] at h1
  exact_mod_cast h1

/-- **The stabilizer entropy gap** of the gauge theory with the group `Extraspecial n` on one loop,
for every abelian group `B` whose order is the number of conjugacy classes. -/
theorem stabilizerEntropyGap_loop_eq [Fintype (loopGraph.OrbitSpace (Extraspecial n))]
    [DecidableEq (loopGraph.OrbitSpace (Extraspecial n))] (hn : 0 < n) (B : Type*) [AddCommGroup B]
    [Fintype B] [DecidableEq B]
    (hB : Fintype.card B = Fintype.card (loopGraph.OrbitSpace (Extraspecial n)))
    (a : loopGraph.OrbitSpace (Extraspecial n)) :
    let M : ℝ := 4 ^ n
    stabilizerEntropyGap (loopGraph.gaugeIsometry (loopLabelling n)) a B =
      -(M * (M - 2) * (M - 7)) / ((M + 1) * (M + 2) * (M + 3) * (M + 4)) := by
  intro M
  have hM : 0 < M := by positivity
  have hcard : (Fintype.card (PhaseSpace n) : ℝ) = M := by
    rw [card_phaseSpace]
    push_cast
    rfl
  have hodd : Odd (Fintype.card B) := by
    rw [hB, card_orbitSpace_loop]
    exact (Even.pow_of_ne_zero (by decide) hn.ne').add_one
  rw [stabilizerEntropyGap_eq _ a B hodd hB,
    meanStabilizerPurity_congr (V := loopGraph.gaugeIsometry (loopLabelling n))
      (blockIsometry_conjTranspose_mul_self
      (loopGraph.orbitOf_surjective (loopLabelling n)))
      centralPairIsometry_conjTranspose_mul_self loop_projection_eq a none,
    meanStabilizerPurity_centralPair phaseSpace_add_self, card_orbitSpace_loop, hcard]
  push_cast
  change 3 / (M + 1 + 2) - _ = _
  field_simp
  ring

/-- **A noncommutative gauge theory with negative gap.** For every `n ≥ 2` the gauge theory with the
group `Extraspecial n`, of order `2^(2n+1)`, on one vertex with one loop has a negative stabilizer
entropy gap. For `n = 2` the group has order `32`. -/
theorem stabilizerEntropyGap_loop_neg [Fintype (loopGraph.OrbitSpace (Extraspecial n))]
    [DecidableEq (loopGraph.OrbitSpace (Extraspecial n))] (hn : 2 ≤ n) (B : Type*) [AddCommGroup B]
    [Fintype B] [DecidableEq B]
    (hB : Fintype.card B = Fintype.card (loopGraph.OrbitSpace (Extraspecial n)))
    (a : loopGraph.OrbitSpace (Extraspecial n)) :
    stabilizerEntropyGap (loopGraph.gaugeIsometry (loopLabelling n)) a B < 0 := by
  rw [stabilizerEntropyGap_loop_eq (by omega) B hB a]
  have hM : (16 : ℝ) ≤ 4 ^ n := by
    calc (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
  refine div_neg_of_neg_of_pos (neg_neg_of_pos ?_) (by positivity)
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

end StabilizerEntropy
