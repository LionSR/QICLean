/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Cube weights of eight unitary matrices

A cube in the group of bit strings `Fin n → ZMod 2` is a family of eight points
`x + j₀ u + j₁ v + j₂ w`, indexed by the vertices `j` of `{0,1}³`. We number the vertices by
`j = j₀ + 2 j₁ + 4 j₂`. The cubes are the words of length eight over the bit strings
of the extended Hamming code, which is self-dual.

For eight unitary matrices `U j` and eight labels `l j` consider the amplitude
`∑_{cubes c} ∏ j, U j (c j) (l j)` and its squared modulus, the cube weight of `l`. Four vertices
that do not lie in a plane determine a cube, and so do the other four. Hence the sum of the cube
weights over the labels at four such vertices is one, whatever the matrices are, and if five
vertices consist of a plane and one more vertex, the sum over the other three labels does not depend
on the label at the additional vertex. These two facts replace, in the study of the stabilizer Rényi
entropy of a bipartite pure state, the bounds of arXiv:2609.13106, Appendix `app:rank`.

## Main definitions

* `StabilizerEntropy.cubePoint` — the points of a cube.
* `StabilizerEntropy.cubeAmplitude`, `StabilizerEntropy.boxWeight` — the amplitude of eight labels,
  and the sum of the cube weights over a product of eight sets of labels.
* `StabilizerEntropy.IsFrame` — four vertices that do not lie in a plane.

## Main results

* `StabilizerEntropy.boxWeight_frame` — the marginal at four vertices outside a plane.
* `StabilizerEntropy.boxWeight_plane_add_vertex` — the marginal at a plane and one more vertex.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace StabilizerEntropy

variable {n : ℕ} {V : Type*}

/-! ### Cubes -/

/-- The bit `k` of the vertex `j = j₀ + 2 j₁ + 4 j₂` of the three-dimensional cube. -/
def vertexBit (j : Fin 8) (k : ℕ) : ZMod 2 := if (j : ℕ).testBit k then 1 else 0

/-- The linear form `(x, u, v, w) ↦ x + j₀ u + j₁ v + j₂ w` of the vertex `j`. -/
def cubeForm (j : Fin 8) : Fin 4 → ZMod 2 := ![1, vertexBit j 0, vertexBit j 1, vertexBit j 2]

/-- The point `x + j₀ u + j₁ v + j₂ w` of the cube with corner `x = p 0` and sides `u = p 1`,
`v = p 2`, `w = p 3`. -/
def cubePoint (p : Fin 4 → V → ZMod 2) (j : Fin 8) : V → ZMod 2 := ∑ k, cubeForm j k • p k

theorem cubePoint_eq (p : Fin 4 → V → ZMod 2) (j : Fin 8) :
    cubePoint p j = p 0 + vertexBit j 0 • p 1 + vertexBit j 1 • p 2 + vertexBit j 2 • p 3 := by
  simp [cubePoint, cubeForm, Fin.sum_univ_four]

theorem cubePoint_zero (p : Fin 4 → V → ZMod 2) : cubePoint p 0 = p 0 := by
  simp [cubePoint_eq, show ∀ k, vertexBit 0 k = 0 from fun k ↦ by simp [vertexBit]]

theorem cubePoint_one (p : Fin 4 → V → ZMod 2) : cubePoint p 1 = p 0 + p 1 := by
  rw [cubePoint_eq, show vertexBit 1 0 = 1 by decide, show vertexBit 1 1 = 0 by decide,
    show vertexBit 1 2 = 0 by decide]; simp

theorem cubePoint_two (p : Fin 4 → V → ZMod 2) : cubePoint p 2 = p 0 + p 2 := by
  rw [cubePoint_eq, show vertexBit 2 0 = 0 by decide, show vertexBit 2 1 = 1 by decide,
    show vertexBit 2 2 = 0 by decide]; simp

theorem cubePoint_three (p : Fin 4 → V → ZMod 2) : cubePoint p 3 = p 0 + p 1 + p 2 := by
  rw [cubePoint_eq, show vertexBit 3 0 = 1 by decide, show vertexBit 3 1 = 1 by decide,
    show vertexBit 3 2 = 0 by decide]; simp

theorem cubePoint_four (p : Fin 4 → V → ZMod 2) : cubePoint p 4 = p 0 + p 3 := by
  rw [cubePoint_eq, show vertexBit 4 0 = 0 by decide, show vertexBit 4 1 = 0 by decide,
    show vertexBit 4 2 = 1 by decide]; simp

theorem cubePoint_five (p : Fin 4 → V → ZMod 2) : cubePoint p 5 = p 0 + p 1 + p 3 := by
  rw [cubePoint_eq, show vertexBit 5 0 = 1 by decide, show vertexBit 5 1 = 0 by decide,
    show vertexBit 5 2 = 1 by decide]; simp

theorem cubePoint_six (p : Fin 4 → V → ZMod 2) : cubePoint p 6 = p 0 + p 2 + p 3 := by
  rw [cubePoint_eq, show vertexBit 6 0 = 0 by decide, show vertexBit 6 1 = 1 by decide,
    show vertexBit 6 2 = 1 by decide]; simp

theorem cubePoint_seven (p : Fin 4 → V → ZMod 2) :
    cubePoint p 7 = p 0 + p 1 + p 2 + p 3 := by
  rw [cubePoint_eq, show vertexBit 7 0 = 1 by decide, show vertexBit 7 1 = 1 by decide,
    show vertexBit 7 2 = 1 by decide]; simp

/-! ### Frames -/

/-- The fourth vertex of the plane through three vertices. -/
def planeVertex (a b c : Fin 8) : Fin 8 := a ^^^ b ^^^ c

/-- The vertices `a, b, c, d` do not lie in a plane. -/
def IsFrame (a b c d : Fin 8) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ d ≠ planeVertex a b c

instance (a b c d : Fin 8) : Decidable (IsFrame a b c d) := by unfold IsFrame; infer_instance

/-- The affine map of the cube that sends the vertices `0, 1, 2, 4` to `a, b, c, d`. -/
def frameMap (a b c d j : Fin 8) : Fin 8 :=
  a ^^^ (if (j : ℕ).testBit 0 then a ^^^ b else 0) ^^^
    (if (j : ℕ).testBit 1 then a ^^^ c else 0) ^^^ (if (j : ℕ).testBit 2 then a ^^^ d else 0)

private theorem fin8_val_xor (x y : Fin 8) : (x ^^^ y).val = x.val ^^^ y.val := by
  rw [Fin.xor_val, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 3) x.isLt y.isLt)]

private theorem fin8_xor_assoc (x y z : Fin 8) : (x ^^^ y) ^^^ z = x ^^^ (y ^^^ z) :=
  Fin.ext (by simp [fin8_val_xor, Nat.xor_assoc])

private theorem fin8_xor_comm (x y : Fin 8) : x ^^^ y = y ^^^ x :=
  Fin.ext (by simp [fin8_val_xor, Nat.xor_comm])

private theorem fin8_xor_self (x : Fin 8) : x ^^^ x = 0 :=
  Fin.ext (by simp [fin8_val_xor])

private theorem fin8_xor_zero (x : Fin 8) : x ^^^ 0 = x :=
  Fin.ext (by simp [fin8_val_xor])

private theorem fin8_zero_xor (x : Fin 8) : 0 ^^^ x = x :=
  Fin.ext (by simp [fin8_val_xor])

private theorem fin8_xor_cancel_left (x y : Fin 8) : x ^^^ (x ^^^ y) = y := by
  rw [← fin8_xor_assoc, fin8_xor_self, fin8_zero_xor]

private theorem fin8_xor_eq_zero_iff (x y : Fin 8) : x ^^^ y = 0 ↔ x = y := by
  revert x y; decide

private theorem fin8_ite_xor (b₁ b₂ : Bool) (u : Fin 8) :
    (if b₁ then u else 0) ^^^ (if b₂ then u else 0) = if (b₁ ^^ b₂) then u else 0 := by
  cases b₁ <;> cases b₂ <;> simp [fin8_xor_self, fin8_xor_zero, fin8_zero_xor]

private def frameLin (u v w j : Fin 8) : Fin 8 :=
  (if (j : ℕ).testBit 0 then u else 0) ^^^
    (if (j : ℕ).testBit 1 then v else 0) ^^^ (if (j : ℕ).testBit 2 then w else 0)

private theorem frameMap_eq_xor_frameLin (a b c d j : Fin 8) :
    frameMap a b c d j = a ^^^ frameLin (a ^^^ b) (a ^^^ c) (a ^^^ d) j := by
  simp only [frameMap, frameLin, fin8_xor_assoc]

private theorem frameLin_xor (u v w i j : Fin 8) :
    frameLin u v w (i ^^^ j) = frameLin u v w i ^^^ frameLin u v w j := by
  simp only [frameLin, fin8_val_xor, Nat.testBit_xor, ← fin8_ite_xor]
  generalize (if (i : ℕ).testBit 0 then u else 0) = u₁
  generalize (if (j : ℕ).testBit 0 then u else 0) = u₂
  generalize (if (i : ℕ).testBit 1 then v else 0) = v₁
  generalize (if (j : ℕ).testBit 1 then v else 0) = v₂
  generalize (if (i : ℕ).testBit 2 then w else 0) = w₁
  generalize (if (j : ℕ).testBit 2 then w else 0) = w₂
  refine Fin.ext ?_
  simp only [fin8_val_xor]
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  simp only [Nat.testBit_xor]
  cases u₁.val.testBit k <;> cases u₂.val.testBit k <;> cases v₁.val.testBit k <;>
    cases v₂.val.testBit k <;> cases w₁.val.testBit k <;> cases w₂.val.testBit k <;> rfl

theorem frameMap_injective : ∀ {a b c d : Fin 8}, IsFrame a b c d →
    ∀ i j, frameMap a b c d i = frameMap a b c d j → i = j := by
  intro a b c d ⟨hab, hac, hbc, hda, hdb, hdc, hdp⟩ i j hij
  rw [frameMap_eq_xor_frameLin, frameMap_eq_xor_frameLin] at hij
  have hlin : frameLin (a ^^^ b) (a ^^^ c) (a ^^^ d) (i ^^^ j) = 0 := by
    rw [frameLin_xor, fin8_xor_eq_zero_iff]
    have := congrArg (a ^^^ ·) hij
    simpa only [fin8_xor_cancel_left] using this
  have hpair (x y : Fin 8) : (a ^^^ x) ^^^ (a ^^^ y) = x ^^^ y := by
    rw [fin8_xor_comm a x, fin8_xor_assoc, ← fin8_xor_assoc a a y, fin8_xor_self, fin8_zero_xor]
  generalize hk : i ^^^ j = k at hlin
  fin_cases k
  · exact (fin8_xor_eq_zero_iff i j).mp hk
  · simp only [frameLin, show Nat.testBit 1 0 = true by decide,
      show Nat.testBit 1 1 = false by decide, show Nat.testBit 1 2 = false by decide,
      ↓reduceIte, Bool.false_eq_true, fin8_xor_zero, fin8_xor_eq_zero_iff] at hlin
    exact absurd hlin hab
  · simp only [frameLin, show Nat.testBit 2 0 = false by decide,
      show Nat.testBit 2 1 = true by decide, show Nat.testBit 2 2 = false by decide,
      ↓reduceIte, Bool.false_eq_true, fin8_zero_xor, fin8_xor_zero, fin8_xor_eq_zero_iff] at hlin
    exact absurd hlin hac
  · simp only [frameLin, show Nat.testBit 3 0 = true by decide,
      show Nat.testBit 3 1 = true by decide, show Nat.testBit 3 2 = false by decide,
      ↓reduceIte, Bool.false_eq_true, fin8_xor_zero, hpair, fin8_xor_eq_zero_iff] at hlin
    exact absurd hlin hbc
  · simp only [frameLin, show Nat.testBit 4 0 = false by decide,
      show Nat.testBit 4 1 = false by decide, show Nat.testBit 4 2 = true by decide,
      ↓reduceIte, Bool.false_eq_true, fin8_zero_xor, fin8_xor_eq_zero_iff] at hlin
    exact absurd hlin.symm hda
  · simp only [frameLin, show Nat.testBit 5 0 = true by decide,
      show Nat.testBit 5 1 = false by decide, show Nat.testBit 5 2 = true by decide,
      ↓reduceIte, Bool.false_eq_true, fin8_xor_zero, hpair, fin8_xor_eq_zero_iff] at hlin
    exact absurd hlin.symm hdb
  · simp only [frameLin, show Nat.testBit 6 0 = false by decide,
      show Nat.testBit 6 1 = true by decide, show Nat.testBit 6 2 = true by decide,
      ↓reduceIte, Bool.false_eq_true, fin8_zero_xor, hpair, fin8_xor_eq_zero_iff] at hlin
    exact absurd hlin.symm hdc
  · simp only [frameLin, show Nat.testBit 7 0 = true by decide,
      show Nat.testBit 7 1 = true by decide, show Nat.testBit 7 2 = true by decide,
      ↓reduceIte] at hlin
    rw [hpair, ← fin8_xor_assoc, fin8_xor_comm (b ^^^ c) a, ← fin8_xor_assoc] at hlin
    exact absurd ((fin8_xor_eq_zero_iff _ _).mp hlin).symm hdp

theorem frameMap_values : ∀ a b c d : Fin 8, frameMap a b c d 0 = a ∧ frameMap a b c d 1 = b ∧
    frameMap a b c d 2 = c ∧ frameMap a b c d 4 = d ∧ frameMap a b c d 3 = planeVertex a b c := by
  intro a b c d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [frameMap, fin8_xor_zero]
  · simp only [frameMap, Fin.val_one, show Nat.testBit 1 0 = true by decide,
      show Nat.testBit 1 1 = false by decide, show Nat.testBit 1 2 = false by decide,
      ↓reduceIte, Bool.false_eq_true, fin8_xor_zero, fin8_xor_cancel_left]
  · simp only [frameMap, Fin.val_two, show Nat.testBit 2 0 = false by decide,
      show Nat.testBit 2 1 = true by decide, show Nat.testBit 2 2 = false by decide,
      ↓reduceIte, Bool.false_eq_true, fin8_xor_zero, fin8_xor_cancel_left]
  · simp only [frameMap, show ((4 : Fin 8) : ℕ) = 4 from rfl,
      show Nat.testBit 4 0 = false by decide, show Nat.testBit 4 1 = false by decide,
      show Nat.testBit 4 2 = true by decide, ↓reduceIte, Bool.false_eq_true,
      fin8_xor_zero, fin8_xor_cancel_left]
  · simp only [frameMap, planeVertex, show ((3 : Fin 8) : ℕ) = 3 from rfl,
      show Nat.testBit 3 0 = true by decide, show Nat.testBit 3 1 = true by decide,
      show Nat.testBit 3 2 = false by decide, ↓reduceIte, Bool.false_eq_true,
      fin8_xor_zero, fin8_xor_cancel_left]
    rw [← fin8_xor_assoc, fin8_xor_comm b a]

theorem vertexBit_xor : ∀ (i j : Fin 8) (k : Fin 3),
    vertexBit (i ^^^ j) k = vertexBit i k + vertexBit j k := by
  intro i j k
  simp only [vertexBit, fin8_val_xor, Nat.testBit_xor]
  cases i.val.testBit k <;> cases j.val.testBit k <;> decide

private theorem add_self (e : Fin n → ZMod 2) : e + e = 0 :=
  funext fun _ ↦ CharTwo.add_self_eq_zero _

/-- The linear part of the parametrization of a cube. -/
private def side (p : Fin 4 → Fin n → ZMod 2) (j : Fin 8) : Fin n → ZMod 2 :=
  vertexBit j 0 • p 1 + vertexBit j 1 • p 2 + vertexBit j 2 • p 3

private theorem cubePoint_eq_side (p : Fin 4 → Fin n → ZMod 2) (j : Fin 8) :
    cubePoint p j = p 0 + side p j := by
  rw [cubePoint_eq, side]; abel

private theorem side_xor (p : Fin 4 → Fin n → ZMod 2) (i j : Fin 8) :
    side p (i ^^^ j) = side p i + side p j := by
  have h0 := vertexBit_xor i j 0
  have h1 := vertexBit_xor i j 1
  have h2 := vertexBit_xor i j 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  simp only [side, h0, h1, h2]
  funext t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem side_ite (p : Fin 4 → Fin n → ZMod 2) (j y : Fin 8) (k : ℕ) :
    side p (if (j : ℕ).testBit k then y else 0) = vertexBit j k • side p y := by
  unfold vertexBit
  split_ifs
  · rw [one_smul]
  · simp [side, vertexBit]

/-- The cube whose points at `0, 1, 2, 4` are the points of the cube `p` at `a, b, c, d`. -/
def frameCube (a b c d : Fin 8) (p : Fin 4 → Fin n → ZMod 2) : Fin 4 → Fin n → ZMod 2 :=
  ![cubePoint p a, cubePoint p a + cubePoint p b, cubePoint p a + cubePoint p c,
    cubePoint p a + cubePoint p d]

theorem cubePoint_frameMap (a b c d : Fin 8) (p : Fin 4 → Fin n → ZMod 2) (j : Fin 8) :
    cubePoint p (frameMap a b c d j) = cubePoint (frameCube a b c d p) j := by
  have h (y : Fin 8) : cubePoint p a + cubePoint p y = side p a + side p y := by
    rw [cubePoint_eq_side, cubePoint_eq_side,
      show p 0 + side p a + (p 0 + side p y) = (p 0 + p 0) + (side p a + side p y) by abel,
      add_self, zero_add]
  rw [cubePoint_eq (frameCube a b c d p), cubePoint_eq_side, frameMap]
  simp only [side_xor, side_ite, frameCube, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, h]
  rw [cubePoint_eq_side]
  abel

/-- A cube is determined by its points at the vertices `0, 1, 2, 4`. -/
theorem eq_of_cubePoint_eq {p q : Fin 4 → Fin n → ZMod 2}
    (h : ∀ j, cubePoint p j = cubePoint q j) : p = q := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h4 := h 4
  rw [cubePoint_zero, cubePoint_zero] at h0
  rw [cubePoint_one, cubePoint_one, h0] at h1
  rw [cubePoint_two, cubePoint_two, h0] at h2
  rw [cubePoint_four, cubePoint_four, h0] at h4
  funext k
  fin_cases k
  exacts [h0, add_left_cancel h1, add_left_cancel h2, add_left_cancel h4]

private theorem frameMap_bijective {a b c d : Fin 8} (h : IsFrame a b c d) :
    Function.Bijective (frameMap a b c d) :=
  Finite.injective_iff_bijective.mp fun i j hij ↦ frameMap_injective h i j hij

private theorem frameCube_bijective {a b c d : Fin 8} (h : IsFrame a b c d) :
    Function.Bijective (frameCube (n := n) a b c d) := by
  refine Finite.injective_iff_bijective.mp fun p q hpq ↦ eq_of_cubePoint_eq fun j ↦ ?_
  obtain ⟨i, rfl⟩ := (frameMap_bijective h).2 j
  rw [cubePoint_frameMap, cubePoint_frameMap, hpq]

/-! ### Amplitudes and box weights -/

/-- The amplitude `∑_c ∏ j, U j (c j) (l j)` of the labels `l`, summed over all cubes `c`. -/
def cubeAmplitude (U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (l : Fin 8 → Fin n → ZMod 2) : ℂ :=
  ∑ p : Fin 4 → Fin n → ZMod 2, ∏ j, U j (cubePoint p j) (l j)

/-- The sum of the squared moduli of the amplitudes over the labels `l j ∈ L j`. -/
def boxWeight (U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (L : Fin 8 → Finset (Fin n → ZMod 2)) : ℝ :=
  ∑ l ∈ Fintype.piFinset L, Complex.normSq (cubeAmplitude U l)

theorem boxWeight_nonneg (U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (L : Fin 8 → Finset (Fin n → ZMod 2)) : 0 ≤ boxWeight U L :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

theorem boxWeight_mono (U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    {L L' : Fin 8 → Finset (Fin n → ZMod 2)} (h : ∀ j, L j ⊆ L' j) :
    boxWeight U L ≤ boxWeight U L' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Fintype.piFinset_subset _ _ h)
    fun _ _ _ ↦ Complex.normSq_nonneg _

/-- Amplitudes are covariant under affine maps of the vertices. -/
theorem cubeAmplitude_comp_frameMap {a b c d : Fin 8} (h : IsFrame a b c d)
    (U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (l : Fin 8 → Fin n → ZMod 2) :
    cubeAmplitude (U ∘ frameMap a b c d) (l ∘ frameMap a b c d) = cubeAmplitude U l := by
  unfold cubeAmplitude
  rw [← (Equiv.ofBijective _ (frameCube_bijective h)).sum_comp fun p ↦
    ∏ j, (U ∘ frameMap a b c d) j (cubePoint p j) ((l ∘ frameMap a b c d) j)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← (Equiv.ofBijective _ (frameMap_bijective h)).prod_comp fun j ↦
    U j (cubePoint p j) (l j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, Equiv.ofBijective_apply, cubePoint_frameMap]

theorem boxWeight_comp_frameMap {a b c d : Fin 8} (h : IsFrame a b c d)
    (U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (L : Fin 8 → Finset (Fin n → ZMod 2)) :
    boxWeight (U ∘ frameMap a b c d) (L ∘ frameMap a b c d) = boxWeight U L := by
  let e := Equiv.ofBijective _ (frameMap_bijective h)
  unfold boxWeight
  symm
  refine Finset.sum_equiv (e.arrowCongr (Equiv.refl _)).symm (fun l ↦ ?_) fun l _ ↦ ?_
  · simp only [Fintype.mem_piFinset]
    exact e.forall_congr_right.symm
  · exact congrArg _ (cubeAmplitude_comp_frameMap h U l).symm

/-- The matrix `∑_{l ∈ L} U a l * conj (U b l)`. -/
private def boxKernel (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (L : Finset (Fin n → ZMod 2)) (a b : Fin n → ZMod 2) : ℂ :=
  ∑ l ∈ L, U a l * conj (U b l)

private theorem boxKernel_univ {U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) (a b : Fin n → ZMod 2) :
    boxKernel U Finset.univ a b = if a = b then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) a) b
  unfold boxKernel
  simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose] using this

private theorem sum_boxKernel {U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) (L : Finset (Fin n → ZMod 2)) :
    ∑ a, boxKernel U L a a = L.card := by
  unfold boxKernel
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) l) l
  simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose, mul_comm] using this

private theorem boxWeight_eq (U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (L : Fin 8 → Finset (Fin n → ZMod 2)) :
    (boxWeight U L : ℂ) = ∑ p : Fin 4 → Fin n → ZMod 2, ∑ q : Fin 4 → Fin n → ZMod 2,
      ∏ j, boxKernel (U j) (L j) (cubePoint p j) (cubePoint q j) := by
  simp only [boxKernel, Finset.prod_univ_sum, boxWeight, Complex.ofReal_sum]
  have h (l : Fin 8 → Fin n → ZMod 2) : ((Complex.normSq (cubeAmplitude U l) : ℝ) : ℂ) =
      ∑ p : Fin 4 → Fin n → ZMod 2, ∑ q : Fin 4 → Fin n → ZMod 2,
        ∏ j, (U j (cubePoint p j) (l j) * conj (U j (cubePoint q j) (l j))) := by
    rw [← Complex.mul_conj, cubeAmplitude, map_sum, Finset.sum_mul_sum]
    simp only [map_prod, Finset.prod_mul_distrib]
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm

private theorem add_add_self (x y : Fin n → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, add_self, zero_add]

/-- The cubes are parametrized by their points at the vertices `0, 1, 2, 4`. -/
private def cornerEquiv : (Fin 4 → Fin n → ZMod 2) ≃ (Fin 4 → Fin n → ZMod 2) where
  toFun p := ![p 0, p 0 + p 1, p 0 + p 2, p 0 + p 3]
  invFun p := ![p 0, p 0 + p 1, p 0 + p 2, p 0 + p 3]
  left_inv p := by funext k; fin_cases k <;> simp [add_add_self]
  right_inv p := by funext k; fin_cases k <;> simp [add_add_self]

private theorem sum_prod_corner (T₀ T₁ T₂ T₃ : (Fin n → ZMod 2) → ℂ) :
    ∑ p : Fin 4 → Fin n → ZMod 2, T₀ (cubePoint p 0) * T₁ (cubePoint p 1) *
      T₂ (cubePoint p 2) * T₃ (cubePoint p 4) =
    (∑ a, T₀ a) * (∑ a, T₁ a) * (∑ a, T₂ a) * ∑ a, T₃ a := by
  have h : (∑ a, T₀ a) * (∑ a, T₁ a) * (∑ a, T₂ a) * ∑ a, T₃ a =
      ∏ k, ∑ a, (![T₀, T₁, T₂, T₃] : Fin 4 → (Fin n → ZMod 2) → ℂ) k a := by
    rw [Fin.prod_univ_four]; rfl
  rw [h, Finset.prod_univ_sum, Fintype.piFinset_univ,
    ← cornerEquiv.sum_comp fun x ↦ ∏ k, (![T₀, T₁, T₂, T₃] : Fin 4 → (Fin n → ZMod 2) → ℂ) k (x k)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fin.prod_univ_four, cubePoint_zero, cubePoint_one, cubePoint_two, cubePoint_four]
  rfl

private theorem boxWeight_corner {U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)
    {L : Fin 8 → Finset (Fin n → ZMod 2)} (h3 : L 3 = Finset.univ) (h5 : L 5 = Finset.univ)
    (h6 : L 6 = Finset.univ) (h7 : L 7 = Finset.univ) :
    boxWeight U L = (L 0).card * (L 1).card * (L 2).card * (L 4).card := by
  have key (p : Fin 4 → Fin n → ZMod 2) : ∑ q : Fin 4 → Fin n → ZMod 2,
      ∏ j, boxKernel (U j) (L j) (cubePoint p j) (cubePoint q j) =
      boxKernel (U 0) (L 0) (cubePoint p 0) (cubePoint p 0) *
        boxKernel (U 1) (L 1) (cubePoint p 1) (cubePoint p 1) *
        boxKernel (U 2) (L 2) (cubePoint p 2) (cubePoint p 2) *
        boxKernel (U 4) (L 4) (cubePoint p 4) (cubePoint p 4) := by
    rw [Finset.sum_eq_single p]
    · rw [Fin.prod_univ_eight, h3, h5, h6, h7]
      simp only [boxKernel_univ (hU _), ite_true]
      ring
    · intro q _ hq
      rw [Fin.prod_univ_eight, h3, h5, h6, h7]
      simp only [boxKernel_univ (hU _)]
      by_contra hne
      refine hq ?_
      have e3 : cubePoint p 3 = cubePoint q 3 := by by_contra hc; simp [hc] at hne
      have e5 : cubePoint p 5 = cubePoint q 5 := by by_contra hc; simp [hc] at hne
      have e6 : cubePoint p 6 = cubePoint q 6 := by by_contra hc; simp [hc] at hne
      have e7 : cubePoint p 7 = cubePoint q 7 := by by_contra hc; simp [hc] at hne
      rw [cubePoint_three, cubePoint_three] at e3
      rw [cubePoint_five, cubePoint_five] at e5
      rw [cubePoint_six, cubePoint_six] at e6
      rw [cubePoint_seven, cubePoint_seven] at e7
      have w : p 3 = q 3 := by rw [e3] at e7; exact add_left_cancel e7
      have v : p 2 = q 2 := by
        rw [show p 0 + p 1 + p 2 + p 3 = (p 0 + p 1 + p 3) + p 2 by abel,
          show q 0 + q 1 + q 2 + q 3 = (q 0 + q 1 + q 3) + q 2 by abel, e5] at e7
        exact add_left_cancel e7
      have u : p 1 = q 1 := by
        rw [show p 0 + p 1 + p 2 + p 3 = (p 0 + p 2 + p 3) + p 1 by abel,
          show q 0 + q 1 + q 2 + q 3 = (q 0 + q 2 + q 3) + q 1 by abel, e6] at e7
        exact add_left_cancel e7
      have x : p 0 = q 0 := by rw [u, v] at e3; exact add_right_cancel (add_right_cancel e3)
      funext k
      fin_cases k
      exacts [x.symm, u.symm, v.symm, w.symm]
    · simp
  have h := boxWeight_eq U L
  simp only [key] at h
  rw [sum_prod_corner (fun a ↦ boxKernel (U 0) (L 0) a a) (fun a ↦ boxKernel (U 1) (L 1) a a)
    (fun a ↦ boxKernel (U 2) (L 2) a a) (fun a ↦ boxKernel (U 4) (L 4) a a)] at h
  simp only [sum_boxKernel (hU _)] at h
  exact_mod_cast h

/-- **The marginal at four vertices outside a plane.** If the labels are unrestricted at the four
other vertices, the box weight is the product of the numbers of labels. -/
theorem boxWeight_frame {U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) {a b c d : Fin 8}
    (h : IsFrame a b c d) {L : Fin 8 → Finset (Fin n → ZMod 2)}
    (hL : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ d → L j = Finset.univ) :
    boxWeight U L = (L a).card * (L b).card * (L c).card * (L d).card := by
  obtain ⟨h0, h1, h2, h4, -⟩ := frameMap_values a b c d
  have hne (i j : Fin 8) (hij : i ≠ j) : frameMap a b c d i ≠ frameMap a b c d j :=
    fun he ↦ hij (frameMap_injective h i j he)
  have huniv (i : Fin 8) (i0 : i ≠ 0) (i1 : i ≠ 1) (i2 : i ≠ 2) (i4 : i ≠ 4) :
      (L ∘ frameMap a b c d) i = Finset.univ :=
    hL _ (fun e ↦ hne i 0 i0 (e.trans h0.symm)) (fun e ↦ hne i 1 i1 (e.trans h1.symm))
      (fun e ↦ hne i 2 i2 (e.trans h2.symm)) (fun e ↦ hne i 4 i4 (e.trans h4.symm))
  rw [← boxWeight_comp_frameMap h, boxWeight_corner (U := U ∘ frameMap a b c d) (fun j ↦ hU _)
    (huniv 3 (by decide) (by decide) (by decide) (by decide))
    (huniv 5 (by decide) (by decide) (by decide) (by decide))
    (huniv 6 (by decide) (by decide) (by decide) (by decide))
    (huniv 7 (by decide) (by decide) (by decide) (by decide))]
  simp only [Function.comp_apply, h0, h1, h2, h4]

/-- Translating the side `w` does not change the points `0, 1, 2, 3` of a cube. -/
private theorem boxWeight_corner_plane
    {U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)
    {L L' : Fin 8 → Finset (Fin n → ZMod 2)} (h5 : L 5 = Finset.univ)
    (h6 : L 6 = Finset.univ) (h7 : L 7 = Finset.univ) (h4' : L' 4 = Finset.univ)
    (h : ∀ j, j ≠ 4 → L' j = L j) :
    boxWeight U L * 2 ^ n = (L 4).card * boxWeight U L' := by
  let g (p q : Fin 4 → Fin n → ZMod 2) : ℂ :=
    boxKernel (U 0) (L 0) (cubePoint p 0) (cubePoint q 0) *
      boxKernel (U 1) (L 1) (cubePoint p 1) (cubePoint q 1) *
      boxKernel (U 2) (L 2) (cubePoint p 2) (cubePoint q 2) *
      boxKernel (U 3) (L 3) (cubePoint p 3) (cubePoint q 3) *
      (if cubePoint p 5 = cubePoint q 5 then 1 else 0) *
      (if cubePoint p 6 = cubePoint q 6 then 1 else 0) *
      (if cubePoint p 7 = cubePoint q 7 then 1 else 0)
  have hg (p q : Fin 4 → Fin n → ZMod 2) (hne : cubePoint p 4 ≠ cubePoint q 4) : g p q = 0 := by
    by_contra hc
    refine hne ?_
    have e5 : cubePoint p 5 = cubePoint q 5 := by by_contra hc'; simp [g, hc'] at hc
    have e6 : cubePoint p 6 = cubePoint q 6 := by by_contra hc'; simp [g, hc'] at hc
    have e7 : cubePoint p 7 = cubePoint q 7 := by by_contra hc'; simp [g, hc'] at hc
    have e4 (r : Fin 4 → Fin n → ZMod 2) :
        cubePoint r 4 = cubePoint r 5 + cubePoint r 6 + cubePoint r 7 := by
      rw [cubePoint_four, cubePoint_five, cubePoint_six, cubePoint_seven,
        show r 0 + r 1 + r 3 + (r 0 + r 2 + r 3) + (r 0 + r 1 + r 2 + r 3) =
          (r 0 + r 0) + (r 1 + r 1) + (r 2 + r 2) + (r 3 + r 3) + (r 0 + r 3) by abel]
      simp only [add_self, zero_add]
    rw [e4 p, e4 q, e5, e6, e7]
  have hbox (M : Fin 8 → Finset (Fin n → ZMod 2)) (hM : ∀ j, j ≠ 4 → M j = L j) :
      (boxWeight U M : ℂ) = ∑ p : Fin 4 → Fin n → ZMod 2, ∑ q : Fin 4 → Fin n → ZMod 2,
        g p q * boxKernel (U 4) (M 4) (cubePoint p 4) (cubePoint p 4) := by
    rw [boxWeight_eq]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have h1 : ∏ j, boxKernel (U j) (M j) (cubePoint p j) (cubePoint q j) =
        g p q * boxKernel (U 4) (M 4) (cubePoint p 4) (cubePoint q 4) := by
      rw [Fin.prod_univ_eight, hM 0 (by decide), hM 1 (by decide), hM 2 (by decide),
        hM 3 (by decide), hM 5 (by decide), hM 6 (by decide), hM 7 (by decide), h5, h6, h7]
      simp only [boxKernel_univ (hU _), g]
      ring
    rw [h1]
    by_cases he : cubePoint p 4 = cubePoint q 4
    · rw [he]
    · rw [hg p q he, zero_mul, zero_mul]
  have hshift (t : Fin n → ZMod 2) (κ : (Fin n → ZMod 2) → ℂ) :
      ∑ p : Fin 4 → Fin n → ZMod 2, ∑ q : Fin 4 → Fin n → ZMod 2, g p q * κ (cubePoint p 4) =
      ∑ p : Fin 4 → Fin n → ZMod 2, ∑ q : Fin 4 → Fin n → ZMod 2,
        g p q * κ (cubePoint p 4 + t) := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single 3 t : Fin 4 → Fin n → ZMod 2))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single 3 t : Fin 4 → Fin n → ZMod 2))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hp (r : Fin 4 → Fin n → ZMod 2) (j : Fin 8) :
        cubePoint (r + Pi.single 3 t) j = cubePoint r j + vertexBit j 2 • t := by
      simp only [cubePoint_eq, Pi.add_apply, Pi.single_apply]
      simp [smul_add, add_assoc]
    simp only [Equiv.coe_addRight, g, hp, add_left_inj, show vertexBit 0 2 = 0 by decide,
      show vertexBit 1 2 = 0 by decide, show vertexBit 2 2 = 0 by decide,
      show vertexBit 3 2 = 0 by decide, show vertexBit 4 2 = 1 by decide, zero_smul, one_smul,
      add_zero]
  have hcard : (Fintype.card (Fin n → ZMod 2) : ℂ) = 2 ^ n := by simp [ZMod.card]
  have hsum : (boxWeight U L : ℂ) * 2 ^ n = (L 4).card * boxWeight U L' := by
    rw [hbox L fun _ _ ↦ rfl, hbox L' h, h4']
    simp only [boxKernel_univ (hU _), ite_true, mul_one]
    rw [← hcard, ← nsmul_eq_mul', ← Finset.card_univ, ← Finset.sum_const]
    rw [Finset.sum_congr rfl fun t _ ↦ hshift t fun a ↦ boxKernel (U 4) (L 4) a a]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, mul_comm, ← sum_boxKernel (hU 4) (L 4)]
    congr 1
    exact Equiv.sum_comp (Equiv.addLeft (cubePoint p 4)) fun a ↦ boxKernel (U 4) (L 4) a a
  exact_mod_cast hsum

/-- **The marginal at a plane and one more vertex.** Let `L j` be unrestricted at the three
vertices other than `a, b, c`, the fourth vertex of their plane, and `d`. Then the box weight is
the box weight without the restriction at `d`, times the fraction of labels allowed at `d`. -/
theorem boxWeight_plane_add_vertex
    {U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) {a b c d : Fin 8}
    (h : IsFrame a b c d) {L L' : Fin 8 → Finset (Fin n → ZMod 2)}
    (hL : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ planeVertex a b c → j ≠ d → L j = Finset.univ)
    (hd : L' d = Finset.univ) (hL' : ∀ j, j ≠ d → L' j = L j) :
    boxWeight U L * 2 ^ n = (L d).card * boxWeight U L' := by
  obtain ⟨h0, h1, h2, h4, h3⟩ := frameMap_values a b c d
  have hne (i j : Fin 8) (hij : i ≠ j) : frameMap a b c d i ≠ frameMap a b c d j :=
    fun he ↦ hij (frameMap_injective h i j he)
  have huniv (i : Fin 8) (i0 : i ≠ 0) (i1 : i ≠ 1) (i2 : i ≠ 2) (i3 : i ≠ 3) (i4 : i ≠ 4) :
      (L ∘ frameMap a b c d) i = Finset.univ :=
    hL _ (fun e ↦ hne i 0 i0 (e.trans h0.symm)) (fun e ↦ hne i 1 i1 (e.trans h1.symm))
      (fun e ↦ hne i 2 i2 (e.trans h2.symm)) (fun e ↦ hne i 3 i3 (e.trans h3.symm))
      (fun e ↦ hne i 4 i4 (e.trans h4.symm))
  rw [← boxWeight_comp_frameMap h U L, ← boxWeight_comp_frameMap h U L',
    boxWeight_corner_plane (U := U ∘ frameMap a b c d) (L' := L' ∘ frameMap a b c d) (fun j ↦ hU _)
    (huniv 5 (by decide) (by decide) (by decide) (by decide) (by decide))
    (huniv 6 (by decide) (by decide) (by decide) (by decide) (by decide))
    (huniv 7 (by decide) (by decide) (by decide) (by decide) (by decide))
    (by rw [Function.comp_apply, h4, hd])
    (fun j hj ↦ hL' _ fun e ↦ hne j 4 hj (e.trans h4.symm))]
  simp only [Function.comp_apply, h4]

end StabilizerEntropy
