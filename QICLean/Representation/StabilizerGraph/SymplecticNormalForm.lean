/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.SetTheory.Cardinal.Finite
public import QICLean.Init.EmptyIndex
import Mathlib.Tactic.Ring

/-!
# The binary symplectic normal form of a Lagrangian subgroup

A Pauli string on the qubits `V` is labelled by a pair `(a, b)` of binary vectors (`X^a Z^b`). Two
labels have the symplectic product `a · b' + b · a'`. Let `L` be a subgroup of labels on which the
symplectic product vanishes, with `2^{|V|}` elements, as for the labels of the stabilizers of a
stabilizer state. Then for some set `T` of qubits, exchanging `a_v` and `b_v` for `v ∈ T` (a
Hadamard gate on these qubits) makes the projection `(a, b) ↦ a` a bijection from `L` onto all
binary vectors. This is the first step of the reduction of stabilizer states to graph states by
local Clifford unitaries (M. Van den Nest, J. Dehaene, B. De Moor, *Graphical description of the
action of local Clifford transformations on graph states*, Phys. Rev. A 69, 022316 (2004),
arXiv:quant-ph/0308151, Theorem 1).

The set `T` is chosen from the stabilizers of the form `Z^b`: it is a set of coordinates on which
these `b` are determined, of minimal size, so that their restrictions to `T` are all binary vectors
on `T`.

## Main definitions

* `StabilizerGraph.symp` — the symplectic product of two labels.
* `StabilizerGraph.hadamardTwist` — the exchange of `a_v` and `b_v` on the qubits of `T`.

## Main results

* `StabilizerGraph.exists_restrict_bijective` — a subgroup of binary vectors is determined, and
  attains every value, on a suitable set of coordinates.
* `StabilizerGraph.exists_twist_bijective` — the normal form.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace StabilizerGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The symplectic product `a · b' + b · a'` of two Pauli labels. -/
def symp (x y : (V → ZMod 2) × (V → ZMod 2)) : ZMod 2 :=
  x.fst ⬝ᵥ y.snd + x.snd ⬝ᵥ y.fst

/-- The exchange of `a_v` and `b_v` for the qubits `v ∈ T`. -/
def hadamardTwist (T : Finset V) (x : (V → ZMod 2) × (V → ZMod 2)) :
    (V → ZMod 2) × (V → ZMod 2) :=
  (fun v ↦ if v ∈ T then x.snd v else x.fst v, fun v ↦ if v ∈ T then x.fst v else x.snd v)

omit [Fintype V] in
theorem hadamardTwist_add (T : Finset V) (x y : (V → ZMod 2) × (V → ZMod 2)) :
    hadamardTwist T (x + y) = hadamardTwist T x + hadamardTwist T y := by
  ext v <;> by_cases hv : v ∈ T <;> simp [hadamardTwist, hv]

omit [DecidableEq V] in
theorem symp_comm (x y : (V → ZMod 2) × (V → ZMod 2)) : symp x y = symp y x := by
  simp only [symp, dotProduct_comm x.fst, dotProduct_comm x.snd, add_comm]

/-- The exchange preserves the symplectic product. -/
theorem symp_hadamardTwist (T : Finset V) (x y : (V → ZMod 2) × (V → ZMod 2)) :
    symp (hadamardTwist T x) (hadamardTwist T y) = symp x y := by
  simp only [symp, hadamardTwist, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ T
  · simp only [hv, ite_true]; ring
  · simp only [hv, ite_false]

/-- The restriction of a binary vector to a set of coordinates. -/
def restrict (T : Finset V) (z : V → ZMod 2) : T → ZMod 2 := fun t ↦ z t

omit [Fintype V] [DecidableEq V] in
/-- **Information sets.** For every subgroup `Z` of binary vectors there is a set `T` of
coordinates such that the restriction to `T` is a bijection from `Z` onto all vectors on `T`. -/
theorem exists_restrict_bijective [Finite V] (Z : AddSubgroup (V → ZMod 2)) :
    ∃ T : Finset V, Function.Bijective (fun z : Z ↦ restrict T z.val) := by
  classical
  have := Fintype.ofFinite V
  let good : Finset (Finset V) :=
    univ.filter fun T ↦ Function.Injective (fun z : Z ↦ restrict T z.val)
  have hgood : (univ : Finset V) ∈ good := by
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    intro z w h
    exact Subtype.ext (funext fun v ↦ congrFun h ⟨v, Finset.mem_univ v⟩)
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image good Finset.card ⟨_, hgood⟩
  have hinj : Function.Injective (fun z : Z ↦ restrict T z.val) := by
    simpa [good] using hT
  refine ⟨T, hinj, ?_⟩
  -- every coordinate of `T` carries a vector of `Z` that is the unit vector on `T`
  have hunit (t : T) : ∃ z ∈ Z, restrict T z = Pi.single t 1 := by
    have hnot : ¬ Function.Injective (fun z : Z ↦ restrict (T.erase t) z.val) := by
      intro h
      have := hmin (T.erase t) (by simpa [good] using h)
      exact absurd this (not_le.mpr (Finset.card_erase_lt_of_mem t.property))
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨z₁, z₂, h, hne⟩ := hnot
    refine ⟨z₁.val - z₂.val, Z.sub_mem z₁.property z₂.property, funext fun s ↦ ?_⟩
    by_cases hs : s = t
    · subst hs
      have hdiff : restrict T (z₁.val - z₂.val) ≠ 0 := by
        intro h0
        apply hne
        apply hinj
        funext u
        have := congrFun h0 u
        simpa [restrict, sub_eq_zero] using this
      have hzero (u : T) (hu : u ≠ s) : (z₁.val - z₂.val) u = 0 := by
        have := congrFun h ⟨u, Finset.mem_erase.mpr ⟨fun e ↦ hu (Subtype.ext e), u.property⟩⟩
        simpa [restrict, sub_eq_zero] using this
      have hval : (z₁.val - z₂.val) s ≠ 0 := by
        intro h0
        apply hdiff
        funext u
        by_cases hu : u = s
        · subst hu; exact h0
        · exact hzero u hu
      have h2 (x : ZMod 2) : x ≠ 0 → x = 1 := by revert x; decide
      simpa [restrict] using h2 _ hval
    · have := congrFun h ⟨s, Finset.mem_erase.mpr ⟨fun e ↦ hs (Subtype.ext e), s.property⟩⟩
      simp only [restrict] at this ⊢
      rw [Pi.single_eq_of_ne hs, Pi.sub_apply, this, sub_self]
  choose zt hzt hzt' using hunit
  intro f
  refine ⟨⟨∑ t : T, (f t).val • zt t, Z.sum_mem fun t _ ↦ Z.nsmul_mem (hzt t) _⟩, ?_⟩
  funext s
  have h (t : T) : ((f t).val • zt t : V → ZMod 2) s = if t = s then f t else 0 := by
    have := congrFun (hzt' t) s
    simp only [restrict] at this
    rw [Pi.smul_apply, this, nsmul_eq_mul]
    by_cases hts : t = s
    · subst hts; simp
    · simp [hts]
  simp only [restrict, Finset.sum_apply, h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The labels `Z^b` of a subgroup of labels. -/
def zPart (L : AddSubgroup ((V → ZMod 2) × (V → ZMod 2))) : AddSubgroup (V → ZMod 2) :=
  L.comap (AddMonoidHom.inr (V → ZMod 2) (V → ZMod 2))

/-- **The binary symplectic normal form.** For an isotropic subgroup `L` of labels with
`2^{|V|}` elements there is a set `T` of qubits such that, after the exchange on `T`, the projection
to the `X` part is a bijection from `L` onto all binary vectors. -/
theorem exists_twist_bijective (L : AddSubgroup ((V → ZMod 2) × (V → ZMod 2)))
    (hiso : ∀ x ∈ L, ∀ y ∈ L, symp x y = 0) (hcard : Nat.card L = 2 ^ Fintype.card V) :
    ∃ T : Finset V, Function.Bijective (fun x : L ↦ (hadamardTwist T x.val).fst) := by
  classical
  obtain ⟨T, hTinj, hTsurj⟩ := exists_restrict_bijective (zPart L)
  refine ⟨T, ?_⟩
  have hinj : Function.Injective (fun x : L ↦ (hadamardTwist T x.val).fst) := by
    intro x y hxy
    -- the difference `w = x - y` has vanishing twisted `X` part
    set w := x.val - y.val with hw
    have hwL : w ∈ L := L.sub_mem x.property y.property
    have h0 (v : V) : (hadamardTwist T w).fst v = 0 := by
      have := congrFun hxy v
      simp only [hadamardTwist] at this ⊢
      by_cases hv : v ∈ T <;> simp only [hv, ite_true, ite_false] at this <;>
        simp [hv, w, this]
    -- the `X` part of `w` vanishes, testing against the `Z^b` stabilizers that are unit on `T`
    have ha : w.fst = 0 := by
      funext v
      by_cases hv : v ∈ T
      · obtain ⟨⟨z, hz⟩, hzv⟩ := hTsurj (Pi.single ⟨v, hv⟩ 1)
        have hs := hiso w hwL (0, z) hz
        have hsum : w.fst ⬝ᵥ z = w.fst v := by
          rw [dotProduct, Finset.sum_eq_single v]
          · have := congrFun hzv ⟨v, hv⟩
            simp only [restrict] at this
            rw [this, Pi.single_eq_same, mul_one]
          · intro u _ huv
            by_cases hu : u ∈ T
            · have := congrFun hzv ⟨u, hu⟩
              simp only [restrict] at this
              rw [this, Pi.single_eq_of_ne (fun e ↦ huv (congrArg Subtype.val e)), mul_zero]
            · have := h0 u
              simp only [hadamardTwist, hu, ite_false] at this
              rw [this, zero_mul]
          · simp
        simpa [symp, hsum] using hs
      · have := h0 v
        simpa [hadamardTwist, hv] using this
    -- hence `w` is a `Z^b` stabilizer vanishing on `T`
    have hwz : w.snd ∈ zPart L := by
      change (0, w.snd) ∈ L
      have : w = (0, w.snd) := Prod.ext ha rfl
      exact this ▸ hwL
    have hb : w.snd = 0 := by
      have := hTinj (a₁ := ⟨w.snd, hwz⟩) (a₂ := 0) (funext fun t ↦ by
        have := h0 t
        simp only [hadamardTwist, t.property, ite_true] at this
        simpa [restrict] using this)
      exact congrArg Subtype.val this
    have : w = 0 := Prod.ext ha hb
    exact Subtype.ext (sub_eq_zero.mp this)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_fun, ZMod.card]

end StabilizerGraph
