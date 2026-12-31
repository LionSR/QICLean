/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Representation.StabilizerGraph.LocalClifford
public import QICLean.Entropy.MultiEntropy.RenyiTwoPhase

/-!
# States stabilized by the Pauli strings of a graph

Let `Γ` be the adjacency matrix of a graph on the qubits `V`. A nonzero vector `f` that is an
eigenvector of `X^a Z^{Γ a}` for every binary vector `a` is, up to a scalar, the graph state
multiplied by the signs `(-1)^{c · x}` of a Pauli string `Z^c`: the eigenvalue equation at
`x = 0` gives `f(a) = λ(a) f(0)`, and `μ(a) = λ(a) (-1)^{φ(a)}` is a character of `F_2^V`.

## Main results

* `StabilizerGraph.eq_smul_graphState_of_isEigen` — the identification.
* `StabilizerGraph.piKronecker_zSign_mulVec` — the signs `(-1)^{c · x}` as a product of
  single-qubit diagonal unitaries.
-/

@[expose] public section

open Finset Matrix StabilizerPolytope MultiEntropy MultiEntropy.RenyiTwo
open scoped BigOperators

namespace StabilizerGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

omit [DecidableEq V] [LinearOrder V] in
theorem bitSign_dotProduct_add (c x y : V → ZMod 2) :
    bitSign (c ⬝ᵥ (x + y)) = bitSign (c ⬝ᵥ x) * bitSign (c ⬝ᵥ y) := by
  rw [dotProduct_add, bitSign_add]

omit [DecidableEq V] [LinearOrder V] in
/-- A function `μ : F_2^V → ℂ` with `μ(0) = 1` and `μ(x + y) = μ(x) μ(y)` is `(-1)^{c · x}`. -/
theorem exists_eq_bitSign_of_mul {μ : (V → ZMod 2) → ℂ} (h0 : μ 0 = 1)
    (hmul : ∀ x y, μ (x + y) = μ x * μ y) : ∃ c : V → ZMod 2, ∀ x, μ x = bitSign (c ⬝ᵥ x) := by
  classical
  have hsq (v : V) : μ (Pi.single v 1) = 1 ∨ μ (Pi.single v 1) = -1 := by
    have h := hmul (Pi.single v 1) (Pi.single v 1)
    rw [show (Pi.single v 1 : V → ZMod 2) + Pi.single v 1 = 0 from
      funext fun u ↦ CharTwo.add_self_eq_zero _, h0] at h
    have : (μ (Pi.single v 1) - 1) * (μ (Pi.single v 1) + 1) = 0 := by
      linear_combination -h
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  let c : V → ZMod 2 := fun v ↦ if μ (Pi.single v 1) = 1 then 0 else 1
  have hsingle (v : V) (t : ZMod 2) : μ (Pi.single v t) = bitSign (c v * t) := by
    rcases ZMod.eq_zero_or_one t with rfl | rfl
    · simp [h0]
    · simp only [c, mul_one]
      rcases hsq v with h | h
      · simp [h]
      · simp [h, show (-1 : ℂ) ≠ 1 by norm_num]
  refine ⟨c, fun x ↦ ?_⟩
  have hx : x = ∑ v, Pi.single v (x v) := (Finset.univ_sum_single x).symm
  have hprod (s : Finset V) : μ (∑ v ∈ s, Pi.single v (x v)) = ∏ v ∈ s, bitSign (c v * x v) := by
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert v s hv ih => rw [Finset.sum_insert hv, hmul, ih, hsingle, Finset.prod_insert hv]
  rw [hx, hprod, ← bitSign_sum]
  congr 1
  simp [dotProduct, Finset.sum_apply, Pi.single_apply]

/-- **The identification.** A nonzero vector that is an eigenvector of `X^a Z^{Γ a}` for every `a`
is a multiple of `x ↦ (-1)^{c · x} ψ_G(x)` for some `c`. -/
theorem eq_smul_graphState_of_isEigen {f : (V → ZMod 2) → ℂ} (hf0 : f ≠ 0)
    (hf : ∀ a, IsEigen f (a, adjApply G a)) :
    ∃ (κ : ℂ) (c : V → ZMod 2), f = κ • fun x ↦ bitSign (c ⬝ᵥ x) * graphState G x := by
  choose lam hlam using hf
  -- the eigenvalue equation at `x`
  have hE (a x : V → ZMod 2) : bitSign (adjApply G a ⬝ᵥ x) * f (x + a) = lam a * f x := by
    have := congrFun (hlam a) x
    rw [pauliString_mulVec, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, dotProduct_add, bitSign_add]
    have h0 : adjApply G a ⬝ᵥ a = 0 := by
      rw [dotProduct_comm, ← adjDot_self G a, adjDot_eq]; rfl
    rw [h0, bitSign_zero, mul_one]
  have hfa (a : V → ZMod 2) : f a = lam a * f 0 := by
    have := hE a 0
    simpa using this
  have hf00 : f 0 ≠ 0 := by
    intro h
    exact hf0 (funext fun a ↦ by rw [hfa, h, mul_zero]; rfl)
  have hlam0 : lam 0 = 1 := by
    have := hfa 0
    exact (mul_eq_right₀ hf00).mp this.symm
  have hlam (x a : V → ZMod 2) :
      lam (x + a) = bitSign (adjApply G a ⬝ᵥ x) * lam a * lam x := by
    have := hE a x
    rw [hfa, hfa x] at this
    have h2 : bitSign (adjApply G a ⬝ᵥ x) * lam (x + a) = lam a * lam x :=
      mul_right_cancel₀ hf00 (by linear_combination this)
    have hs := bitSign_mul_self (adjApply G a ⬝ᵥ x)
    linear_combination (bitSign (adjApply G a ⬝ᵥ x)) * h2 - lam (x + a) * hs
  let μ : (V → ZMod 2) → ℂ := fun x ↦ lam x * bitSign (graphPhase G x)
  have hμ0 : μ 0 = 1 := by simp [μ, hlam0, graphPhase_zero]
  have hμ (x a : V → ZMod 2) : μ (x + a) = μ x * μ a := by
    simp only [μ, hlam, graphPhase_add, bitSign_add]
    have : (∑ u, ∑ v, if G.Adj u v then x u * a v else 0) = adjApply G a ⬝ᵥ x := by
      rw [dotProduct_comm]; exact adjDot_eq G x a
    rw [this]
    have hs := bitSign_mul_self (adjApply G a ⬝ᵥ x)
    linear_combination (lam a * lam x * bitSign (graphPhase G x) * bitSign (graphPhase G a)) * hs
  obtain ⟨c, hc⟩ := exists_eq_bitSign_of_mul hμ0 hμ
  refine ⟨f 0 / ((√(1 / 2) : ℝ) : ℂ) ^ Fintype.card V, c, funext fun x ↦ ?_⟩
  have hs : ((√(1 / 2) : ℝ) : ℂ) ^ Fintype.card V ≠ 0 := by
    refine pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ?_)
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hlx : lam x = bitSign (c ⬝ᵥ x) * bitSign (graphPhase G x) := by
    have := hc x
    simp only [μ] at this
    rw [← this, mul_assoc, bitSign_mul_self, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, graphState]
  rw [hfa, hlx]
  field_simp

/-- The diagonal single-qubit unitary `Z^{c_v}`. -/
def zSign (c : V → ZMod 2) (v : V) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  diagonal fun t ↦ bitSign (c v * t)

omit [LinearOrder V] in
theorem piKronecker_zSign_mulVec (c : V → ZMod 2) (g : (V → ZMod 2) → ℂ) :
    piKronecker (zSign c) *ᵥ g = fun x ↦ bitSign (c ⬝ᵥ x) * g x := by
  unfold zSign
  rw [piKronecker_diagonal]
  funext x
  rw [mulVec_diagonal, ← bitSign_sum]
  rfl

omit [Fintype V] [DecidableEq V] [LinearOrder V] in
theorem zSign_unitary (c : V → ZMod 2) (v : V) : (zSign c v)ᴴ * zSign c v = 1 := by
  unfold zSign
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext t
  simp [star_bitSign, bitSign_mul_self]

end StabilizerGraph
