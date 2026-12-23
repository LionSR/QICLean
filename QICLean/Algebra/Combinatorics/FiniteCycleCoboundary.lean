/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Coboundaries on a finite cycle

A product-one family of elements of a commutative group around a finite cycle is a coboundary:
one may choose vertex values so that each edge value is the ratio of consecutive vertex values.
This is the algebraic form of the phase telescoping in arXiv:1708.00029, Appendix A, lines
1093--1102.

Moved from TNLean, `TNLean/Algebra/FiniteCycleCoboundary.lean` at commit `49b78ed821`
(Apache-2.0). Changes: the declarations move from the namespace `TNLean.Algebra` to `Fin`, and
the `fin_` component of their names is dropped.

## Main results

* `Fin.exists_succ_coboundary_of_prod_eq_one`, `Fin.exists_cyclic_coboundary_of_prod_eq_one`:
  a product-one family on a finite cycle is a coboundary.
* `Fin.exists_complex_unit_cyclic_coboundary_of_prod_eq_one`: the same with unit-modulus
  complex vertex values.
-/

@[expose] public section

open scoped BigOperators

namespace Fin

variable {G : Type*} [CommGroup G]

private lemma prod_eq_partialProd_last {n : ℕ} (ψ : Fin n → G) :
    (∏ v : Fin n, ψ v) = Fin.partialProd ψ (Fin.last n) := by
  rw [← Fin.prod_ofFn]
  rw [Fin.partialProd]
  rw [List.take_of_length_le]
  simp

/-- A product-one family on a finite cycle is a multiplicative coboundary.

This is the group-valued version of the phase choice in arXiv:1708.00029,
Appendix A, lines 1093--1102.  The witness is
φ(k) = (κ₀ ··· κ_{k-1})⁻¹; hence κ_k = φ(k) · φ(k+1)⁻¹ for each
interior edge, and the hypothesis ∏ κ = 1 supplies the closing equation
κ(n) = φ(n) · φ(0)⁻¹ at the last vertex. -/
lemma exists_succ_coboundary_of_prod_eq_one {n : ℕ}
    (κ : Fin (n + 1) → G) (hprod : ∏ v : Fin (n + 1), κ v = 1) :
    ∃ φ : Fin (n + 1) → G,
      (∀ v : Fin n, κ v.castSucc = φ v.castSucc * (φ v.succ)⁻¹) ∧
      κ (Fin.last n) = φ (Fin.last n) * (φ 0)⁻¹ := by
  let ψ : Fin n → G := fun v => κ v.castSucc
  let φ : Fin (n + 1) → G := fun v => (Fin.partialProd ψ v)⁻¹
  refine ⟨φ, ?_, ?_⟩
  · intro v
    have hquot : (Fin.partialProd ψ v.castSucc)⁻¹ * Fin.partialProd ψ v.succ = ψ v :=
      Fin.partialProd_right_inv ψ v
    simpa [φ, ψ] using hquot.symm
  · have hsplit : (∏ v : Fin n, κ v.castSucc) * κ (Fin.last n) = 1 := by
      simpa [Fin.prod_univ_castSucc] using hprod
    have hpartial : (∏ v : Fin n, κ v.castSucc) =
        Fin.partialProd ψ (Fin.last n) := by
      simpa [ψ] using prod_eq_partialProd_last ψ
    have hlast : Fin.partialProd ψ (Fin.last n) * κ (Fin.last n) = 1 := by
      simpa [hpartial] using hsplit
    have hlast' : (Fin.partialProd ψ (Fin.last n))⁻¹ = κ (Fin.last n) := by
      calc
        (Fin.partialProd ψ (Fin.last n))⁻¹ =
            (Fin.partialProd ψ (Fin.last n))⁻¹ * 1 := by simp
        _ = (Fin.partialProd ψ (Fin.last n))⁻¹ *
            (Fin.partialProd ψ (Fin.last n) * κ (Fin.last n)) := by rw [hlast]
        _ = κ (Fin.last n) := by simp
    simp [φ, hlast']

/-- A product-one family on a nonempty finite cycle is a cyclic coboundary.

This is the same phase choice as `exists_succ_coboundary_of_prod_eq_one`,
rewritten in the cyclic notation used in arXiv:1708.00029, Appendix A, lines
1093--1102: after choosing vertex phases `φ`, every edge phase satisfies
`κ v = φ v * (φ (v + 1))⁻¹`. -/
lemma exists_cyclic_coboundary_of_prod_eq_one {m : ℕ} [NeZero m]
    (κ : Fin m → G) (hprod : ∏ v : Fin m, κ v = 1) :
    ∃ φ : Fin m → G, ∀ v : Fin m, κ v = φ v * (φ (v + 1))⁻¹ := by
  rcases m with _ | n
  · exact (NeZero.ne 0 rfl).elim
  obtain ⟨φ, hsucc, hlast⟩ := exists_succ_coboundary_of_prod_eq_one κ hprod
  refine ⟨φ, ?_⟩
  intro v
  rcases Fin.eq_castSucc_or_eq_last v with ⟨w, rfl⟩ | rfl
  · simpa using hsucc w
  · have hlast_add : (Fin.last n + 1 : Fin (n + 1)) = 0 := by
      ext
      simp
    simpa [hlast_add] using hlast

/-- A product-one family of complex phases on a nonempty finite cycle is a
cyclic coboundary by complex phases.

This is the complex-scalar form of the phase choice in arXiv:1708.00029,
Appendix A, lines 1093--1102.  If `κ_v` has unit modulus and `∏_v κ_v = 1`,
then one may choose unit-modulus vertex phases `φ_v` such that
`κ_v = φ_v · φ_{v+1}^{-1}` around the cycle. -/
lemma exists_complex_unit_cyclic_coboundary_of_prod_eq_one {m : ℕ} [NeZero m]
    (κ : Fin m → ℂ) (hκ : ∀ v : Fin m, ‖κ v‖ = 1)
    (hprod : ∏ v : Fin m, κ v = 1) :
    ∃ φ : Fin m → ℂ,
      (∀ v : Fin m, ‖φ v‖ = 1) ∧
      ∀ v : Fin m, κ v = φ v * (φ (v + 1))⁻¹ := by
  let κc : Fin m → Circle := fun v =>
    ⟨κ v, by simpa [Submonoid.unitSphere] using hκ v⟩
  have hprod_c : ∏ v : Fin m, κc v = 1 := by
    apply Circle.ext
    calc
      ((∏ v : Fin m, κc v : Circle) : ℂ) = ∏ v : Fin m, (κc v : ℂ) := by
        exact map_prod Circle.coeHom κc Finset.univ
      _ = ∏ v : Fin m, κ v := by
        simp [κc]
      _ = 1 := hprod
  obtain ⟨φc, hφc⟩ :=
    exists_cyclic_coboundary_of_prod_eq_one κc hprod_c
  refine ⟨fun v => (φc v : ℂ), fun v => Circle.norm_coe (φc v), ?_⟩
  intro v
  exact congrArg (fun z : Circle => (z : ℂ)) (hφc v)

/-- Shifted form of the finite-cycle phase choice.

This is the form used in arXiv:1708.00029, Appendix A, lines 1093--1102.  If the
comparison is indexed by an offset `q`, the same vertex phases satisfy the
coboundary equation at the shifted vertex `u + q`. -/
lemma exists_complex_unit_cyclic_coboundary_shift_of_prod_eq_one
    {m : ℕ} [NeZero m]
    (κ : Fin m → ℂ) (hκ : ∀ v : Fin m, ‖κ v‖ = 1)
    (hprod : ∏ v : Fin m, κ v = 1) (q : Fin m) :
    ∃ φ : Fin m → ℂ,
      (∀ v : Fin m, ‖φ v‖ = 1) ∧
      ∀ u : Fin m, κ (u + q) = φ (u + q) * (φ (u + q + 1))⁻¹ := by
  obtain ⟨φ, hφ_norm, hφ⟩ :=
    exists_complex_unit_cyclic_coboundary_of_prod_eq_one κ hκ hprod
  exact ⟨φ, hφ_norm, fun u => hφ (u + q)⟩

end Fin
