/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Finite monomial interpolation

Evaluation at finitely many complex points recovers the coefficients of any
polynomial with a prescribed finite monomial support. The points and scalar
recovery coefficients depend only on that support. The same witnesses therefore
recover coefficients in any complex vector space, including dependent families
of operators. One set of evaluation points also recovers every scalar-weighted
coefficient sum, with recovery coefficients chosen before the vector family.

**Local fix (interpolation):** The evaluated operator families in the source
need only span the coefficient-operator space. They need not form a basis when
the coefficient operators are dependent. The scalar recovery identities below
supply the required spanning assertion without an independence hypothesis; see
`docs/paper-gaps/aklv13_interpolation_and_word_count.tex`.

This is the interpolation argument in AKLV, arXiv:1301.1162v1,
Lemma l:agsp, lines 626–644. It does not assert the subsequent locality or
operator-Schmidt-rank estimates.
-/

@[expose] public section

open scoped BigOperators

namespace MvPolynomial

private theorem evaluation_monomials_linearIndependent {σ : Type*}
    (S : Finset (σ →₀ ℕ)) :
    LinearIndependent ℂ (fun (β : S) (z : σ → ℂ) =>
      eval z (monomial (β : σ →₀ ℕ) (1 : ℂ))) := by
  classical
  let E : MvPolynomial σ ℂ →ₗ[ℂ] ((σ → ℂ) → ℂ) :=
    LinearMap.pi fun z => (aeval z).toLinearMap
  have hinj : Function.Injective E := fun p q h => funext (congrFun h)
  exact ((basisMonomials σ ℂ).linearIndependent.comp
    (fun β : S => (β : σ →₀ ℕ)) Subtype.val_injective).map' E
      (LinearMap.ker_eq_bot.mpr hinj)

open Classical in
/-- Finite monomial interpolation, AKLV arXiv:1301.1162v1,
Lemma l:agsp, lines 626–644. The evaluations recover coefficients without
requiring the coefficient operators to be linearly independent. -/
theorem exists_monomial_evaluation_recovery
    {σ : Type*} (S : Finset (σ →₀ ℕ)) :
    ∃ z : Fin S.card → (σ → ℂ),
      ∃ c : S → Fin S.card → ℂ,
        ∀ α β : S,
          (∑ r : Fin S.card,
            c α r * eval (z r) (monomial (β : σ →₀ ℕ) (1 : ℂ))) =
            if α = β then 1 else 0 := by
  have hspan : Submodule.span ℂ (Set.range (fun (z : σ → ℂ) (β : S) =>
      eval z (monomial (β : σ →₀ ℕ) (1 : ℂ)))) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr (evaluation_monomials_linearIndependent S)
  have hcard : Module.finrank ℂ (Submodule.span ℂ
      (Set.range (fun (z : σ → ℂ) (β : S) =>
        eval z (monomial (β : σ →₀ ℕ) (1 : ℂ))))) = S.card := by
    simpa only [finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] using
      congrArg (fun U : Submodule ℂ (S → ℂ) => Module.finrank ℂ U) hspan
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℂ
    (Set.range (fun (z : σ → ℂ) (β : S) =>
      eval z (monomial (β : σ →₀ ℕ) (1 : ℂ))))
  rw [hcard, hspan] at hex
  obtain ⟨v, hv, hvspan, _⟩ := hex
  choose z hz using hv
  have hc : ∀ α : S, ∃ c : Fin S.card → ℂ,
      ∑ r, c r • v r = Pi.single α (1 : ℂ) :=
    fun α => (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (hvspan.symm ▸ Submodule.mem_top)
  choose c hc using hc
  refine ⟨z, c, fun α β => ?_⟩
  simpa [← hz, Pi.single_apply, eq_comm] using congrFun (hc α) β

open Classical in
/-- The same scalar interpolation witnesses recover coefficients in any
complex vector space. AKLV arXiv:1301.1162v1, Lemma l:agsp, lines 626–644. -/
theorem monomial_evaluation_recovery_smul
    {σ V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset (σ →₀ ℕ))
    (z : Fin S.card → (σ → ℂ)) (c : S → Fin S.card → ℂ)
    (h : ∀ α β : S,
      (∑ r : Fin S.card,
        c α r * eval (z r) (monomial (β : σ →₀ ℕ) (1 : ℂ))) =
        if α = β then 1 else 0)
    (f : S → V) (α : S) :
    (∑ r : Fin S.card, c α r •
      (∑ β : S, eval (z r) (monomial (β : σ →₀ ℕ) (1 : ℂ)) • f β)) = f α := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h]
  simp [ite_smul]

open Classical in
/-- Fixed monomial-recovery witnesses recover any scalar-weighted sum of
module-valued coefficients. The weights on the evaluations are the finite
contractions of the mask with the given recovery matrix. This is the
finite linear-combination step in AKLV, arXiv:1301.1162v1,
Lemma l:agsp, lines 626–644, without a coefficient-independence assumption. -/
theorem weighted_monomial_evaluation_recovery_smul
    {σ M : Type*} [AddCommGroup M] [Module ℂ M]
    (S : Finset (σ →₀ ℕ))
    (z : Fin S.card → (σ → ℂ)) (c : S → Fin S.card → ℂ)
    (h : ∀ α β : S,
      (∑ r : Fin S.card,
        c α r * eval (z r) (monomial (β : σ →₀ ℕ) (1 : ℂ))) =
        if α = β then 1 else 0)
    (mask : S → ℂ) (f : S → M) :
    (∑ α : S, mask α • f α) =
      ∑ r : Fin S.card, (∑ α : S, mask α * c α r) •
        (∑ β : S, eval (z r) (monomial (β : σ →₀ ℕ) (1 : ℂ)) • f β) := by
  classical
  let E : Fin S.card → M := fun r ↦
    ∑ β : S, eval (z r) (monomial (β : σ →₀ ℕ) (1 : ℂ)) • f β
  change (∑ α : S, mask α • f α) =
    ∑ r : Fin S.card, (∑ α : S, mask α * c α r) • E r
  have hrec (α : S) : (∑ r : Fin S.card, c α r • E r) = f α :=
    monomial_evaluation_recovery_smul S z c h f α
  calc
    (∑ α : S, mask α • f α) =
        ∑ α : S, mask α • (∑ r : Fin S.card, c α r • E r) := by
      apply Finset.sum_congr rfl
      intro α _
      rw [hrec α]
    _ = ∑ r : Fin S.card, (∑ α : S, mask α * c α r) • E r := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_smul]


/-- A single finite family of evaluations recovers every scalar-weighted sum
of module-valued coefficients. The evaluation points are chosen before the
scalar weights, and the recovery coefficients before the module-valued family.
This is the finite linear-combination consequence of AKLV, arXiv:1301.1162v1,
Lemma l:agsp, lines 626–644, without a coefficient-independence assumption. -/
theorem exists_weighted_monomial_evaluation_recovery
    {σ M : Type*} [AddCommGroup M] [Module ℂ M] (S : Finset (σ →₀ ℕ)) :
    ∃ z : Fin S.card → (σ → ℂ),
      ∀ mask : S → ℂ, ∃ gamma : Fin S.card → ℂ,
        ∀ f : S → M,
          (∑ α : S, mask α • f α) =
            ∑ r : Fin S.card, gamma r •
              (∑ β : S, eval (z r) (monomial (β : σ →₀ ℕ) (1 : ℂ)) • f β) := by
  classical
  obtain ⟨z, c, hc⟩ := exists_monomial_evaluation_recovery S
  refine ⟨z, ?_⟩
  intro mask
  refine ⟨fun r ↦ ∑ α : S, mask α * c α r, ?_⟩
  intro f
  exact weighted_monomial_evaluation_recovery_smul S z c hc mask f

end MvPolynomial
