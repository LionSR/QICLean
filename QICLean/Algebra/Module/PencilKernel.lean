/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.Irreducible
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Kernel vectors of linear pencils

Over an algebraically closed field, two linear maps \(f, g : V \to W\) with
\(\dim W \le \dim V\) and \(V \ne 0\) have a nontrivial combination \(\alpha f + \beta g\) with a
nonzero kernel vector. For \(g = 1\) this is the existence of an eigenvector.

## Main results

* `LinearMap.exists_pencil_kernel`
* `Matrix.exists_mulVec_eq_smul`
-/

@[expose] public section

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field, for linear maps \(f, g : V \to W\) with
\(\dim W \le \dim V\) and \(V \ne 0\), there are \((\alpha, \beta) \ne (0, 0)\) and \(v \ne 0\) with
\(\alpha f(v) + \beta g(v) = 0\). -/
theorem LinearMap.exists_pencil_kernel {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] [Nontrivial V]
    (h : Module.finrank k W ≤ Module.finrank k V) (f g : V →ₗ[k] W) :
    ∃ α β : k, (α ≠ 0 ∨ β ≠ 0) ∧ ∃ v : V, v ≠ 0 ∧ α • f v + β • g v = 0 := by
  by_cases hf : Function.Injective f
  · let e : V ≃ₗ[k] W := LinearEquiv.ofInjectiveOfFinrankEq f hf
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective hf) h)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap ∘ₗ g)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have he : ∀ x, e x = f x := LinearMap.congr_fun (LinearEquiv.coe_ofInjectiveOfFinrankEq f hf _)
    have hgv : g v = μ • f v := by
      rw [← he v, ← map_smul, ← show e.symm (g v) = μ • v from hv.apply_eq_smul,
        e.apply_symm_apply]
    exact ⟨-μ, 1, .inr one_ne_zero, v, hv.2, by rw [hgv]; module⟩
  · rw [← LinearMap.ker_eq_bot] at hf
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    exact ⟨1, 0, .inl one_ne_zero, v, hv0, by simpa using hv⟩

/-- A square matrix of positive size over an algebraically closed field has an eigenvector. -/
theorem Matrix.exists_mulVec_eq_smul {n : Type*} [Fintype n] [Nonempty n] (A : Matrix n n k) :
    ∃ v : n → k, v ≠ 0 ∧ ∃ μ : k, A.mulVec v = μ • v := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A.mulVecLin
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  exact ⟨v, hv.2, μ, hv.apply_eq_smul⟩
