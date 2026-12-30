/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Init.EmptyIndex
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Products of generalized eigenvectors

An equivariant bilinear map sends generalized eigenvectors with eigenvalues
`a` and `b` into the generalized eigenspace of `a b`. No splitting hypothesis
is needed. In particular the result applies to evaluation of an operator on
a vector when the operator evolves by conjugation.
-/

@[expose] public section

namespace Module.End

variable {F U V W : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
  {A : End F U} {B : End F V} {C : End F W} {a b : F}

/-- An equivariant bilinear map respects products of generalized eigenvalues. -/
theorem mem_maxGenEigenspace_of_bilinear (f : U →ₗ[F] V →ₗ[F] W)
    (hf : ∀ x y, C (f x y) = f (A x) (B y))
    {x : U} {y : V} (hx : x ∈ A.maxGenEigenspace a) (hy : y ∈ B.maxGenEigenspace b) :
    f x y ∈ C.maxGenEigenspace (a * b) := by
  obtain ⟨m, hm⟩ := (mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨n, hn⟩ := (mem_maxGenEigenspace _ _ _).mp hy
  clear hx hy
  induction m generalizing x y n with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hm
    simp [hm]
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp] at hm
    induction n generalizing y with
    | zero =>
      rw [pow_zero, one_apply_eq_self] at hn
      simp [hn]
    | succ n jh =>
      have h₁ := ih hm _ hn
      rw [pow_succ, mul_apply_eq_comp] at hn
      have h₂ := ih hm _ hn
      have h₃ := jh hn
      let Z := C.maxGenEigenspace (a * b)
      have he : (C - (a * b) • 1) (f x y) ∈ Z := by
        have hz := Z.add_mem (Z.add_mem h₂ (Z.smul_mem b h₁)) (Z.smul_mem a h₃)
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          map_sub, map_smul, hf, smul_sub, smul_smul] at hz ⊢
        convert hz using 1
        abel
      obtain ⟨r, hr⟩ := (mem_maxGenEigenspace _ _ _).mp he
      exact (mem_maxGenEigenspace _ _ _).mpr ⟨r + 1, by rw [pow_succ, mul_apply_eq_comp, hr]⟩

end Module.End
