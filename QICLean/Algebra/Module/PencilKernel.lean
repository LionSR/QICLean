/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Init.EmptyIndex
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Kernel vectors of linear pencils

Over an algebraically closed field, two linear maps \(f, g : V \to W\) with
\(\dim W \le \dim V\) and \(V \ne 0\) have a nontrivial combination \(\alpha f + \beta g\) with a
nonzero kernel vector. For \(g = 1\) this is the existence of an eigenvector.

## Main results

* `LinearMap.exists_pencil_kernel`
* `Matrix.exists_mulVec_eq_smul`
* `LinearMap.mapsTo_ker_range_of_maximal_rank`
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

omit [IsAlgClosed k] in
/-- If no member of the pencil `B - t A` has rank greater than `A`, then `B` sends
the kernel of `A` into its range. This is the vanishing block in the argument of
H. Flanders, *On spaces of linear transformations with bounded rank* (1962),
DOI 10.1112/jlms/s1-37.1.10. Here the field is infinite. -/
theorem LinearMap.mapsTo_ker_range_of_maximal_rank [Infinite k]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k V] (A B : V →ₗ[k] W)
    (h : ∀ t : k, Module.finrank k (range (B - t • A)) ≤ Module.finrank k (range A)) :
    Set.MapsTo B (ker A) (range A) := by
  intro x hx
  by_contra hbad
  have hdis : Disjoint (range A) (k ∙ B x) :=
    Submodule.disjoint_span_singleton.mpr fun hm ↦ (hbad hm).elim
  let q := (k ∙ B x).mkQ
  have hinj : ker (q.comp (range A).subtype) = ⊥ := by
    apply ker_eq_bot'.mpr
    intro v hv
    refine Subtype.ext (Submodule.disjoint_def.mp hdis v.val v.property ?_)
    exact (Submodule.Quotient.mk_eq_zero _).mp hv
  obtain ⟨p, hp⟩ := (q.comp (range A).subtype).exists_leftInverse_of_injective hinj
  obtain ⟨L, hL⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let P := p.comp q
  have hP : P.comp A = A.rangeRestrict := by
    ext v
    exact congrArg Subtype.val (LinearMap.congr_fun hp (A.rangeRestrict v))
  have hPx : P (B x) = 0 := by
    have hq : q (B x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_span_singleton_self _)
    exact (congrArg p hq).trans (map_zero p)
  -- Project away the extra vector. Away from the spectrum, the projected pencil
  -- already has rank equal to the rank of A.
  let T : Module.End k (range A) := (P.comp B).comp L
  obtain ⟨t, ht⟩ := (Module.End.finite_hasEigenvalue T).exists_notMem
  have hk : ker (T - t • 1) = ⊥ := by
    simpa only [Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff, Module.End.eigenspace_def,
      not_not] using ht
  let C := B - t • A
  have he : (P.comp C).comp L = T - t • 1 := by
    rw [show C = B - t • A from rfl, comp_sub, comp_smul, hP, sub_comp, smul_comp, hL]
    rfl
  have hle : Module.finrank k (range A) ≤ Module.finrank k (range (P.comp C)) := by
    have htop := (ker_eq_bot_iff_range_eq_top.mp hk)
    have hge := range_comp_le_range L (P.comp C)
    rw [he, htop] at hge
    simpa only [finrank_top] using Submodule.finrank_mono hge
  have hCx : C x = B x := by simp [C, show A x = 0 from hx]
  have hlt : ker C < ker (P.comp C) := by
    refine lt_of_le_of_ne (ker_le_ker_comp _ _) fun heq ↦ hbad ?_
    have hx' : x ∈ ker (P.comp C) := by rw [mem_ker, comp_apply, hCx, hPx]
    rw [← heq, mem_ker, hCx] at hx'
    rw [hx']
    exact Submodule.zero_mem _
  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
  have hu : Module.finrank k (range C) ≤ Module.finrank k (range A) := h t
  have ha := C.finrank_range_add_finrank_ker
  have hb := (P.comp C).finrank_range_add_finrank_ker
  omega
