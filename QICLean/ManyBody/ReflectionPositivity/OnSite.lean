/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Support
public import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Operators acting on one site

`ManyBody.onSite x K` is the operator `K` acting at the site `x` of a finite system and as the
identity elsewhere, as a homomorphism of star algebras in `K`. Operators at different sites
commute, and a relabelling of the sites moves the operator with its site. When the sites are two
copies of a set `W`, an operator at a site of the first copy is `K ⊗ 1` and one at a site of the
second copy is `1 ⊗ K`.

## Main definitions

* `ManyBody.onSite`: the operator `K` at the site `x`.
* `ManyBody.twoCopies`: configurations of `V ≃ W ⊕ W` as pairs of configurations of `W`.
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

omit [∀ v, Fintype (X v)] in
private theorem piKronecker_update_apply (x : V) (K : Matrix (X x) (X x) ℂ) (σ τ : Config X) :
    piKronecker (Function.update (fun v ↦ (1 : Matrix (X v) (X v) ℂ)) x K) σ τ =
      if ∀ y, y ≠ x → σ y = τ y then K (σ x) (τ x) else 0 := by
  rw [piKronecker_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self]
  have h : ∀ y ∈ Finset.univ.erase x,
      Function.update (fun v ↦ (1 : Matrix (X v) (X v) ℂ)) x K y (σ y) (τ y) =
        if σ y = τ y then 1 else 0 := fun y hy ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hy), Matrix.one_apply]
  rw [Finset.prod_congr rfl h, Finset.prod_boole]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, mul_ite, mul_one, mul_zero]

private theorem piKronecker_update_mul (x : V) (K L : Matrix (X x) (X x) ℂ) :
    piKronecker (Function.update (fun v ↦ (1 : Matrix (X v) (X v) ℂ)) x (K * L)) =
      piKronecker (Function.update (fun v ↦ (1 : Matrix (X v) (X v) ℂ)) x K) *
        piKronecker (Function.update (fun v ↦ (1 : Matrix (X v) (X v) ℂ)) x L) := by
  rw [piKronecker_mul]
  congr 1
  funext v
  by_cases hv : v = x
  · subst hv; simp
  · simp [Function.update_of_ne hv]

/-- The operator `K` at the site `x`, acting as the identity at the other sites. -/
noncomputable def onSite (x : V) :
    Matrix (X x) (X x) ℂ →⋆ₐ[ℂ] Matrix (Config X) (Config X) ℂ :=
  { AlgHom.ofLinearMap
      { toFun := fun K ↦ piKronecker (Function.update (fun v ↦ (1 : Matrix (X v) (X v) ℂ)) x K)
        map_add' := by
          intro K L
          ext σ τ
          rw [Matrix.add_apply, piKronecker_update_apply, piKronecker_update_apply,
            piKronecker_update_apply]
          split_ifs <;> simp
        map_smul' := by
          intro c K
          ext σ τ
          rw [RingHom.id_apply, Matrix.smul_apply, piKronecker_update_apply,
            piKronecker_update_apply]
          split_ifs <;> simp }
      (by simp) (by exact piKronecker_update_mul x) with
    map_star' := by
      intro K
      ext σ τ
      change piKronecker _ σ τ = star (piKronecker _ τ σ)
      rw [piKronecker_update_apply, piKronecker_update_apply, apply_ite star, star_zero]
      exact if_congr (forall₂_congr fun _ _ ↦ eq_comm) rfl rfl }

theorem onSite_apply (x : V) (K : Matrix (X x) (X x) ℂ) (σ τ : Config X) :
    onSite x K σ τ = if ∀ y, y ≠ x → σ y = τ y then K (σ x) (τ x) else 0 :=
  piKronecker_update_apply x K σ τ

/-- The operator `K` at the site `x` is supported on `{x}`. -/
theorem onSite_mem_supportedOperators (x : V) (K : Matrix (X x) (X x) ℂ) :
    onSite x K ∈ supportedOperators X {x} := by
  rw [mem_supportedOperators_iff]
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [onSite_apply, ite_eq_right fun h ↦ hne (h v (by simpa using hv))]
  · rw [onSite_apply, onSite_apply, ite_eq_left fun y hy ↦ h3 y (by simpa using hy),
      ite_eq_left fun y hy ↦ h4 y (by simpa using hy), h1 x (by simp), h2 x (by simp)]

/-- Operators at different sites commute. -/
theorem commute_onSite {x y : V} (h : x ≠ y) (K : Matrix (X x) (X x) ℂ)
    (L : Matrix (X y) (X y) ℂ) : Commute (onSite x K) (onSite y L) :=
  commute_of_mem_supportedOperators_of_disjoint (onSite_mem_supportedOperators x K)
    (onSite_mem_supportedOperators y L) (by simpa using h)

section Uniform

variable {W S : Type*}

omit [Fintype V] [DecidableEq V] in
/-- When the sites `V` are two copies of `W`, a configuration of `V` is a pair of configurations
of `W`. -/
def twoCopies (e : W ⊕ W ≃ V) (S : Type*) : (W → S) × (W → S) ≃ (V → S) where
  toFun p v := Sum.elim p.1 p.2 (e.symm v)
  invFun σ := (fun w ↦ σ (e (.inl w)), fun w ↦ σ (e (.inr w)))
  left_inv p := by simp
  right_inv σ := by
    funext v
    obtain ⟨w | w, rfl⟩ := e.surjective v <;> simp

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem twoCopies_apply_inl (e : W ⊕ W ≃ V) (p : (W → S) × (W → S)) (w : W) :
    twoCopies e S p (e (.inl w)) = p.1 w := by
  simp [twoCopies]

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem twoCopies_apply_inr (e : W ⊕ W ≃ V) (p : (W → S) × (W → S)) (w : W) :
    twoCopies e S p (e (.inr w)) = p.2 w := by
  simp [twoCopies]

variable [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]

/-- A relabelling of the sites moves the operator at a site to the image of the site. -/
theorem onSite_submatrix_arrowCongr (e : W ≃ V) (w : W) (K : Matrix S S ℂ) :
    (onSite (X := fun _ : V ↦ S) (e w) K).submatrix (fun σ v ↦ σ (e.symm v))
      (fun σ v ↦ σ (e.symm v)) = onSite (X := fun _ : W ↦ S) w K := by
  ext σ τ
  simp only [Matrix.submatrix_apply, onSite_apply]
  refine if_congr ⟨fun h y hy ↦ ?_, fun h y hy ↦ h _ fun h' ↦ hy ?_⟩
    (congrArg₂ K (congrArg σ (e.symm_apply_apply w)) (congrArg τ (e.symm_apply_apply w))) rfl
  · have h' := h (e y) (e.injective.ne hy)
    rwa [e.symm_apply_apply] at h'
  · rw [← h', Equiv.apply_symm_apply]

/-- An operator at a site of the first copy of `W` is `K ⊗ 1`. -/
theorem onSite_submatrix_twoCopies_inl (e : W ⊕ W ≃ V) (w : W) (K : Matrix S S ℂ) :
    (onSite (X := fun _ : V ↦ S) (e (.inl w)) K).submatrix (twoCopies e S) (twoCopies e S) =
      onSite (X := fun _ : W ↦ S) w K ⊗ₖ (1 : Matrix (W → S) (W → S) ℂ) := by
  ext p q
  simp only [Matrix.submatrix_apply, onSite_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    twoCopies_apply_inl]
  have h : (∀ y, y ≠ e (.inl w) → twoCopies e S p y = twoCopies e S q y) ↔
      (∀ y, y ≠ w → p.1 y = q.1 y) ∧ p.2 = q.2 := by
    rw [← e.forall_congr_right, Sum.forall, funext_iff]
    simp
  rw [if_congr h rfl rfl, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

/-- An operator at a site of the second copy of `W` is `1 ⊗ K`. -/
theorem onSite_submatrix_twoCopies_inr (e : W ⊕ W ≃ V) (w : W) (K : Matrix S S ℂ) :
    (onSite (X := fun _ : V ↦ S) (e (.inr w)) K).submatrix (twoCopies e S) (twoCopies e S) =
      (1 : Matrix (W → S) (W → S) ℂ) ⊗ₖ onSite (X := fun _ : W ↦ S) w K := by
  ext p q
  simp only [Matrix.submatrix_apply, onSite_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    twoCopies_apply_inr]
  have h : (∀ y, y ≠ e (.inr w) → twoCopies e S p y = twoCopies e S q y) ↔
      p.1 = q.1 ∧ (∀ y, y ≠ w → p.2 y = q.2 y) := by
    rw [← e.forall_congr_right, Sum.forall, funext_iff]
    simp
  rw [if_congr h rfl rfl, ite_and, ite_mul, one_mul, zero_mul]

end Uniform

end ManyBody
