/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.Support
public import Mathlib.Algebra.Star.StarProjection

/-!
# Local topological quantum order from a gauge symmetry

The ground states of a quantum double model are the functions on the configurations that vanish off
the flat configurations and are invariant under gauge transformations. Let a finite group act on the
configurations of a system site by site, let `F` be an invariant set of configurations, and let `P`
be an orthogonal projection onto functions of this kind. The compression `P O P` of an operator `O`
on a region `A` is a multiple of `P` if

1. two configurations in `F` that agree outside `A` differ by a gauge transformation that acts
   trivially outside `A`, and
2. every configuration in `F` can be brought by a gauge transformation to agree on `A` with any
   other one.

Indeed, by the first condition `O` multiplies an invariant function that vanishes off `F` by the
function `f σ = ∑ τ ∈ F, O σ τ` on `F`, up to a function that vanishes on `F`. By the first
condition `f σ` depends only on the restriction of `σ` to `A`, and by the second one its average
over an orbit does not depend on the orbit.

## Main results

* `ManyBody.exists_compression_eq_smul_of_gauge` — the criterion.

## References

* S. X. Cui, D. Ding, X. Han, G. Penington, D. Ranard, B. C. Rayhaun and Z. Shangnan, *Kitaev's
  quantum double model as an error correcting code*, arXiv:1908.02829.
-/

public section

open Matrix

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {Γ : Type*} [Group Γ] {γ : Γ →* Equiv.Perm (Config X)}
  {F : Set (Config X)} {A : Finset V} {O : Matrix (Config X) (Config X) ℂ}

open Classical in
/-- The sum of the entries of `O` in a row over the columns in `F` depends only on the restriction
of the row index to the support of `O`. -/
private theorem sum_row_eq (hF : ∀ g σ, γ g σ ∈ F ↔ σ ∈ F)
    (hloc : ∀ g σ τ, ∀ v ∈ A, σ v = τ v → γ g σ v = γ g τ v)
    (h1 : ∀ σ ∈ F, ∀ τ ∈ F, (∀ v ∉ A, σ v = τ v) →
      ∃ g, γ g σ = τ ∧ ∀ ρ, ∀ v ∉ A, γ g ρ v = ρ v)
    (hO : O ∈ supportedOperators X A) {σ σ' : Config X} (hσ : σ ∈ F) (hσ' : σ' ∈ F)
    (h : ∀ v ∈ A, σ v = σ' v) :
    ∑ τ with τ ∈ F, O σ τ = ∑ τ with τ ∈ F, O σ' τ := by
  have hsum (σ : Config X) : ∑ τ with τ ∈ F, O σ τ =
      ∑ τ with τ ∈ F ∧ ∀ v ∉ A, σ v = τ v, O σ τ := by
    rw [← Finset.filter_filter]
    refine (Finset.sum_filter_of_ne fun τ _ hτ v hv ↦ ?_).symm
    by_contra hne
    exact hτ (apply_eq_zero_of_mem_supportedOperators hO hv hne)
  -- replace the restriction to the complement of `A`
  let e (ρ : Config X) (τ : Config X) : Config X := fun v ↦ if v ∈ A then τ v else ρ v
  have he {σ σ' τ : Config X} (hσ : σ ∈ F) (hσ' : σ' ∈ F) (h : ∀ v ∈ A, σ v = σ' v) (hτ : τ ∈ F)
      (hτ' : ∀ v ∉ A, σ v = τ v) : e σ' τ ∈ F := by
    obtain ⟨g, rfl, hg⟩ := h1 σ hσ τ hτ hτ'
    have h2 : e σ' (γ g σ) = γ g σ' := funext fun v ↦ by
      by_cases hv : v ∈ A
      · simp only [e, hv, ite_true]
        exact hloc g _ _ v hv (h v hv)
      · simp only [e, hv, ite_false]
        exact (hg σ' v hv).symm
    rw [h2]
    exact (hF g σ').mpr hσ'
  have hee {σ σ' τ : Config X} (hτ : ∀ v ∉ A, σ v = τ v) : e σ (e σ' τ) = τ := funext fun v ↦ by
    by_cases hv : v ∈ A <;> simp [e, hv, hτ]
  rw [hsum, hsum]
  refine Finset.sum_bij' (fun τ _ ↦ e σ' τ) (fun τ _ ↦ e σ τ) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    obtain ⟨h2, h3⟩ := (Finset.mem_filter.mp hτ).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, he hσ hσ' h h2 h3, fun v hv ↦ by simp [e, hv]⟩
  · intro τ hτ
    obtain ⟨h2, h3⟩ := (Finset.mem_filter.mp hτ).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, he hσ' hσ (fun v hv ↦ (h v hv).symm) h2 h3, fun v hv ↦ by simp [e, hv]⟩
  · exact fun τ hτ ↦ hee (Finset.mem_filter.mp hτ).2.2
  · exact fun τ hτ ↦ hee (Finset.mem_filter.mp hτ).2.2
  · intro τ hτ
    exact (mem_supportedOperators_iff.mp hO).2 _ _ _ _ h (fun v hv ↦ by simp [e, hv])
      (Finset.mem_filter.mp hτ).2.2 fun v hv ↦ by simp [e, hv]

/-- **Compressions to gauge-invariant functions on flat configurations.** Let a finite group act on
the configurations, site by site on the region `A`, and let `F` be an invariant set of
configurations. Suppose that two configurations in `F` that agree outside `A` differ by a gauge
transformation that acts trivially outside `A`, and that for any two configurations in `F` a gauge
transformation carries the first to a configuration that agrees with the second on `A`. Let `P` be
an orthogonal projection whose range consists of functions that vanish off `F` and are invariant.
Then `P O P` is a multiple of `P` for every operator `O` on `A`. For the quantum double models this
is due to Cui et al., arXiv:1908.02829. -/
theorem exists_compression_eq_smul_of_gauge [Finite Γ] (hF : ∀ g σ, γ g σ ∈ F ↔ σ ∈ F)
    (hloc : ∀ g σ τ, ∀ v ∈ A, σ v = τ v → γ g σ v = γ g τ v)
    (h1 : ∀ σ ∈ F, ∀ τ ∈ F, (∀ v ∉ A, σ v = τ v) →
      ∃ g, γ g σ = τ ∧ ∀ ρ, ∀ v ∉ A, γ g ρ v = ρ v)
    (h2 : ∀ σ ∈ F, ∀ τ ∈ F, ∃ g, ∀ v ∈ A, γ g σ v = τ v)
    {P : Matrix (Config X) (Config X) ℂ} (hP : IsStarProjection P)
    (hP' : ∀ ψ : Config X → ℂ, P *ᵥ ψ = ψ →
      (∀ σ ∉ F, ψ σ = 0) ∧ ∀ g σ, ψ (γ g σ) = ψ σ)
    (hO : O ∈ supportedOperators X A) : ∃ z : ℂ, P * O * P = z • P := by
  classical
  have := Fintype.ofFinite Γ
  let f (σ : Config X) : ℂ := ∑ τ with τ ∈ F, O σ τ
  let c (σ : Config X) : ℂ := ∑ g, f (γ g σ)
  -- the sum of `f` over an orbit does not depend on the orbit
  have hc {σ σ' : Config X} (hσ : σ ∈ F) (hσ' : σ' ∈ F) : c σ = c σ' := by
    obtain ⟨k, hk⟩ := h2 σ hσ σ' hσ'
    calc c σ = ∑ g, f (γ (g * k) σ) := (Equiv.sum_comp (Equiv.mulRight k) fun g ↦ f (γ g σ)).symm
      _ = c σ' := Finset.sum_congr rfl fun g _ ↦ by
        rw [map_mul, Equiv.Perm.mul_apply]
        exact sum_row_eq hF hloc h1 hO ((hF _ _).mpr ((hF _ _).mpr hσ)) ((hF _ _).mpr hσ')
          fun v hv ↦ hloc g _ _ v hv (hk v hv)
  obtain ⟨z, hz⟩ : ∃ z : ℂ, ∀ σ ∈ F, c σ = Fintype.card Γ * z := by
    obtain rfl | ⟨σ₀, h0⟩ := F.eq_empty_or_nonempty
    · exact ⟨0, fun σ hσ ↦ hσ.elim⟩
    · refine ⟨(Fintype.card Γ : ℂ)⁻¹ * c σ₀, fun σ hσ ↦ ?_⟩
      rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), hc hσ h0]
  have hPP := hP.isIdempotentElem.eq
  have hcol (j : Config X) := hP' (P.col j) (by
    rw [← mulVec_single_one, mulVec_mulVec, hPP])
  have hrow (i σ : Config X) : P i σ = star (P σ i) := by
    rw [← star_apply, hP.isSelfAdjoint.star_eq]
  have hO' (σ j : Config X) (hσ : σ ∈ F) : (O * P) σ j = f σ * P σ j := by
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    split_ifs with hτ
    · by_cases h3 : ∀ v ∉ A, σ v = τ v
      · obtain ⟨g, rfl, -⟩ := h1 σ hσ τ hτ h3
        exact congrArg _ ((hcol j).2 g σ)
      · push Not at h3
        obtain ⟨v, hv, hne⟩ := h3
        rw [apply_eq_zero_of_mem_supportedOperators hO hv hne, zero_mul, zero_mul]
    · exact mul_eq_zero_of_right _ ((hcol j).1 τ hτ)
  refine ⟨z, Matrix.ext fun i j ↦ ?_⟩
  let w (σ : Config X) : ℂ := P i σ * P σ j
  have hw0 (σ : Config X) (hσ : σ ∉ F) : w σ = 0 := mul_eq_zero_of_right _ ((hcol j).1 σ hσ)
  have hw (g : Γ) (σ : Config X) : w (γ g σ) = w σ := by
    have h3 : P (γ g σ) i = P σ i := (hcol i).2 g σ
    have h4 : P (γ g σ) j = P σ j := (hcol j).2 g σ
    simp only [w, hrow i, h3, h4]
  have h3 : (P * O * P) i j = ∑ σ, w σ * f σ := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : σ ∈ F
    · rw [hO' σ j hσ]; ring
    · have h4 : P σ i = 0 := (hcol i).1 σ hσ
      rw [hw0 σ hσ, hrow i, h4, star_zero, zero_mul, zero_mul]
  have h4 : (Fintype.card Γ : ℂ) * ∑ σ, w σ * f σ = Fintype.card Γ * (z * P i j) := by
    calc _ = ∑ g : Γ, ∑ σ, w (γ g σ) * f (γ g σ) := by
          simp only [fun g ↦ Equiv.sum_comp (γ g) fun σ ↦ w σ * f σ, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
      _ = ∑ σ, w σ * c σ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ ↦ by simp only [hw, c, Finset.mul_sum]
      _ = ∑ σ, w σ * (Fintype.card Γ * z) := Finset.sum_congr rfl fun σ _ ↦ by
          by_cases hσ : σ ∈ F
          · rw [hz σ hσ]
          · rw [hw0 σ hσ, zero_mul, zero_mul]
      _ = _ := by
          have h5 : ∑ σ, w σ = P i j := by rw [← Matrix.mul_apply, hPP]
          rw [← Finset.sum_mul, h5]; ring
  rw [h3, Matrix.smul_apply, smul_eq_mul]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h4

end ManyBody
