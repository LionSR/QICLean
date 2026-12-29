/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
public import Mathlib.Analysis.Matrix.Hermitian
import QICLean.Analysis.Projection.Geometry
import QICLean.Analysis.Projection.MatrixStarProjection
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Qubit bonds and the overlap of neighboring projections

An oriented XXZ bond kills parallel spins. On the basis `10, 01` it has diagonal
`p, 1 - p` and off-diagonal `-t`, with `p (1 - p) = t²`. At `p = t = 1/2` it is
the singlet projector. Neighboring bonds obey `P Q P = t² P`. The proof only needs
that when the first two spins differ, the third agrees with exactly one of them.

See Koma and Nachtergaele, arXiv:cond-mat/9512120, Section 3.
-/

@[expose] public section

open Matrix LinearMap
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace SpinChain

noncomputable section

/-- Parameters of a real rank-one bond on the mixed-spin sector. -/
structure XXZBond where
  p : ℝ
  t : ℝ
  nonneg : 0 ≤ t
  det : p * (1 - p) = t ^ 2

namespace XXZBond

/-- The isotropic ferromagnet. -/
def isotropic : XXZBond := ⟨1 / 2, 1 / 2, by norm_num, by norm_num⟩

variable (b : XXZBond) {ι : Type*} [DecidableEq ι]

/-- The diagonal coefficient before subtracting `t` times the swap. -/
def weight (x y : Fin 2) : ℂ :=
  if x = y then b.t else if x = 1 then b.p else 1 - b.p

/-- The bond at two sites, acting as the identity on spectator qubits. -/
def projection [Fintype ι] (i j : ι) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦ (if τ = σ then b.weight (σ i) (σ j) else 0) -
    (if τ = σ ∘ Equiv.swap i j then (b.t : ℂ) else 0)

private theorem weight_pair {x y : Fin 2} (h : x ≠ y) :
    b.weight x y + b.weight y x = 1 ∧ b.weight x y * b.weight y x = (b.t : ℂ) ^ 2 := by
  have hp : (b.p : ℂ) * (1 - b.p) = (b.t : ℂ) ^ 2 := by exact_mod_cast b.det
  fin_cases x <;> fin_cases y <;> norm_num at h
  all_goals simp [weight, hp, mul_comm]

private theorem swap_twice (a b : ι) (σ : ι → Fin 2) :
    (σ ∘ Equiv.swap a b) ∘ Equiv.swap a b = σ := by
  funext j
  simp

private theorem swap_eq_self {a b : ι} {σ : ι → Fin 2} (h : σ a = σ b) :
    σ ∘ Equiv.swap a b = σ := by
  funext j
  by_cases h₁ : j = a
  · simp [h₁, h]
  by_cases h₂ : j = b
  · simp [h₂, h]
  simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

variable [Fintype ι]

theorem projection_apply (i j : ι) (v : EuclideanSpace ℂ (ι → Fin 2)) (σ : ι → Fin 2) :
    toEuclideanLin (b.projection i j) v σ =
      b.weight (σ i) (σ j) * v σ - b.t * v (σ ∘ Equiv.swap i j) := by
  change (b.projection i j *ᵥ v.ofLp) σ = _
  simp only [mulVec, dotProduct, projection, Matrix.of_apply,
    sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  simp

private theorem projection_zero {i j : ι} (v : EuclideanSpace ℂ (ι → Fin 2))
    {σ : ι → Fin 2} (he : σ i = σ j) : toEuclideanLin (b.projection i j) v σ = 0 := by
  rw [projection_apply, swap_eq_self he, weight, ite_eq_left he, sub_self]

private theorem projection_swap (i j : ι) (v : EuclideanSpace ℂ (ι → Fin 2)) (σ : ι → Fin 2) :
    b.t * toEuclideanLin (b.projection i j) v (σ ∘ Equiv.swap i j) =
      -(b.weight (σ j) (σ i) * toEuclideanLin (b.projection i j) v σ) := by
  by_cases he : σ i = σ j
  · rw [swap_eq_self he, b.projection_zero v he]
    ring
  rw [projection_apply, swap_twice, projection_apply]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  linear_combination v σ * (b.weight_pair he).2

theorem isProjection (i j : ι) :
    (toEuclideanLin (b.projection i j)).IsSymmetricProjection := by
  constructor
  · apply LinearMap.ext
    intro v
    apply PiLp.ext
    intro σ
    change toEuclideanLin (b.projection i j) (toEuclideanLin (b.projection i j) v) σ = _
    rw [projection_apply, projection_swap]
    by_cases he : σ i = σ j
    · rw [b.projection_zero v he]
      ring
    linear_combination toEuclideanLin (b.projection i j) v σ * (b.weight_pair he).1
  · refine isSymmetric_toEuclideanLin_iff.mpr (Matrix.IsHermitian.ext fun σ τ ↦ ?_)
    have hs : σ = τ ∘ Equiv.swap i j ↔ τ = σ ∘ Equiv.swap i j := by
      constructor <;> intro h <;> rw [h, swap_twice]
    by_cases he : τ = σ
    · subst τ
      simp only [projection, Matrix.of_apply, weight]
      split_ifs <;> simp
    simp [projection, hs, he, Ne.symm he]

/-- Placing the two-site matrix gives the bond at the two images of the embedding. -/
theorem placeAlong_projection (w : Fin 2 ↪ ι) :
    ManyBody.placeAlong (X := fun _ ↦ Fin 2) w (b.projection (0 : Fin 2) 1) =
      b.projection (w 0) (w 1) := by
  ext σ τ
  rw [ManyBody.placeAlong_apply]
  let t := Equiv.swap (w 0) (w 1)
  have ht (u : Fin 2) : t (w u) = w (Equiv.swap 0 1 u) := by
    fin_cases u <;> simp [t]
  have hfree (x : ι) (hx : ∀ u, w u ≠ x) : t x = x :=
    Equiv.swap_apply_of_ne_of_ne (hx 0).symm (hx 1).symm
  simp only [projection, Matrix.of_apply]
  split
  · rename_i he
    have h₁ : (fun u ↦ τ (w u)) = (fun u ↦ σ (w u)) ↔ τ = σ := by
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
      funext x
      by_cases hx : ∃ u, w u = x
      · obtain ⟨u, rfl⟩ := hx
        exact congrFun h u
      · exact (he x (not_exists.mp hx)).symm
    have h₂ : (fun u ↦ τ (w u)) = (fun u ↦ σ (w u)) ∘ Equiv.swap 0 1 ↔
        τ = σ ∘ Equiv.swap (w 0) (w 1) := by
      constructor
      · intro h
        funext x
        change τ x = σ (t x)
        by_cases hx : ∃ u, w u = x
        · obtain ⟨u, rfl⟩ := hx
          rw [ht]
          exact congrFun h u
        · rw [hfree x (not_exists.mp hx)]
          exact (he x (not_exists.mp hx)).symm
      · intro h
        funext u
        rw [h]
        exact congrArg σ (ht u)
    simp only [h₁, h₂]
  · rename_i he
    push Not at he
    obtain ⟨x, hx, hne⟩ := he
    have h₁ : τ ≠ σ := fun h ↦ hne (congrFun h.symm x)
    have h₂ : τ ≠ σ ∘ Equiv.swap (w 0) (w 1) := by
      intro h
      apply hne
      rw [h]
      exact congrArg σ (hfree x hx).symm
    simp [h₁, h₂]

/-- The three-site relation for consecutive bonds. -/
theorem triple {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (v : EuclideanSpace ℂ (ι → Fin 2)) :
    let P := toEuclideanLin (b.projection i j)
    let Q := toEuclideanLin (b.projection j k)
    P (Q (P v)) = (b.t : ℂ) ^ 2 • P v := by
  intro P Q
  apply PiLp.ext
  intro σ
  change toEuclideanLin (b.projection i j) (Q (P v)) σ = (b.t : ℂ) ^ 2 * P v σ
  by_cases he : σ i = σ j
  · rw [b.projection_zero _ he, show P v σ = 0 from b.projection_zero _ he, mul_zero]
  rw [b.projection_apply i j]
  have hs : b.t * P v (σ ∘ Equiv.swap i j) = -(b.weight (σ j) (σ i) * P v σ) :=
    b.projection_swap i j v σ
  have hp := (b.weight_pair he).2
  unfold Q
  by_cases h : σ k = σ j
  · have ht : P v ((σ ∘ Equiv.swap i j) ∘ Equiv.swap j k) = 0 := by
      apply b.projection_zero
      simp [Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
        h]
    have hu : b.weight ((σ ∘ Equiv.swap i j) j) ((σ ∘ Equiv.swap i j) k) =
        b.weight (σ i) (σ j) := by
      simp [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm, h]
    rw [b.projection_zero (P v) h.symm, b.projection_apply j k, ht, hu]
    linear_combination -b.weight (σ i) (σ j) * hs + P v σ * hp
  · have hki : σ k = σ i := by omega
    have ht : P v (σ ∘ Equiv.swap j k) = 0 := by
      apply b.projection_zero
      simp [Equiv.swap_apply_of_ne_of_ne hij hik, hki]
    have hu : (σ ∘ Equiv.swap i j) j = (σ ∘ Equiv.swap i j) k := by
      simp [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm, hki]
    rw [b.projection_zero (P v) hu, b.projection_apply j k, ht, hki]
    linear_combination P v σ * hp

/-- The normalized adjacent overlap is the hopping coefficient. -/
theorem adjacent_bound {i j k : ι} (hab : i ≠ j) (hac : i ≠ k) (hbc : j ≠ k)
    (v : EuclideanSpace ℂ (ι → Fin 2)) :
    let P := toEuclideanLin (b.projection i j)
    let Q := toEuclideanLin (b.projection j k)
    (-(b.t * ‖P v‖ * ‖Q v‖) ≤ (⟪P v, Q v⟫_ℂ).re) := by
  intro P Q
  have hP := b.isProjection i j
  have hQ := b.isProjection j k
  have hsq : ‖Q (P v)‖ ^ 2 = (b.t * ‖P v‖) ^ 2 := by
    have hdiag : ⟪P v, v⟫_ℂ = ⟪P v, P v⟫_ℂ := by
      rw [← hP.isSymmetric (P v), show P (P v) = P v from LinearMap.congr_fun hP.isIdempotentElem v]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hQ.re_inner_apply_apply_self,
      ← hP.isSymmetric, b.triple hab hac hbc v, inner_smul_left,
      hdiag, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
    ring
  have hnorm := (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg b.nonneg (norm_nonneg _))).mp hsq
  have hh := re_inner_le_norm (𝕜 := ℂ) (-(Q (P v))) (Q v)
  rw [norm_neg, hnorm, inner_neg_left, hQ.isSymmetric,
    show Q (Q v) = Q v from LinearMap.congr_fun hQ.isIdempotentElem v,
    map_neg, RCLike.re_to_complex] at hh
  linarith only [hh]

/-- In the isotropic case the projection is half the identity minus half the swap. -/
theorem isotropic_apply (i j : ι) (v : EuclideanSpace ℂ (ι → Fin 2)) (σ : ι → Fin 2) :
    toEuclideanLin (isotropic.projection i j) v σ = (v σ - v (σ ∘ Equiv.swap i j)) / 2 := by
  rw [projection_apply, weight]
  simp only [isotropic, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  split_ifs <;> ring

end XXZBond
end
end SpinChain
