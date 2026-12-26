/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Algebra.Star.StarAlgHom
public import QICLean.Algebra.Hermitian.HermitianPartSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# Schwarz maps with a Schwarz inverse are star isomorphisms

Let `F : A → B` be a complex-linear map between star-ordered algebras which satisfies the Schwarz
inequality `F(x)^* F(x) ≤ F(x^* x)`.  Then `F` is monotone and commutes with the star operation.
If `F` is bijective and its inverse satisfies the Schwarz inequality as well, equality holds
throughout, and polarization shows that `F` is multiplicative.

## Main results

* `LinearMap.map_star_mul_eq_zero`: polarization.
* `LinearMap.monotone_of_schwarz`, `LinearMap.map_star_of_monotone`.
* `StarAlgEquiv.ofSchwarz`: the star-algebra isomorphism given by two mutually inverse
  Schwarz maps.
-/

@[expose] public section

/-- **Polarization.** A complex-linear map that vanishes at `z* z` for `z = x, y, x + y, x + iy`
vanishes at `x* y`. -/
theorem LinearMap.map_star_mul_eq_zero {A V : Type*} [NonUnitalNonAssocRing A] [StarRing A]
    [Module ℂ A] [StarModule ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [AddCommGroup V]
    [Module ℂ V] (L : A →ₗ[ℂ] V) {x y : A} (hx : L (star x * x) = 0) (hy : L (star y * y) = 0)
    (h₁ : L (star (x + y) * (x + y)) = 0)
    (h₂ : L (star (x + Complex.I • y) * (x + Complex.I • y)) = 0) : L (star x * y) = 0 := by
  simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add,
    map_smul, hx, hy, Complex.star_def, Complex.conj_I, smul_zero, add_zero, zero_add] at h₁ h₂
  have h₃ : Complex.I • (L (star x * y) - L (star y * x)) = 0 := by
    linear_combination (norm := module) h₂
  have h₄ := (smul_eq_zero.1 h₃).resolve_left Complex.I_ne_zero
  have h : (2 : ℂ) • L (star x * y) = 0 := by linear_combination (norm := module) h₁ + h₄
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

variable {A B : Type*}
  [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [PartialOrder B] [StarOrderedRing B] [Algebra ℂ B]

/-- A complex-linear map satisfying the Schwarz inequality is monotone. -/
theorem LinearMap.monotone_of_schwarz {F : A →ₗ[ℂ] B}
    (hF : ∀ x, star (F x) * F x ≤ F (star x * x)) : Monotone F := by
  intro x y hxy
  obtain ⟨p, hp, rfl⟩ := (StarOrderedRing.le_iff _ _).1 hxy
  rw [map_add]
  refine le_add_of_nonneg_right ?_
  clear hxy
  induction hp using AddSubmonoid.closure_induction with
  | mem p hp =>
    obtain ⟨s, rfl⟩ := hp
    exact (star_mul_self_nonneg _).trans (hF s)
  | zero => rw [map_zero]
  | add p q _ _ hp hq => rw [map_add]; exact add_nonneg hp hq

variable [StarModule ℂ A] [StarModule ℂ B]

/-- A monotone complex-linear map between star-ordered algebras commutes with the star operation:
`4 x = (x + 1)² - (x - 1)²` for a self-adjoint `x`. -/
theorem LinearMap.map_star_of_monotone {F : A →ₗ[ℂ] B} (hF : Monotone F) (x : A) :
    F (star x) = star (F x) := by
  refine F.map_star_of_forall_isSelfAdjoint (fun x hx ↦ ?_) x
  have hsq (y : A) (hy : IsSelfAdjoint y) : IsSelfAdjoint (F (y * y)) := by
    refine .of_nonneg (F.map_zero ▸ hF ?_)
    simpa only [hy.star_eq] using star_mul_self_nonneg y
  have h4 : F x = (4 : ℂ)⁻¹ • (F ((x + 1) * (x + 1)) - F ((x - 1) * (x - 1))) := by
    rw [← map_sub, ← map_smul]
    congr 1
    rw [show (x + 1) * (x + 1) - (x - 1) * (x - 1) = (4 : ℂ) • x by
      simp only [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, one_smul]; noncomm_ring,
      inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)]
  rw [h4]
  exact .smul (by simp [IsSelfAdjoint]) ((hsq _ (hx.add (.one A))).sub (hsq _ (hx.sub (.one A))))

/-- Two mutually inverse complex-linear maps between star-ordered algebras which both satisfy the
Schwarz inequality are star-algebra isomorphisms. -/
def StarAlgEquiv.ofSchwarz (F : A →ₗ[ℂ] B) (G : B →ₗ[ℂ] A) (hGF : ∀ x, G (F x) = x)
    (hFG : ∀ y, F (G y) = y) (hF : ∀ x, star (F x) * F x ≤ F (star x * x))
    (hG : ∀ y, star (G y) * G y ≤ G (star y * y)) : A ≃⋆ₐ[ℂ] B where
  toFun := F
  invFun := G
  left_inv := hGF
  right_inv := hFG
  map_add' := F.map_add
  map_smul' := F.map_smul
  map_star' := F.map_star_of_monotone (F.monotone_of_schwarz hF)
  map_mul' := by
    have hstar := F.map_star_of_monotone (F.monotone_of_schwarz hF)
    have hsq (x : A) : F (star x * x) = star (F x) * F x := by
      refine le_antisymm ?_ (hF x)
      simpa only [hGF, hFG] using F.monotone_of_schwarz hF (hG (F x))
    have hD (x y : A) : F (star x * y) + F (star y * x) =
        star (F x) * F y + star (F y) * F x := by
      have h := hsq (x + y)
      simp only [star_add, add_mul, mul_add, map_add, hsq] at h
      linear_combination (norm := abel) h
    intro x y
    have h₁ := hD (star x) y
    have h₂ := hD (star x) (Complex.I • y)
    simp only [star_smul, smul_mul_assoc, mul_smul_comm, map_smul, star_star, Complex.star_def,
      Complex.conj_I, hstar] at h₁ h₂
    have h₃ : (2 * Complex.I) • F (x * y) = (2 * Complex.I) • (F x * F y) := by
      linear_combination (norm := module) h₂ + Complex.I • h₁
    exact smul_right_injective B (mul_ne_zero two_ne_zero Complex.I_ne_zero) h₃

@[simp]
theorem StarAlgEquiv.ofSchwarz_apply (F : A →ₗ[ℂ] B) (G : B →ₗ[ℂ] A) (hGF : ∀ x, G (F x) = x)
    (hFG : ∀ y, F (G y) = y) (hF : ∀ x, star (F x) * F x ≤ F (star x * x))
    (hG : ∀ y, star (G y) * G y ≤ G (star y * y)) (x : A) :
    StarAlgEquiv.ofSchwarz F G hGF hFG hF hG x = F x :=
  rfl

@[simp]
theorem StarAlgEquiv.ofSchwarz_symm_apply (F : A →ₗ[ℂ] B) (G : B →ₗ[ℂ] A)
    (hGF : ∀ x, G (F x) = x) (hFG : ∀ y, F (G y) = y)
    (hF : ∀ x, star (F x) * F x ≤ F (star x * x))
    (hG : ∀ y, star (G y) * G y ≤ G (star y * y)) (y : B) :
    (StarAlgEquiv.ofSchwarz F G hGF hFG hF hG).symm y = G y :=
  rfl
