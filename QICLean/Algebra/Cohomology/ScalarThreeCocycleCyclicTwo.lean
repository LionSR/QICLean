/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import QICLean.Algebra.Cohomology.LSymbol
public import QICLean.Algebra.Cohomology.ScalarThreeCocycleInversion
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Complex.Basic
import QICLean.Algebra.MonoidAux

/-!
# Scalar three-cocycles for Z₂

This file proves the scalar part of the Z₂ anomaly calculation in
arXiv:2502.20257, Appendix `app:Z2`, lines 5327--5341. It identifies the
inversion scalar with a ratio of normalized permutation two-cochains and classifies normalized
scalar three-cocycles on `Multiplicative (ZMod 2)` by their value at the
nonidentity generator.

The explicit representatives `ωₚ(a,b,c) = (-1)^(pabc)`, for `p = 0, 1`, are normalized,
unit-modulus scalar three-cocycles with distinct `H³` classes. Here `a, b, c` are bits, written
multiplicatively as elements of `Multiplicative (ZMod 2)`; only the triple of nonidentity
elements can carry a value other than one.

## References

* arXiv:2502.20257, Appendix `app:Z2`, lines 5327--5341.
* arXiv:2405.00439, lines 1676--1778, equation `3cocycleeq` and the coboundary convention.
-/

@[expose] public section

variable {G : Type} {X : Type*} [Group G] [MulAction G X]

namespace PermutationCochains

/-- For normalized permutation two-cochains with `d₂₃ F = constCochain ω`, the inversion scalar
is the ratio `σ(g) = Lˣ_{g⁻¹,g} / L^{g • x}_{g,g⁻¹}`.

This is the scalar calculation after `eq:sigmadiag` in arXiv:2502.20257,
Appendix `app:Z2`, lines 5327--5329. -/
theorem sigma_eq_div {F : G × G → representation G X ℂˣ} {ω : G × G × G → ℂˣ}
    (hF : groupCohomology.d₂₃ (representation G X ℂˣ) F = constCochain (G := G) (X := X) ω)
    (hFn : IsNormalized₂ F) (x : X) (g : G) :
    ScalarCohomology.sigma ω g =
      twoCochainEquiv.symm F x g⁻¹ g / twoCochainEquiv.symm F (g • x) g g⁻¹ := by
  have h := (d₂₃_eq_constCochain_iff F ω).1 hF x g g⁻¹ g
  have h1 := (isNormalized₂_iff_label F).1 hFn
  simp only [inv_mul_cancel, mul_inv_cancel, h1.1, h1.2, one_mul, mul_one] at h
  simp only [ScalarCohomology.sigma, div_eq_mul_inv, h]
  group

end PermutationCochains

namespace ScalarCohomology

local notation "s₂" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

private lemma z2_generator_inv : s₂⁻¹ = s₂ := by
  decide

private lemma z2_generator_mul_self : s₂ * s₂ = 1 := by
  decide

/-- A normalized scalar three-cochain on `ℤ₂` is a coboundary exactly when its inversion scalar
at the nonidentity generator is one.

For the forward implication, the witnessing two-cochain need not be normalized. Normalization
of its coboundary instead forces both identity-axis restrictions to equal one common constant,
by `isNormalized₃_d₂₃_iff`; at the triple of nonidentity elements this constant and the
remaining self-pair factor cancel. This formalizes the normalized-cochain classification used
in arXiv:2502.20257, Appendix `app:Z2`, lines 5340--5341. -/
theorem isMulCoboundary₃_iff_sigma_generator_eq_one
    {ω : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → ℂˣ}
    (hωn : IsNormalized₃ ω) :
    groupCohomology.IsMulCoboundary₃ ω ↔ sigma ω s₂ = 1 := by
  constructor
  · rintro ⟨β, hβ⟩
    have hcob_eq :
        (fun p ↦ ((scalarRepresentationEquiv (Multiplicative (ZMod 2))).symm
          (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
            (fun q ↦ scalarRepresentationEquiv (Multiplicative (ZMod 2))
              (Additive.ofMul (β q))) p)).toMul) = ω := by
      funext ⟨g, h, k⟩
      exact hβ g h k
    have hcob : IsNormalized₃
        (fun p ↦ ((scalarRepresentationEquiv (Multiplicative (ZMod 2))).symm
          (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
            (fun q ↦ scalarRepresentationEquiv (Multiplicative (ZMod 2))
              (Additive.ofMul (β q))) p)).toMul) := hcob_eq ▸ hωn
    obtain ⟨c, hleft, hright⟩ := (isNormalized₃_d₂₃_iff β).1 hcob
    have hvalue := congrFun hcob_eq (s₂, s₂, s₂)
    dsimp only at hvalue
    rw [d₂₃_toMul_apply, z2_generator_mul_self, hleft, hright] at hvalue
    simp only [sigma, z2_generator_inv, ← hvalue]
    rw [mul_comm c]
    exact div_self' _
  · intro hsigma
    simp only [sigma, z2_generator_inv] at hsigma
    have hω : ω = 1 := by
      funext ⟨g, h, k⟩
      rcases Multiplicative.zmod2_cases g with rfl | rfl <;>
        rcases Multiplicative.zmod2_cases h with rfl | rfl <;>
          rcases Multiplicative.zmod2_cases k with rfl | rfl
      all_goals simp only [Pi.one_apply, hωn.1, hωn.2.1, hωn.2.2, hsigma]
    rw [hω]
    simpa only [div_self'] using
      isMulCoboundary₃_div_self (1 : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2) → ℂˣ)

/-- The inversion scalar of a normalized scalar three-cocycle on `ℤ₂` is either one or minus
one. This is the scalar counterpart of the two signs stated in arXiv:2502.20257, Appendix
`app:Z2`, lines 5335 and 5340. -/
theorem sigma_generator_eq_one_or_eq_neg_one
    {ω : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (hωn : IsNormalized₃ ω) :
    sigma ω s₂ = 1 ∨ sigma ω s₂ = -1 := by
  have hinv := sigma_inv ω hω hωn s₂
  rw [z2_generator_inv] at hinv
  exact (Units.inv_eq_self_iff _).mp hinv.symm

/-- A normalized scalar three-cocycle on `ℤ₂` has nonzero class in `H³(ℤ₂, ℂˣ)` exactly when
its inversion scalar at the nonidentity generator is minus one.

This is the scalar cohomology step in the proof at arXiv:2502.20257, Appendix `app:Z2`,
lines 5340--5341. -/
theorem H3π_ne_zero_iff_sigma_generator_eq_neg_one
    {ω : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (hωn : IsNormalized₃ ω) :
    groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ hω) ≠ 0 ↔ sigma ω s₂ = -1 := by
  rw [ne_eq, H3π_eq_zero_iff_isMulCoboundary₃ hω,
    not_congr (isMulCoboundary₃_iff_sigma_generator_eq_one hωn)]
  rcases sigma_generator_eq_one_or_eq_neg_one hω hωn with hone | hneg
  · simp [hone]
  · simp [hneg]

/-! ### The explicit representatives `(-1)^(pabc)` -/

/-- The representative `ωₚ(a,b,c) = (-1)^(pabc)`, with bit parameter `p`. -/
def cyclicTwoCocycle (p : Fin 2) :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → ℂˣ :=
  fun ⟨a, b, c⟩ ↦ if a = s₂ ∧ b = s₂ ∧ c = s₂ then (-1) ^ p.val else 1

/-- The value of `ωₚ` on the generator triple is `(-1)^p`. -/
@[simp]
theorem cyclicTwoCocycle_generator (p : Fin 2) :
    cyclicTwoCocycle p (s₂, s₂, s₂) = (-1) ^ p.val := by
  simp [cyclicTwoCocycle]

/-- The parameter zero gives the constant cocycle one. -/
@[simp]
theorem cyclicTwoCocycle_zero : cyclicTwoCocycle 0 = 1 := by
  funext ⟨a, b, c⟩
  simp [cyclicTwoCocycle]

/-- Each representative is normalized in all three arguments. -/
theorem cyclicTwoCocycle_isNormalized₃ (p : Fin 2) :
    IsNormalized₃ (cyclicTwoCocycle p) := by
  have h : (1 : Multiplicative (ZMod 2)) ≠ s₂ := by decide
  exact ⟨fun _ _ ↦ by simp [cyclicTwoCocycle, h],
    fun _ _ ↦ by simp [cyclicTwoCocycle, h],
    fun _ _ ↦ by simp [cyclicTwoCocycle, h]⟩

/-- The representatives satisfy the scalar three-cocycle equation. -/
theorem cyclicTwoCocycle_isMulCocycle₃ (p : Fin 2) :
    groupCohomology.IsMulCocycle₃ (cyclicTwoCocycle p) := by
  rw [isMulCocycle₃_iff]
  have hs : s₂ * s₂ = 1 := by decide
  have hn : (1 : Multiplicative (ZMod 2)) ≠ s₂ := by decide
  intro a b c d
  rcases Multiplicative.zmod2_cases a with rfl | rfl <;>
    rcases Multiplicative.zmod2_cases b with rfl | rfl <;>
      rcases Multiplicative.zmod2_cases c with rfl | rfl <;>
        rcases Multiplicative.zmod2_cases d with rfl | rfl <;>
          fin_cases p <;> simp [cyclicTwoCocycle, hs, hn]

/-- All values of the representatives are phases. -/
theorem cyclicTwoCocycle_norm (p : Fin 2) (a b c : Multiplicative (ZMod 2)) :
    ‖(cyclicTwoCocycle p (a, b, c) : ℂ)‖ = 1 := by
  dsimp only [cyclicTwoCocycle]
  split_ifs <;> simp

/-- The inversion scalar is precisely the sign `(-1)^p`. -/
@[simp]
theorem cyclicTwoCocycle_sigma_generator (p : Fin 2) :
    sigma (cyclicTwoCocycle p) s₂ = (-1) ^ p.val := by
  have hs : s₂⁻¹ = s₂ := by decide
  simp [sigma, hs]

/-- The sign-minus representative has nonzero class in `H³(ℤ₂, ℂˣ)`, even when arbitrary (not
necessarily normalized) scalar two-cochains are allowed. -/
theorem cyclicTwoCocycle_one_H3π_ne_zero :
    groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ (cyclicTwoCocycle_isMulCocycle₃ 1)) ≠ 0 := by
  rw [H3π_ne_zero_iff_sigma_generator_eq_neg_one (cyclicTwoCocycle_isMulCocycle₃ 1)
    (cyclicTwoCocycle_isNormalized₃ 1)]
  simp

/-- The two explicit representatives have equal `H³(ℤ₂, ℂˣ)` classes exactly when their
parameters agree. The witnessing two-cochain is not required to be normalized. -/
theorem H3π_cyclicTwoCocycle_eq_iff (p q : Fin 2) :
    groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ (cyclicTwoCocycle_isMulCocycle₃ p)) =
      groupCohomology.H3π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ (cyclicTwoCocycle_isMulCocycle₃ q)) ↔
      p = q := by
  constructor
  · intro h
    fin_cases p <;> fin_cases q
    · rfl
    · refine False.elim (cyclicTwoCocycle_one_H3π_ne_zero ?_)
      rw [← h, H3π_eq_zero_iff_isMulCoboundary₃]
      change groupCohomology.IsMulCoboundary₃ (cyclicTwoCocycle 0)
      rw [cyclicTwoCocycle_zero]
      simpa only [div_self'] using
        isMulCoboundary₃_div_self (1 : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2) → ℂˣ)
    · refine False.elim (cyclicTwoCocycle_one_H3π_ne_zero ?_)
      rw [h, H3π_eq_zero_iff_isMulCoboundary₃]
      change groupCohomology.IsMulCoboundary₃ (cyclicTwoCocycle 0)
      rw [cyclicTwoCocycle_zero]
      simpa only [div_self'] using
        isMulCoboundary₃_div_self (1 : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2) → ℂˣ)
    · rfl
  · rintro rfl
    rfl

/-- A normalized gauge leaves the generator-triple sign unchanged. -/
theorem cyclicTwoCocycle_d₂₃_mul_generator (p : Fin 2)
    {β : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → ℂˣ} (hβ : IsNormalized₂ β) :
    ((scalarRepresentationEquiv (Multiplicative (ZMod 2))).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) ℂˣ)
          (fun q ↦ scalarRepresentationEquiv (Multiplicative (ZMod 2))
            (Additive.ofMul (β q))) (s₂, s₂, s₂))).toMul *
        cyclicTwoCocycle p (s₂, s₂, s₂) =
      (-1) ^ p.val := by
  have hs : s₂ * s₂ = 1 := by decide
  rw [d₂₃_toMul_apply]
  simp [hs, hβ.1, hβ.2]

end ScalarCohomology
