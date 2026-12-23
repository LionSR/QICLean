/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import QICLean.Algebra.Cohomology.CocycleCohomology
public import QICLean.Algebra.Cohomology.PermutationCochains
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import QICLean.Algebra.Cohomology.LSymbol

/-!
# Time reversal and real scalar three-cocycles

This file studies complex conjugation of scalar three-cochains `ω : G × G × G → ℂˣ` and
permutation-coefficient two-cochains `F : G × G → PermutationCochains.representation G X ℂˣ`,
acting pointwise through `star`. It formalizes the scalar relations that arXiv:2203.12563,
subsection `sec:TRS`, lines 865--958, derives from an antiunitary time-reversal symmetry.

## Main definitions

* `Units.phaseRoot`, `Units.modulusUnit`: polar-decomposition factors in `ℂˣ`.
* `PermutationCochains.starOne`, `PermutationCochains.starTwo`: pointwise complex conjugation
  on permutation one- and two-cochains.

## Main results

* `ScalarCohomology.exists_isMulCoboundary₃_div_star_eq_self`,
  `ScalarCohomology.exists_H3π_eq_star_eq_self`: a scalar three-cochain cohomologous to its
  complex conjugate is cohomologous to a real one (lines 873--891).
* `PermutationCochains.exists_gauge_star_eq_self`: if complex conjugation of `(ω, F)` is a
  joint scalar gauge, one joint scalar gauge makes both `ω` and `F` real.
* `PermutationCochains.star_apply_eq_sub_d₁₂_apply`: the scalar step of lines 935--954.
* `PermutationCochains.phase_sq_eq_of_gauge_eq_star`: the squared phase of a conjugated
  L-symbol is a gauge ratio.

## References

* Garre-Rubio, Lootens, Molnár, arXiv:2203.12563, Section 4.3, lines 865--958.
-/

@[expose] public section

open Complex ScalarCohomology

variable {G : Type} {X : Type*} [Group G] [MulAction G X]

/-! ### Unimodular square roots of phases -/

/-- The unimodular square root `exp (i arg u / 2)` of the phase of a nonzero
complex number. -/
noncomputable def Units.phaseRoot (u : Units ℂ) : Units ℂ :=
  Units.mk0 (exp (arg (u : ℂ) / 2 * I)) (exp_ne_zero _)

/-- The modulus `|u|` of a nonzero complex number, as a complex unit. -/
noncomputable def Units.modulusUnit (u : Units ℂ) : Units ℂ :=
  Units.mk0 ((‖(u : ℂ)‖ : ℝ) : ℂ) (by simp)

/-- The phase root is unimodular: its conjugate is its inverse. -/
theorem Units.star_phaseRoot (u : Units ℂ) : star (Units.phaseRoot u) = (Units.phaseRoot u)⁻¹ := by
  apply Units.ext
  rw [Units.coe_star, Units.val_inv_eq_inv_val]
  simp only [Units.phaseRoot, Units.val_mk0]
  rw [← exp_neg, star_def, ← exp_conj]
  congr 1
  simp [map_div₀, conj_ofReal, map_ofNat]

/-- Polar decomposition `u = Units.phaseRoot u ^ 2 · |u|`. -/
theorem Units.phaseRoot_mul_phaseRoot_mul_modulusUnit (u : Units ℂ) :
    Units.phaseRoot u * Units.phaseRoot u * Units.modulusUnit u = u := by
  apply Units.ext
  simp only [Units.phaseRoot, Units.modulusUnit, Units.val_mul, Units.val_mk0]
  rw [← exp_add, ← add_mul, add_halves, mul_comm]
  exact norm_mul_exp_arg_mul_I (u : ℂ)

/-- A complex unit whose conjugate is a positive real multiple of itself is real. -/
theorem Units.star_eq_self_of_star_eq_ofReal_mul {w p : Units ℂ}
    (hp : ∃ r : ℝ, 0 < r ∧ (p : ℂ) = r) (h : star w = p * w) :
    p = 1 ∧ star w = w := by
  obtain ⟨r, hr, hpr⟩ := hp
  have hnorm := congrArg (fun u : Units ℂ ↦ ‖(u : ℂ)‖) h
  simp only [Units.coe_star, norm_star, Units.val_mul, norm_mul] at hnorm
  have hw : ‖(w : ℂ)‖ ≠ 0 := by simp
  have hpn : ‖(p : ℂ)‖ = 1 := by
    have := hnorm.symm
    field_simp at this
    linarith [this]
  have hp1 : p = 1 := by
    apply Units.ext
    rw [hpr, Units.val_one]
    rw [hpr, norm_real, Real.norm_eq_abs, abs_of_pos hr] at hpn
    simp [hpn]
  exact ⟨hp1, by simpa [hp1] using h⟩

/-! ### Scalar three-cochains -/

namespace ScalarCohomology

/-- Complex conjugation commutes with Mathlib's second differential `d₂₃` on scalar
two-cochains. -/
theorem star_d₂₃_toMul_apply (β : G × G → ℂˣ) (g h k : G) :
    star ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) (g, h, k))).toMul =
      ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (star β q))) (g, h, k))).toMul := by
  rw [d₂₃_toMul_apply, d₂₃_toMul_apply]
  apply Units.ext
  simp only [Pi.star_apply, Units.coe_star, Units.val_mul, Units.val_div_eq_div_val, star_mul',
    star_div₀]

/-- The three-coboundary of the modulus of a scalar two-cochain takes positive real
values. -/
theorem d₂₃_modulusUnit_pos (β : G × G → ℂˣ) (g h k : G) :
    ∃ r : ℝ, 0 < r ∧
      (((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (Units.modulusUnit (β q))))
          (g, h, k))).toMul : ℂ) = r := by
  refine ⟨‖(β (g, h * k) : ℂ)‖ * ‖(β (h, k) : ℂ)‖ /
      (‖(β (g, h) : ℂ)‖ * ‖(β (g * h, k) : ℂ)‖), ?_, ?_⟩
  · have := fun u : Units ℂ ↦ norm_pos_iff.2 u.ne_zero
    exact div_pos (mul_pos (this _) (this _)) (mul_pos (this _) (this _))
  rw [d₂₃_toMul_apply]
  simp [Units.modulusUnit]

/-- **Time reversal makes the anomaly real, explicit gauge.** If multiplying `ω` by `d₂₃ β`
yields `star ω`, then multiplying `ω` by `d₂₃ (phaseRoot ∘ β)` makes `ω` real
(arXiv:2203.12563, lines 873--891). -/
theorem star_d₂₃_mul_phaseRoot {β : G × G → ℂˣ} {ω : G × G × G → ℂˣ}
    (hω : (fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) * ω = star ω) :
    star ((fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (Units.phaseRoot (β q))))
          p)).toMul) * ω) =
      (fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (Units.phaseRoot (β q))))
          p)).toMul) * ω := by
  let s : G × G → ℂˣ := fun p ↦ Units.phaseRoot (β p)
  let N : G × G → ℂˣ := fun p ↦ Units.modulusUnit (β p)
  let d (γ : G × G → ℂˣ) : G × G × G → ℂˣ :=
    fun p ↦ ((scalarRepresentationEquiv G).symm
      (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
        (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (γ q))) p)).toMul
  have hd_mul (γ₁ γ₂ : G × G → ℂˣ) : d (γ₁ * γ₂) = d γ₁ * d γ₂ := by
    funext ⟨g, h, k⟩
    simp only [d, Pi.mul_apply]
    rw [d₂₃_toMul_apply, d₂₃_toMul_apply, d₂₃_toMul_apply]
    apply Units.ext; push_cast; field_simp
  have hd_one : d 1 = 1 := by
    funext ⟨g, h, k⟩
    simp only [d, Pi.one_apply]
    rw [d₂₃_toMul_apply]
    simp
  have hβ : β = s * s * N := by
    funext ⟨g, h⟩
    exact (Units.phaseRoot_mul_phaseRoot_mul_modulusUnit (β (g, h))).symm
  have hs : star s = s⁻¹ := by
    funext ⟨g, h⟩
    exact Units.star_phaseRoot (β (g, h))
  have hstar : star (d s * ω) = d N * (d s * ω) := by
    funext ⟨g, h, k⟩
    have hpt := congrFun hω (g, h, k)
    have hspt : star (d s (g, h, k)) = d s⁻¹ (g, h, k) := by
      simpa only [hs] using star_d₂₃_toMul_apply s g h k
    have h1 : star (d s (g, h, k) * ω (g, h, k)) =
        d s⁻¹ (g, h, k) * (d β (g, h, k) * ω (g, h, k)) := by
      simp only [star_mul', hspt]
      simpa only [d, Pi.mul_apply, Pi.star_apply] using
        congrArg (d s⁻¹ (g, h, k) * ·) hpt.symm
    have h2 : d s⁻¹ * d β = d N * d s := by
      rw [← hd_mul, ← hd_mul, hβ]
      congr 1
      funext ⟨a, b⟩
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [mul_comm (s (a, b) * s (a, b)), mul_left_comm (s (a, b))⁻¹, inv_mul_cancel_left]
    have h2pt := congrFun h2 (g, h, k)
    simp only [Pi.star_apply, Pi.mul_apply] at h2pt ⊢
    rw [h1, ← mul_assoc, h2pt, mul_assoc]
  funext ⟨g, h, k⟩
  have hpt := congrFun hstar (g, h, k)
  simp only [Pi.star_apply, Pi.mul_apply] at hpt ⊢
  exact (Units.star_eq_self_of_star_eq_ofReal_mul (d₂₃_modulusUnit_pos β g h k) hpt).2

/-- **Time reversal makes the anomaly real.** A scalar three-cochain differing from its
complex conjugate by a coboundary differs by a coboundary from a real-valued one
(arXiv:2203.12563, lines 873--891). -/
theorem exists_isMulCoboundary₃_div_star_eq_self {ω : G × G × G → ℂˣ}
    (h : groupCohomology.IsMulCoboundary₃ (ω / star ω)) :
    ∃ ω' : G × G × G → ℂˣ, groupCohomology.IsMulCoboundary₃ (ω' / ω) ∧ star ω' = ω' := by
  obtain ⟨β, hβ⟩ := (isMulCoboundary₃_div_iff ω (star ω)).1 h
  have hω : (fun p ↦ ((scalarRepresentationEquiv G).symm
      (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
        (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (star β q))) p)).toMul) * ω =
      star ω := by
    funext ⟨g, h, k⟩
    have hpt := congrArg star (hβ g h k)
    simp only [Pi.star_apply, star_mul', star_star] at hpt
    have hst : star ((β (g, h * k) * β (h, k)) / (β (g, h) * β (g * h, k))) =
        (star β (g, h * k) * star β (h, k)) / (star β (g, h) * star β (g * h, k)) := by
      apply Units.ext
      simp only [Pi.star_apply, Units.coe_star, Units.val_mul, Units.val_div_eq_div_val,
        star_mul', star_div₀]
    rw [hst] at hpt
    rw [Pi.mul_apply, Pi.star_apply, d₂₃_toMul_apply]
    exact hpt
  refine ⟨_, ?_, star_d₂₃_mul_phaseRoot hω⟩
  rw [isMulCoboundary₃_div_iff]
  refine ⟨fun p ↦ Units.phaseRoot (star β p), fun g h k ↦ ?_⟩
  rw [Pi.mul_apply, d₂₃_toMul_apply]

/-- **Time reversal makes a three-cocycle real in `H³(G, ℂˣ)`.** If a scalar three-cocycle
has the same `H³` class as its complex conjugate, then its `H³` class has a real-valued
cocycle representative (arXiv:2203.12563, lines 873--891). -/
theorem exists_H3π_eq_star_eq_self {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω)
    (hstar_cocycle : groupCohomology.IsMulCocycle₃ (star ω))
    (h : groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ hω) =
      groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃ hstar_cocycle)) :
    ∃ (ω' : G × G × G → ℂˣ) (hω' : groupCohomology.IsMulCocycle₃ ω'),
      groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
          (groupCohomology.cocyclesOfIsMulCocycle₃ hω') =
        groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
          (groupCohomology.cocyclesOfIsMulCocycle₃ hω) ∧
        star ω' = ω' := by
  obtain ⟨ω', hcob, hreal⟩ :=
    exists_isMulCoboundary₃_div_star_eq_self
      ((H3π_eq_iff_isMulCoboundary₃_div hω hstar_cocycle).1 h)
  have hω' := isMulCocycle₃_of_isMulCoboundary₃_div hω hcob
  exact ⟨ω', hω', (H3π_eq_iff_isMulCoboundary₃_div hω' hω).2 hcob, hreal⟩

end ScalarCohomology

/-! ### Permutation-coefficient two-cochains -/

namespace PermutationCochains

/-- Pointwise complex conjugation of a permutation one-cochain. -/
noncomputable def starOne (c : G → representation G X ℂˣ) : G → representation G X ℂˣ :=
  oneCochainEquiv (star (oneCochainEquiv.symm c))

/-- Pointwise complex conjugation of a permutation two-cochain. -/
noncomputable def starTwo (F : G × G → representation G X ℂˣ) :
    G × G → representation G X ℂˣ :=
  twoCochainEquiv (star (twoCochainEquiv.symm F))

@[simp]
theorem oneCochainEquiv_symm_starOne (c : G → representation G X ℂˣ) (g : G) (x : X) :
    oneCochainEquiv.symm (starOne c) g x = star (oneCochainEquiv.symm c g x) := by
  rw [starOne, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem twoCochainEquiv_symm_starTwo (F : G × G → representation G X ℂˣ) (x : X) (g h : G) :
    twoCochainEquiv.symm (starTwo F) x g h = star (twoCochainEquiv.symm F x g h) := by
  rw [starTwo, Equiv.symm_apply_apply]
  rfl

/-- Complex conjugation commutes with the joint scalar gauge on permutation two-cochains. -/
theorem starTwo_gauge (F : G × G → representation G X ℂˣ) (β : G × G → ℂˣ)
    (c : G → representation G X ℂˣ) :
    starTwo (F + constCochain (G := G) (X := X) β -
        groupCohomology.d₁₂ (representation G X ℂˣ) c) =
      starTwo F + constCochain (G := G) (X := X) (star β) -
        groupCohomology.d₁₂ (representation G X ℂˣ) (starOne c) := by
  apply twoCochainEquiv.symm.injective
  funext x g h
  rw [twoCochainEquiv_symm_starTwo, twoCochainEquiv_symm_gauge, twoCochainEquiv_symm_gauge,
    twoCochainEquiv_symm_starTwo, oneCochainEquiv_symm_starOne, oneCochainEquiv_symm_starOne,
    oneCochainEquiv_symm_starOne, Pi.star_apply]
  apply Units.ext
  simp only [Units.coe_star, Units.val_mul, Units.val_div_eq_div_val, star_mul', star_div₀]

/-- The joint scalar gauge by the moduli of `β` and `c` has positive real prefactor. -/
theorem gauge_modulusUnit_pos (β : G × G → ℂˣ) (c : G → representation G X ℂˣ)
    (x : X) (g h : G) :
    ∃ r : ℝ, 0 < r ∧
      (((Units.modulusUnit (oneCochainEquiv.symm c (g * h) x) * Units.modulusUnit (β (g, h))) /
        (Units.modulusUnit (oneCochainEquiv.symm c g (h • x)) *
          Units.modulusUnit (oneCochainEquiv.symm c h x)) : Units ℂ) : ℂ) = r := by
  refine ⟨‖((oneCochainEquiv.symm c (g * h) x : ℂˣ) : ℂ)‖ * ‖(β (g, h) : ℂ)‖ /
      (‖((oneCochainEquiv.symm c g (h • x) : ℂˣ) : ℂ)‖ *
        ‖((oneCochainEquiv.symm c h x : ℂˣ) : ℂ)‖), ?_, ?_⟩
  · have := fun u : Units ℂ ↦ norm_pos_iff.2 u.ne_zero
    exact div_pos (mul_pos (this _) (this _)) (mul_pos (this _) (this _))
  simp [Units.modulusUnit]

/-- **Time reversal makes the L-symbols real, explicit gauge.** If the joint gauge by
`(β, c)` maps `F` to `starTwo F`, then the joint gauge by the unimodular square roots of
the phases of `β` and `c` makes `F` real. -/
theorem starTwo_gauge_phaseRoot {β : G × G → ℂˣ} {c : G → representation G X ℂˣ}
    {F : G × G → representation G X ℂˣ}
    (hF : F + constCochain (G := G) (X := X) β -
        groupCohomology.d₁₂ (representation G X ℂˣ) c = starTwo F) :
    starTwo (F + constCochain (G := G) (X := X) (fun p ↦ Units.phaseRoot (β p)) -
        groupCohomology.d₁₂ (representation G X ℂˣ)
          (oneCochainEquiv (fun g x ↦ Units.phaseRoot (oneCochainEquiv.symm c g x)))) =
      F + constCochain (G := G) (X := X) (fun p ↦ Units.phaseRoot (β p)) -
        groupCohomology.d₁₂ (representation G X ℂˣ)
          (oneCochainEquiv (fun g x ↦ Units.phaseRoot (oneCochainEquiv.symm c g x))) := by
  set s : G × G → ℂˣ := fun p ↦ Units.phaseRoot (β p)
  set N : G × G → ℂˣ := fun p ↦ Units.modulusUnit (β p)
  set t : G → representation G X ℂˣ :=
    oneCochainEquiv (fun g x ↦ Units.phaseRoot (oneCochainEquiv.symm c g x))
  set M : G → representation G X ℂˣ :=
    oneCochainEquiv (fun g x ↦ Units.modulusUnit (oneCochainEquiv.symm c g x))
  have hβ : β = s * s * N := by
    funext ⟨g, h⟩
    exact (Units.phaseRoot_mul_phaseRoot_mul_modulusUnit (β (g, h))).symm
  have hc : c = t + t + M := by
    apply oneCochainEquiv.symm.injective
    funext g x
    simp only [oneCochainEquiv_symm_add, t, M, Equiv.symm_apply_apply]
    exact (Units.phaseRoot_mul_phaseRoot_mul_modulusUnit (oneCochainEquiv.symm c g x)).symm
  have hs : star s = s⁻¹ := by
    funext ⟨g, h⟩
    exact Units.star_phaseRoot (β (g, h))
  have ht : starOne t = -t := by
    apply oneCochainEquiv.symm.injective
    funext g x
    simp only [oneCochainEquiv_symm_starOne, oneCochainEquiv_symm_neg, t, Equiv.symm_apply_apply]
    exact Units.star_phaseRoot (oneCochainEquiv.symm c g x)
  have hstar :
      starTwo (F + constCochain (G := G) (X := X) s -
          groupCohomology.d₁₂ (representation G X ℂˣ) t) =
        (F + constCochain (G := G) (X := X) s -
          groupCohomology.d₁₂ (representation G X ℂˣ) t) +
          constCochain (G := G) (X := X) N -
          groupCohomology.d₁₂ (representation G X ℂˣ) M := by
    rw [starTwo_gauge, hs, ht, ← hF, hβ, hc]
    simp only [constCochain_mul, constCochain_inv, map_add, map_neg]
    abel
  apply twoCochainEquiv.symm.injective
  funext x g h
  have hpt := congrFun (congrFun (congrFun (congrArg twoCochainEquiv.symm hstar) x) g) h
  rw [twoCochainEquiv_symm_starTwo] at hpt ⊢
  conv_rhs at hpt => rw [twoCochainEquiv_symm_gauge]
  have hM : ∀ g' x', oneCochainEquiv.symm M g' x' =
      Units.modulusUnit (oneCochainEquiv.symm c g' x') := fun g' x' ↦ by
    simp only [M, Equiv.symm_apply_apply]
  simp only [hM] at hpt
  exact (Units.star_eq_self_of_star_eq_ofReal_mul (gauge_modulusUnit_pos β c x g h) hpt).2

/-- **Time reversal makes the anomaly and the L-symbols jointly real.** If complex
conjugation of `(ω, F)` is the joint scalar gauge by `(β, c)`, then a single joint scalar
gauge makes both real. -/
theorem exists_gauge_star_eq_self {β : G × G → ℂˣ} {c : G → representation G X ℂˣ}
    {ω : G × G × G → ℂˣ} {F : G × G → representation G X ℂˣ}
    (hω : (fun p ↦ ((scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β q))) p)).toMul) * ω = star ω)
    (hF : F + constCochain (G := G) (X := X) β -
        groupCohomology.d₁₂ (representation G X ℂˣ) c = starTwo F) :
    ∃ (β' : G × G → ℂˣ) (c' : G → representation G X ℂˣ),
      star ((fun p ↦ ((scalarRepresentationEquiv G).symm
          (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
            (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β' q))) p)).toMul) * ω) =
        (fun p ↦ ((scalarRepresentationEquiv G).symm
          (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
            (fun q ↦ scalarRepresentationEquiv G (Additive.ofMul (β' q))) p)).toMul) * ω ∧
      starTwo (F + constCochain (G := G) (X := X) β' -
          groupCohomology.d₁₂ (representation G X ℂˣ) c') =
        F + constCochain (G := G) (X := X) β' -
          groupCohomology.d₁₂ (representation G X ℂˣ) c' :=
  ⟨_, _, ScalarCohomology.star_d₂₃_mul_phaseRoot hω, starTwo_gauge_phaseRoot hF⟩

/-- **Corrected L-symbol relation under time reversal.** Let `T` be a nonzero vector of a
complex vector space and `P = L*ˣ_{g,h} T`. If
`γ_{h,x} γ_{g,h·x} P = Lˣ_{g,h} γ_{gh,x} T`, then
`L*ˣ_{g,h} = γ_{gh,x} / (γ_{h,x} γ_{g,h·x}) · Lˣ_{g,h}`, that is, the conjugate of `L` is
the action-gauge shift `F - d₁₂ c`.

This is the scalar step of arXiv:2203.12563, lines 935--954.

**Local fix (conjugate ratio in `TRSF1group`):** The source prints the consequence,
`TRSF1group` at line 954, as `|Lˣ_{g,h}|² = γ_{gh,x} / (γ_{h,x} γ_{g,h·x})`. Its own display
at lines 935--952 together with the conjugate of `F1group` gives the ratio `L* / L` in place
of `|L|²`, and the printed form fails for an on-site `ℤ₂ × ℤ₂` symmetry. This declaration and
`PermutationCochains.phase_sq_eq_of_gauge_eq_star` use the corrected ratio. See
https://sirui-lu.com/TNLean/paper-gaps/glm23_time_reversal_l_symbol.pdf. -/
theorem star_apply_eq_sub_d₁₂_apply {E : Type*} [AddCommGroup E] [Module ℂ E]
    {c : G → representation G X ℂˣ} {F : G × G → representation G X ℂˣ}
    {x : X} {g h : G} {T P : E}
    (hT : T ≠ 0) (hconj : P = (star ((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ)) • T)
    (hdisp : (((oneCochainEquiv.symm c h x : ℂˣ) : ℂ) *
        ((oneCochainEquiv.symm c g (h • x) : ℂˣ) : ℂ)) • P =
      (((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ) *
        ((oneCochainEquiv.symm c (g * h) x : ℂˣ) : ℂ)) • T) :
    star (twoCochainEquiv.symm F x g h) =
      twoCochainEquiv.symm (F - groupCohomology.d₁₂ (representation G X ℂˣ) c) x g h := by
  rw [hconj, smul_smul] at hdisp
  have hscalar := smul_left_injective ℂ hT hdisp
  apply Units.ext
  rw [Units.coe_star, twoCochainEquiv_symm_sub, twoCochainEquiv_symm_d₁₂]
  simp only [Units.val_mul, Units.val_div_eq_div_val]
  have h1 : ((oneCochainEquiv.symm c h x : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : ((oneCochainEquiv.symm c g (h • x) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h3 : ((oneCochainEquiv.symm c (g * h) x : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp
  linear_combination hscalar

/-- **The squared phase of an L-symbol is a gauge ratio.** If the conjugate of `F` is its
joint gauge by `(β, c)`, then the square of the phase `Lˣ_{g,h} / |Lˣ_{g,h}|` equals
`γ_{g,h·x} γ_{h,x} / (γ_{gh,x} β_{g,h})`.

For `β = 1` this is the correct form of arXiv:2203.12563, lines 954--957. The local
correction is recorded at `PermutationCochains.star_apply_eq_sub_d₁₂_apply`. -/
theorem phase_sq_eq_of_gauge_eq_star {β : G × G → ℂˣ} {c : G → representation G X ℂˣ}
    {F : G × G → representation G X ℂˣ}
    (hF : F + constCochain (G := G) (X := X) β -
        groupCohomology.d₁₂ (representation G X ℂˣ) c = starTwo F) (x : X) (g h : G) :
    (((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ) /
        (‖((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ)‖ : ℂ)) ^ 2 =
      ((oneCochainEquiv.symm c g (h • x) * oneCochainEquiv.symm c h x /
        (oneCochainEquiv.symm c (g * h) x * β (g, h)) : Units ℂ) : ℂ) := by
  have hpt := congrArg Units.val
    (congrFun (congrFun (congrFun (congrArg twoCochainEquiv.symm hF) x) g) h)
  rw [twoCochainEquiv_symm_gauge, twoCochainEquiv_symm_starTwo] at hpt
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.coe_star] at hpt
  have hsq : (star ((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ)) *
      ((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ) =
      ((‖((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ)‖ : ℂ)) ^ 2 := by
    rw [star_def, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
    push_cast
    ring
  have hLn : (‖((twoCochainEquiv.symm F x g h : ℂˣ) : ℂ)‖ : ℂ) ≠ 0 := by simp
  have h1 : ((oneCochainEquiv.symm c g (h • x) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : ((oneCochainEquiv.symm c h x : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h3 : ((oneCochainEquiv.symm c (g * h) x : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h4 : (β (g, h) : ℂ) ≠ 0 := Units.ne_zero _
  simp only [Units.val_mul, Units.val_div_eq_div_val]
  rw [← hpt] at hsq
  field_simp
  field_simp at hsq
  linear_combination hsq

end PermutationCochains
