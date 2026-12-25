/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
public import QICLean.Algebra.Cohomology.ProjectiveRepresentation
public import Mathlib.Analysis.CStarAlgebra.Matrix
import QICLean.Analysis.Cohomology.ProjectiveUnitary
import QICLean.Spectral.Eigenvalue.StampfliDerivationNorm
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Rigidity of the class of a unitary projective representation

Two unitary projective representations of a group on `ℂ^D` whose matrices agree, up to phases, with
an error less than `2 / (3 D)` have the same class in `H²(G, ℂˣ)`. The same holds if their actions
by conjugation differ by less than `2 / (3 D)`. The group is arbitrary.

Put `V_g = c_g W_g U_g`, with `W_g` close to the identity. The mean of the arguments of the
eigenvalues of `W_g` gives a `D`-th root of `det W_g` close to `1`. Rephasing `U` by this root and
by `c_g` makes the `D`-th powers of the two factor systems equal. Their ratio is then a `D`-th root
of unity close to `1`, hence equal to `1`.

## Main results

* `ProjectiveRepresentation.H2π_eq_of_norm_sub_smul_le`: matrices close up to phases.
* `ProjectiveRepresentation.H2π_eq_of_norm_conj_sub_le`: actions by conjugation that are close.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ScalarCohomology
open Complex Matrix ScalarCohomology

/-- The mean of the arguments of the eigenvalues of a unitary matrix close to the identity gives a
small `D`-th root of the determinant. -/
private theorem exists_exp_pow_eq_det {D : ℕ} [NeZero D] {W : Matrix (Fin D) (Fin D) ℂ}
    (hW : W ∈ unitaryGroup (Fin D) ℂ) {ε : ℝ} (h : ‖W - 1‖ ≤ ε) :
    ∃ a : ℝ, |a| ≤ Real.pi / 2 * ε ∧ exp (a * I) ^ D = W.det := by
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hcard : W.charpoly.roots.card = D := by
    rw [← (IsAlgClosed.splits W.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hroot : ∀ z ∈ W.charpoly.roots, ‖z‖ = 1 ∧ |z.arg| ≤ Real.pi / 2 * ε := by
    intro z hz
    have hz' : z ∈ spectrum ℂ W :=
      mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hz)
    have hz1 : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary hW hz'
    refine ⟨hz1, ?_⟩
    have hsub : z - 1 ∈ spectrum ℂ (W - 1) := by
      simpa using spectrum.sub_singleton_eq W (1 : ℂ) ▸ Set.sub_mem_sub hz' (Set.mem_singleton _)
    rw [← angle_one_right (norm_ne_zero_iff.mp (by simp [hz1]))]
    exact (angle_le_mul_norm_sub hz1 (by simp)).trans (by
      gcongr
      exact (spectrum.norm_le_norm_of_mem hsub).trans h)
  refine ⟨(W.charpoly.roots.map arg).sum / D, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    refine (Multiset.abs_sum_le_sum_abs).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ (Real.pi / 2 * ε) ?_).trans ?_
    · simp only [Multiset.mem_map, Function.comp_apply]
      rintro _ ⟨z, hz, rfl⟩
      exact (hroot z hz).2
    · rw [Multiset.card_map, hcard, nsmul_eq_mul, mul_comm]
  · rw [← exp_natCast_mul, det_eq_prod_roots_charpoly]
    have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
    have hsum : (D : ℂ) * (((W.charpoly.roots.map arg).sum / D : ℝ) * I) =
        (W.charpoly.roots.map fun z ↦ (arg z : ℂ) * I).sum := by
      have hcast : (((W.charpoly.roots.map arg).sum : ℝ) : ℂ) =
          (W.charpoly.roots.map fun z ↦ (arg z : ℂ)).sum := by
        simpa using map_multiset_sum ofRealHom (W.charpoly.roots.map arg)
      rw [Multiset.sum_map_mul_right, ← hcast]
      push_cast
      field_simp
    rw [hsum, exp_multiset_sum, Multiset.map_map]
    exact congrArg _ ((Multiset.map_congr rfl fun z hz ↦ by
      simpa [(hroot z hz).1] using norm_mul_exp_arg_mul_I z).trans (Multiset.map_id _))

namespace ProjectiveRepresentation

variable {G : Type} [Group G] {D : ℕ} [NeZero D] {ω₀ ω₁ : ScalarCocycle G}

/-- **Unitary projective representations that are close up to phases have the same class.** If
`‖ρ₁(g) - c_g ρ₀(g)‖ ≤ ε` for phases `c_g` and `ε < 2 / (3 D)`, then the factor systems of `ρ₀` and
`ρ₁` have the same class in `H²(G, ℂˣ)`. -/
theorem H2π_eq_of_norm_sub_smul_le (ρ₀ : ProjectiveRepresentation (D := D) ω₀)
    (ρ₁ : ProjectiveRepresentation (D := D) ω₁)
    (h₀ : ∀ g, (ρ₀.X g : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ)
    (h₁ : ∀ g, (ρ₁.X g : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ)
    {c : G → ℂ} (hc : ∀ g, ‖c g‖ = 1) {ε : ℝ} (hε : 3 * D * ε < 2)
    (h : ∀ g, ‖(ρ₁.X g : Matrix (Fin D) (Fin D) ℂ) -
      c g • (ρ₀.X g : Matrix (Fin D) (Fin D) ℂ)‖ ≤ ε) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D))) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D))) := by
  let U (g : G) := (ρ₀.X g : Matrix (Fin D) (Fin D) ℂ)
  let V (g : G) := (ρ₁.X g : Matrix (Fin D) (Fin D) ℂ)
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hc0 (g : G) : c g ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  -- the determinant of `V U⁻¹ / c` and its root
  have hroot (g : G) : ∃ a : ℝ, |a| ≤ Real.pi / 2 * ε ∧
      (V g).det = (c g * exp (a * I)) ^ D * (U g).det := by
    have hUU : U g * star (U g) = 1 := mem_unitaryGroup_iff.mp (h₀ g)
    have hunit : (c g)⁻¹ ∈ unitary ℂ := by
      rw [Unitary.mem_iff_self_mul_star, RCLike.star_def, mul_conj, normSq_eq_norm_sq, norm_inv, hc]
      simp
    have hW : (c g)⁻¹ • (V g * star (U g)) ∈ unitaryGroup (Fin D) ℂ :=
      Unitary.smul_mem_of_mem hunit (mul_mem (h₁ g) (Unitary.star_mem (h₀ g)))
    have hsub : (c g)⁻¹ • (V g * star (U g)) - 1 = (c g)⁻¹ • ((V g - c g • U g) * star (U g)) := by
      rw [sub_mul, smul_mul_assoc, hUU, smul_sub, smul_smul, inv_mul_cancel₀ (hc0 g), one_smul]
    obtain ⟨a, ha, hdet⟩ := exists_exp_pow_eq_det hW (ε := ε) (by
      rw [hsub, norm_smul, norm_inv, hc, inv_one, one_mul,
        CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (h₀ g))]
      exact h g)
    refine ⟨a, ha, ?_⟩
    have hVW : V g = c g • ((c g)⁻¹ • (V g * star (U g)) * U g) := by
      rw [smul_mul_assoc, smul_smul, mul_inv_cancel₀ (hc0 g), one_smul, mul_assoc,
        mem_unitaryGroup_iff'.mp (h₀ g), mul_one]
    rw [hVW, det_smul, det_mul, ← hdet, Fintype.card_fin]
    ring
  choose a ha hdet using hroot
  -- the ratio of the two factor systems, after both changes of phase
  have hω₀ (g h : G) : ‖(ω₀ (g, h) : ℂ)‖ = 1 := ρ₀.norm_factor_eq_one_of_unitary h₀ g h
  have hω₁ (g h : G) : ‖(ω₁ (g, h) : ℂ)‖ = 1 := ρ₁.norm_factor_eq_one_of_unitary h₁ g h
  have hclose (g k : G) :
      ‖(ω₁ (g, k) : ℂ) * c (g * k) - c g * c k * (ω₀ (g, k) : ℂ)‖ ≤ 3 * ε := by
    have key : ((ω₁ (g, k) : ℂ) * c (g * k) - c g * c k * (ω₀ (g, k) : ℂ)) • U (g * k) =
        (V g - c g • U g) * V k + c g • (U g * (V k - c k • U k)) -
          (ω₁ (g, k) : ℂ) • (V (g * k) - c (g * k) • U (g * k)) := by
      have e₀ : U g * U k = (ω₀ (g, k) : ℂ) • U (g * k) := ρ₀.map_mul g k
      have e₁ : V g * V k = (ω₁ (g, k) : ℂ) • V (g * k) := ρ₁.map_mul g k
      rw [sub_mul, mul_sub, smul_sub, smul_sub, e₁, mul_smul_comm, e₀, smul_mul_assoc]
      module
    have hn := congrArg norm key
    rw [norm_smul, CStarRing.norm_of_mem_unitary (h₀ (g * k)), mul_one] at hn
    rw [hn]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [CStarRing.norm_mul_mem_unitary _ (h₁ k), norm_smul, norm_smul, hc, hω₁,
      CStarRing.norm_mem_unitary_mul _ (h₀ g), one_mul, one_mul]
    linarith [h g, h k, h (g * k)]
  apply (H2π_eq_iff_isMulCoboundary₂_div _ _).mpr
  apply (isMulCoboundary₂_div_iff _ _).mpr
  refine ⟨fun g ↦ Units.mk0 (c g * exp (a g * I)) (mul_ne_zero (hc0 g) (exp_ne_zero _)),
    fun g k ↦ ?_⟩
  -- the ratio `ξ` before the change of phase by the roots, close to `1`
  have hden : c g * c k * (ω₀ (g, k) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hc0 g) (hc0 k)) (Units.ne_zero _)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, (ω₁ (g, k) : ℂ) * c (g * k) = c g * c k * (ω₀ (g, k) : ℂ) * ξ :=
    ⟨_, (mul_div_cancel₀ _ hden).symm⟩
  have hξ1 : ‖ξ‖ = 1 := by
    simpa [hc, hω₀, hω₁] using (congrArg norm hξ).symm
  have hξ2 : ‖ξ - 1‖ ≤ 3 * ε := by
    have := hclose g k
    rw [hξ, ← mul_sub_one, norm_mul] at this
    simpa [hc, hω₀] using this
  have harg : |ξ.arg| ≤ Real.pi / 2 * (3 * ε) := by
    rw [← angle_one_right (norm_ne_zero_iff.mp (by simp [hξ1]))]
    exact (angle_le_mul_norm_sub hξ1 (by simp)).trans (by gcongr)
  have hξe : ξ = exp (ξ.arg * I) := by simpa [hξ1] using (norm_mul_exp_arg_mul_I ξ).symm
  let θ : ℝ := ξ.arg + a (g * k) - a g - a k
  have hθ : |θ| ≤ 3 * Real.pi * ε := by
    have := abs_le.mp harg
    have := abs_le.mp (ha g)
    have := abs_le.mp (ha k)
    have := abs_le.mp (ha (g * k))
    exact abs_le.mpr ⟨by simp only [θ]; linarith, by simp only [θ]; linarith⟩
  have hratio : (ω₁ (g, k) : ℂ) * (c (g * k) * exp (a (g * k) * I)) =
      c g * exp (a g * I) * (c k * exp (a k * I)) * (ω₀ (g, k) : ℂ) * exp (θ * I) := by
    have he : exp (ξ.arg * I) * exp (a (g * k) * I) =
        exp (a g * I) * exp (a k * I) * exp (θ * I) := by
      simp only [← exp_add, θ]
      congr 1
      push_cast
      ring
    rw [← mul_assoc, hξ, mul_assoc (_ * _), hξe, he]
    ring
  have hpow : exp (θ * I) ^ D = 1 := by
    have e₀ := congrArg det (show U g * U k = (ω₀ (g, k) : ℂ) • U (g * k) from ρ₀.map_mul g k)
    have e₁ := congrArg det (show V g * V k = (ω₁ (g, k) : ℂ) • V (g * k) from ρ₁.map_mul g k)
    rw [det_mul, det_smul, Fintype.card_fin] at e₀ e₁
    rw [hdet, hdet, hdet] at e₁
    have hU : (U g).det * (U k).det ≠ 0 :=
      mul_ne_zero (ρ₀.X g).det_ne_zero (ρ₀.X k).det_ne_zero
    have hq : (c g * exp (a g * I) * (c k * exp (a k * I))) ^ D ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (mul_ne_zero (hc0 _) (exp_ne_zero _))
        (mul_ne_zero (hc0 _) (exp_ne_zero _)))
    have hr := congrArg (· ^ D * (U (g * k)).det) hratio
    simp only [mul_pow] at hr hq e₁
    refine mul_left_cancel₀ (mul_ne_zero hq hU) ?_
    rw [mul_one]
    linear_combination (exp (a g * I) ^ D * c g ^ D * c k ^ D * exp (a k * I) ^ D *
      exp (θ * I) ^ D) * e₀ - hr - e₁
  have hone : exp (θ * I) = 1 := by
    rw [← exp_natCast_mul, exp_eq_one_iff] at hpow
    obtain ⟨n, hn⟩ := hpow
    have hn' : D * θ = n * (2 * Real.pi) := by
      have : ((D * θ : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast
        exact mul_right_cancel₀ I_ne_zero (by linear_combination hn)
      exact_mod_cast this
    have hlt : |(n : ℝ)| < 1 := by
      have h2π : 0 < 2 * Real.pi := Real.two_pi_pos
      have h1 : |(n : ℝ)| * (2 * Real.pi) ≤ D * (3 * Real.pi * ε) := by
        calc |(n : ℝ)| * (2 * Real.pi) = |(n : ℝ) * (2 * Real.pi)| := by
              rw [abs_mul, abs_of_pos h2π]
          _ = D * |θ| := by rw [← hn', abs_mul, abs_of_pos hD]
          _ ≤ _ := by gcongr
      nlinarith [Real.pi_pos]
    have hn0 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.mp this
    rw [hn0, Int.cast_zero, zero_mul] at hn'
    rw [(mul_eq_zero.mp hn').resolve_left hD.ne']
    simp
  apply Units.ext
  rw [hone, mul_one] at hratio
  push_cast
  rw [Units.val_mk0, Units.val_mk0, Units.val_mk0, mul_right_comm, ← div_eq_mul_inv, eq_div_iff
    (mul_ne_zero (hc0 _) (exp_ne_zero _))]
  exact hratio

/-- **Unitary projective representations with close actions by conjugation have the same class.** If
`‖ρ₁(g) M ρ₁(g)⁻¹ - ρ₀(g) M ρ₀(g)⁻¹‖ ≤ ε ‖M‖` for all `M`, with `ε < 2 / (3 D)`, then the factor
systems of `ρ₀` and `ρ₁` have the same class in `H²(G, ℂˣ)`. -/
theorem H2π_eq_of_norm_conj_sub_le (ρ₀ : ProjectiveRepresentation (D := D) ω₀)
    (ρ₁ : ProjectiveRepresentation (D := D) ω₁)
    (h₀ : ∀ g, (ρ₀.X g : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ)
    (h₁ : ∀ g, (ρ₁.X g : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ)
    {ε : ℝ} (hε : 3 * D * ε < 2)
    (h : ∀ g, ∀ M : Matrix (Fin D) (Fin D) ℂ,
      ‖(ρ₁.X g : Matrix (Fin D) (Fin D) ℂ) * M * (ρ₁.X g : Matrix (Fin D) (Fin D) ℂ)ᴴ -
        (ρ₀.X g : Matrix (Fin D) (Fin D) ℂ) * M * (ρ₀.X g : Matrix (Fin D) (Fin D) ℂ)ᴴ‖ ≤
          ε * ‖M‖) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D))) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D))) := by
  have hD : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr (NeZero.pos D)
  have hphase (g : G) : ∃ c : ℂ, ‖c‖ = 1 ∧ ‖(ρ₁.X g : Matrix (Fin D) (Fin D) ℂ) -
      c • (ρ₀.X g : Matrix (Fin D) (Fin D) ℂ)‖ ≤ ε := by
    have hU := h₀ g
    have hV := h₁ g
    have hg := h g
    generalize (ρ₀.X g : Matrix (Fin D) (Fin D) ℂ) = U at hU hg
    generalize (ρ₁.X g : Matrix (Fin D) (Fin D) ℂ) = V at hV hg
    simp only [← star_eq_conjTranspose] at hg
    let W := V * star U
    have hW : W ∈ unitaryGroup (Fin D) ℂ := mul_mem hV (Unitary.star_mem hU)
    -- the scalar nearest to `W`, which the commutator with one reflection `R` detects
    obtain ⟨c, v, -, -, hR, hnorm, htwo, -⟩ := exists_reflection_attaining_norm_commutatorCLM W
    generalize unitLineReflection v = R at hR hnorm
    have hcomm : ‖GaussianFilter.commutatorCLM W R‖ ≤ ε := by
      have hWR : (W * R - R * W) * star W =
          V * (star U * R * U) * star V - U * (star U * R * U) * star U := by
        have e₁ : U * star U = 1 := mem_unitaryGroup_iff.mp hU
        have e₂ : W * star W = 1 := mem_unitaryGroup_iff.mp hW
        have e₃ : U * (star U * R * U) * star U = (U * star U) * R * (U * star U) := by
          simp only [mul_assoc]
        rw [sub_mul, mul_assoc R, e₂, e₃, e₁, one_mul]
        simp only [W, star_mul, star_star, mul_assoc]
      have hM : ‖star U * R * U‖ = 1 :=
        CStarRing.norm_of_mem_unitary (mul_mem (mul_mem (Unitary.star_mem hU) hR) hU)
      rw [GaussianFilter.commutatorCLM_apply,
        ← CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hW), hWR]
      simpa [hM] using hg (star U * R * U)
    have hc : ‖W - c • 1‖ ≤ ε / 2 := by linarith
    have hW1 : ‖W‖ = 1 := CStarRing.norm_of_mem_unitary hW
    have hc1 : ‖c • (1 : Matrix (Fin D) (Fin D) ℂ)‖ = ‖c‖ := by rw [norm_smul, norm_one, mul_one]
    have hdiff : |1 - ‖c‖| ≤ ε / 2 := by
      rw [← hW1, ← hc1]
      exact (abs_norm_sub_norm_le _ _).trans hc
    have hε0 : 0 ≤ ε := by linarith [(norm_nonneg _).trans hc]
    have hcpos : 0 < ‖c‖ := by
      have := (abs_le.mp hdiff).2
      nlinarith
    refine ⟨c / ‖c‖, by simp [hcpos.ne'], ?_⟩
    have hsplit : V - (c / ‖c‖) • U =
        ((W - c • 1) + (c - c / ‖c‖) • (1 : Matrix (Fin D) (Fin D) ℂ)) * U := by
      have : W * U = V := by rw [mul_assoc, mem_unitaryGroup_iff'.mp hU, mul_one]
      rw [add_mul, sub_mul, this, smul_mul_assoc, smul_mul_assoc, one_mul, sub_smul]
      abel
    have hcc : ‖c - c / ‖c‖‖ = |1 - ‖c‖| := by
      have : c - c / ‖c‖ = c / ‖c‖ * ((‖c‖ - 1 : ℝ) : ℂ) := by
        have := ofReal_ne_zero.mpr hcpos.ne'
        push_cast
        field_simp
      rw [this, norm_mul, norm_div, norm_real, norm_real, norm_norm, div_self hcpos.ne', one_mul,
        Real.norm_eq_abs, abs_sub_comm]
    rw [hsplit, CStarRing.norm_mul_mem_unitary _ hU]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_one, mul_one, hcc]
    linarith
  choose c hc hcε using hphase
  exact H2π_eq_of_norm_sub_smul_le ρ₀ ρ₁ h₀ h₁ hc hε hcε

end ProjectiveRepresentation
