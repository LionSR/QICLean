/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Hermitian.HermitianPartSum
public import QICLean.Channel.KrausMap.KrausCPTP
public import QICLean.Channel.Semigroup.LindbladForm.Basic
public import QICLean.Channel.Choi.Jamiolkowski
import QICLean.Channel.KrausMap.CompletelyPositiveClosure

/-!
# Conditionally completely positive generators (Wolf Propositions 7.2 and 7.3)

A Hermiticity-preserving map `L` has the form `L ρ = φ ρ - κ ρ - ρ κ†` with `φ` completely positive
if and only if its projected Choi matrix `P τ_L P`, `P = 𝟙 - |Ω⟩⟨Ω|`, is positive semidefinite, and
if and only if `exp (t L)` is completely positive for all `t ≥ 0`.

* If `exp (t L)` is completely positive, the difference quotients `(exp (t L) - id) / t` preserve
  Hermiticity and have positive projected Choi matrices, since that of the identity vanishes. Both
  properties pass to the limit `L`.
* If `L ρ = φ ρ - κ ρ - ρ κ†`, then
  `L ρ + s κ ρ κ† + s⁻¹ ρ = φ ρ + s⁻¹ (1 - s κ) ρ (1 - s κ)†` is completely positive for `s > 0`.
  Hence `exp (t (L + s κ · κ†))` is `exp (-t / s)` times the exponential of a completely positive
  map, and `s ↓ 0` gives `exp (t L)`.

## Main results

* `ccp_implies_choi_projected_posSemidef`, `choi_projected_posSemidef_implies_ccp`: the
  characterization of conditional complete positivity by the projected Choi matrix
  (Wolf Proposition 7.2).
* `cp_semigroup_iff_ccp_generator`: the generators of completely positive semigroups are the
  conditionally completely positive maps (Wolf Proposition 7.3).
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder TNOperatorSpace Topology
open Matrix Filter

noncomputable section

variable {D : ℕ}

/-! ## Proposition 7.2: Characterization of CCP (Wolf Proposition 7.2) -/

/-- **Wolf Proposition 7.2 (direction 1 → 2)**: If `L = φ(·) - κ(·) - (·)κ†` with `φ` CP,
then the projected Choi matrix `P τ_L P` is positive semidefinite, where
`P = 𝟙 - |Ω⟩⟨Ω|` and `τ_L` is the Choi matrix of `L`.

The proof is the Choi-side identity
`P ((L⊗id)(|Ω⟩⟨Ω|)) P = P ((φ⊗id)(|Ω⟩⟨Ω|)) P`,
because the left/right multiplication terms are annihilated by the projector `P`. -/
theorem ccp_implies_choi_projected_posSemidef
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hL : IsCCP L) :
    ChoiJamiolkowski.IsProjectedChoiPosSemidef L := by
  rcases hL with ⟨G, rfl⟩
  change (ChoiJamiolkowski.projectedChoiMatrix G.toLinearMap).PosSemidef
  rw [G.toLinearMap_eq_sub_mulLeft_mulRight,
    ChoiJamiolkowski.projectedChoiMatrix_sub,
    ChoiJamiolkowski.projectedChoiMatrix_sub,
    ChoiJamiolkowski.projectedChoiMatrix_mulLeft_eq_zero,
    ChoiJamiolkowski.projectedChoiMatrix_mulRight_eq_zero,
    sub_zero, sub_zero]
  exact ChoiJamiolkowski.projectedChoiPosSemidef_of_cp G.φ_cp

/-- **Wolf Proposition 7.2 (direction 2 → 1)**: If `L` is Hermiticity-preserving
and its projected Choi matrix is positive semidefinite, then `L` is CCP.

With `u = τ_L Ω`, `α = ⟨Ω, u⟩` and `a = -u + (α / 2) Ω`, the projected Choi matrix is
`P τ_L P = τ_L + |a⟩⟨Ω| + |Ω⟩⟨a|`, the Choi matrix of `L + κ(·) + (·)κ†` for the matrix `κ` with
`(κ ⊗ 1) Ω = a`. -/
theorem choi_projected_posSemidef_implies_ccp
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hL_herm : ∀ (ρ : Matrix (Fin D) (Fin D) ℂ), ρ.IsHermitian → (L ρ).IsHermitian)
    (hL_proj : ChoiJamiolkowski.IsProjectedChoiPosSemidef L) :
    IsCCP L := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨⟨0, 0, isCPMap_finZero _⟩, Subsingleton.elim _ _⟩
  have : NeZero D := ⟨hD.ne'⟩
  let τ := ChoiRectangular.choiMatrix L
  let ω := Matrix.omegaVec D
  let c : ℂ := (1 : ℂ) / ((D : ℝ).sqrt : ℂ)
  have hc : c ≠ 0 := one_div_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by simpa)).ne')
  have hcstar : star c = c := by simp [c]
  have hω : star ω = ω := Matrix.star_omegaVec
  have hτ : τ.IsHermitian :=
    (ChoiRectangular.choiMatrix_isHermitian_iff_hermiticityPreserving L).2
      (L.map_star_of_forall_isSelfAdjoint hL_herm)
  let u : Fin D × Fin D → ℂ := τ *ᵥ ω
  let α : ℂ := ω ⬝ᵥ u
  have hu : ω ᵥ* τ = star u := by rw [Matrix.star_mulVec, hτ.eq, hω]
  have hα : star α = α := by
    change star (ω ⬝ᵥ u) = ω ⬝ᵥ u
    rw [← Matrix.star_dotProduct_star, hω, ← hu, ← Matrix.dotProduct_mulVec]
  let a : Fin D × Fin D → ℂ := -u + (α / 2) • ω
  have ha : star a = -star u + (α / 2) • ω := by
    rw [star_add, star_neg, star_smul, hω, star_div₀, hα, star_ofNat]
  let κ : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun i j ↦ c⁻¹ * a (i, j)
  let φ := L + LinearMap.mulLeft ℂ κ + LinearMap.mulRight ℂ κᴴ
  have hleft : ChoiRectangular.choiMatrix (LinearMap.mulLeft ℂ κ) = Matrix.vecMulVec a ω := by
    rw [ChoiJamiolkowski.choiMatrix_mulLeft]
    congr 1
    ext p
    exact mul_inv_cancel_left₀ hc _
  have hright : ChoiRectangular.choiMatrix (LinearMap.mulRight ℂ κᴴ) =
      Matrix.vecMulVec ω (star a) := by
    rw [ChoiJamiolkowski.choiMatrix_mulRight]
    congr 1
    ext p
    change c * star (c⁻¹ * a p) = star (a p)
    rw [star_mul', star_inv₀, hcstar, mul_inv_cancel_left₀ hc]
  have hφ : ChoiRectangular.choiMatrix φ = ChoiJamiolkowski.projectedChoiMatrix L := by
    have hproj : ChoiJamiolkowski.projectedChoiMatrix L =
        τ - Matrix.vecMulVec ω (star u) - Matrix.vecMulVec u ω + α • Matrix.vecMulVec ω ω := by
      rw [ChoiJamiolkowski.projectedChoiMatrix, Matrix.omegaProj, hω, Matrix.sub_mul,
        Matrix.one_mul, Matrix.vecMulVec_mul, hu, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
        Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, ← hu, ← Matrix.dotProduct_mulVec,
        Matrix.vecMulVec_smul]
      abel
    rw [ChoiRectangular.choiMatrix_add, ChoiRectangular.choiMatrix_add, hleft, hright, hproj, ha]
    simp only [a, Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.neg_vecMulVec,
      Matrix.vecMulVec_neg, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
    module
  refine ⟨⟨φ, κ, (ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef φ).2 (hφ ▸ hL_proj)⟩, ?_⟩
  ext1 ρ
  simp only [φ, GeneratorDecomp.toLinearMap_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  abel

/-! ## Proposition 7.3: CP semigroup ↔ CCP generator (Wolf Proposition 7.3) -/

/-- **Wolf Proposition 7.3 (direction 1 → 2)**: If `T_t = exp(tL)` is a semigroup
of completely positive maps, then `L` is conditionally completely positive.

The difference quotients `(T_t - id) / t` preserve Hermiticity and, as the projected Choi matrix of
the identity vanishes, have positive projected Choi matrices. Both properties pass to the limit
`L`, and Wolf Proposition 7.2 applies. -/
theorem cp_semigroup_implies_ccp_generator
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hCP : ∀ t : ℝ, 0 ≤ t → IsCPMap (expSemigroup L t)) :
    IsCCP L := by
  refine choi_projected_posSemidef_implies_ccp L (fun ρ hρ ↦ ?_) ?_
  · exact generator_apply_mem_of_forall_expSemigroup_apply_mem L
      (W := selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℂ)) fun t ht ↦
        (hCP t ht).isPositiveMap.map_isHermitian hρ
  · have hslope := (hasDerivAt_expSemigroupCLM_zero (endEquiv L)).tendsto_slope_zero_right
    have hcont : Continuous fun T : MatrixCLM (Fin D) ↦
        ChoiJamiolkowski.projectedChoiMatrix T.toLinearMap :=
      (continuous_const.matrix_mul ChoiJamiolkowski.choiCLM.continuous).matrix_mul continuous_const
    have hlim := (hcont.tendsto (endEquiv L)).comp hslope
    refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hval : (t⁻¹ • (expSemigroupCLM (endEquiv L) (0 + t) -
        expSemigroupCLM (endEquiv L) 0)).toLinearMap =
        ((t⁻¹ : ℝ) : ℂ) • (expSemigroup L t - LinearMap.mulLeft ℂ 1) := by
      rw [zero_add, expSemigroupCLM_zero, ← expSemigroup_toCLM, LinearMap.mulLeft_one]
      rfl
    have hpsd := (ChoiJamiolkowski.projectedChoiPosSemidef_of_cp
      (hCP t (Set.mem_Ioi.1 ht).le)).smul
        (Complex.zero_le_real.2 (inv_nonneg.2 (Set.mem_Ioi.1 ht).le))
    rw [← sub_zero (ChoiJamiolkowski.projectedChoiMatrix (expSemigroup L t)),
      ← ChoiJamiolkowski.projectedChoiMatrix_mulLeft_eq_zero 1,
      ← ChoiJamiolkowski.projectedChoiMatrix_sub, ← ChoiJamiolkowski.projectedChoiMatrix_smul,
      ← hval] at hpsd
    exact hpsd

/-- For `s > 0`, the generator `ρ ↦ φ ρ - κ ρ - ρ κ†`, perturbed by `s κ ρ κ†`, generates a
completely positive semigroup: adding `s⁻¹ ρ` completes the square
`s⁻¹ (1 - s κ) ρ (1 - s κ)†`. -/
private theorem GeneratorDecomp.isCPMap_expSemigroup_add_smul (G : GeneratorDecomp D) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) :
    IsCPMap (expSemigroup (G.toLinearMap + (s : ℂ) • singleKrausMap G.κ) t) := by
  have hsq : G.toLinearMap + (s : ℂ) • singleKrausMap G.κ =
      (G.φ + ((s⁻¹ : ℝ) : ℂ) • singleKrausMap (1 - (s : ℂ) • G.κ)) +
        (-(s⁻¹ : ℝ) : ℂ) • LinearMap.id := by
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    ext1 ρ
    simp only [LinearMap.add_apply, LinearMap.smul_apply, singleKrausMap_apply,
      GeneratorDecomp.toLinearMap_apply, LinearMap.id_apply, conjTranspose_sub, conjTranspose_one,
      conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_inv]
    match_scalars <;> field_simp
    norm_num
  rw [hsq, expSemigroup_add_smul_id, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp]
  exact ((G.φ_cp.add ((singleKrausMap_isCPMap _).smul_nonneg (inv_nonneg.2 hs.le))).expSemigroup
    t ht).smul_nonneg (Real.exp_nonneg _)

/-- **Wolf Proposition 7.3 (direction 2 → 1)**: If `L` is CCP, then `T_t = exp(tL)`
is completely positive for all `t ≥ 0`.

The semigroups generated by `L + s κ(·)κ†`, `s > 0`, are completely positive and converge to `T_t`
as `s ↓ 0`; completely positive maps form a closed set. -/
theorem ccp_generator_implies_cp_semigroup
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hCCP : IsCCP L) :
    ∀ t : ℝ, 0 ≤ t → IsCPMap (expSemigroup L t) := by
  obtain ⟨G, rfl⟩ := hCCP
  intro t ht
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact isCPMap_finZero _
  have : NeZero D := ⟨hD.ne'⟩
  have hcont : Continuous fun s : ℝ ↦
      endEquiv (expSemigroup (G.toLinearMap + (s : ℂ) • singleKrausMap G.κ) t) := by
    simp only [expSemigroup_toCLM, expSemigroupCLM, map_add, map_smul]
    exact NormedSpace.exp_continuous.comp (by fun_prop)
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h : IsCPMap (expSemigroup (G.toLinearMap + ((0 : ℝ) : ℂ) • singleKrausMap G.κ) t) :=
    isClosed_setOf_isCPMap.mem_of_tendsto hlim
      (by filter_upwards [self_mem_nhdsWithin] with s hs using
        G.isCPMap_expSemigroup_add_smul hs ht)
  rwa [Complex.ofReal_zero, zero_smul, add_zero] at h

/-- **Wolf Proposition 7.3**: `T_t = exp(tL)` is a semigroup of CP maps iff
`L` is conditionally completely positive. -/
theorem cp_semigroup_iff_ccp_generator
    (L : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    (∀ t : ℝ, 0 ≤ t → IsCPMap (expSemigroup L t)) ↔ IsCCP L :=
  ⟨cp_semigroup_implies_ccp_generator L, ccp_generator_implies_cp_semigroup L⟩

end
