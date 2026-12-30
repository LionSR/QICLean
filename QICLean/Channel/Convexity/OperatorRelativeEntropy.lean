/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
public import QICLean.Channel.Basic
import QICLean.Algebra.Matrix.InvariantBlocks
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.Order.DensityMatrix
import QICLean.Analysis.Support.InverseSandwich
import QICLean.Channel.Convexity.PowerJensen
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Channel.KrausMap.KrausCPTP

/-!
# Operator relative entropy on the support

For positive semidefinite matrices with `ker B ⊆ ker A`, the operator
relative entropy of `A` with respect to `B` is the perspective of
`x ↦ x log x`. It decreases under every positive linear map in the sense that
`D(T A ‖ T B) ≤ T (D(A ‖ B))`. We deduce the transformer inequality for
rectangular matrices and joint subadditivity, allowing singular matrices.

The reference is Fawzi, Fawzi and Scalet, arXiv:2311.18706, (35)–(36).
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {A B : Matrix n n ℂ}

/-- The operator relative entropy in arXiv:2311.18706, (35), with the inverse
of `B` taken on its support. The entropy formula applies for `A ≥ 0` with
`ker B ⊆ ker A`. -/
noncomputable def operatorRelativeEntropy (A : Matrix n n ℂ) (hB : B.PosSemidef) :
    Matrix n n ℂ :=
  CFC.sqrt A * CFC.log (CFC.sqrt A * hB.supportInv * CFC.sqrt A) * CFC.sqrt A

/-- Operator relative entropy is unchanged when its arguments are
replaced by equal matrices with their own positivity proofs. -/
theorem operatorRelativeEntropy_congr {A' B' : Matrix n n ℂ}
    {hB : B.PosSemidef} {hB' : B'.PosSemidef} (h : A = A') (h' : B = B') :
    operatorRelativeEntropy A hB = operatorRelativeEntropy A' hB' := by
  subst A' B'
  rfl

/-- The perspective formula for (35) of arXiv:2311.18706, including the
boundary of the positive cone. -/
theorem operatorRelativeEntropy_eq_sqrt_mul (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) :
    operatorRelativeEntropy A hB =
      let X := hB.supportInvSqrt * A * hB.supportInvSqrt
      CFC.sqrt B * (X * CFC.log X) * CFC.sqrt B := by
  let S := CFC.sqrt A
  let R := hB.supportInvSqrt
  have hS : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hR : R.IsHermitian := hB.supportInvSqrt_isHermitian
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hkerS (v : n → ℂ) (hv : B *ᵥ v = 0) : S *ᵥ v = 0 := by
    rw [← conjTranspose_mul_self_mulVec_eq_zero, hS.eq, hSS]
    exact hker v hv
  have hl : hB.supportProj * S = S :=
    hB.isHermitian.supportProj_mul_eq_self_of_mulVec_kernel_le hS hkerS
  have hr : S * hB.supportProj = S :=
    hB.isHermitian.mul_supportProj_eq_self_of_mulVec_kernel_le hkerS
  let T := R * S
  have hT : Tᴴ = S * R := by rw [show T = R * S from rfl, conjTranspose_mul, hR.eq, hS.eq]
  have h₁ : T * Tᴴ = R * A * R := by
    rw [hT, show T = R * S from rfl, ← Matrix.mul_assoc, Matrix.mul_assoc R S S, hSS]
  have h₂ : Tᴴ * T = S * hB.supportInv * S := by
    rw [hT, show T = R * S from rfl, PosSemidef.supportInv]
    simp only [R, Matrix.mul_assoc]
  have hlog : CFC.log (Tᴴ * T) * Tᴴ = Tᴴ * CFC.log (T * Tᴴ) :=
    ConditionalMovement.QuantumSSA.cfc_intertwine
      (isHermitian_conjTranspose_mul_self T) (isHermitian_mul_conjTranspose_self T)
      Tᴴ (Matrix.mul_assoc _ _ _) Real.log
  have hleft : CFC.sqrt B * T = S := by
    rw [show T = R * S from rfl, ← Matrix.mul_assoc, show R = hB.supportInvSqrt from rfl,
      hB.sqrt_mul_supportInvSqrt, hl]
  have hright : Tᴴ * CFC.sqrt B = S := by
    rw [hT, Matrix.mul_assoc, show R = hB.supportInvSqrt from rfl,
      hB.supportInvSqrt_mul_sqrt, hr]
  change S * CFC.log (S * hB.supportInv * S) * S =
    CFC.sqrt B * (R * A * R * CFC.log (R * A * R)) * CFC.sqrt B
  rw [← h₁, ← h₂, Matrix.mul_assoc T Tᴴ, ← hlog,
    ← Matrix.mul_assoc (CFC.sqrt B) T, hleft, ← Matrix.mul_assoc S _ Tᴴ,
    Matrix.mul_assoc _ Tᴴ, hright]

section MapSupport

variable {ι : Type*} [Finite ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
  {U : Matrix ι ι ℂ →ₗ[ℂ] Matrix m m ℂ}

omit [DecidableEq m] in
/-- For a positive map, every positive output is supported on the
range of the image of the identity. -/
theorem _root_.IsPositiveMap.mulVec_eq_zero_of_map_one (hT : IsPositiveMap U)
    (hA : X.PosSemidef) (v : m → ℂ) (hv : U 1 *ᵥ v = 0) : U X *ᵥ v = 0 := by
  let := Fintype.ofFinite ι
  have h := hT.map_le_map (Matrix.le_iff.mpr hA.trace_smul_one_sub_self_posSemidef)
  rw [map_smul] at h
  exact (hT X hA).mulVec_eq_zero_of_le h v (by rw [smul_mulVec, hv, smul_zero])

/-- The support projection of `T 1` acts as an identity on the entire
range of a positive map. -/
theorem _root_.IsPositiveMap.supportProj_map_one_mul_mul_supportProj
    (hT : IsPositiveMap U) (A : Matrix ι ι ℂ) :
    let P := (hT 1 PosSemidef.one).supportProj
    P * U A * P = U A := by
  let := Fintype.ofFinite ι
  have hB := hT 1 PosSemidef.one
  let P := hB.supportProj
  have hp : Pᴴ = P := hB.isHermitian.supportProj_isHermitian.eq
  have heq : singleKrausMap P ∘ₗ U = U := by
    refine linearMap_ext_of_posSemidef fun X hX ↦ ?_
    rw [LinearMap.comp_apply, singleKrausMap_apply, hp]
    exact hB.isHermitian.supportProj_mul_mul_supportProj_of_mulVec_kernel_le
      (hT X hX).isHermitian (hT.mulVec_eq_zero_of_map_one hX)
  have h := LinearMap.congr_fun heq A
  rwa [LinearMap.comp_apply, singleKrausMap_apply, hp] at h


end MapSupport

variable {T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}

/-- Entropic Jensen for a positive map with no normalization condition.
The second argument carries the image of the identity. -/
theorem _root_.IsPositiveMap.operatorRelativeEntropy_map_one_le (hT : IsPositiveMap T)
    (hA : A.PosSemidef) :
    operatorRelativeEntropy (T A) (hT 1 PosSemidef.one) ≤ T (A * CFC.log A) := by
  let D := T 1
  have hD : D.PosSemidef := hT 1 PosSemidef.one
  let S := CFC.sqrt D
  let R := hD.supportInvSqrt
  have hS : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian
  have hR : R.IsHermitian := hD.supportInvSqrt_isHermitian
  let U := singleKrausMap R ∘ₗ T
  have hU : IsPositiveMap U := (singleKrausMap_isCPMap R).isPositiveMap.comp hT
  have hUX (X : Matrix n n ℂ) : U X = R * T X * R := by
    rw [show U = singleKrausMap R ∘ₗ T from rfl, LinearMap.comp_apply, singleKrausMap_apply, hR.eq]
  have hsub : U 1 ≤ 1 := by
    rw [hUX, show R * T 1 * R = hD.supportProj from
      hD.supportInvSqrt_mul_self_mul_supportInvSqrt]
    exact Matrix.le_iff.mpr hD.one_sub_supportProj_posSemidef
  have hj := hU.entropic_jensen_subunital hsub hA
  have hp := (Matrix.le_iff.mp hj).conjTranspose_mul_mul_same S
  have hrec (X : Matrix n n ℂ) : S * U X * S = T X := by
    rw [hUX, ← Matrix.mul_assoc S _ R, ← Matrix.mul_assoc S R, Matrix.mul_assoc _ R,
      show S * R = hD.supportProj from hD.sqrt_mul_supportInvSqrt,
      show R * S = hD.supportProj from hD.supportInvSqrt_mul_sqrt]
    exact hT.supportProj_map_one_mul_mul_supportProj X
  rw [hS.eq, Matrix.mul_sub, Matrix.sub_mul, hrec, hUX] at hp
  rw [operatorRelativeEntropy_eq_sqrt_mul (hT A hA) hD (hT.mulVec_eq_zero_of_map_one hA)]
  exact Matrix.le_iff.mpr hp


/-- A common congruence takes `1`, `X` and `X log X` to `B`, `A` and their
operator relative entropy. -/
theorem exists_sqrt_mul_log_eq_operatorRelativeEntropy (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) :
    ∃ X : Matrix n n ℂ, X.PosSemidef ∧ CFC.sqrt B * X * CFC.sqrt B = A ∧
      CFC.sqrt B * (X * CFC.log X) * CFC.sqrt B = operatorRelativeEntropy A hB := by
  let R := hB.supportInvSqrt
  let X := R * A * R
  let S := CFC.sqrt B
  have hR : R.IsHermitian := hB.supportInvSqrt_isHermitian
  have hX : X.PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same R
    rwa [hR.eq] at h
  have hSX : S * X * S = A := by
    rw [show X = R * A * R from rfl, ← Matrix.mul_assoc S _ R, ← Matrix.mul_assoc S R,
      Matrix.mul_assoc _ R, show S * R = hB.supportProj from hB.sqrt_mul_supportInvSqrt,
      show R * S = hB.supportProj from hB.supportInvSqrt_mul_sqrt]
    exact hB.isHermitian.supportProj_mul_mul_supportProj_of_mulVec_kernel_le hA.isHermitian hker
  exact ⟨X, hX, hSX, (operatorRelativeEntropy_eq_sqrt_mul hA hB hker).symm⟩

/-- A positive map preserves the support condition and satisfies the
operator relative entropy inequality. This extends arXiv:2311.18706,
(36), from one rectangular congruence to any positive linear map. -/
theorem _root_.IsPositiveMap.operatorRelativeEntropy_map (hT : IsPositiveMap T)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0) :
    (∀ v : m → ℂ, T B *ᵥ v = 0 → T A *ᵥ v = 0) ∧
      operatorRelativeEntropy (T A) (hT B hB) ≤ T (operatorRelativeEntropy A hB) := by
  obtain ⟨X, hX, hSX, hf⟩ := exists_sqrt_mul_log_eq_operatorRelativeEntropy hA hB hker
  let S := CFC.sqrt B
  have hS : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  let U := T ∘ₗ singleKrausMap S
  have hU : IsPositiveMap U := hT.comp (singleKrausMap_isCPMap S).isPositiveMap
  have hUX (Y : Matrix n n ℂ) : U Y = T (S * Y * S) := by
    rw [show U = T ∘ₗ singleKrausMap S from rfl, LinearMap.comp_apply, singleKrausMap_apply, hS.eq]
  have h₁ : U 1 = T B := by
    rw [hUX, Matrix.mul_one, show S * S = B from CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have h₂ : U X = T A := by rw [hUX, hSX]
  constructor
  · rw [← h₁, ← h₂]
    exact hU.mulVec_eq_zero_of_map_one hX
  · have h := hU.operatorRelativeEntropy_map_one_le hX
    rw [operatorRelativeEntropy_congr (hB' := hT B hB) h₂ h₁, hUX] at h
    rwa [hf] at h

/-- The Gram matrix form of the transformer inequality, arXiv:2311.18706,
(36), applied to the pair `(A, 1)`. -/
theorem operatorRelativeEntropy_conjTranspose_mul_self_le (V : Matrix n m ℂ)
    (hA : A.PosSemidef) :
    operatorRelativeEntropy (Vᴴ * A * V) (posSemidef_conjTranspose_mul_self V) ≤
      Vᴴ * (A * CFC.log A) * V := by
  have h := (singleKrausMap_isCPMap Vᴴ).isPositiveMap.operatorRelativeEntropy_map_one_le hA
  have h₁ : singleKrausMap Vᴴ 1 = Vᴴ * V := by
    rw [singleKrausMap_apply, Matrix.mul_one, conjTranspose_conjTranspose]
  have h₂ : singleKrausMap Vᴴ A = Vᴴ * A * V := by
    rw [singleKrausMap_apply, conjTranspose_conjTranspose]
  rwa [operatorRelativeEntropy_congr (hB' := posSemidef_conjTranspose_mul_self V) h₂ h₁,
    singleKrausMap_apply, conjTranspose_conjTranspose] at h

/-- The transformer inequality of arXiv:2311.18706, (36). The compressing
matrix may be rectangular and need not be injective. -/
theorem operatorRelativeEntropy_conjTranspose_mul_mul_le (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hker : ∀ v : n → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0)
    (V : Matrix n m ℂ) :
    operatorRelativeEntropy (Vᴴ * A * V) (hB.conjTranspose_mul_mul_same V) ≤
      Vᴴ * operatorRelativeEntropy A hB * V := by
  have h := ((singleKrausMap_isCPMap Vᴴ).isPositiveMap.operatorRelativeEntropy_map
    hA hB hker).2
  have hV (Y : Matrix n n ℂ) : singleKrausMap Vᴴ Y = Vᴴ * Y * V := by
    rw [singleKrausMap_apply, conjTranspose_conjTranspose]
  rwa [operatorRelativeEntropy_congr (hB' := hB.conjTranspose_mul_mul_same V)
    (hV A) (hV B), hV] at h


/-- Joint subadditivity of operator relative entropy, arXiv:2311.18706,
between (35) and (36), including a singular sum. -/
theorem operatorRelativeEntropy_sum_le {ι : Type*} [Fintype ι]
    {A B : ι → Matrix n n ℂ} (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hker : ∀ i (v : n → ℂ), B i *ᵥ v = 0 → A i *ᵥ v = 0) :
    operatorRelativeEntropy (∑ i, A i) (posSemidef_sum Finset.univ fun i _ ↦ hB i) ≤
      ∑ i, operatorRelativeEntropy (A i) (hB i) := by
  classical
  choose X hX hAX hf using fun i ↦
    exists_sqrt_mul_log_eq_operatorRelativeEntropy (hA i) (hB i) (hker i)
  let U (i : ι) := singleKrausMap (CFC.sqrt (B i))
  have hU (i : ι) : IsPositiveMap (U i) := (singleKrausMap_isCPMap _).isPositiveMap
  have hUY (i : ι) (Y : Matrix n n ℂ) :
      U i Y = CFC.sqrt (B i) * Y * CFC.sqrt (B i) := by
    have hs := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B i))).isHermitian
    exact (singleKrausMap_apply _ _).trans (by rw [hs.eq])
  have h₁ : sumBlockMap U 1 = ∑ i, B i := by
    rw [sumBlockMap_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hUY, Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ (hB i).nonneg]
  have h₂ : sumBlockMap U (blockDiagonal X) = ∑ i, A i := by
    rw [sumBlockMap_blockDiagonal]
    exact Finset.sum_congr rfl fun i _ ↦ (hUY i _).trans (hAX i)
  have hl : CFC.log (blockDiagonal X) = blockDiagonal (fun i ↦ CFC.log (X i)) :=
    cfc_blockDiagonal (fun i ↦ (hX i).isHermitian) Real.log
  have h := (sumBlockMap_isPositive hU).operatorRelativeEntropy_map_one_le
    ((posSemidef_blockDiagonal_iff X).mpr hX)
  rw [operatorRelativeEntropy_congr (hB' := posSemidef_sum Finset.univ fun i _ ↦ hB i) h₂ h₁,
    hl, ← blockDiagonal_mul, sumBlockMap_blockDiagonal] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact (hUY i _).trans (hf i)


/-- Joint homogeneity of operator relative entropy, arXiv:2311.18706,
between (35) and (36). -/
theorem operatorRelativeEntropy_smul (hA : A.PosSemidef) (hB : B.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) :
    operatorRelativeEntropy (c • A) (hB.smul hc) = c • operatorRelativeEntropy A hB := by
  unfold operatorRelativeEntropy
  rw [hA.sqrt_smul hc]
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have hr := Real.sqrt_pos.2 hc
  rw [PosSemidef.supportInv, PosSemidef.supportInv, hB.supportInvSqrt_smul hc]
  have hmid :
      (√c • CFC.sqrt A) * (((√c)⁻¹ • hB.supportInvSqrt) * ((√c)⁻¹ • hB.supportInvSqrt)) *
        (√c • CFC.sqrt A) =
      CFC.sqrt A * (hB.supportInvSqrt * hB.supportInvSqrt) * CFC.sqrt A := by
    have h₁ : (√c • CFC.sqrt A) * ((√c)⁻¹ • hB.supportInvSqrt) =
        CFC.sqrt A * hB.supportInvSqrt := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ hr.ne']
    have h₂ : ((√c)⁻¹ • hB.supportInvSqrt) * (√c • CFC.sqrt A) =
        hB.supportInvSqrt * CFC.sqrt A := by
      rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hr.ne']
    rw [← Matrix.mul_assoc, h₁, Matrix.mul_assoc _ ((√c)⁻¹ • hB.supportInvSqrt), h₂]
    simp only [Matrix.mul_assoc]
  rw [hmid, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc.le]


end Matrix
