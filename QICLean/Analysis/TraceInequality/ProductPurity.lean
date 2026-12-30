/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QICLean.Algebra.PartialTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.Norm.RootChannel
import QICLean.Analysis.TraceInequality.TraceMulBound
import QICLean.Analysis.TraceInequality.WeightedSesquilinear
import QICLean.Analysis.TraceNorm.TraceDistance

/-!
# Isometries whose output is nearly a product state

Let `S` be an isometry from `b` to `k ⊗ b`, and suppose that `S ρ_b Sᴴ` is close to a product state
`μ ⊗ σ_b` with `‖σ_b‖ ≤ p`, where `p` is the expectation of `ρ_b` in a unit vector. The norm of
`S ρ_b Sᴴ` is at least `p`, so `‖μ‖ p` is nearly at least `p`, and `μ` is nearly pure. The output
is close to a product when `S` factors as `X Y` through a third system `c`, where `X` does not act
on `b` and `Y` maps the state of `c ⊗ b` close to a product.

More generally an effect `E` on the input with mass at least `p - s` and
`Tr(E) ‖σ_b‖ ≤ p` suffices. The difference of two positive tests has norm at most
`max 1 p`. This keeps the two errors together and permits the use of an entire
spectral subspace even if every single eigenvalue is small.

## Main results

* `Matrix.PosSemidef.exists_star_dotProduct_mulVec_eq_norm`: the norm is attained at a unit vector.
* `Matrix.norm_trace_mul_isometry_conj_sub_le_of_product_output`: the output is nearly a product.
* `Matrix.exists_unit_vector_le_re_trace_of_effect`: its factor on `k` is nearly pure.
* `Matrix.exists_unit_vector_le_re_trace_of_isometry_conj`: the unit-vector specialization.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {k b c : Type*} [Fintype k] [Fintype b] [Fintype c]
  [DecidableEq k] [DecidableEq b] [DecidableEq c]

/-- The norm of a positive semidefinite matrix is its expectation in some unit vector. -/
theorem PosSemidef.exists_star_dotProduct_mulVec_eq_norm [Nonempty k] {μ : Matrix k k ℂ}
    (hμ : μ.PosSemidef) :
    ∃ α : k → ℂ, star α ⬝ᵥ α = 1 ∧ star α ⬝ᵥ μ *ᵥ α = ‖μ‖ := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hμ.nonneg
  obtain ⟨x, hx, hBx⟩ := exists_unit_toEuclideanLin_norm_eq_l2_opNorm B
  refine ⟨WithLp.ofLp x, ?_, ?_⟩
  · have := EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℂ) x x
    rw [inner_self_eq_norm_sq_to_K, hx] at this
    rw [dotProduct_comm, ← this]
    simp
  · have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (toEuclideanLin B x)
    rw [hBx, EuclideanSpace.inner_eq_star_dotProduct] at this
    rw [CStarRing.norm_star_mul_self, ← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose,
      ← star_mulVec, dotProduct_comm]
    simpa [sq, toLpLin_apply] using this

/-- The projection onto a unit vector is a contraction. -/
private theorem norm_vecMulVec_self_star_le_one {w : k → ℂ} (hw : star w ⬝ᵥ w = 1) :
    ‖vecMulVec w (star w)‖ ≤ 1 := by
  have h : IsStarProjection (vecMulVec w (star w)) :=
    ⟨by rw [IsIdempotentElem, vecMulVec_mul_vecMulVec, hw, one_smul],
      (posSemidef_vecMulVec_self_star w).isHermitian⟩
  exact h.norm_le

/-- `((k, b), c) ↦ ((k, c), b)`. -/
def swapLast (k b c : Type*) : (k × b) × c ≃ (k × c) × b where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype k] [Fintype b] [Fintype c] [DecidableEq k] [DecidableEq b] [DecidableEq c] in
@[simp] theorem swapLast_apply (p : (k × b) × c) :
    swapLast k b c p = ((p.1.1, p.2), p.1.2) := rfl

omit [DecidableEq k] [DecidableEq b] in
/-- The expectation of `Z ⊗ 1` after `S ⊗ 1`. -/
private theorem trace_conj_left (S : Matrix (k × b) b ℂ) (Z : Matrix (k × b) (k × b) ℂ)
    (ρb : Matrix b b ℂ) (ρc : Matrix c c ℂ) :
    ((ρc ⊗ₖ ρb) * (((S ⊗ₖ (1 : Matrix c c ℂ)).submatrix id Prod.swap)ᴴ *
      (Z ⊗ₖ (1 : Matrix c c ℂ)) * (S ⊗ₖ (1 : Matrix c c ℂ)).submatrix id Prod.swap)).trace =
      ρc.trace * (Z * (S * ρb * Sᴴ)).trace := by
  have h1 : ((S ⊗ₖ (1 : Matrix c c ℂ)).submatrix id Prod.swap)ᴴ *
      (Z ⊗ₖ (1 : Matrix c c ℂ)) * (S ⊗ₖ (1 : Matrix c c ℂ)).submatrix id Prod.swap =
      (1 : Matrix c c ℂ) ⊗ₖ (Sᴴ * Z * S) := by
    have h2 : (1 : Matrix c c ℂ) ⊗ₖ (Sᴴ * Z * S) =
        (((S ⊗ₖ (1 : Matrix c c ℂ))ᴴ * (Z ⊗ₖ (1 : Matrix c c ℂ)) *
          (S ⊗ₖ (1 : Matrix c c ℂ)))).submatrix Prod.swap Prod.swap := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.one_mul, Matrix.one_mul]
      ext ⟨i, j⟩ ⟨i', j'⟩
      simp [mul_comm]
    rw [h2]
    ext i j
    simp [Matrix.mul_apply]
  rw [h1, ← mul_kronecker_mul, Matrix.mul_one, trace_kronecker, ← Matrix.mul_assoc,
    trace_mul_comm Z]
  congr 1
  rw [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]

omit [DecidableEq k] in
/-- The expectation of `Z ⊗ 1` after `X ⊗ 1`, where `X` acts on `c` and `Z` does not. -/
private theorem trace_conj_right (X : Matrix (k × c) c ℂ) (Z : Matrix (k × b) (k × b) ℂ)
    (σb : Matrix b b ℂ) (σc : Matrix c c ℂ) :
    ((σc ⊗ₖ σb) * (((X ⊗ₖ (1 : Matrix b b ℂ)).submatrix (swapLast k b c) id)ᴴ *
      (Z ⊗ₖ (1 : Matrix c c ℂ)) *
        (X ⊗ₖ (1 : Matrix b b ℂ)).submatrix (swapLast k b c) id)).trace =
      (Z * (partialTraceRight (X * σc * Xᴴ) ⊗ₖ σb)).trace := by
  have h1 : (X ⊗ₖ (1 : Matrix b b ℂ)).submatrix (swapLast k b c) id * (σc ⊗ₖ σb) *
      ((X ⊗ₖ (1 : Matrix b b ℂ)).submatrix (swapLast k b c) id)ᴴ =
      ((X * σc * Xᴴ) ⊗ₖ σb).submatrix (swapLast k b c) (swapLast k b c) := by
    have h2 : (X * σc * Xᴴ) ⊗ₖ σb = (X ⊗ₖ (1 : Matrix b b ℂ)) * (σc ⊗ₖ σb) *
        (X ⊗ₖ (1 : Matrix b b ℂ))ᴴ := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
    rw [h2]
    ext i j
    simp [Matrix.mul_apply]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h1]
  rw [← trace_partialTraceRight_mul, trace_mul_comm]
  congr 2
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [partialTraceRight_apply, swapLast, Finset.sum_mul]

/-- **The output of the isometry is nearly a product.** Let `S` be an isometry from `b` to `k ⊗ b`,
let `X` be a contraction from `c` to `k ⊗ c`, and let `Y` be a contraction of `c ⊗ b`. If `S` and
`X Y` are within `ε` of one another on the state `ρ_c ⊗ ρ_b`, and `Y (ρ_c ⊗ ρ_b) Yᴴ` is within `ε'`
of `σ_c ⊗ σ_b`, then `S ρ_b Sᴴ` is within `2 ε + ε'` of `tr_c (X σ_c Xᴴ) ⊗ σ_b`. -/
theorem norm_trace_mul_isometry_conj_sub_le_of_product_output {S : Matrix (k × b) b ℂ}
    (hS : Sᴴ * S = 1) {X : Matrix (k × c) c ℂ} (hX : ‖X‖ ≤ 1)
    {Y : Matrix (c × b) (c × b) ℂ} (hY : ‖Y‖ ≤ 1)
    {ρb σb : Matrix b b ℂ} {ρc σc : Matrix c c ℂ} (hρb : ρb.PosSemidef) (hρc : ρc.PosSemidef)
    (hρb1 : ρb.trace = 1) (hρc1 : ρc.trace = 1) {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (h₁ : ((ρc ⊗ₖ ρb) * (((S ⊗ₖ (1 : Matrix c c ℂ)).submatrix id Prod.swap -
      (X ⊗ₖ (1 : Matrix b b ℂ)).submatrix (swapLast k b c) id * Y)ᴴ *
        ((S ⊗ₖ (1 : Matrix c c ℂ)).submatrix id Prod.swap -
          (X ⊗ₖ (1 : Matrix b b ℂ)).submatrix (swapLast k b c) id * Y))).trace.re ≤ ε ^ 2)
    (h₂ : ∀ Z : Matrix (c × b) (c × b) ℂ, ‖((ρc ⊗ₖ ρb) * (Yᴴ * Z * Y)).trace -
      ((σc ⊗ₖ σb) * Z).trace‖ ≤ ε' * ‖Z‖)
    (Z : Matrix (k × b) (k × b) ℂ) :
    ‖(Z * (S * ρb * Sᴴ)).trace - (Z * (partialTraceRight (X * σc * Xᴴ) ⊗ₖ σb)).trace‖ ≤
      (2 * ε + ε') * ‖Z‖ := by
  set Sl := (S ⊗ₖ (1 : Matrix c c ℂ)).submatrix id Prod.swap with hSl
  set Xl := (X ⊗ₖ (1 : Matrix b b ℂ)).submatrix (swapLast k b c) id with hXl
  have hR : (ρc ⊗ₖ ρb).PosSemidef := hρc.kronecker hρb
  have hR1 : (ρc ⊗ₖ ρb).trace = 1 := by rw [trace_kronecker, hρc1, hρb1, mul_one]
  have hXln : ‖Xl‖ ≤ 1 := by
    refine (l2_opNorm_submatrix_le_of_injective _ (swapLast k b c).injective
      Function.injective_id).trans ?_
    exact (l2_opNorm_kronecker_one_le X).trans hX
  have hSln : ‖Sl‖ ≤ 1 := by
    refine (l2_opNorm_submatrix_le_of_injective _ Function.injective_id
      Prod.swap_injective).trans ?_
    exact (l2_opNorm_kronecker_one_le S).trans (IsIsometry.l2_opNorm_le_one hS)
  -- a contraction has weighted square norm at most one
  have hcontr {T : Matrix ((k × b) × c) (c × b) ℂ} (hT : ‖T‖ ≤ 1) :
      ((ρc ⊗ₖ ρb) * (Tᴴ * T)).trace.re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ((hR.norm_trace_mul_le _).trans ?_)
    rw [hR1, Complex.one_re, one_mul, l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg T]
  have hZ : ‖Z ⊗ₖ (1 : Matrix c c ℂ)‖ ≤ ‖Z‖ := l2_opNorm_kronecker_one_le Z
  have e1 := hR.norm_trace_conj_sub_conj_le hε (hcontr hSln)
    (hcontr (l2_opNorm_mul_le_one _ _ hXln hY)) h₁ (Z ⊗ₖ (1 : Matrix c c ℂ))
  have e2 := h₂ (Xlᴴ * (Z ⊗ₖ (1 : Matrix c c ℂ)) * Xl)
  rw [hSl, trace_conj_left, hρc1, one_mul] at e1
  rw [hXl, trace_conj_right] at e2
  have e3 : (Xl * Y)ᴴ * (Z ⊗ₖ (1 : Matrix c c ℂ)) * (Xl * Y) =
      Yᴴ * (Xlᴴ * (Z ⊗ₖ (1 : Matrix c c ℂ)) * Xl) * Y := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e3] at e1
  have e4 : ‖Xlᴴ * (Z ⊗ₖ (1 : Matrix c c ℂ)) * Xl‖ ≤ ‖Z‖ := by
    refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hXln).trans ?_)
    refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans hZ)
    rwa [l2_opNorm_conjTranspose]
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ε * ‖Z‖ + ε' * ‖Z‖ := add_le_add (e1.trans (by gcongr)) (e2.trans (by gcongr))
    _ = _ := by ring

/-- A unit vector is a rank-one effect with the same expectation. -/
theorem exists_effect_of_unit_vector {v : b → ℂ} (hv : star v ⬝ᵥ v = 1)
    (ρ : Matrix b b ℂ) :
    ∃ E : Matrix b b ℂ, E.PosSemidef ∧ ‖E‖ ≤ 1 ∧ E.trace.re = 1 ∧
      (E * ρ).trace = star v ⬝ᵥ ρ *ᵥ v := by
  refine ⟨_, posSemidef_vecMulVec_self_star v, norm_vecMulVec_self_star_le_one hv, ?_, ?_⟩
  · rw [trace_vecMulVec, dotProduct_comm, hv, Complex.one_re]
  · rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- **Purity from an arbitrary effect.** An effect `E` retains at
least `p - s` of the input and has expectation at most `p` against
any state of norm at most `‖σb‖`. Test the difference of the lifted
effect and the top-eigenvector projection multiplied by `p`. The
single test has norm at most `max 1 p`, saving the additive `δ` of
two separate tests when `p ≤ 1`. -/
theorem exists_unit_vector_le_re_trace_of_effect {S : Matrix (k × b) b ℂ}
    (hS : Sᴴ * S = 1) {ρb σb : Matrix b b ℂ} {μ : Matrix k k ℂ} (hμ0 : μ.PosSemidef)
    (hσb1 : σb.trace = 1) {p δ s : ℝ} (hp : 0 < p) (hδ : 0 ≤ δ)
    {E : Matrix b b ℂ} (hE : E.PosSemidef) (hE1 : ‖E‖ ≤ 1)
    (hσp : E.trace.re * ‖σb‖ ≤ p) (he : p - s ≤ (E * ρb).trace.re)
    (key : ∀ Z : Matrix (k × b) (k × b) ℂ,
      ‖(Z * (S * ρb * Sᴴ)).trace - (Z * (μ ⊗ₖ σb)).trace‖ ≤ δ * ‖Z‖) :
    ∃ α : k → ℂ, star α ⬝ᵥ α = 1 ∧ 1 - (δ * max 1 p + s) / p ≤
      ((vecMulVec α (star α) ⊗ₖ (1 : Matrix b b ℂ)) * (S * ρb * Sᴴ)).trace.re := by
  have hbne : Nonempty b := by
    by_contra! h
    simp [Matrix.trace] at hσb1
  have hkne : Nonempty k := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := congrArg trace hS
    rw [Subsingleton.elim S 0, Matrix.mul_zero, trace_zero, trace_one] at this
    exact Fintype.card_ne_zero (α := b) (by exact_mod_cast this.symm)
  obtain ⟨α, hα, hαμ⟩ := hμ0.exists_star_dotProduct_mulVec_eq_norm
  let Z := S * E * Sᴴ
  let P := vecMulVec α (star α) ⊗ₖ (1 : Matrix b b ℂ)
  have hZ0 : Z.PosSemidef := hE.mul_mul_conjTranspose_same S
  have hP0 : P.PosSemidef := (posSemidef_vecMulVec_self_star α).kronecker PosSemidef.one
  have hZn : ‖Z‖ ≤ 1 := by
    have hS1 := IsIsometry.l2_opNorm_le_one hS
    exact l2_opNorm_mul_le_one _ _ (l2_opNorm_mul_le_one _ _ hS1 hE1)
      (by rwa [l2_opNorm_conjTranspose])
  have hPn : ‖P‖ ≤ 1 :=
    (l2_opNorm_kronecker_one_le _).trans (norm_vecMulVec_self_star_le_one hα)
  have htest : ‖Z - p • P‖ ≤ max 1 p := by
    refine (CStarAlgebra.norm_sub_le_max_of_nonneg hZ0.nonneg
      (smul_nonneg hp.le hP0.nonneg)).trans (max_le_max hZn ?_)
    rw [norm_smul, Real.norm_of_nonneg hp.le]
    exact mul_le_of_le_one_right hp.le hPn
  have hZt : Z.trace = E.trace := by
    unfold Z
    rw [trace_mul_comm, ← Matrix.mul_assoc, hS, Matrix.one_mul]
  have e1 : (Z * (S * ρb * Sᴴ)).trace = (E * ρb).trace := by
    unfold Z
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, ← Matrix.mul_assoc Sᴴ, hS,
      Matrix.one_mul, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hS, Matrix.one_mul]
  have e2 : (Z * (μ ⊗ₖ σb)).trace.re ≤ p * ‖μ‖ := by
    refine (Complex.re_le_norm _).trans ((hZ0.norm_trace_mul_le _).trans ?_)
    rw [hZt, l2_opNorm_kronecker, mul_comm ‖μ‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hσp (norm_nonneg _)
  have e3 : (P * (μ ⊗ₖ σb)).trace = ‖μ‖ := by
    unfold P
    rw [← mul_kronecker_mul, Matrix.one_mul, trace_kronecker, hσb1, mul_one, trace_mul_comm,
      mul_vecMulVec, trace_vecMulVec, dotProduct_comm, hαμ]
  have htest' := (Complex.re_le_norm _).trans ((key (Z - p • P)).trans
    (mul_le_mul_of_nonneg_left htest hδ))
  simp only [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, e1, e3,
    Complex.sub_re, Complex.smul_re, smul_eq_mul, Complex.ofReal_re] at htest'
  refine ⟨α, hα, ?_⟩
  rw [sub_le_comm, le_div_iff₀ hp]
  unfold P at *
  linarith

/-- **An isometry with nearly product output has a nearly pure output factor.** Let `S` be an
isometry from `b` to `k ⊗ b`, let `ρ_b` have the expectation `p > 0` in some unit vector, and let
`σ_b` be a state of norm at most `p`. If `S ρ_b Sᴴ` is within `δ` of `μ ⊗ σ_b`, then it has overlap
at least `1 - δ (1 + 1 / p)` with a pure state of `k`. -/
theorem exists_unit_vector_le_re_trace_of_isometry_conj {S : Matrix (k × b) b ℂ}
    (hS : Sᴴ * S = 1) {ρb σb : Matrix b b ℂ} {μ : Matrix k k ℂ} (hμ0 : μ.PosSemidef)
    (hσb1 : σb.trace = 1) {p δ : ℝ} (hp : 0 < p) (hδ : 0 ≤ δ) (hσp : ‖σb‖ ≤ p)
    {v : b → ℂ} (hv : star v ⬝ᵥ v = 1) (hvp : star v ⬝ᵥ ρb *ᵥ v = p)
    (key : ∀ Z : Matrix (k × b) (k × b) ℂ,
      ‖(Z * (S * ρb * Sᴴ)).trace - (Z * (μ ⊗ₖ σb)).trace‖ ≤ δ * ‖Z‖) :
    ∃ α : k → ℂ, star α ⬝ᵥ α = 1 ∧ 1 - δ * (1 + 1 / p) ≤
      ((vecMulVec α (star α) ⊗ₖ (1 : Matrix b b ℂ)) * (S * ρb * Sᴴ)).trace.re := by
  obtain ⟨E, hE, hE1, hEt, hEv⟩ := exists_effect_of_unit_vector hv ρb
  obtain ⟨α, hα, he⟩ := exists_unit_vector_le_re_trace_of_effect hS hμ0 hσb1 hp hδ hE hE1
    (by rwa [hEt, one_mul]) (s := 0) (by rw [hEv, hvp, Complex.ofReal_re, sub_zero]) key
  refine ⟨α, hα, le_trans (sub_le_sub_left ?_ _) he⟩
  rw [add_zero, div_le_iff₀ hp, mul_assoc, add_mul, one_mul, one_div, inv_mul_cancel₀ hp.ne']
  exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hδ

end Matrix
