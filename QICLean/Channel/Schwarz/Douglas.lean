/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
import QICLean.Algebra.Matrix.MatrixAux
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Douglas factorization theorem

Douglas' theorem for finite matrices: the range inclusion
`ran A ⊆ ran B` is equivalent to a factorization `A = BC`
and to a quadratic domination `AA† ≤ λ²BB†`.

The Moore-Penrose pseudoinverse witness `C = pinv(B)·A`
is constructed via `supportInv`; it satisfies the support constraint
`ran C ⊆ ran B†`, is the unique factor that does, and minimizes the
operator norm `‖C‖`.

## Main results

* `douglas_tfae` : the three-way TFAE equivalence
* `pinv` : Moore-Penrose pseudoinverse via `supportInv`
* `mul_pinv_eq_supportProj` : `B·pinv(B) = supportProj(B·B†)`
* `factorization_of_range_mulVecLin_le` : range inclusion → factorization
* `le_norm_sq_mul_of_factorization` : `A = BC → AA† ≤ ‖C‖²·BB†`
* `pinv_norm_minimal` : `‖pinv(B)·A‖ ≤ ‖C‖` for any factorization `A = BC`
* `norm_pinv_mul_B_le_one` : `‖pinv(B)·B‖ ≤ 1` (contraction)
* `factorization_unique` : uniqueness under the range constraint
* `existsUnique_factorization` : the unique factor with its kernel, range and norm

## References

* [M. Wolf, *Quantum Channels & Operations*, Theorem at
  Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex line 88][Wolf2012QChannels]
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Matrix

namespace Douglas

variable {D : ℕ}
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- Finite-dimensional factorization form of the easy direction of Douglas'
theorem: range inclusion for `mulVec` implies a right factorization
`A = B * C` (columnwise construction). -/
theorem factorization_of_range_mulVecLin_le
    {A B : Mat} (hAB : A.mulVecLin.range ≤ B.mulVecLin.range) :
    ∃ C : Mat, A = B * C := by
  classical
  have hcol : ∀ j : Fin D, ∃ c : Fin D → ℂ, B.mulVec c = A.col j := by
    intro j
    have hAj_mem : A.col j ∈ A.mulVecLin.range := by
      refine ⟨Pi.single j 1, ?_⟩
      change A.mulVec (Pi.single j 1) = A.col j
      exact Matrix.mulVec_single_one A j
    have hBj_mem : A.col j ∈ B.mulVecLin.range := hAB hAj_mem
    rcases hBj_mem with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    simpa [Matrix.mulVecLin_apply] using hc
  choose c hc using hcol
  let C : Mat := fun i j => c j i
  refine ⟨C, ?_⟩
  apply Matrix.ext_col
  intro j
  have hCcol : C.col j = c j := by ext i; rfl
  calc
    A.col j = B.mulVec (c j) := by symm; exact hc j
    _ = B.mulVec (C.col j) := by rw [hCcol]
    _ = B.mulVec (C.mulVec (Pi.single j 1)) := by rw [Matrix.mulVec_single_one]
    _ = (B * C).mulVec (Pi.single j 1) := by
      simpa using (Matrix.mulVec_mulVec (Pi.single j 1) B C)
    _ = (B * C).col j := by exact Matrix.mulVec_single_one (B * C) j

/-- Pointwise form of the range-inclusion premise: if every vector `A *ᵥ v`
lies in the range of `B`, then `A = B * C` for some matrix `C`. -/
theorem factorization_of_forall_mulVec_mem_range
    {A B : Mat} (hAB : ∀ v : Fin D → ℂ, A.mulVec v ∈ B.mulVecLin.range) :
    ∃ C : Mat, A = B * C := by
  apply factorization_of_range_mulVecLin_le
  intro w hw; rcases hw with ⟨v, rfl⟩
  simpa [Matrix.mulVecLin_apply] using hAB v

/-- The **Moore–Penrose pseudoinverse** `B⁺ := Bᴴ (B Bᴴ)⁻¹_supp`, with the
support inverse from `Matrix.PosSemidef.supportInv`. This is Wolf's
"inverse on the range": `B * B⁺` is the support projection of `B Bᴴ`
(`mul_pinv_eq_supportProj`). -/
noncomputable def pinv {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) : Matrix n n ℂ :=
  Bᴴ * (Matrix.PosSemidef.supportInv (Matrix.posSemidef_self_mul_conjTranspose B))

/-- The pseudoinverse is a right inverse on the support: `B * B⁺` equals the
support projection of `B * Bᴴ`. -/
theorem mul_pinv_eq_supportProj {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) :
    B * pinv B = (Matrix.posSemidef_self_mul_conjTranspose B).supportProj := by
  unfold pinv
  have h := (Matrix.posSemidef_self_mul_conjTranspose B).self_mul_supportInv
  calc
    B * (Bᴴ * (Matrix.posSemidef_self_mul_conjTranspose B).supportInv) =
        (B * Bᴴ) * (Matrix.posSemidef_self_mul_conjTranspose B).supportInv := by
      simp [Matrix.mul_assoc]
    _ = (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian.supportProj := h
    _ = (Matrix.posSemidef_self_mul_conjTranspose B).supportProj := rfl

/-- Any factorization `A = B * C` yields quadratic domination with constant
`‖C‖²`: `A * Aᴴ ≤ ‖C‖² • (B * Bᴴ)`. This is the domination bound of Douglas'
theorem, witnessed by the squared norm of the factor. -/
theorem le_norm_sq_mul_of_factorization (A B C : Mat) (hA : A = B * C) :
    A * Aᴴ ≤ (‖C‖ ^ 2 : ℝ) • (B * Bᴴ) := by
  subst hA
  have h := CStarAlgebra.star_right_conjugate_le_norm_smul B (C * star C)
    (IsSelfAdjoint.mul_star_self C)
  rw [CStarRing.norm_self_mul_star, ← pow_two] at h
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h

/-- Quadratic domination `A * Aᴴ ≤ μ • (B * Bᴴ)` forces the columns of `A`
into the support of `B * Bᴴ`: the support projection of `B * Bᴴ` fixes `A`. -/
theorem supportProj_mul_eq_of_conjTranspose_le (A B : Mat) (μ : ℝ)
    (hle : A * Aᴴ ≤ μ • (B * Bᴴ)) :
    (Matrix.posSemidef_self_mul_conjTranspose B).supportProj * A = A := by
  let P := (Matrix.posSemidef_self_mul_conjTranspose B).supportProj
  let Q := 1 - P
  have hQ_herm : Qᴴ = Q := by
    have hP_herm := (Matrix.posSemidef_self_mul_conjTranspose B).supportProj_isHermitian
    simp [Q, P, hP_herm.eq]
  have hQ_mul_BBstar : Q * (B * Bᴴ) = 0 := by
    have hP_mul_BBstar : P * (B * Bᴴ) = B * Bᴴ :=
      (Matrix.posSemidef_self_mul_conjTranspose B).supportProj_mul_self
    dsimp [Q, P]
    calc
      (1 - P) * (B * Bᴴ) = (B * Bᴴ) - P * (B * Bᴴ) := by simp [Matrix.sub_mul]
      _ = (B * Bᴴ) - (B * Bᴴ) := by rw [hP_mul_BBstar]
      _ = 0 := by simp
  have h_conj_ineq : Q * (A * Aᴴ) * Q ≤ Q * (μ • (B * Bᴴ)) * Q := by
    rw [Matrix.le_iff] at hle ⊢
    have hdiff : Q * (μ • (B * Bᴴ)) * Q - Q * (A * Aᴴ) * Q =
        Q * ((μ • (B * Bᴴ)) - A * Aᴴ) * Qᴴ := by
      simp [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub, hQ_herm]
    rw [hdiff]
    exact hle.mul_mul_conjTranspose_same Q
  have h_RHS : Q * (μ • (B * Bᴴ)) * Q = 0 := by
    calc
      Q * (μ • (B * Bᴴ)) * Q = (μ : ℂ) • (Q * (B * Bᴴ) * Q) := by simp
      _ = (μ : ℂ) • ((Q * (B * Bᴴ)) * Q) := by simp [Matrix.mul_assoc]
      _ = (μ : ℂ) • (0 * Q) := by rw [hQ_mul_BBstar]
      _ = 0 := by simp
  rw [h_RHS] at h_conj_ineq
  have h_LHS : Q * (A * Aᴴ) * Q = (Q * A) * (Q * A)ᴴ := by
    calc
      Q * (A * Aᴴ) * Q = (Q * A) * (Aᴴ * Q) := by simp [Matrix.mul_assoc]
      _ = (Q * A) * ((Qᴴ * A)ᴴ) := by simp [Matrix.conjTranspose_mul, hQ_herm]
      _ = (Q * A) * (Q * A)ᴴ := by
        simp [Matrix.conjTranspose_mul, hQ_herm, Matrix.mul_assoc]
  rw [h_LHS] at h_conj_ineq
  have h_LHS_nonneg : 0 ≤ (Q * A) * (Q * A)ᴴ :=
    (Matrix.posSemidef_self_mul_conjTranspose (Q * A)).nonneg
  have h_sq_zero : (Q * A) * (Q * A)ᴴ = 0 :=
    le_antisymm h_conj_ineq h_LHS_nonneg
  have h_QA_zero : Q * A = 0 := (self_mul_conjTranspose_eq_zero.mp h_sq_zero)
  dsimp [P, Q] at h_QA_zero ⊢
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h_QA_zero
  exact h_QA_zero.symm

/-- **Douglas' theorem** (Wolf, *Quantum Channels & Operations*, Ch. 5,
Theorem at `Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex` line 88).

For finite matrices `A`, `B` the following are equivalent: (i) the range
inclusion `ran A ⊆ ran B`, (ii) the factorization `A = B C` for some `C`, and
(iii) the quadratic domination `AA† ≤ λ² · BB†` for some `λ ≥ 0`. -/
theorem douglas_tfae (A B : Mat) : List.TFAE [
    A.mulVecLin.range ≤ B.mulVecLin.range,
    ∃ (μ : ℝ), 0 ≤ μ ∧ A * Aᴴ ≤ μ • (B * Bᴴ),
    ∃ C : Mat, A = B * C
  ] := by
  tfae_have h31 : 3 → 1 := by
    intro h; rcases h with ⟨C, hC⟩; subst hC
    intro x hx; rcases hx with ⟨v, rfl⟩
    refine ⟨C *ᵥ v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVecLin_apply]
  tfae_have h12 : 1 → 2 := by
    intro hAB
    rcases factorization_of_range_mulVecLin_le hAB with ⟨C, hC⟩
    exact ⟨‖C‖ ^ 2, pow_two_nonneg _, le_norm_sq_mul_of_factorization A B C hC⟩
  tfae_have h23 : 2 → 3 := by
    intro h; rcases h with ⟨μ, _hμ, hle⟩
    have hSPA : (Matrix.posSemidef_self_mul_conjTranspose B).supportProj * A = A :=
      supportProj_mul_eq_of_conjTranspose_le A B μ hle
    let C := pinv B * A
    have hBC : A = B * C := by
      calc
        A = (Matrix.posSemidef_self_mul_conjTranspose B).supportProj * A := hSPA.symm
        _ = (B * pinv B) * A := by rw [mul_pinv_eq_supportProj B]
        _ = B * (pinv B * A) := by simp [Matrix.mul_assoc]
        _ = B * C := rfl
    refine ⟨C, hBC⟩
  tfae_finish

/-- Explicit pseudoinverse witness for the factorization direction of Douglas'
theorem: if `ran A ⊆ ran B`, then `A = B * (B⁺ * A)`. -/
theorem factorization_pinv (A B : Mat) (hAB : A.mulVecLin.range ≤ B.mulVecLin.range) :
    B * (pinv B * A) = A := by
  have hSPA : (Matrix.posSemidef_self_mul_conjTranspose B).supportProj * A = A := by
    have hle := ((douglas_tfae A B).out 1 2).mp hAB
    rcases hle with ⟨μ, _hμ, hle'⟩
    exact supportProj_mul_eq_of_conjTranspose_le A B μ hle'
  calc
    B * (pinv B * A) = (B * pinv B) * A := by simp [Matrix.mul_assoc]
    _ = (Matrix.posSemidef_self_mul_conjTranspose B).supportProj * A := by
      rw [mul_pinv_eq_supportProj B]
    _ = A := hSPA

/-! ## Moreover clauses of Douglas' theorem -/

/-- `(pinv B * B)` is idempotent. -/
theorem pinv_mul_B_idem (B : Mat) : (pinv B * B) * (pinv B * B) = pinv B * B := by
  have h := Matrix.supportProj_mul_conjTranspose_mul_self B
  calc
    (pinv B * B) * (pinv B * B) = pinv B * (B * pinv B) * B := by simp [Matrix.mul_assoc]
    _ = pinv B * (Matrix.posSemidef_self_mul_conjTranspose B).supportProj * B := by
      rw [mul_pinv_eq_supportProj B]
    _ = pinv B * ((Matrix.posSemidef_self_mul_conjTranspose B).supportProj * B) := by
      simp [Matrix.mul_assoc]
    _ = pinv B * B := by
      simpa [Matrix.PosSemidef.supportProj] using
        congrArg (fun (M : Mat) => pinv B * M) h

/-- `(pinv B * B)` is Hermitian. -/
theorem pinv_mul_B_herm (B : Mat) : (pinv B * B)ᴴ = pinv B * B := by
  unfold pinv
  have hS_herm : ((Matrix.posSemidef_self_mul_conjTranspose B).supportInv)ᴴ =
      (Matrix.posSemidef_self_mul_conjTranspose B).supportInv := by
    have hSqrt :=
      Matrix.PosSemidef.supportInvSqrt_isHermitian (Matrix.posSemidef_self_mul_conjTranspose B)
    unfold Matrix.PosSemidef.supportInv
    simp [Matrix.conjTranspose_mul, hSqrt.eq]
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hS_herm]

/-! ### Projection contraction -/

/-- `B⁺ * B` is an orthogonal projection (idempotent and Hermitian), hence a
contraction: `‖B⁺ * B‖ ≤ 1`. -/
theorem norm_pinv_mul_B_le_one (B : Mat) : ‖pinv B * B‖ ≤ 1 :=
  IsStarProjection.norm_le _ ⟨pinv_mul_B_idem B, pinv_mul_B_herm B⟩

/-! ### Norm minimality of the pseudoinverse factorization -/

/-- Norm minimality of the pseudoinverse factorization: for every factor `C`
with `A = B * C`, the pseudoinverse witness satisfies `‖B⁺ * A‖ ≤ ‖C‖`. -/
theorem pinv_norm_minimal (A B C : Mat) (hA : A = B * C) : ‖pinv B * A‖ ≤ ‖C‖ := by
  calc
    ‖pinv B * A‖ = ‖(pinv B * B) * C‖ := by rw [hA, Matrix.mul_assoc]
    _ ≤ ‖pinv B * B‖ * ‖C‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖C‖ := mul_le_of_le_one_left (norm_nonneg C) (norm_pinv_mul_B_le_one B)

/-- The squared norm of `B⁺ * A` bounds every admissible constant from below:
`A * Aᴴ ≤ μ • (B * Bᴴ)` with `0 ≤ μ` implies `‖B⁺ * A‖² ≤ μ`. -/
theorem norm_pinv_mul_sq_le (A B : Mat) {μ : ℝ} (hμ : 0 ≤ μ)
    (hle : A * Aᴴ ≤ μ • (B * Bᴴ)) : ‖pinv B * A‖ ^ 2 ≤ μ := by
  have hconj : (pinv B * A) * star (pinv B * A) ≤
      μ • ((pinv B * B) * star (pinv B * B)) := by
    have h := star_right_conjugate_le_conjugate hle (pinv B)
    simpa only [star_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] using h
  calc
    ‖pinv B * A‖ ^ 2 = ‖(pinv B * A) * star (pinv B * A)‖ := by
      rw [CStarRing.norm_self_mul_star, pow_two]
    _ ≤ ‖μ • ((pinv B * B) * star (pinv B * B))‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg hconj (mul_star_self_nonneg _)
    _ = μ * ‖pinv B * B‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hμ, CStarRing.norm_self_mul_star, pow_two]
    _ ≤ μ := mul_le_of_le_one_right hμ
      (pow_le_one₀ (norm_nonneg _) (norm_pinv_mul_B_le_one B))

/-! ## Uniqueness of the factorization under the support constraint -/

/-- The pseudoinverse absorbs `B * Bᴴ` on its support: `B⁺ * B * Bᴴ = Bᴴ`. -/
theorem pinv_mul_B_mul_conjTranspose (B : Mat) : pinv B * B * Bᴴ = Bᴴ := by
  unfold pinv
  have hS : (Matrix.posSemidef_self_mul_conjTranspose B).supportInv * (B * Bᴴ) =
      (Matrix.posSemidef_self_mul_conjTranspose B).supportProj :=
    (Matrix.posSemidef_self_mul_conjTranspose B).supportInv_mul_self
  have hP : (Matrix.posSemidef_self_mul_conjTranspose B).supportProj * B = B :=
    Matrix.supportProj_mul_conjTranspose_mul_self B
  calc
    (Bᴴ * (Matrix.posSemidef_self_mul_conjTranspose B).supportInv * B) * Bᴴ =
        Bᴴ * (Matrix.posSemidef_self_mul_conjTranspose B).supportInv * (B * Bᴴ) := by
      simp [Matrix.mul_assoc]
    _ = Bᴴ * ((Matrix.posSemidef_self_mul_conjTranspose B).supportInv * (B * Bᴴ)) := by
      simp [Matrix.mul_assoc]
    _ = Bᴴ * (Matrix.posSemidef_self_mul_conjTranspose B).supportProj := by rw [hS]
    _ = ((Matrix.posSemidef_self_mul_conjTranspose B).supportProj * B)ᴴ := by
      simp [Matrix.conjTranspose_mul,
        (Matrix.posSemidef_self_mul_conjTranspose B).supportProj_isHermitian.eq]
    _ = Bᴴ := by rw [hP]

/-- `B⁺ * B` acts as the identity on matrices whose columns lie in the range
of `Bᴴ`: `ran C ⊆ ran Bᴴ` implies `(B⁺ * B) * C = C`. -/
theorem pinv_mul_B_mul_C_eq_C (C B : Mat) (hC : C.mulVecLin.range ≤ Bᴴ.mulVecLin.range) :
    (pinv B * B) * C = C := by
  apply Matrix.ext; intro i j
  let c := mulVec C (Pi.single j (1 : ℂ))
  have hc : c ∈ Bᴴ.mulVecLin.range := hC ⟨Pi.single j (1 : ℂ), rfl⟩
  rcases hc with ⟨w, hw⟩; rw [Matrix.mulVecLin_apply] at hw
  have h_eq : mulVec (pinv B * B) c = c := by
    calc
      mulVec (pinv B * B) c = mulVec (pinv B * B) (mulVec (Bᴴ) w) := by rw [← hw]
      _ = mulVec ((pinv B * B) * Bᴴ) w := by rw [Matrix.mulVec_mulVec]
      _ = mulVec (pinv B * B * Bᴴ) w := by simp [Matrix.mul_assoc]
      _ = mulVec (Bᴴ) w := by rw [pinv_mul_B_mul_conjTranspose B]
      _ = c := by rw [hw]
  calc
    ((pinv B * B) * C) i j = (mulVec ((pinv B * B) * C) (Pi.single j (1 : ℂ))) i := by simp
    _ = (mulVec (pinv B * B) (mulVec C (Pi.single j (1 : ℂ)))) i := by rw [Matrix.mulVec_mulVec]
    _ = (mulVec (pinv B * B) c) i := rfl
    _ = (c i) := by rw [h_eq]
    _ = (mulVec C (Pi.single j (1 : ℂ))) i := rfl
    _ = C i j := by simp

/-- Uniqueness of the factorization under the support constraint: two factors
`C₁`, `C₂` with `A = B * Cᵢ` whose ranges lie in `ran Bᴴ` must coincide, so
`B⁺ * A` is the unique factor supported on `ran Bᴴ`. -/
theorem factorization_unique (A B C₁ C₂ : Mat) (hA₁ : A = B * C₁) (hA₂ : A = B * C₂)
    (hC₁_range : C₁.mulVecLin.range ≤ Bᴴ.mulVecLin.range)
    (hC₂_range : C₂.mulVecLin.range ≤ Bᴴ.mulVecLin.range) : C₁ = C₂ := by
  calc
    C₁ = (pinv B * B) * C₁ := (pinv_mul_B_mul_C_eq_C C₁ B hC₁_range).symm
    _ = pinv B * (B * C₁) := by simp [Matrix.mul_assoc]
    _ = pinv B * A := by rw [hA₁]
    _ = pinv B * (B * C₂) := by rw [hA₂]
    _ = (pinv B * B) * C₂ := by simp [Matrix.mul_assoc]
    _ = C₂ := pinv_mul_B_mul_C_eq_C C₂ B hC₂_range

/-- The factor in **Douglas' theorem** (Wolf, *Quantum Channels & Operations*, Theorem at
`Notes/WolfNoteTexSource/ch05_schwarz_inequalities.tex` line 88, "Moreover" part): if
`ran A ⊆ ran B`, there is a unique `C` with `A = B C`, `ker A ⊆ ker C`, `ran C ⊆ ran Bᴴ` and
`‖C‖² = min {μ ≥ 0 | A Aᴴ ≤ μ B Bᴴ}`. It is `C = B⁺ A`. -/
theorem existsUnique_factorization (A B : Mat) (hAB : A.mulVecLin.range ≤ B.mulVecLin.range) :
    ∃! C : Mat, A = B * C ∧ A.mulVecLin.ker ≤ C.mulVecLin.ker ∧
      C.mulVecLin.range ≤ Bᴴ.mulVecLin.range ∧
      IsLeast {μ : ℝ | 0 ≤ μ ∧ A * Aᴴ ≤ μ • (B * Bᴴ)} (‖C‖ ^ 2) := by
  have hA : A = B * (pinv B * A) := (factorization_pinv A B hAB).symm
  have hrange : (pinv B * A).mulVecLin.range ≤ Bᴴ.mulVecLin.range := by
    rw [pinv, Matrix.mul_assoc, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  refine ⟨pinv B * A, ⟨hA, ?_, hrange, ⟨sq_nonneg _, le_norm_sq_mul_of_factorization A B _ hA⟩,
    fun μ hμ ↦ norm_pinv_mul_sq_le A B hμ.1 hμ.2⟩,
    fun C hC ↦ factorization_unique A B C _ hC.1 hA hC.2.2.1 hrange⟩
  rw [Matrix.mulVecLin_mul]
  exact LinearMap.ker_le_ker_comp _ _

end Douglas
