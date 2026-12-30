/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausCPTP

/-!
# Completely positive maps from block Gram matrices

A rectangular family `Cᵢ` yields the map sending a matrix unit to
`Cᵢᴴ Cⱼ`. Evaluating on a transposed pure input gives the Gram matrix
of the pencil. Symmetry of the blocks removes the transpose.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {m n : Type*} [Fintype m] {r : ℕ}

/-- Choi blocks specified by a rectangular Gram factor. -/
noncomputable def gramBlockMap (C : m → Matrix (Fin r) n ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := ∑ i, ∑ j, X i j • ((C i)ᴴ * C j)
  map_add' X Y := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- The action of the Gram map on general matrices. -/
theorem gramBlockMap_apply (C : m → Matrix (Fin r) n ℂ) (X : Matrix m m ℂ) :
    gramBlockMap C X = ∑ i, ∑ j, X i j • ((C i)ᴴ * C j) := rfl

/-- A column of the Kraus factor in the Gram representation. -/
def gramKraus {R : Type*} [Star R] (C : m → Matrix (Fin r) n R) (k : Fin r) :
    Matrix n m R := of fun a i => star (C i k a)

/-- An explicit Kraus representation obtained by rearranging the factors. -/
theorem gramBlockMap_kraus (C : m → Matrix (Fin r) n ℂ) (X : Matrix m m ℂ) :
    gramBlockMap C X = ∑ k, gramKraus C k * X * (gramKraus C k)ᴴ := by
  ext a b
  simp only [gramBlockMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    conjTranspose_apply, gramKraus, of_apply, star_star, Finset.sum_mul, Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Reading the Gram factor row by row yields `r` Kraus operators. -/
theorem gramBlockMap_isCPMap (C : m → Matrix (Fin r) n ℂ) : IsCPMap (gramBlockMap C) :=
  ⟨r, gramKraus C, gramBlockMap_kraus C⟩

/-- The map evaluated on a transposed pure input is the Gram matrix
of the linear pencil. -/
theorem gramBlockMap_transpose_pure (C : m → Matrix (Fin r) n ℂ) (x : m → ℂ) :
    gramBlockMap C (vecMulVec x (star x))ᵀ =
      (∑ i, x i • C i)ᴴ * (∑ i, x i • C i) := by
  rw [conjTranspose_sum, Matrix.sum_mul]
  simp only [gramBlockMap_apply, transpose_vecMulVec, vecMulVec_apply, Pi.star_apply,
    conjTranspose_smul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

variable {C : m → Matrix (Fin r) n ℂ}

/-- Symmetric cross blocks make the input transpose invisible. -/
theorem gramBlockMap_transpose (h : ∀ i j, (C i)ᴴ * C j = (C j)ᴴ * C i)
    (X : Matrix m m ℂ) : gramBlockMap C Xᵀ = gramBlockMap C X := by
  rw [gramBlockMap_apply, gramBlockMap_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    congrArg (fun B => X j i • B) (h i j)

/-- Input symmetry turns the pure output directly into a Gram matrix. -/
theorem gramBlockMap_pure (h : ∀ i j, (C i)ᴴ * C j = (C j)ᴴ * C i) (x : m → ℂ) :
    gramBlockMap C (vecMulVec x (star x)) = (∑ i, x i • C i)ᴴ * (∑ i, x i • C i) := by
  rw [← gramBlockMap_transpose h]
  exact gramBlockMap_transpose_pure C x

/-- Reality and input symmetry imply output symmetry, even on complex inputs. -/
theorem transpose_gramBlockMap (hr : ∀ i, (C i)ᴴ = (C i)ᵀ)
    (h : ∀ i j, (C i)ᴴ * C j = (C j)ᴴ * C i) (X : Matrix m m ℂ) :
    (gramBlockMap C X)ᵀ = gramBlockMap C X := by
  simp only [gramBlockMap_apply, transpose_sum, transpose_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [transpose_mul, hr, transpose_transpose, ← hr j, h j i, hr i]

/-- In particular the map is completely copositive. -/
theorem gramBlockMap_isCompletelyCopositiveMap
    (h : ∀ i j, (C i)ᴴ * C j = (C j)ᴴ * C i) :
    IsCompletelyCopositiveMap (gramBlockMap C) := by
  unfold IsCompletelyCopositiveMap
  convert gramBlockMap_isCPMap C using 1
  exact LinearMap.ext (gramBlockMap_transpose h)

end Matrix
