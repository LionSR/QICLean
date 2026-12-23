/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Central.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import QICLean.Algebra.Matrix.MatrixReindex
public import QICLean.Algebra.MatrixAlgebra.ScalarCommutant
public import QICLean.Algebra.MatrixAlgebra.SkolemNoether

/-!
# Algebraic structure theorem for abstract finite-dimensional proper ⋆-algebras

Every finite-dimensional complex unital ⋆-algebra with a proper star (`star x * x = 0 → x = 0`,
recorded by `IsProperStar`) is ⋆-isomorphic to a finite direct sum of full complex matrix
algebras `∏ i : Fin K, M_{d i}(ℂ)` with positive non-increasing block sizes
`d 0 ≥ d 1 ≥ ⋯ ≥ 1`, uniquely determined up to isomorphism.

Internally, cutting the algebra by the minimal projections `z i` of its centre gives
`A = ⨁ i, z i · A`, where each central cut `z i · A` is a unital ⋆-algebra with scalar centre
⋆-isomorphic to `M_{d i}(ℂ)`. Mapping `∏ i, M_{d i}(ℂ)` block-diagonally into `M_D(ℂ)` yields
a faithful unital ⋆-representation into a concrete complex matrix algebra. The isometric
C⋆-algebra corollaries (for the L² operator norm) live in
`QICLean.Analysis.Isometry.FiniteCStarIsometry`.

## References

* B. Schumacher and R. F. Werner, *Reversible quantum cellular automata*,
  arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098.
* D. Gross, V. Nesme, H. Vogts, and R. F. Werner, *Index theory of one dimensional quantum walks
  and cellular automata*, arXiv:0910.3675, lines 1278--1282.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder DirectSum

namespace IsProperStar

/-- In a ring with a proper star (`star x * x = 0 → x = 0`), every nilpotent self-adjoint element
vanishes. -/
theorem eq_zero_of_isSelfAdjoint_of_isNilpotent {R : Type*} [Ring R] [StarRing R] [IsProperStar R]
    {z : R} (hz : IsSelfAdjoint z) (hnil : IsNilpotent z) : z = 0 := by
  have hpow : ∀ k : ℕ, z ^ (2 ^ k) = 0 → z = 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        intro hk
        apply ih (IsProperStar.eq_zero_of_star_mul_self_eq_zero ?_)
        rw [(hz.pow (2 ^ k)).star_eq, ← pow_add, ← two_mul, mul_comm 2, ← pow_succ]; exact hk
  obtain ⟨n, hn⟩ := hnil
  exact hpow n (by rw [← Nat.add_sub_of_le (Nat.le_of_lt Nat.lt_two_pow_self), pow_add, hn,
    zero_mul])

/-- In a ring with a proper star, if `star x * x` is nilpotent then `x = 0`. -/
theorem eq_zero_of_isNilpotent_star_mul_self {R : Type*} [Ring R] [StarRing R] [IsProperStar R]
    {x : R} (hnil : IsNilpotent (star x * x)) : x = 0 :=
  star_mul_self_eq_zero.mp (eq_zero_of_isSelfAdjoint_of_isNilpotent (.star_mul_self x) hnil)

/-- **Abstract semisimplicity from a proper star.** Every finite-dimensional unital algebra over a
field equipped with a proper star involution (`star x * x = 0 → x = 0`) has vanishing Jacobson
radical and is therefore a semisimple ring.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098. -/
theorem isSemisimpleRing_of_finite (K A : Type*) [Field K] [Ring A] [Algebra K A] [StarRing A]
    [IsProperStar A] [Module.Finite K A] : IsSemisimpleRing A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rw [Submodule.mem_bot]
  exact eq_zero_of_isNilpotent_star_mul_self ⟨k, by
    have hpow := Ideal.pow_mem_pow (Ideal.mul_mem_left _ (star x) hx) k
    rw [hk] at hpow; exact (Submodule.mem_bot _).mp hpow⟩

end IsProperStar

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Conjugation by an invertible matrix, as an algebra automorphism of the full matrix algebra;
the inverse is supplied as an explicit second matrix. -/
def innerAlgEquiv {R K : Matrix m m ℂ} (hRK : R * K = 1) (hKR : K * R = 1) :
    Matrix m m ℂ ≃ₐ[ℂ] Matrix m m ℂ where
  toFun X := R * X * K
  invFun X := K * X * R
  left_inv X := by
    change K * (R * X * K) * R = X
    calc K * (R * X * K) * R = (K * R) * X * (K * R) := by simp [mul_assoc]
      _ = X := by rw [hKR, one_mul, mul_one]
  right_inv X := by
    change R * (K * X * R) * K = X
    calc R * (K * X * R) * K = (R * K) * X * (R * K) := by simp [mul_assoc]
      _ = X := by rw [hRK, one_mul, mul_one]
  map_mul' X Y := by
    change R * (X * Y) * K = (R * X * K) * (R * Y * K)
    calc R * (X * Y) * K = R * X * (K * R) * Y * K := by rw [hKR]; simp [mul_assoc]
      _ = (R * X * K) * (R * Y * K) := by simp [mul_assoc]
  map_add' X Y := by
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem innerAlgEquiv_apply {R K : Matrix m m ℂ} (hRK : R * K = 1) (hKR : K * R = 1)
    (X : Matrix m m ℂ) : innerAlgEquiv hRK hKR X = R * X * K := rfl

omit [DecidableEq m] in
/-- Conjugating the rank-one matrix `v w⋆` by a matrix `H` collapses to the Hermitian form of
`H` at `v` times the rank-one matrix `w w⋆`. -/
theorem conjTranspose_vecMulVec_mul_mul_vecMulVec (H : Matrix m m ℂ) (v w : m → ℂ) :
    (vecMulVec v (star w))ᴴ * H * vecMulVec v (star w) =
      (star v ⬝ᵥ H *ᵥ v) • vecMulVec w (star w) := by
  ext s t
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.star_apply, star_mul', star_star, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

end Matrix

namespace Matrix.IsHermitian

/-- A Hermitian complex matrix whose quadratic form never vanishes on nonzero vectors is either
positive definite or negative definite. -/
theorem posDef_or_neg_posDef_of_dotProduct_ne_zero {m : Type*} [Fintype m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (hne : ∀ v : m → ℂ, v ≠ 0 → star v ⬝ᵥ H *ᵥ v ≠ 0) : H.PosDef ∨ (-H).PosDef := by
  classical
  set U : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ) with hUdef
  have hUstarU : Uᴴ * U = 1 := by
    simpa [hUdef, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUstar : U * Uᴴ = 1 := by
    simpa [hUdef, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hdiag : Uᴴ * H * U = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    simpa [hUdef, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, mul_assoc] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hquad : ∀ x : m → ℂ, x ≠ 0 →
      star x ⬝ᵥ Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ x ≠ 0 := fun x hx ↦ by
    have hUx : U *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      simpa [Matrix.mulVec_mulVec, hUstarU] using congrArg (Uᴴ *ᵥ ·) h0
    have heq : star (U *ᵥ x) ⬝ᵥ H *ᵥ (U *ᵥ x) =
        star x ⬝ᵥ Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ x := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hdiag]
    exact heq ▸ hne (U *ᵥ x) hUx
  have hev_ne : ∀ i : m, hH.eigenvalues i ≠ 0 := fun i hi ↦
    hquad (Pi.single i 1) (fun h ↦ by simpa using congrFun h i) (by simp [dotProduct, hi])
  have hsame : ∀ i j : m, ¬ (0 < hH.eigenvalues i ∧ hH.eigenvalues j < 0) := fun i j ⟨hi, hj⟩ ↦ by
    have hij : i ≠ j := fun h ↦ by subst h; linarith
    let a : ℝ := Real.sqrt (-hH.eigenvalues j); let b : ℝ := Real.sqrt (hH.eigenvalues i)
    let x : m → ℂ := Pi.single i (a : ℂ) + Pi.single j (b : ℂ)
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have hxi : x i = 0 := congrFun h0 i
      simp only [x, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero] at hxi
      exact (Real.sqrt_pos.mpr (by linarith) : 0 < a).ne' (Complex.ofReal_eq_zero.mp hxi)
    apply hquad x hx_ne
    have hsum : star x ⬝ᵥ Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ x =
        ∑ k : m, star (x k) * ((hH.eigenvalues k : ℂ) * x k) := by
      simp [dotProduct, Matrix.mulVec_diagonal]
    rw [hsum, Finset.sum_eq_add i j hij]
    · simp only [x, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
        Pi.single_eq_of_ne hij.symm, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
      have ha2 : a * a = -hH.eigenvalues j := Real.mul_self_sqrt (by linarith)
      have hb2 : b * b = hH.eigenvalues i := Real.mul_self_sqrt (by linarith)
      exact_mod_cast (by nlinarith : a * (hH.eigenvalues i * a) + b * (hH.eigenvalues j * b) = 0)
    · intro k _ ⟨hki, hkj⟩; simp [x, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  rcases isEmpty_or_nonempty m with _ | hne_m
  · exact Or.inl (hH.posDef_iff_eigenvalues_pos.mpr fun i ↦ isEmptyElim i)
  · obtain ⟨j₀⟩ := hne_m
    rcases lt_or_gt_of_ne (hev_ne j₀) with hneg | hpos
    · right
      have hall : ∀ i : m, hH.eigenvalues i < 0 := fun i ↦
        (lt_or_gt_of_ne (hev_ne i)).elim id fun hi ↦ absurd ⟨hi, hneg⟩ (hsame i j₀)
      have hdn : -(Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix m m ℂ) =
          Matrix.diagonal (fun i ↦ ((-hH.eigenvalues i : ℝ) : ℂ)) := by
        ext r s; by_cases hrs : r = s <;> simp [hrs]
      have hspec : -H = U * Matrix.diagonal (fun i ↦ ((-hH.eigenvalues i : ℝ) : ℂ)) * star U := by
        have hS := congrArg Neg.neg hH.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hS
        rw [hS, ← Matrix.neg_mul, ← Matrix.mul_neg, hdn]
      rw [hspec, Matrix.IsUnit.posDef_star_right_conjugate_iff
        (⟨⟨U, Uᴴ, hUUstar, hUstarU⟩, rfl⟩ : IsUnit U), Matrix.posDef_diagonal_iff]
      exact fun i ↦ by exact_mod_cast (neg_pos.mpr (hall i))
    · exact Or.inl <| hH.posDef_iff_eigenvalues_pos.mpr fun i ↦
        (lt_or_gt_of_ne (hev_ne i)).elim (fun hi ↦ absurd ⟨hpos, hi⟩ (hsame j₀ i)) id

end Matrix.IsHermitian

namespace StarAlgebra

section SimpleFactor

/-- **Abstract star-upgrade for a simple factor.** If a unital complex ⋆-algebra `A` with a proper
star (`star x * x = 0 → x = 0`) is isomorphic as a `ℂ`-algebra to a nonzero full complex matrix
algebra `M_m(ℂ)`, then it is isomorphic to `M_m(ℂ)` as a ⋆-algebra.

No ambient matrix embedding or trace is assumed: the rescaled Skolem--Noether implementer `H₁` is
Hermitian with nonvanishing quadratic form by `IsProperStar`, hence either `H₁` or `-H₁` is
positive definite.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098. -/
theorem exists_starAlgEquiv_of_algEquiv_matrix {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] [IsProperStar A] {m : Type*} [Fintype m] [Nonempty m]
    (φ : A ≃ₐ[ℂ] Matrix m m ℂ) : Nonempty (A ≃⋆ₐ[ℂ] Matrix m m ℂ) := by
  classical
  have hbij : Function.Bijective (fun Z : Matrix m m ℂ ↦ star (φ (star (φ.symm Z)))) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun Z ↦ φ (star (φ.symm (star Z))), fun _ ↦ by simp, fun _ ↦ by simp⟩
  set ψ : Matrix m m ℂ ≃ₐ[ℂ] Matrix m m ℂ := AlgEquiv.ofBijective
    { toFun := fun Z ↦ star (φ (star (φ.symm Z)))
      map_one' := by simp, map_mul' := fun _ _ ↦ by simp [star_mul]
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp
      commutes' := fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one, star_smul] } hbij with hψ
  obtain ⟨X, hX⟩ := Matrix.skolemNoether_matrix ψ
  set H : Matrix m m ℂ := star (X : Matrix m m ℂ) with hHdef
  set K : Matrix m m ℂ := star (((X⁻¹ : GL m ℂ) : Matrix m m ℂ)) with hKdef
  have hHK : H * K = 1 := by rw [hHdef, hKdef, ← star_mul, X.inv_mul, star_one]
  have hKH : K * H = 1 := by rw [hHdef, hKdef, ← star_mul, X.mul_inv, star_one]
  have hkey : ∀ y : A, φ (star y) = K * star (φ y) * H := fun y ↦ by
    have h' : star (φ (star y)) =
        (X : Matrix m m ℂ) * φ y * ((X⁻¹ : GL m ℂ) : Matrix m m ℂ) := by
      simpa [hψ] using hX (φ y)
    have h'' := congrArg star h'
    rw [star_star, star_mul, star_mul, ← hHdef, ← hKdef] at h''; rw [h'', mul_assoc]
  have hZ : ∀ Z : Matrix m m ℂ, Z = (K * Hᴴ) * Z * (Kᴴ * H) := fun Z ↦ by
    have h1 : φ (star (φ.symm Z)) = K * Zᴴ * H := by
      simpa [Matrix.star_eq_conjTranspose] using hkey (φ.symm Z)
    have h2 := hkey (star (φ.symm Z))
    rw [star_star, AlgEquiv.apply_symm_apply, h1] at h2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, mul_assoc] using h2
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℂ, K * Hᴴ = Matrix.scalar m c₀ :=
    Matrix.isScalar_of_commute_span_eq_top _ Submodule.span_univ fun Z _ ↦ by
      have hother : (Kᴴ * H) * (K * Hᴴ) = 1 := mul_eq_one_comm.mp (by simpa using (hZ 1).symm)
      calc (K * Hᴴ) * Z = ((K * Hᴴ) * Z * (Kᴴ * H)) * (K * Hᴴ) := by
              rw [mul_assoc, mul_assoc, hother, mul_one]
        _ = Z * (K * Hᴴ) := by rw [← hZ Z]
  have hHstar : Hᴴ = c₀ • H := by
    have h : H * (K * Hᴴ) = H * Matrix.scalar m c₀ := by rw [hc₀]
    rwa [← mul_assoc, hHK, one_mul, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      Matrix.mul_smul, mul_one] at h
  obtain ⟨j₀⟩ := ‹Nonempty m›
  have hc₀_unit : star c₀ * c₀ = 1 := by
    have hHH : H = (star c₀ * c₀) • H := by
      calc H = (Hᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose H).symm
        _ = (star c₀ * c₀) • H := by rw [hHstar, Matrix.conjTranspose_smul, hHstar, smul_smul]
    have h1 : (1 : Matrix m m ℂ) = (star c₀ * c₀) • (1 : Matrix m m ℂ) := by
      calc (1 : Matrix m m ℂ) = H * K := hHK.symm
        _ = (star c₀ * c₀) • (1 : Matrix m m ℂ) := by nth_rw 1 [hHH]; rw [Matrix.smul_mul, hHK]
    simpa using (congrFun (congrFun h1 j₀) j₀).symm
  let u : ℂ := if c₀ = -1 then Complex.I else 1 + c₀
  have hu_ne : u ≠ 0 := by
    by_cases h : c₀ = -1
    · simp [u, h]
    · simp only [u, ite_eq_right h]; exact fun h0 ↦ h (eq_neg_of_add_eq_zero_right h0)
  have hu_star : star u * c₀ = u := by
    by_cases h : c₀ = -1
    · simp [u, h]
    · simp only [u, ite_eq_right h, star_add, star_one, add_mul, one_mul, hc₀_unit, add_comm]
  set H₁ : Matrix m m ℂ := u • H with hH₁def
  set K₁ : Matrix m m ℂ := u⁻¹ • K with hK₁def
  have hK₁H₁ : K₁ * H₁ = 1 := by
    rw [hH₁def, hK₁def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hu_ne,
      one_smul, hKH]
  have hkey₁ : ∀ y : A, φ (star y) = K₁ * star (φ y) * H₁ := fun y ↦ by
    rw [hkey y, hH₁def, hK₁def, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hu_ne, one_smul]
  have hH₁_herm : H₁.IsHermitian := by
    rw [Matrix.IsHermitian, hH₁def, Matrix.conjTranspose_smul, hHstar, smul_smul, hu_star]
  have hqne : ∀ v : m → ℂ, v ≠ 0 → star v ⬝ᵥ H₁ *ᵥ v ≠ 0 := fun v hv h0 ↦ by
    let Y : Matrix m m ℂ := Matrix.vecMulVec v (star (Pi.single j₀ 1))
    have hY : Y ≠ 0 := fun hY0 ↦ hv <| funext fun i ↦ by
      simpa [Y, Matrix.vecMulVec_apply, Pi.single_apply] using congrFun (congrFun hY0 i) j₀
    have hy : φ.symm Y ≠ 0 := fun hy0 ↦ hY (by rw [← φ.apply_symm_apply Y, hy0, map_zero])
    have hprod : φ (star (φ.symm Y) * φ.symm Y) = 0 := by
      rw [map_mul, hkey₁, AlgEquiv.apply_symm_apply, Matrix.star_eq_conjTranspose, mul_assoc,
        mul_assoc, ← mul_assoc Yᴴ H₁ Y, Matrix.conjTranspose_vecMulVec_mul_mul_vecMulVec, h0,
        zero_smul, mul_zero]
    exact hy (IsProperStar.eq_zero_of_star_mul_self_eq_zero
      (φ.injective (hprod.trans (map_zero φ).symm)))
  obtain ⟨H', K', hK'H', hkey', hH'pos⟩ :
      ∃ H' K' : Matrix m m ℂ, K' * H' = 1 ∧
        (∀ y : A, φ (star y) = K' * star (φ y) * H') ∧ H'.PosDef :=
    (hH₁_herm.posDef_or_neg_posDef_of_dotProduct_ne_zero hqne).elim
      (fun h ↦ ⟨H₁, K₁, hK₁H₁, hkey₁, h⟩)
      (fun h ↦ ⟨-H₁, -K₁, by simp [hK₁H₁], fun y ↦ by simp [hkey₁ y], h⟩)
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH'pos.posSemidef.nonneg
  have hH'eq : H' = Rᴴ * R := by rw [hR, Matrix.star_eq_conjTranspose]
  have hRdet : IsUnit R.det := isUnit_of_mul_isUnit_right (by
    have hPu := (Matrix.isUnit_iff_isUnit_det _).mp hH'pos.isUnit
    rwa [hH'eq, Matrix.det_mul] at hPu)
  have hRK : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRdet
  have hKR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRdet
  have hK'eq : K' = R⁻¹ * (R⁻¹)ᴴ := by
    have hRHK : Rᴴ * (R⁻¹)ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hKR, Matrix.conjTranspose_one]
    have hH'M : H' * (R⁻¹ * (R⁻¹)ᴴ) = 1 := by
      rw [hH'eq, show Rᴴ * R * (R⁻¹ * (R⁻¹)ᴴ) = Rᴴ * (R * R⁻¹) * (R⁻¹)ᴴ by simp [mul_assoc],
        hRK, mul_one, hRHK]
    rw [← mul_one K', ← hH'M, ← mul_assoc, hK'H', one_mul]
  refine ⟨StarAlgEquiv.ofAlgEquiv (φ.trans (Matrix.innerAlgEquiv hRK hKR)) fun y ↦ ?_⟩
  change R * φ (star y) * R⁻¹ = star (R * φ y * R⁻¹)
  rw [hkey' y, hK'eq, hH'eq,
    show R * (R⁻¹ * (R⁻¹)ᴴ * star (φ y) * (Rᴴ * R)) * R⁻¹ =
      (R * R⁻¹) * ((R⁻¹)ᴴ * star (φ y) * Rᴴ) * (R * R⁻¹) by simp [mul_assoc],
    hRK, one_mul, mul_one]
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, mul_assoc]

end SimpleFactor

section CentralCuts

/-- A central projection in a ⋆-ring: a central self-adjoint idempotent element `z`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098. -/
@[ext]
structure CentralProjection (A : Type*) [Ring A] [StarRing A] where
  /-- The underlying algebra element. -/
  val : A
  /-- Idempotence: `val * val = val`. -/
  idemp : val * val = val
  /-- Self-adjointness: `star val = val`. -/
  star_eq : star val = val
  /-- Centrality: `val` commutes with every element of `A`. -/
  comm : ∀ x : A, val * x = x * val

/-- The submodule `z · A = {a : A | z * a = a}` cut out by a central projection `z`. -/
def CentralProjection.submodule {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (p : CentralProjection A) : Submodule ℂ A where
  carrier := {a : A | p.val * a = a}
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_add, ha, hb]
  zero_mem' := by simp
  smul_mem' _ _ hx := by simp only [Set.mem_ofPred_eq] at hx ⊢; rw [mul_smul_comm, hx]

/-- Membership in the cut submodule `p.submodule` is characterized by `p.val * a = a`. -/
@[simp]
theorem CentralProjection.mem_submodule_iff {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (p : CentralProjection A) {a : A} : a ∈ p.submodule ↔ p.val * a = a := Iff.rfl

/-- The central cut `z · A` of a ⋆-algebra `A` by a central projection `z`, equipped with its
unital ⋆-algebra structure whose multiplicative unit is `z`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098. -/
@[ext]
structure CentralCut {A : Type*} [Ring A] [StarRing A] (p : CentralProjection A) where
  /-- The underlying element of `A`. -/
  val : A
  /-- Membership in the cut: `p.val * val = val`. -/
  mul_eq : p.val * val = val

namespace CentralCut

variable {A : Type*} [Ring A] [StarRing A] {p : CentralProjection A}

instance : Zero (CentralCut p) := ⟨⟨0, mul_zero _⟩⟩
instance : One (CentralCut p) := ⟨⟨p.val, p.idemp⟩⟩
instance : Add (CentralCut p) := ⟨fun x y ↦ ⟨x.val + y.val, by rw [mul_add, x.mul_eq, y.mul_eq]⟩⟩
instance : Neg (CentralCut p) := ⟨fun x ↦ ⟨-x.val, by rw [mul_neg, x.mul_eq]⟩⟩
instance : Sub (CentralCut p) := ⟨fun x y ↦ ⟨x.val - y.val, by rw [mul_sub, x.mul_eq, y.mul_eq]⟩⟩
instance : Mul (CentralCut p) := ⟨fun x y ↦ ⟨x.val * y.val, by rw [← mul_assoc, x.mul_eq]⟩⟩

instance : Ring (CentralCut p) :=
  { add_assoc := fun _ _ _ ↦ CentralCut.ext (add_assoc _ _ _),
    zero_add := fun _ ↦ CentralCut.ext (zero_add _),
    add_zero := fun _ ↦ CentralCut.ext (add_zero _), nsmul := nsmulRec,
    add_comm := fun _ _ ↦ CentralCut.ext (add_comm _ _), zsmul := zsmulRec,
    neg_add_cancel := fun _ ↦ CentralCut.ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ CentralCut.ext (sub_eq_add_neg _ _),
    mul_assoc := fun _ _ _ ↦ CentralCut.ext (mul_assoc _ _ _),
    one_mul := fun x ↦ CentralCut.ext x.mul_eq,
    mul_one := fun x ↦ CentralCut.ext ((p.comm x.val).symm.trans x.mul_eq),
    left_distrib := fun _ _ _ ↦ CentralCut.ext (mul_add _ _ _),
    right_distrib := fun _ _ _ ↦ CentralCut.ext (add_mul _ _ _),
    zero_mul := fun _ ↦ CentralCut.ext (zero_mul _),
    mul_zero := fun _ ↦ CentralCut.ext (mul_zero _) }

instance : StarRing (CentralCut p) :=
  { star := fun x ↦ ⟨star x.val, by rw [← p.star_eq, ← star_mul, ← p.comm, x.mul_eq]⟩,
    star_involutive := fun _ ↦ CentralCut.ext (star_star _),
    star_mul := fun _ _ ↦ CentralCut.ext (star_mul _ _),
    star_add := fun _ _ ↦ CentralCut.ext (star_add _ _) }

/-- The central cut of a ring with a proper star inherits the proper-star property:
`star x * x = 0` in `CentralCut p` implies `x = 0`. -/
instance instIsProperStar [IsProperStar A] : IsProperStar (CentralCut p) :=
  ⟨fun hx ↦ CentralCut.ext (IsProperStar.eq_zero_of_star_mul_self_eq_zero
    (congrArg CentralCut.val hx))⟩

instance [Algebra ℂ A] : SMul ℂ (CentralCut p) :=
  ⟨fun c x ↦ ⟨c • x.val, by rw [mul_smul_comm, x.mul_eq]⟩⟩

instance [Algebra ℂ A] : Module ℂ (CentralCut p) :=
  { one_smul := fun _ ↦ CentralCut.ext (one_smul ℂ _),
    mul_smul := fun _ _ _ ↦ CentralCut.ext (mul_smul _ _ _),
    smul_zero := fun _ ↦ CentralCut.ext (smul_zero _),
    smul_add := fun _ _ _ ↦ CentralCut.ext (smul_add _ _ _),
    add_smul := fun _ _ _ ↦ CentralCut.ext (add_smul _ _ _),
    zero_smul := fun _ ↦ CentralCut.ext (zero_smul ℂ _) }

instance [Algebra ℂ A] : Algebra ℂ (CentralCut p) :=
  Algebra.ofModule (fun c x y ↦ by ext; exact smul_mul_assoc c x.val y.val)
    (fun c x y ↦ by ext; exact mul_smul_comm c x.val y.val)

instance [Algebra ℂ A] [StarModule ℂ A] : StarModule ℂ (CentralCut p) where
  star_smul c x := by ext; exact star_smul c x.val

private theorem val_algebraMap [Algebra ℂ A] (c : ℂ) :
    (algebraMap ℂ (CentralCut p) c).val = c • p.val := by
  rw [Algebra.algebraMap_eq_smul_one]; rfl

end CentralCut

end CentralCuts

section DirectSumStructure

section PiSingleCoords
variable {ι : Type*} [DecidableEq ι] {d : ι → ℕ}

private theorem piSingle_one_mul (i : ι) (x : ∀ k : ι, Matrix (Fin (d k)) (Fin (d k)) ℂ) :
    (Pi.single i 1 : ∀ k : ι, Matrix (Fin (d k)) (Fin (d k)) ℂ) * x = Pi.single i (x i) := by
  funext l; by_cases hl : l = i
  · subst hl; simp
  · simp [Pi.single_eq_of_ne hl]

private theorem mul_piSingle_one (x : ∀ k : ι, Matrix (Fin (d k)) (Fin (d k)) ℂ) (i : ι) :
    x * (Pi.single i 1 : ∀ k : ι, Matrix (Fin (d k)) (Fin (d k)) ℂ) = Pi.single i (x i) := by
  funext l; by_cases hl : l = i
  · subst hl; simp
  · simp [Pi.single_eq_of_ne hl]

private theorem piSingle_one_comm (i : ι) (x : ∀ k : ι, Matrix (Fin (d k)) (Fin (d k)) ℂ) :
    (Pi.single i 1 : ∀ k : ι, Matrix (Fin (d k)) (Fin (d k)) ℂ) * x = x * Pi.single i 1 :=
  (piSingle_one_mul i x).trans (mul_piSingle_one x i).symm

private theorem piSingle_one_mul_self (i : ι) :
    (Pi.single i 1 : ∀ k : ι, Matrix (Fin (d k)) (Fin (d k)) ℂ) * Pi.single i 1 =
      Pi.single i 1 := by rw [piSingle_one_mul, Pi.single_eq_same]

private theorem piSingle_one_mul_piSingle_one (i j : ι) :
    (Pi.single i 1 : ∀ k : ι, Matrix (Fin (d k)) (Fin (d k)) ℂ) * Pi.single j 1 =
      if i = j then Pi.single i 1 else 0 := by
  rw [piSingle_one_mul]; by_cases hij : i = j
  · subst hij; simp
  · simp [Pi.single_eq_of_ne hij, ite_eq_right hij]

private theorem sum_piSingle_one [Fintype ι] :
    (∑ i : ι, (Pi.single i 1 : ∀ k : ι, Matrix (Fin (d k)) (Fin (d k)) ℂ)) = 1 := by
  funext l; rw [Finset.sum_apply, Finset.sum_eq_single l]
  · simp
  · intro k _ hkl; simp [Pi.single_eq_of_ne (Ne.symm hkl)]
  · intro hl; exact absurd (Finset.mem_univ l) hl

private theorem piSingle_one_ne_zero (hd : ∀ i, NeZero (d i)) (i : ι) :
    (Pi.single i 1 : ∀ k : ι, Matrix (Fin (d k)) (Fin (d k)) ℂ) ≠ 0 := fun h0 ↦ by
  have h10 : (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) = 0 := by simpa using congrFun h0 i
  have := hd i; have : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  exact one_ne_zero h10

end PiSingleCoords

private theorem matrix_central_idempotent_eq_zero_or_one {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℂ} (hcomm : ∀ X : Matrix (Fin n) (Fin n) ℂ, M * X = X * M)
    (hidemp : M * M = M) : M = 0 ∨ M = 1 := by
  obtain ⟨c, hc⟩ := Matrix.isScalar_of_commute_span_eq_top M Submodule.span_univ
    (fun X _ ↦ hcomm X)
  have hM : M = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hcc : c * c = c := by
    have hsq := hidemp
    rw [hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one] at hsq
    simpa using congrFun (congrFun hsq ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hcc) with rfl | h1
  · left; simp [hM]
  · right; rw [sub_eq_zero.mp h1] at hM; simpa using hM

private theorem pi_matrix_central_idempotent_apply {ι : Type*} {d : ι → ℕ}
    (hd : ∀ i, NeZero (d i)) {p : ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hcomm : ∀ x, p * x = x * p) (hidemp : p * p = p) (i : ι) : p i = 0 ∨ p i = 1 := by
  classical
  have := hd i
  refine matrix_central_idempotent_eq_zero_or_one (fun X ↦ ?_) (congrFun hidemp i)
  simpa [Pi.single_eq_same] using congrFun (hcomm (Pi.single i X)) i

/-- **Self-adjointness of Wedderburn minimal central idempotents.** For any `ℂ`-algebra isomorphism
from a complex ⋆-algebra `A` with a proper star onto a product of nonzero complex matrix algebras,
every coordinate central idempotent `φ⁻¹(eᵢ)` is automatically self-adjoint.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098. -/
theorem star_symm_piSingle_one_eq_self {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] [IsProperStar A] {ι : Type*} [DecidableEq ι]
    {d : ι → ℕ} (hd : ∀ i, NeZero (d i))
    (φ : A ≃ₐ[ℂ] ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : ι) :
    star (φ.symm (Pi.single i 1)) = φ.symm (Pi.single i 1) := by
  let z : ι → A := fun k ↦ φ.symm (Pi.single k 1)
  have hz_comm : ∀ k x, z k * x = x * z k := fun k x ↦ φ.injective <| by
    simp only [z, map_mul, AlgEquiv.apply_symm_apply]; exact piSingle_one_comm k (φ x)
  have hz_idemp : ∀ k, z k * z k = z k := fun k ↦ φ.injective <| by
    simp only [z, map_mul, AlgEquiv.apply_symm_apply, piSingle_one_mul_self]
  have hstar_comm : ∀ k x, star (z k) * x = x * star (z k) := fun k x ↦ by
    calc star (z k) * x = star (star x * z k) := by rw [star_mul, star_star]
      _ = x * star (z k) := by rw [← hz_comm, star_mul, star_star]
  have h01 : ∀ k j, φ (star (z k)) j = 0 ∨ φ (star (z k)) j = 1 := fun k j ↦
    pi_matrix_central_idempotent_apply hd (fun x ↦ by
      rw [← φ.apply_symm_apply x, ← map_mul, hstar_comm, map_mul, φ.apply_symm_apply])
      (by rw [← map_mul, ← star_mul, hz_idemp]) j
  have hdiag : ∀ k, φ (star (z k)) k = 1 := fun k ↦ (h01 k k).resolve_left fun h0 ↦ by
    have hmul : φ (star (z k) * z k) = 0 := by
      rw [map_mul, show φ (z k) = Pi.single k 1 from φ.apply_symm_apply _, mul_piSingle_one, h0,
        Pi.single_zero]
    have hzk0 : z k = 0 :=
      IsProperStar.eq_zero_of_star_mul_self_eq_zero (φ.injective (hmul.trans (map_zero φ).symm))
    exact piSingle_one_ne_zero hd k (by simpa [z] using congrArg φ hzk0)
  apply φ.injective; rw [AlgEquiv.apply_symm_apply]; funext j
  by_cases hji : j = i
  · subst hji; simpa using hdiag j
  · rw [Pi.single_eq_of_ne hji]
    refine (h01 i j).resolve_right fun h1 ↦ ?_
    have hzj : z j * star (z i) = z j := φ.injective <| by
      rw [map_mul, show φ (z j) = Pi.single j 1 from φ.apply_symm_apply _, piSingle_one_mul, h1]
    have hzi_sj : z i * star (z j) = star (z j) := by
      simpa [star_mul, star_star] using congrArg star hzj
    have hcontra := congrFun (congrArg φ hzi_sj) j
    rw [map_mul, Pi.mul_apply, show φ (z i) = Pi.single i 1 from φ.apply_symm_apply _,
      Pi.single_eq_of_ne hji, zero_mul, hdiag j] at hcontra
    have := hd j; have : Nonempty (Fin (d j)) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
    exact zero_ne_one hcontra

section CentralProjectionConstruction
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] {ι : Type*} [DecidableEq ι] {d : ι → ℕ}

private noncomputable def centralProjOfAlgEquiv
    (φ : A ≃ₐ[ℂ] ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : ι)
    (hstar : star (φ.symm (Pi.single i 1)) = φ.symm (Pi.single i 1)) : CentralProjection A where
  val := φ.symm (Pi.single i 1)
  idemp := φ.injective <| by simp only [map_mul, AlgEquiv.apply_symm_apply, piSingle_one_mul_self]
  star_eq := hstar
  comm x := φ.injective <| by
    simp only [map_mul, AlgEquiv.apply_symm_apply]; exact piSingle_one_comm i (φ x)

private theorem centralProjOfAlgEquiv_orth
    (φ : A ≃ₐ[ℂ] ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hs : ∀ i, star (φ.symm (Pi.single i 1)) = φ.symm (Pi.single i 1)) (i j : ι) :
    (centralProjOfAlgEquiv φ i (hs i)).val * (centralProjOfAlgEquiv φ j (hs j)).val =
      if i = j then (centralProjOfAlgEquiv φ i (hs i)).val else 0 := φ.injective <| by
  rw [map_mul]; dsimp only [centralProjOfAlgEquiv]
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, piSingle_one_mul_piSingle_one]
  split_ifs <;> simp

private theorem centralProjOfAlgEquiv_sum [Fintype ι]
    (φ : A ≃ₐ[ℂ] ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hs : ∀ i, star (φ.symm (Pi.single i 1)) = φ.symm (Pi.single i 1)) :
    ∑ i : ι, (centralProjOfAlgEquiv φ i (hs i)).val = 1 := φ.injective <| by
  rw [map_sum, map_one]; dsimp only [centralProjOfAlgEquiv]
  simp_rw [AlgEquiv.apply_symm_apply]; exact sum_piSingle_one

private noncomputable def centralCutAlgEquivOfPiEquiv
    (φ : A ≃ₐ[ℂ] ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : ι)
    (z : CentralProjection A) (hz : z.val = φ.symm (Pi.single i 1)) :
    CentralCut z ≃ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ where
  toFun x := φ x.val i
  invFun M := ⟨φ.symm (Pi.single i M), φ.injective <| by
    rw [map_mul, hz, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, piSingle_one_mul,
      Pi.single_eq_same]⟩
  left_inv x := CentralCut.ext <| φ.injective <| by
    rw [AlgEquiv.apply_symm_apply, ← piSingle_one_mul i (φ x.val), ← φ.apply_symm_apply
      (Pi.single i 1), ← hz, ← map_mul, x.mul_eq]
  right_inv _ := by simp
  map_mul' _ _ := by change φ (_ * _) i = _; simp
  map_add' _ _ := by change φ (_ + _) i = _; simp
  map_smul' c x := by
    change φ (c • x.val) i = c • φ x.val i
    rw [map_smul, Pi.smul_apply]

end CentralProjectionConstruction

private noncomputable def piMatrixReindexStarAlgEquiv {α β : Type*} {d : β → ℕ} (σ : α ≃ β) :
    (∀ j : β, Matrix (Fin (d j)) (Fin (d j)) ℂ) ≃⋆ₐ[ℂ]
      (∀ i : α, Matrix (Fin (d (σ i))) (Fin (d (σ i))) ℂ) :=
  { Equiv.piCongrLeft' (fun j : β ↦ Matrix (Fin (d j)) (Fin (d j)) ℂ) σ.symm with
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }

/-- **Schumacher--Werner Proposition `Csform` (abstract direct-sum structure theorem).**
Every abstract finite-dimensional complex unital ⋆-algebra `A` with a proper star (`star x * x = 0 →
x = 0`) is ⋆-isomorphic to a finite direct sum of full complex matrix algebras
`∏ i : Fin K, M_{d i}(ℂ)` with positive non-increasing block sizes `d 0 ≥ d 1 ≥ ⋯ ≥ 1`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098. -/
theorem exists_starAlgEquiv_pi_matrix (A : Type*) [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] [IsProperStar A] [Module.Finite ℂ A] :
    ∃ (K : ℕ) (d : Fin K → ℕ), (∀ i, 0 < d i) ∧ Antitone d ∧
      Nonempty (A ≃⋆ₐ[ℂ] ∀ i : Fin K, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  classical
  have : IsSemisimpleRing A := IsProperStar.isSemisimpleRing_of_finite ℂ A
  obtain ⟨K, d, hd, ⟨φ⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  have hs := star_symm_piSingle_one_eq_self hd φ
  let z : Fin K → CentralProjection A := fun i ↦ centralProjOfAlgEquiv φ i (hs i)
  have hz_orth := centralProjOfAlgEquiv_orth φ hs
  have hz_sum := centralProjOfAlgEquiv_sum φ hs
  let ψ : ∀ i : Fin K, CentralCut (z i) ≃⋆ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ := fun i ↦
    have := hd i; have : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
    Classical.choice (exists_starAlgEquiv_of_algEquiv_matrix
      (centralCutAlgEquivOfPiEquiv φ i (z i) rfl))
  let e : A ≃⋆ₐ[ℂ] ∀ i : Fin K, Matrix (Fin (d i)) (Fin (d i)) ℂ :=
    { toFun := fun a i ↦ ψ i ⟨(z i).val * a, by rw [← mul_assoc, (z i).idemp]⟩
      invFun := fun f ↦ ∑ i : Fin K, ((ψ i).symm (f i)).val
      left_inv := fun a ↦ by
        simp only [StarAlgEquiv.symm_apply_apply]; rw [← Finset.sum_mul, hz_sum, one_mul]
      right_inv := fun f ↦ funext fun j ↦ by
        have hcut_eq : (⟨(z j).val * ∑ i : Fin K, ((ψ i).symm (f i)).val,
            by rw [← mul_assoc, (z j).idemp]⟩ : CentralCut (z j)) = (ψ j).symm (f j) := by
          apply CentralCut.ext; dsimp only; rw [Finset.mul_sum, Finset.sum_eq_single j]
          · exact ((ψ j).symm (f j)).mul_eq
          · intro i _ hij
            rw [← ((ψ i).symm (f i)).mul_eq, ← mul_assoc, hz_orth, ite_eq_right (Ne.symm hij),
              zero_mul]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        dsimp only; rw [hcut_eq, StarAlgEquiv.apply_symm_apply]
      map_mul' := fun a b ↦ funext fun i ↦ by
        rw [Pi.mul_apply, ← map_mul]; congr 1; apply CentralCut.ext
        change (z i).val * (a * b) = ((z i).val * a) * ((z i).val * b)
        calc (z i).val * (a * b) = ((z i).val * (z i).val) * (a * b) := by rw [(z i).idemp]
          _ = (z i).val * (((z i).val * a) * b) := by simp [mul_assoc]
          _ = (z i).val * ((a * (z i).val) * b) := by rw [(z i).comm a]
          _ = ((z i).val * a) * ((z i).val * b) := by simp [mul_assoc]
      map_add' := fun _ _ ↦ funext fun i ↦ by
        rw [Pi.add_apply, ← map_add]; congr 1; exact CentralCut.ext (mul_add _ _ _)
      map_smul' := fun _ _ ↦ funext fun i ↦ by
        rw [Pi.smul_apply, ← map_smul]; congr 1; exact CentralCut.ext (mul_smul_comm _ _ _)
      map_star' := fun a ↦ funext fun i ↦ by
        rw [Pi.star_apply, ← map_star]; congr 1; apply CentralCut.ext
        change (z i).val * star a = star ((z i).val * a)
        rw [star_mul, (z i).star_eq, (z i).comm] }
  let σ : Equiv.Perm (Fin K) := Fin.revPerm.trans (Tuple.sort d)
  exact ⟨K, d ∘ σ, fun i ↦ Nat.pos_of_ne_zero (hd (σ i)).ne,
    fun _ _ hij ↦ Tuple.monotone_sort d (Fin.rev_le_rev.mpr hij),
    ⟨e.trans (piMatrixReindexStarAlgEquiv σ)⟩⟩

private theorem existsUnique_map_piSingle {K₁ K₂ : ℕ} {d₁ : Fin K₁ → ℕ} {d₂ : Fin K₂ → ℕ}
    (hd₁ : ∀ i, NeZero (d₁ i)) (hd₂ : ∀ j, NeZero (d₂ j))
    (e : (∀ i : Fin K₁, Matrix (Fin (d₁ i)) (Fin (d₁ i)) ℂ) ≃ₐ[ℂ]
      (∀ j : Fin K₂, Matrix (Fin (d₂ j)) (Fin (d₂ j)) ℂ)) (i : Fin K₁) :
    ∃! j : Fin K₂, e (Pi.single i 1) = Pi.single j 1 := by
  let p := e (Pi.single i 1)
  have hp_comm : ∀ y, p * y = y * p := fun y ↦ by
    rw [← e.apply_symm_apply y, ← map_mul, piSingle_one_comm i, map_mul, e.apply_symm_apply]
  have hp_idemp : p * p = p := by rw [← map_mul, piSingle_one_mul_self]
  obtain ⟨j, hj⟩ : ∃ j : Fin K₂, p j ≠ 0 := by
    by_contra hall; push Not at hall
    exact piSingle_one_ne_zero hd₁ i (e.injective ((funext hall).trans (map_zero e).symm))
  have hpj : p j = 1 := (pi_matrix_central_idempotent_apply hd₂ hp_comm hp_idemp j).resolve_left hj
  let q' := e.symm (Pi.single j 1)
  have hq'c : ∀ x, q' * x = x * q' := fun x ↦ e.injective <| by
    simp only [q', map_mul, AlgEquiv.apply_symm_apply]; exact piSingle_one_comm j (e x)
  have hq'i : q' * q' = q' := e.injective <| by
    simp only [q', map_mul, AlgEquiv.apply_symm_apply, piSingle_one_mul_self]
  have hq'p : q' * Pi.single i 1 = q' := e.injective <| by
    simp only [q', map_mul, AlgEquiv.apply_symm_apply]; rw [piSingle_one_mul]
    dsimp only [p] at hpj; rw [hpj]
  have hq'i_eq : q' i = 1 := (pi_matrix_central_idempotent_apply hd₁ hq'c hq'i i).resolve_left
    fun h0 ↦ piSingle_one_ne_zero hd₂ j <| by
      have hq'0 : q' = 0 := by rw [← hq'p, mul_piSingle_one, h0, Pi.single_zero]
      rw [← e.apply_symm_apply (Pi.single j 1), show e.symm (Pi.single j 1) = 0 from hq'0, map_zero]
  have hpeq : p = Pi.single j 1 := by
    have hq'1 : q' = Pi.single i 1 := by rw [← hq'p, mul_piSingle_one, hq'i_eq]
    rw [← e.apply_symm_apply (Pi.single j 1)]; exact congrArg e hq'1.symm
  refine ⟨j, hpeq, fun j' hj' ↦ by_contra fun hne ↦ ?_⟩
  have hcontra := congrFun (hpeq.symm.trans hj') j
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at hcontra
  have := hd₂ j; have : Nonempty (Fin (d₂ j)) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  exact one_ne_zero hcontra

/-- **Uniqueness of the sorted block sizes in `Csform`.** If two finite direct sums of full
complex matrix algebras with positive non-increasing block sizes are isomorphic as `ℂ`-algebras
(in particular, as ⋆-algebras), then they have the same number of blocks and identical block sizes.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098. -/
theorem pi_matrix_sizes_unique {K₁ K₂ : ℕ} {d₁ : Fin K₁ → ℕ} {d₂ : Fin K₂ → ℕ}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) (ha₁ : Antitone d₁) (ha₂ : Antitone d₂)
    (e : (∀ i : Fin K₁, Matrix (Fin (d₁ i)) (Fin (d₁ i)) ℂ) ≃ₐ[ℂ]
      (∀ j : Fin K₂, Matrix (Fin (d₂ j)) (Fin (d₂ j)) ℂ)) :
    ∃ hK : K₁ = K₂, ∀ i : Fin K₁, d₁ i = d₂ (i.cast hK) := by
  have hd₁' : ∀ i, NeZero (d₁ i) := fun i ↦ ⟨(hd₁ i).ne'⟩
  have hd₂' : ∀ j, NeZero (d₂ j) := fun j ↦ ⟨(hd₂ j).ne'⟩
  choose π hπ hπ_uniq using fun i ↦ existsUnique_map_piSingle hd₁' hd₂' e i
  choose π' hπ' hπ'_uniq using fun j ↦ existsUnique_map_piSingle hd₂' hd₁' e.symm j
  let eIdx : Fin K₁ ≃ Fin K₂ :=
    { toFun := π, invFun := π'
      left_inv := fun i ↦ (hπ'_uniq (π i) i (by rw [← hπ i, AlgEquiv.symm_apply_apply])).symm
      right_inv := fun j ↦ (hπ_uniq (π' j) j (by rw [← hπ' j, AlgEquiv.apply_symm_apply])).symm }
  have hK : K₁ = K₂ := by simpa using Fintype.card_congr eIdx
  have hdim : ∀ i : Fin K₁, d₁ i = d₂ (π i) := fun i ↦ by
    let f : Matrix (Fin (d₁ i)) (Fin (d₁ i)) ℂ ≃ₗ[ℂ]
        Matrix (Fin (d₂ (π i))) (Fin (d₂ (π i))) ℂ :=
      { toFun := fun M ↦ e (Pi.single i M) (π i)
        invFun := fun N ↦ e.symm (Pi.single (π i) N) i
        map_add' := fun _ _ ↦ by rw [Pi.single_add, map_add, Pi.add_apply]
        map_smul' := fun _ _ ↦ by rw [Pi.single_smul, map_smul, Pi.smul_apply, RingHom.id_apply]
        left_inv := fun M ↦ by
          dsimp only
          have hsupp : e (Pi.single i M) = Pi.single (π i) (e (Pi.single i M) (π i)) := by
            rw [← piSingle_one_mul (π i), ← hπ i, ← map_mul, piSingle_one_mul, Pi.single_eq_same]
          rw [← hsupp, AlgEquiv.symm_apply_apply, Pi.single_eq_same]
        right_inv := fun N ↦ by
          dsimp only
          have hsupp : e.symm (Pi.single (π i) N) = Pi.single i (e.symm (Pi.single (π i) N) i) := by
            rw [← piSingle_one_mul i]
            exact e.injective (by
              rw [map_mul, AlgEquiv.apply_symm_apply, hπ i, piSingle_one_mul, Pi.single_eq_same])
          rw [← hsupp, AlgEquiv.apply_symm_apply, Pi.single_eq_same] }
    have hfr := f.finrank_eq
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hfr
    nlinarith
  refine ⟨hK, fun i ↦ ?_⟩
  let d₂' : Fin K₁ → ℕ := fun k ↦ d₂ (k.cast hK)
  let σ : Equiv.Perm (Fin K₁) := eIdx.trans (finCongr hK).symm
  have hd₁_eq : d₁ = d₂' ∘ σ := funext fun k ↦ by
    simp only [Function.comp_apply, d₂', σ, Equiv.trans_apply, finCongr_symm, finCongr_apply,
      Fin.cast_cast, Fin.cast_eq_self]; exact hdim k
  have heq := Tuple.unique_antitone (hd₁_eq ▸ ha₁ : Antitone (d₂' ∘ σ))
    (fun _ _ hab ↦ ha₂ hab : Antitone (d₂' ∘ Equiv.refl (Fin K₁)))
  simpa [d₂', hd₁_eq] using congrFun heq i

/-- **Central-cut decomposition of an abstract finite-dimensional proper ⋆-algebra.**
Every abstract finite-dimensional complex unital ⋆-algebra `A` with a proper star decomposes as an
internal direct sum `A = ⨁ i, z i · A` cut out by minimal pairwise orthogonal central projections
`z 0, …, z (K - 1)` summing to `1`, with non-increasing positive sizes `d 0 ≥ ⋯ ≥ 1` such that
each central cut `CentralCut (z i)` has scalar centre and is ⋆-isomorphic to `M_{d i}(ℂ)`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098. -/
theorem exists_centralCut_decomp (A : Type*) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [IsProperStar A] [Module.Finite ℂ A] :
    ∃ (K : ℕ) (d : Fin K → ℕ) (z : Fin K → CentralProjection A),
      (∀ i, 0 < d i) ∧ Antitone d ∧ (∀ i, (z i).val ≠ 0) ∧
      (∀ i j, (z i).val * (z j).val = if i = j then (z i).val else 0) ∧
      (∑ i, (z i).val = 1) ∧
      (∀ i (q : CentralProjection A), q.val * (z i).val = q.val → q.val = 0 ∨ q.val = (z i).val) ∧
      DirectSum.IsInternal (fun i ↦ (z i).submodule) ∧
      (∀ i, Algebra.IsCentral ℂ (CentralCut (z i))) ∧
      (∀ i, Nonempty (CentralCut (z i) ≃⋆ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ)) := by
  classical
  obtain ⟨K, d, hd, hant, ⟨e⟩⟩ := exists_starAlgEquiv_pi_matrix A
  have hd' : ∀ i, NeZero (d i) := fun i ↦ ⟨(hd i).ne'⟩
  have hs := star_symm_piSingle_one_eq_self hd' e.toAlgEquiv
  let z : Fin K → CentralProjection A := fun i ↦ centralProjOfAlgEquiv e.toAlgEquiv i (hs i)
  have hz_ne : ∀ i, (z i).val ≠ 0 := fun i h0 ↦
    piSingle_one_ne_zero hd' i (by simpa [z, centralProjOfAlgEquiv] using congrArg e.toAlgEquiv h0)
  have hz_orth := centralProjOfAlgEquiv_orth e.toAlgEquiv hs
  have hz_sum := centralProjOfAlgEquiv_sum e.toAlgEquiv hs
  have hz_min : ∀ i (q : CentralProjection A),
      q.val * (z i).val = q.val → q.val = 0 ∨ q.val = (z i).val := fun i q hq ↦ by
    have hqc : ∀ y, e q.val * y = y * e q.val := fun y ↦ by
      rw [← e.apply_symm_apply y, ← map_mul, q.comm, map_mul, e.apply_symm_apply]
    have hqe : e q.val = Pi.single i (e q.val i) := by
      rw [← mul_piSingle_one (e q.val) i, ← e.apply_symm_apply (Pi.single i 1), ← map_mul]
      exact congrArg e hq.symm
    rcases pi_matrix_central_idempotent_apply hd' hqc (by rw [← map_mul, q.idemp]) i with h0 | h1
    · left; exact EquivLike.injective e (by rw [hqe, h0, Pi.single_zero, map_zero])
    · right; exact EquivLike.injective e (by rw [hqe, h1]; exact (e.apply_symm_apply _).symm)
  have hinternal : DirectSum.IsInternal (fun i ↦ (z i).submodule) := by
    let eDS : (⨁ i : Fin K, (z i).submodule) ≃ₗ[ℂ] A :=
      (DirectSum.linearEquivFunOnFintype ℂ (Fin K) (fun i ↦ (z i).submodule)).trans
        { toFun := fun f ↦ ∑ i : Fin K, (f i : A)
          invFun := fun a i ↦ ⟨(z i).val * a, by rw [CentralProjection.mem_submodule_iff,
            ← mul_assoc, (z i).idemp]⟩
          map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [Finset.smul_sum]
          left_inv := fun f ↦ funext fun j ↦ Subtype.ext <| by
            change (z j).val * ∑ i : Fin K, (f i : A) = (f j : A)
            rw [Finset.mul_sum, Finset.sum_eq_single j]
            · exact (f j).property
            · intro i _ hij
              rw [← (f i).property, ← mul_assoc, hz_orth, ite_eq_right (Ne.symm hij), zero_mul]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          right_inv := fun a ↦ by
            change ∑ i : Fin K, (z i).val * a = a; rw [← Finset.sum_mul, hz_sum, one_mul] }
    have hcoe : DirectSum.coeLinearMap (fun i : Fin K ↦ (z i).submodule) = eDS.toLinearMap :=
      DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun v ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
        change (v : A) = ∑ j : Fin K, ((DirectSum.of (fun k : Fin K ↦ (z k).submodule) i v j :
          (z j).submodule) : A)
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; rw [DirectSum.of_apply, dite_eq_right hji.symm]; rfl
        · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [DirectSum.IsInternal, show (DirectSum.coeAddMonoidHom (fun i ↦ (z i).submodule) : _ → _) =
      eDS from congrArg DFunLike.coe hcoe]
    exact eDS.bijective
  let hcut_equiv : ∀ i : Fin K, CentralCut (z i) ≃⋆ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ :=
    fun i ↦ StarAlgEquiv.ofAlgEquiv (centralCutAlgEquivOfPiEquiv e.toAlgEquiv i (z i) rfl)
      fun x ↦ by change e (star x.val) i = star (e x.val i); rw [map_star, Pi.star_apply]
  have hcentral : ∀ i : Fin K, Algebra.IsCentral ℂ (CentralCut (z i)) := fun i ↦ ⟨fun x hx ↦ by
    obtain ⟨c, hc⟩ := Matrix.isScalar_of_commute_span_eq_top (hcut_equiv i x) Submodule.span_univ
      fun Y _ ↦ by
        have := congrArg (hcut_equiv i)
          ((Subalgebra.mem_center_iff.mp hx ((hcut_equiv i).symm Y)).symm)
        simpa using this
    refine Algebra.mem_bot.mpr ⟨c, EquivLike.injective (hcut_equiv i) ?_⟩
    rw [AlgHomClass.commutes, hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      Algebra.algebraMap_eq_smul_one]⟩
  exact ⟨K, d, z, hd, hant, hz_ne, hz_orth, hz_sum, hz_min, hinternal, hcentral,
    fun i ↦ ⟨hcut_equiv i⟩⟩

/-- **Abstract single-block structure theorem.** Every nontrivial finite-dimensional complex unital
⋆-algebra with a proper star and scalar centre is ⋆-isomorphic to a single full complex matrix
algebra `M_r(ℂ)` with `r > 0`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098;
Gross--Nesme--Vogts--Werner, arXiv:0910.3675, lines 1278--1282. -/
theorem exists_starAlgEquiv_matrix_of_isCentral (A : Type*) [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] [IsProperStar A] [Module.Finite ℂ A] [Nontrivial A] [Algebra.IsCentral ℂ A] :
    ∃ r : ℕ, 0 < r ∧ Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ) := by
  obtain ⟨K, d, z, hd, _, hz_ne, hz_orth, hz_sum, _, _, _, hcut⟩ := exists_centralCut_decomp A
  have hz_one : ∀ i, (z i).val = 1 := fun i ↦ by
    obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff (K := ℂ)).mp
      (Subalgebra.mem_center_iff.mpr fun x ↦ ((z i).comm x).symm)
    have ha2 : a * a = a := FaithfulSMul.algebraMap_injective ℂ A
      (by rw [map_mul, ← ha, (z i).idemp])
    rcases mul_eq_zero.mp (show a * (a - 1) = 0 by linear_combination ha2) with rfl | h1
    · exact absurd (by simpa using ha) (hz_ne i)
    · rw [ha, sub_eq_zero.mp h1, map_one]
  have hsub : Subsingleton (Fin K) := ⟨fun i j ↦ by_contra fun hij ↦ by
    have h10 := hz_orth i j
    rw [hz_one i, hz_one j, mul_one, ite_eq_right hij] at h10
    exact one_ne_zero h10⟩
  have hK : K = 1 := by
    have hle : K ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub
    have hne : K ≠ 0 := by rintro rfl; simp at hz_sum
    omega
  subst hK
  let eCut : A ≃⋆ₐ[ℂ] CentralCut (z 0) :=
    { toFun := fun a ↦ ⟨a, by rw [hz_one 0, one_mul]⟩, invFun := CentralCut.val
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  exact ⟨d 0, hd 0, ⟨eCut.trans (Classical.choice (hcut 0))⟩⟩

/-- **Algebraic finite-dimensional Gelfand--Naimark theorem.** Every abstract finite-dimensional
complex unital ⋆-algebra `A` with a proper star admits an injective unital ⋆-algebra homomorphism
`π : A →⋆ₐ[ℂ] M_D(ℂ)`, realizing `A` as a concrete unital ⋆-subalgebra of `M_D(ℂ)`.
Source: Schumacher--Werner, arXiv:quant-ph/0405174, Proposition `Csform`, lines 2082--2098. -/
theorem exists_injective_starAlgHom_matrix (A : Type*) [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] [IsProperStar A] [Module.Finite ℂ A] :
    ∃ (D : ℕ) (π : A →⋆ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ),
      Function.Injective π ∧ Nonempty (A ≃⋆ₐ[ℂ] π.range) := by
  classical
  obtain ⟨K, d, _, _, ⟨e⟩⟩ := exists_starAlgEquiv_pi_matrix A
  let blkHom : (∀ i : Fin K, Matrix (Fin (d i)) (Fin (d i)) ℂ) →⋆ₐ[ℂ]
      Matrix ((i : Fin K) × Fin (d i)) ((i : Fin K) × Fin (d i)) ℂ :=
    { toFun := Matrix.blockDiagonal'
      map_one' := Matrix.blockDiagonal'_one
      map_mul' := Matrix.blockDiagonal'_mul
      map_zero' := Matrix.blockDiagonal'_zero
      map_add' := Matrix.blockDiagonal'_add
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one]
        change Matrix.blockDiagonal' (c • (1 : ∀ i : Fin K, Matrix (Fin (d i)) (Fin (d i)) ℂ)) = _
        rw [Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]
      map_star' := fun B ↦ by
        ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩; by_cases hi : i₁ = i₂
        · subst hi; simp [Matrix.blockDiagonal'_apply_eq]
        · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hi,
            Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hi)] }
  have hblk_inj : Function.Injective blkHom := fun _ _ hB ↦ funext fun i ↦ Matrix.ext fun r s ↦ by
    simpa [blkHom, Matrix.blockDiagonal'_apply_eq] using congrArg (fun M ↦ M ⟨i, r⟩ ⟨i, s⟩) hB
  let D : ℕ := Fintype.card ((i : Fin K) × Fin (d i))
  let idxEquiv : ((i : Fin K) × Fin (d i)) ≃ Fin D := Fintype.equivFin _
  let π : A →⋆ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    (Matrix.reindexStarAlgEquiv ℂ ℂ idxEquiv).toStarAlgHom.comp (blkHom.comp e.toStarAlgHom)
  have hπ_inj : Function.Injective π :=
    (Matrix.reindexStarAlgEquiv ℂ ℂ idxEquiv).injective.comp (hblk_inj.comp e.injective)
  have hbij : Function.Bijective π.rangeRestrict :=
    ⟨fun _ _ h ↦ hπ_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  exact ⟨D, π, hπ_inj, ⟨StarAlgEquiv.ofBijective π.rangeRestrict hbij⟩⟩

end DirectSumStructure

end StarAlgebra
