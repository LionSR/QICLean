/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.OperatorConvexJensen
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Channel.Convexity.DividedDifferenceDerivative
import QICLean.Channel.Convexity.OperatorMonotoneJensen
import Aesop.Main
import QICLean.Analysis.FunctionalCalculus.MatrixPowers
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Closure properties, operator concavity, and duality for operator-monotone functions

This file develops the algebraic and duality properties of operator-monotone functions on
`[0, ∞)` needed for Hansen's Krein--Milman proof of Loewner's theorem:

1. Closure of `IsOperatorMonotoneOn` under pointwise limits, restriction, congruence, affine
   combinations, and translations.
2. Operator concavity of every operator-monotone function on `[0, ∞)`
   (`Matrix.IsOperatorMonotoneOn.isOperatorConvexOn_neg`) and on shifted open rays `Ioi (-ε)`.
3. Antitonicity and limit at infinity of the slope `s ↦ h s / s` for operator-monotone `h` on
   `[0, ∞)` vanishing at `0`.
4. Duality `Matrix.dualOpMon h t = t * h (t⁻¹)` (extended continuously at `0`), proved operator
   monotone on `[0, ∞)` via the contraction `K = A^{1/2} B^{-1/2}` and subunital Jensen.

## Main results

* `Matrix.isOperatorMonotoneOn_of_tendsto`: pointwise limits preserve operator monotonicity.
* `Matrix.IsOperatorMonotoneOn.isOperatorConvexOn_neg`: operator monotonicity on `[0, ∞)` implies
  operator concavity.
* `Matrix.dualOpMon`, `Matrix.IsOperatorMonotoneOn.dual`: the dual transform `t ↦ t * h(t⁻¹)`
  preserves operator monotonicity on `[0, ∞)`.

## References

* F. Hansen, *The fast track to Löwner's theorem*, Linear Algebra Appl. 438 (2013), 4557–4571.
* M. M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 5.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric NormedSpace Real Set Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Spectral `cfc` algebraic identities and closure properties -/

section ClosureProps

private theorem cfc_add_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (_hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc (fun x ↦ f x + g x) A = cfc f A + cfc g A :=
  cfc_add (a := A) f g (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)

private theorem cfc_const_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (_hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    cfc (fun x ↦ c * f x) A = c • cfc f A :=
  cfc_const_mul c f A (A.finite_real_spectrum.continuousOn _)

private theorem cfc_const_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    cfc (fun _ ↦ c) A = algebraMap ℝ (Matrix n n ℂ) c :=
  cfc_const c A hA.isSelfAdjoint

private theorem cfc_id_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : cfc (id : ℝ → ℝ) A = A :=
  cfc_id ℝ A hA.isSelfAdjoint

/-- Pointwise convergence on `I` implies convergence of `cfc` on every Hermitian matrix with
spectrum in `I`. -/
theorem tendsto_cfc_of_tendsto_on {n : Type*} [Fintype n] [DecidableEq n] {α : Type*}
    {l : Filter α} {I : Set ℝ} {f : α → ℝ → ℝ} {g : ℝ → ℝ}
    (hlim : ∀ x ∈ I, Tendsto (fun a ↦ f a x) l (𝓝 (g x)))
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (hspec : spectrum ℝ A ⊆ I) :
    Tendsto (fun a ↦ cfc (f a) A) l (𝓝 (cfc g A)) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hrew : ∀ φ : ℝ → ℝ, cfc φ A = U * diagonal (fun i ↦ (φ (hA.eigenvalues i) : ℂ)) * star U :=
    fun φ ↦ by rw [hA.cfc_eq, hA.cfc_form]
  simp_rw [hrew]
  let Φ : (n → ℂ) →L[ℂ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun d ↦ U * diagonal d * star U
        map_add' := fun d₁ d₂ ↦ by
          have hd : diagonal (d₁ + d₂) = diagonal d₁ + diagonal d₂ := by
            ext i j; by_cases h : i = j <;> simp [h]
          rw [hd, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r d ↦ by simp [diagonal_smul] }
  have hvec : Tendsto (fun a ↦ fun i : n ↦ (f a (hA.eigenvalues i) : ℂ)) l
      (𝓝 (fun i : n ↦ (g (hA.eigenvalues i) : ℂ))) :=
    tendsto_pi_nhds.mpr fun i ↦
      (Complex.continuous_ofReal.tendsto _).comp
        (hlim _ (hspec (hA.eigenvalues_mem_spectrum_real i)))
  exact (Φ.continuous.tendsto _).comp hvec

/-- The set of operator-monotone functions on `I` is closed under pointwise limits along any
nontrivial filter. -/
theorem isOperatorMonotoneOn_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {I : Set ℝ}
    {f : α → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ a in l, IsOperatorMonotoneOn I (f a))
    (hlim : ∀ x ∈ I, Tendsto (fun a ↦ f a x) l (𝓝 (g x))) :
    IsOperatorMonotoneOn I g := by
  intro m A B hA hB hspecA hspecB hAB
  rw [Matrix.le_iff]
  have hdiff_lim : Tendsto (fun a ↦ cfc (f a) B - cfc (f a) A) l (𝓝 (cfc g B - cfc g A)) :=
    (tendsto_cfc_of_tendsto_on hlim hB hspecB).sub (tendsto_cfc_of_tendsto_on hlim hA hspecA)
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto hdiff_lim
    (hf.mono fun a ha ↦ Matrix.le_iff.mp (ha m A B hA hB hspecA hspecB hAB))

/-- Restriction of `IsOperatorMonotoneOn` to a subset. -/
theorem IsOperatorMonotoneOn.subset {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn J f) (hIJ : I ⊆ J) : IsOperatorMonotoneOn I f :=
  fun m A B hA hB hspecA hspecB hAB ↦
    hf m A B hA hB (hspecA.trans hIJ) (hspecB.trans hIJ) hAB

/-- Restriction of `IsOperatorConvexOn` to a subset. -/
theorem IsOperatorConvexOn.subset {I J : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn J f) (hIJ : I ⊆ J) : IsOperatorConvexOn I f :=
  fun m A B hA hB hspecA hspecB t ht ↦
    hf m A B hA hB (hspecA.trans hIJ) (hspecB.trans hIJ) t ht

private theorem cfc_diagonal_real {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun i ↦ (d i : ℂ))) = diagonal (fun i ↦ (f (d i) : ℂ)) :=
  Matrix.cfc_diagonal d f ((Set.finite_range d).continuousOn _)

private theorem le_add_right_matrix {n : Type*}
    {A B C : Matrix n n ℂ} (hAB : A ≤ B) : A + C ≤ B + C := by
  rw [Matrix.le_iff] at hAB ⊢
  simpa [add_sub_add_right_eq_sub] using hAB

/-- Every operator-monotone function on `I` is scalar monotone on `I`. -/
theorem IsOperatorMonotoneOn.monotoneOn {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn I f) : MonotoneOn f I := by
  intro x hx y hy hxy
  let A : Matrix (Fin 1) (Fin 1) ℂ := diagonal (fun _ ↦ (x : ℂ))
  let B : Matrix (Fin 1) (Fin 1) ℂ := diagonal (fun _ ↦ (y : ℂ))
  have hA : A.IsHermitian := isHermitian_diagonal_ofReal _
  have hB : B.IsHermitian := isHermitian_diagonal_ofReal _
  have hspA : spectrum ℝ A ⊆ I := by
    rw [spectrum_real_diagonal_ofReal]; rintro _ ⟨_, rfl⟩; exact hx
  have hspB : spectrum ℝ B ⊆ I := by
    rw [spectrum_real_diagonal_ofReal]; rintro _ ⟨_, rfl⟩; exact hy
  have hAB : A ≤ B := by
    rw [Matrix.le_iff]
    have : B - A = diagonal (fun _ ↦ ((y - x : ℝ) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [A, B]
    rw [this]
    exact PosSemidef.diagonal fun _ ↦
      Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr hxy], by simp⟩
  have hle := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (Matrix.le_iff.mp (hf 1 A B hA hB hspA hspB hAB))).2 (fun _ ↦ 1)
  have hre := (Complex.nonneg_iff.mp hle).1
  rw [cfc_diagonal_real (fun _ : Fin 1 ↦ x) f, cfc_diagonal_real (fun _ : Fin 1 ↦ y) f] at hre
  simp [dotProduct, Matrix.mulVec] at hre
  linarith

/-- Congruence of `IsOperatorMonotoneOn` for functions agreeing on `I`. -/
theorem IsOperatorMonotoneOn.congr {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn I f) (hfg : Set.EqOn f g I) :
    IsOperatorMonotoneOn I g := by
  intro m A B hA hB hspecA hspecB hAB
  have hAeq : cfc g A = cfc f A := cfc_congr fun x hx ↦ (hfg (hspecA hx)).symm
  have hBeq : cfc g B = cfc f B := cfc_congr fun x hx ↦ (hfg (hspecB hx)).symm
  rw [hAeq, hBeq]
  exact hf m A B hA hB hspecA hspecB hAB

/-- Functional calculus of a shifted function equals functional calculus of the shifted matrix. -/
theorem cfc_comp_add_const {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) (c : ℝ) :
    cfc (fun x ↦ f (x + c)) A = cfc f (A + (c : ℂ) • 1) := by
  simpa only [Complex.ofReal_neg, neg_smul, sub_neg_eq_add] using
    (hA.cfc_sub_smul_one f (-c)).symm

/-- Adding a real scalar shifts the spectrum of a matrix by that scalar. -/
theorem spectrum_add_smul_one_subset {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {I J : Set ℝ} {c : ℝ}
    (hspec : spectrum ℝ A ⊆ I) (hshift : ∀ x ∈ I, x + c ∈ J) :
    spectrum ℝ (A + (c : ℂ) • 1) ⊆ J := by
  intro x hx
  have hsub : x - c ∈ spectrum ℝ A := by
    have h1 : algebraMap ℝ (Matrix n n ℂ) x - (A + (c : ℂ) • 1) =
        algebraMap ℝ (Matrix n n ℂ) (x - c) - A := by
      have hsc : (c : ℂ) • (1 : Matrix n n ℂ) = algebraMap ℝ (Matrix n n ℂ) c := by
        rw [Algebra.algebraMap_eq_smul_one]; ext i j; simp [Complex.real_smul]
      rw [hsc, map_sub]; abel
    rw [spectrum.mem_iff] at hx ⊢
    rwa [← h1]
  have := hshift (x - c) (hspec hsub)
  simpa using this

/-- Translation preserves operator monotonicity: if `f` is operator monotone on `J` and
`x ∈ I → x + c ∈ J`, then `x ↦ f (x + c)` is operator monotone on `I`. -/
theorem IsOperatorMonotoneOn.comp_add_const {I J : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : IsOperatorMonotoneOn J f) (hshift : ∀ x ∈ I, x + c ∈ J) :
    IsOperatorMonotoneOn I (fun x ↦ f (x + c)) := by
  intro m A B hA hB hspecA hspecB hAB
  rw [cfc_comp_add_const hA, cfc_comp_add_const hB]
  have hAc : (A + (c : ℂ) • 1).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, hA.eq]
  have hBc : (B + (c : ℂ) • 1).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, hB.eq]
  exact hf m _ _ hAc hBc (spectrum_add_smul_one_subset hspecA hshift)
    (spectrum_add_smul_one_subset hspecB hshift) (le_add_right_matrix hAB)

/-- Adding a constant preserves operator monotonicity. -/
theorem IsOperatorMonotoneOn.add_const {I : Set ℝ} {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn I f)
    (c : ℝ) : IsOperatorMonotoneOn I (fun x ↦ f x + c) := by
  intro m A B hA hB hspecA hspecB hAB
  rw [cfc_add_eq hA, cfc_add_eq hB, cfc_const_eq hA, cfc_const_eq hB]
  exact le_add_right_matrix (hf m A B hA hB hspecA hspecB hAB)

/-- Nonnegative scalar multiplication preserves operator monotonicity. -/
theorem IsOperatorMonotoneOn.const_mul {I : Set ℝ} {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn I f)
    {c : ℝ} (hc : 0 ≤ c) : IsOperatorMonotoneOn I (fun x ↦ c * f x) := by
  intro m A B hA hB hspecA hspecB hAB
  rw [cfc_const_mul_eq hA, cfc_const_mul_eq hB]
  exact smul_le_smul_of_nonneg_left (hf m A B hA hB hspecA hspecB hAB) hc

/-- Sum of two operator-monotone functions is operator monotone. -/
theorem IsOperatorMonotoneOn.add {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn I f) (hg : IsOperatorMonotoneOn I g) :
    IsOperatorMonotoneOn I (fun x ↦ f x + g x) := by
  intro m A B hA hB hspecA hspecB hAB
  rw [cfc_add_eq hA, cfc_add_eq hB]
  exact add_le_add (hf m A B hA hB hspecA hspecB hAB) (hg m A B hA hB hspecA hspecB hAB)

/-- The identity function `x ↦ x` is operator monotone on any set `I`. -/
theorem isOperatorMonotoneOn_id (I : Set ℝ) : IsOperatorMonotoneOn I id := by
  intro m A B hA hB _ _ hAB
  rw [cfc_id_eq hA, cfc_id_eq hB]
  exact hAB

/-- Nonnegative scalar multiplication preserves operator convexity. -/
theorem IsOperatorConvexOn.const_mul {I : Set ℝ} {f : ℝ → ℝ} (hf : IsOperatorConvexOn I f)
    {c : ℝ} (hc : 0 ≤ c) : IsOperatorConvexOn I (fun x ↦ c * f x) := by
  intro m A B hA hB hspecA hspecB t ht
  have hAB : (t • A + (1 - t) • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all t)).add (hB.smul (IsSelfAdjoint.all (1 - t)))
  rw [cfc_const_mul_eq hAB, cfc_const_mul_eq hA, cfc_const_mul_eq hB, smul_comm t c,
    smul_comm (1 - t) c, ← smul_add]
  exact smul_le_smul_of_nonneg_left (hf m A B hA hB hspecA hspecB t ht) hc

/-- Sum of two operator-convex functions is operator convex. -/
theorem IsOperatorConvexOn.add {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) (hg : IsOperatorConvexOn I g) :
    IsOperatorConvexOn I (fun x ↦ f x + g x) := by
  intro m A B hA hB hspecA hspecB t ht
  have hAB : (t • A + (1 - t) • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all t)).add (hB.smul (IsSelfAdjoint.all (1 - t)))
  rw [cfc_add_eq hAB, cfc_add_eq hA, cfc_add_eq hB, smul_add, smul_add, add_add_add_comm]
  exact add_le_add (hf m A B hA hB hspecA hspecB t ht) (hg m A B hA hB hspecA hspecB t ht)

/-- Affine functions are operator convex on any set. -/
theorem isOperatorConvexOn_affine (I : Set ℝ) (a b : ℝ) :
    IsOperatorConvexOn I (fun x ↦ a + b * x) := by
  intro m A B hA hB _ _ t _
  have hAB : (t • A + (1 - t) • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all t)).add (hB.smul (IsSelfAdjoint.all (1 - t)))
  have hcfc : ∀ M : Matrix (Fin m) (Fin m) ℂ, M.IsHermitian →
      cfc (fun x ↦ a + b * x) M = algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) a + b • M :=
    fun M hM ↦ by
      rw [cfc_const_add a (fun x ↦ b * x) M (M.finite_real_spectrum.continuousOn _)
        hM.isSelfAdjoint, cfc_const_mul_id b M hM.isSelfAdjoint]
  rw [hcfc _ hAB, hcfc _ hA, hcfc _ hB, Algebra.algebraMap_eq_smul_one]
  exact le_of_eq (by module)

/-- Adding a constant preserves operator convexity. -/
theorem IsOperatorConvexOn.add_const {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn I f) (c : ℝ) : IsOperatorConvexOn I (fun x ↦ f x + c) := by
  simpa only [zero_mul, add_zero] using hf.add (isOperatorConvexOn_affine I c 0)

/-- The square is operator convex on any set. -/
theorem isOperatorConvexOn_sq (I : Set ℝ) : IsOperatorConvexOn I (fun x : ℝ ↦ x ^ 2) := by
  intro m A B hA hB _ _ t ht
  have hAB : (t • A + (1 - t) • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all t)).add (hB.smul (IsSelfAdjoint.all (1 - t)))
  rw [cfc_pow_id _ 2 hAB.isSelfAdjoint, cfc_pow_id _ 2 hA.isSelfAdjoint,
    cfc_pow_id _ 2 hB.isSelfAdjoint, Matrix.le_iff]
  -- `t A² + (1 - t) B² - (t A + (1 - t) B)² = t (1 - t) (A - B)ᴴ (A - B)`.
  have hdiff : t • A ^ 2 + (1 - t) • B ^ 2 - (t • A + (1 - t) • B) ^ 2 =
      (t * (1 - t)) • ((A - B)ᴴ * (A - B)) := by
    rw [conjTranspose_sub, hA.eq, hB.eq]
    simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul]
    module
  rw [hdiff]
  exact (Matrix.posSemidef_conjTranspose_mul_self (A - B)).smul
    (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))

/-- Translation preserves operator convexity: if `f` is operator convex on `J` and
`x ∈ I → x + c ∈ J`, then `x ↦ f (x + c)` is operator convex on `I`. -/
theorem IsOperatorConvexOn.comp_add_const {I J : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : IsOperatorConvexOn J f) (hshift : ∀ x ∈ I, x + c ∈ J) :
    IsOperatorConvexOn I (fun x ↦ f (x + c)) := by
  intro m A B hA hB hspecA hspecB t ht
  have hAc : (A + (c : ℂ) • 1).IsHermitian := hA.add (isHermitian_one.smul (Complex.conj_ofReal c))
  have hBc : (B + (c : ℂ) • 1).IsHermitian := hB.add (isHermitian_one.smul (Complex.conj_ofReal c))
  have hAB_herm : (t • A + (1 - t) • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all t)).add (hB.smul (IsSelfAdjoint.all (1 - t)))
  have hcomb : t • (A + (c : ℂ) • 1) + (1 - t) • (B + (c : ℂ) • 1) =
      (t • A + (1 - t) • B) + (c : ℂ) • 1 := by
    ext i j; simp [Complex.real_smul]; ring
  rw [cfc_comp_add_const hAB_herm, cfc_comp_add_const hA, cfc_comp_add_const hB, ← hcomb]
  exact hf m _ _ hAc hBc (spectrum_add_smul_one_subset hspecA hshift)
    (spectrum_add_smul_one_subset hspecB hshift) t ht

end ClosureProps

/-! ### Operator concavity of operator-monotone functions -/

section OperatorConcavity

/-- Every operator-monotone function on `[0, ∞)` is operator concave on `[0, ∞)`, i.e.,
`x ↦ -h x` is operator convex on `[0, ∞)`. -/
theorem IsOperatorMonotoneOn.isOperatorConvexOn_neg {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h) :
    IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x ↦ -h x) := by
  let h0 : ℝ → ℝ := fun x ↦ h x + (-h 0)
  have hh0 : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h0 := hh.add_const (-h 0)
  have hh0_zero : 0 ≤ h0 0 := by simp [h0]
  intro m A B hA hB hspecA hspecB t ht
  have hA_psd : A.PosSemidef := hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    hspecA (hA.eigenvalues_mem_spectrum_real i)
  have hB_psd : B.PosSemidef := hB.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    hspecB (hB.eigenvalues_mem_spectrum_real i)
  let T : Fin 2 → Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    ![(t : ℂ) • LinearMap.id, ((1 - t : ℝ) : ℂ) • LinearMap.id]
  have hT_pos : ∀ i : Fin 2, IsPositiveMap (T i) := by
    intro i X hX
    fin_cases i
    · change ((t : ℂ) • X).PosSemidef
      have : (t : ℂ) • X = t • X := by ext a b; simp [Complex.real_smul]
      rw [this]; exact hX.smul ht.1
    · change (((1 - t : ℝ) : ℂ) • X).PosSemidef
      have : ((1 - t : ℝ) : ℂ) • X = (1 - t) • X := by ext a b; simp [Complex.real_smul]
      rw [this]; exact hX.smul (sub_nonneg.mpr ht.2)
  have hT_sub : ∑ i : Fin 2, T i 1 ≤ 1 := by
    rw [Fin.sum_univ_two]
    have h1 : T 0 1 + T 1 1 = 1 := by
      ext a b
      simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.smul_apply,
        LinearMap.id_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [h1]
  let X : Fin 2 → Matrix (Fin m) (Fin m) ℂ := ![A, B]
  have hX_psd : ∀ i, (X i).PosSemidef := fun i ↦ by fin_cases i <;> assumption
  have hj := hh0.jensen_sum_subunital hh0_zero hT_pos hT_sub hX_psd
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hj
  have hsmul_eq : ∀ (r : ℝ) (M : Matrix (Fin m) (Fin m) ℂ), (r : ℂ) • M = r • M := fun r M ↦ by
    ext a b; simp [Complex.real_smul]
  simp only [T, X, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.smul_apply,
    LinearMap.id_apply, hsmul_eq] at hj
  have hAB_herm : (t • A + (1 - t) • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all t)).add (hB.smul (IsSelfAdjoint.all (1 - t)))
  have hrew : ∀ (M : Matrix (Fin m) (Fin m) ℂ), M.IsHermitian →
      cfc h0 M = cfc h M + algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) (-h 0) := fun M hM ↦ by
    change cfc (fun x ↦ h x + (-h 0)) M = _
    rw [cfc_add_eq hM, cfc_const_eq hM]
  rw [hrew A hA, hrew B hB, hrew _ hAB_herm] at hj
  have hcancel : t • cfc h A + (1 - t) • cfc h B ≤ cfc h (t • A + (1 - t) • B) := by
    have h1 : t • algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) (-h 0) +
        (1 - t) • algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) (-h 0) =
        algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) (-h 0) := by
      rw [← add_smul, add_sub_cancel, one_smul]
    have hcomb : t • (cfc h A + algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) (-h 0)) +
        (1 - t) • (cfc h B + algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) (-h 0)) =
        (t • cfc h A + (1 - t) • cfc h B) + algebraMap ℝ (Matrix (Fin m) (Fin m) ℂ) (-h 0) := by
      rw [smul_add, smul_add]
      conv_rhs => rw [← h1]
      abel
    rw [hcomb] at hj
    rw [Matrix.le_iff] at hj ⊢
    simpa [add_sub_add_right_eq_sub] using hj
  have hcfc_neg : ∀ (M : Matrix (Fin m) (Fin m) ℂ), M.IsHermitian →
      cfc (fun x ↦ -h x) M = -cfc h M := fun M hM ↦ by
    have h1 : (fun x ↦ -h x) = (fun x ↦ (-1 : ℝ) * h x) := funext fun x ↦ by ring
    rw [h1, cfc_const_mul_eq hM, neg_one_smul]
  rw [hcfc_neg _ hAB_herm, hcfc_neg A hA, hcfc_neg B hB, smul_neg, smul_neg, ← neg_add]
  exact neg_le_neg hcancel

/-- Shifted operator concavity: if `h` is operator monotone on `Ioi (-ε)`, then `x ↦ -h x` is
operator convex on `Ioi (-ε)`. -/
theorem IsOperatorMonotoneOn.isOperatorConvexOn_neg_Ioi {ε : ℝ} {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ioi (-ε)) h) :
    IsOperatorConvexOn (Set.Ioi (-ε)) (fun x ↦ -h x) := by
  intro m A B hA hB hspecA hspecB t ht
  have hshift_le : ∀ M : Matrix (Fin m) (Fin m) ℂ, M.IsHermitian → spectrum ℝ M ⊆ Set.Ioi (-ε) →
      ∃ δ : ℝ, 0 < δ ∧ spectrum ℝ M ⊆ Set.Ici (-ε + δ) := by
    intro M hM hspec
    by_cases hm : m = 0
    · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
      rw [hM.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, _⟩ := hx
      exact absurd i.isLt (by omega)
    have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    let μ0 := Finset.inf' Finset.univ Finset.univ_nonempty hM.eigenvalues
    obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hM.eigenvalues
    have hgt : -ε < μ0 := by
      change -ε < Finset.inf' Finset.univ Finset.univ_nonempty hM.eigenvalues
      rw [hi0]; exact hspec (hM.eigenvalues_mem_spectrum_real i0)
    refine ⟨μ0 + ε, by linarith, fun x hx ↦ ?_⟩
    rw [hM.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hle : μ0 ≤ hM.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
    change -ε + (μ0 + ε) ≤ hM.eigenvalues i
    linarith
  obtain ⟨δA, hδA, hspA⟩ := hshift_le A hA hspecA
  obtain ⟨δB, hδB, hspB⟩ := hshift_le B hB hspecB
  let δ : ℝ := min δA δB
  have hδ : 0 < δ := lt_min hδA hδB
  have hmon_shift : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun x ↦ h (x + (-ε + δ))) :=
    hh.comp_add_const fun x hx ↦ by
      have hx' : 0 ≤ x := hx
      change -ε < x + (-ε + δ); linarith
  have hconv_shift := hmon_shift.isOperatorConvexOn_neg
  let c : ℝ := ε - δ
  have hAc : (A + (c : ℂ) • 1).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, hA.eq]
  have hBc : (B + (c : ℂ) • 1).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, hB.eq]
  have hspAc : spectrum ℝ (A + (c : ℂ) • 1) ⊆ Set.Ici 0 :=
    spectrum_add_smul_one_subset hspA fun x hx ↦ by
      have hx' : -ε + δA ≤ x := hx
      change 0 ≤ x + (ε - δ); linarith [min_le_left δA δB]
  have hspBc : spectrum ℝ (B + (c : ℂ) • 1) ⊆ Set.Ici 0 :=
    spectrum_add_smul_one_subset hspB fun x hx ↦ by
      have hx' : -ε + δB ≤ x := hx
      change 0 ≤ x + (ε - δ); linarith [min_le_right δA δB]
  have hcomb : t • (A + (c : ℂ) • 1) + (1 - t) • (B + (c : ℂ) • 1) =
      (t • A + (1 - t) • B) + (c : ℂ) • 1 := by
    ext i j; simp [Complex.real_smul]; ring
  have happ := hconv_shift m _ _ hAc hBc hspAc hspBc t ht
  rw [hcomb] at happ
  have hrew : ∀ (M : Matrix (Fin m) (Fin m) ℂ), M.IsHermitian →
      cfc (fun x ↦ -h (x + (-ε + δ))) (M + (c : ℂ) • 1) = cfc (fun x ↦ -h x) M := by
    intro M hM
    rw [← cfc_comp_add_const hM (fun x ↦ -h (x + (-ε + δ))) c]
    refine cfc_congr fun x _ ↦ ?_
    have : x + c + (-ε + δ) = x := by dsimp [c]; ring
    rw [this]
  have hAB_herm : (t • A + (1 - t) • B).IsHermitian :=
    (hA.smul (IsSelfAdjoint.all t)).add (hB.smul (IsSelfAdjoint.all (1 - t)))
  rwa [hrew (t • A + (1 - t) • B) hAB_herm, hrew A hA, hrew B hB] at happ

end OperatorConcavity

/-! ### Duality `h*(t) = t * h(t⁻¹)` for operator-monotone functions -/

section Duality

/-- The dual function `h*(t) = t * h(t⁻¹)` on `(0, ∞)`, extended continuously to `t ≤ 0` by
`inf_{s > 0} h(s) / s`. -/
noncomputable def dualOpMon (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then sInf ((fun s : ℝ ↦ h s / s) '' Set.Ioi (0 : ℝ)) else t * h t⁻¹

/-- For an operator-monotone function `h` on `[0, ∞)` with `h 0 = 0`, the slope `s ↦ h s / s` is
antitone on `(0, ∞)`. -/
theorem slope_antitone_of_opMon {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0) :
    AntitoneOn (fun s : ℝ ↦ h s / s) (Set.Ioi (0 : ℝ)) := by
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) h := by
    have hcv := hh.isOperatorConvexOn_neg
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := hcv.apply (n := Fin 1)
      (A := diagonal (fun _ : Fin 1 ↦ (x : ℂ)))
      (B := diagonal (fun _ : Fin 1 ↦ (y : ℂ)))
      (isHermitian_diagonal_ofReal _) (isHermitian_diagonal_ofReal _)
      (by rw [spectrum_real_diagonal_ofReal]; rintro _ ⟨_, rfl⟩; exact hx)
      (by rw [spectrum_real_diagonal_ofReal]; rintro _ ⟨_, rfl⟩; exact hy)
      (t := a) ⟨ha, by linarith⟩
    have hb_eq : 1 - a = b := by linarith
    rw [hb_eq] at h1
    have hle := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp h1)).2 (fun _ ↦ 1)
    have hcomb : a • diagonal (fun _ : Fin 1 ↦ (x : ℂ)) +
        b • diagonal (fun _ : Fin 1 ↦ (y : ℂ)) =
        diagonal (fun _ : Fin 1 ↦ ((a * x + b * y : ℝ) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [Complex.real_smul]
    rw [hcomb, cfc_diagonal_real, cfc_diagonal_real, cfc_diagonal_real] at hle
    have hre := (Complex.nonneg_iff.mp hle).1
    simp [dotProduct, Matrix.mulVec, Complex.real_smul] at hre
    simpa [smul_eq_mul] using show a * h x + b * h y ≤ h (a * x + b * y) by linarith
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have h1 := hconc.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hy'))
    (sub_nonneg.mpr ((div_le_one hy').mpr hxy)) (div_nonneg hx'.le hy'.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, hh0] at h1
  have hxy_eq : x / y * y = x := div_mul_cancel₀ x hy'.ne'
  rw [hxy_eq] at h1
  rw [div_le_div_iff₀ hy' hx']
  have := (mul_le_mul_iff_left₀ hy').mpr h1
  have hcancel : y * (x / y * h y) = x * h y := by field_simp [hy'.ne']
  linarith

/-- For an operator-monotone function `h` on `[0, ∞)` with `h 0 = 0`, `h s / s` tends to
`sInf {h t / t | t > 0}` as `s → +∞`. -/
theorem tendsto_slope_atTop {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0) :
    Tendsto (fun s : ℝ ↦ h s / s) atTop
      (𝓝 (sInf ((fun s : ℝ ↦ h s / s) '' Set.Ioi (0 : ℝ)))) := by
  let L := sInf ((fun s : ℝ ↦ h s / s) '' Set.Ioi (0 : ℝ))
  have hmono_scalar := hh.monotoneOn
  have hnonneg : ∀ s > 0, 0 ≤ h s / s := fun s hs ↦ by
    have : 0 ≤ h s := by
      rw [← hh0]; exact hmono_scalar (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs.le
    exact div_nonneg this hs.le
  have hbdd : BddBelow ((fun s : ℝ ↦ h s / s) '' Set.Ioi (0 : ℝ)) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact hnonneg s hs⟩
  have hne : ((fun s : ℝ ↦ h s / s) '' Set.Ioi (0 : ℝ)).Nonempty :=
    ⟨h 1 / 1, ⟨1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩⟩
  have hant := slope_antitone_of_opMon hh hh0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨M, hMpos, rfl⟩, hMlt⟩ := exists_lt_of_csInf_lt hne (by linarith : L < L + ε)
  refine ⟨M, fun s hs ↦ ?_⟩
  have hspos : 0 < s := lt_of_lt_of_le hMpos hs
  have h1 : L ≤ h s / s := csInf_le hbdd ⟨s, hspos, rfl⟩
  have h2 : h s / s ≤ h M / M := hant hMpos hspos hs
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

/-- `dualOpMon h` is continuous on `[0, ∞)` whenever `h` is operator monotone on `[0, ∞)` with
`h 0 = 0`. -/
theorem IsOperatorMonotoneOn.dual_continuousOn_Ici {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0) :
    ContinuousOn (dualOpMon h) (Set.Ici (0 : ℝ)) := by
  have hcont_Ioi : ContinuousOn h (Set.Ioi 0) := hh.continuousOn_Ioi
  intro x hx
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
  · rw [ContinuousWithinAt]
    have hval : dualOpMon h 0 = sInf ((fun s : ℝ ↦ h s / s) '' Set.Ioi (0 : ℝ)) := by
      simp [dualOpMon]
    rw [hval]
    have hlim_pos : Tendsto (fun t : ℝ ↦ t * h t⁻¹) (𝓝[>] 0)
        (𝓝 (sInf ((fun s : ℝ ↦ h s / s) '' Set.Ioi (0 : ℝ)))) := by
      have h1 := (tendsto_slope_atTop hh hh0).comp tendsto_inv_nhdsGT_zero
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Function.comp_def, div_inv_eq_mul, mul_comm]
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim_pos ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hlim_pos ε hε
    refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ y from hy) with rfl | hypos
    · simpa [dualOpMon] using hε
    · rw [dualOpMon, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hypos))]
      exact hball hypos hyd
  · have hinv : ContinuousAt (fun t : ℝ ↦ t⁻¹) x := continuousAt_inv₀ hxpos.ne'
    have houter : ContinuousAt h (x⁻¹) :=
      hcont_Ioi.continuousAt (Ioi_mem_nhds (inv_pos.mpr hxpos))
    have hca : ContinuousAt (fun t : ℝ ↦ t * h t⁻¹) x :=
      continuousAt_id.mul (houter.comp hinv)
    have hev : dualOpMon h =ᶠ[𝓝 x] (fun t : ℝ ↦ t * h t⁻¹) := by
      filter_upwards [Ioi_mem_nhds hxpos] with t ht
      exact ite_eq_right (not_le.mpr ht)
    exact (hca.congr hev.symm).continuousWithinAt

private theorem posDef_inv_eq_rpow_neg_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : A⁻¹ = A ^ (-1 : ℝ) := by
  rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_eq_rpow_neg_one]

private theorem posDef_rpow_half_mul_cfc_inv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (h : ℝ → ℝ) :
    A ^ (1 / 2 : ℝ) * cfc h A⁻¹ * A ^ (1 / 2 : ℝ) = cfc (fun t ↦ t * h t⁻¹) A := by
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  let ev : n → ℝ := hA.isHermitian.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := hA.eigenvalues_pos
  have hU'_mul : star U * U = 1 :=
    Unitary.star_mul_self_of_mem hA.isHermitian.eigenvectorUnitary.property
  have hAhalf : A ^ (1 / 2 : ℝ) =
      U * diagonal (fun i ↦ ((ev i ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * star U := by
    rw [CFC.rpow_eq_cfc_real hA.posSemidef.nonneg, hA.isHermitian.cfc_eq, hA.isHermitian.cfc_form]
  have hAinv_eq : A⁻¹ = U * diagonal (fun i ↦ (((ev i)⁻¹ : ℝ) : ℂ)) * star U := by
    rw [posDef_inv_eq_rpow_neg_one hA, CFC.rpow_eq_cfc_real hA.posSemidef.nonneg,
      hA.isHermitian.cfc_eq, hA.isHermitian.cfc_form]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [ev, Real.rpow_neg_one]
    · simp [hij]
  have hD_herm : (diagonal (fun i ↦ (((ev i)⁻¹ : ℝ) : ℂ))).IsHermitian :=
    isHermitian_diagonal_ofReal (fun i ↦ (ev i)⁻¹)
  have hcfc_inv : cfc h A⁻¹ = U * diagonal (fun i ↦ (h (ev i)⁻¹ : ℂ)) * star U := by
    rw [hAinv_eq, cfc_conj_unitary hD_herm h hA.isHermitian.eigenvectorUnitary, cfc_diagonal_real]
  rw [hAhalf, hcfc_inv, hA.isHermitian.cfc_eq, hA.isHermitian.cfc_form]
  calc (U * diagonal (fun i ↦ ((ev i ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * star U) *
          (U * diagonal (fun i ↦ (h (ev i)⁻¹ : ℂ)) * star U) *
          (U * diagonal (fun i ↦ ((ev i ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * star U)
      = U * (diagonal (fun i ↦ ((ev i ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * (star U * U) *
          diagonal (fun i ↦ (h (ev i)⁻¹ : ℂ)) * (star U * U) *
          diagonal (fun i ↦ ((ev i ^ (1 / 2 : ℝ) : ℝ) : ℂ))) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i ↦ ((ev i * h (ev i)⁻¹ : ℝ) : ℂ)) * star U := by
          rw [hU'_mul, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [diagonal_apply_eq]
            have hsq : ev i ^ (1 / 2 : ℝ) * ev i ^ (1 / 2 : ℝ) = ev i := by
              rw [← Real.rpow_add (hev_pos i)]; norm_num
            have : ((ev i ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (h (ev i)⁻¹ : ℂ) *
                ((ev i ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
                (((ev i ^ (1 / 2 : ℝ) * ev i ^ (1 / 2 : ℝ)) * h (ev i)⁻¹ : ℝ) : ℂ) := by
              push_cast; ring
            rw [this, hsq]
          · simp [hij]

/-- **Duality of operator-monotone functions:** If `h` is operator monotone on `[0, ∞)` with
`h 0 = 0`, then `dualOpMon h` (`t ↦ t * h(t⁻¹)` for `t > 0`, extended continuously at `0`) is
operator monotone on `[0, ∞)`. -/
theorem IsOperatorMonotoneOn.dual {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0) :
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (dualOpMon h) := by
  have hposDef : ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ),
      A.PosDef → B.PosDef → A ≤ B → cfc (dualOpMon h) A ≤ cfc (dualOpMon h) B := by
    intro m A B hA hB hAB
    have heqA : cfc (dualOpMon h) A = cfc (fun t ↦ t * h t⁻¹) A := by
      refine cfc_congr fun x hx ↦ ?_
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr (hA.eigenvalues_pos i)))
    have heqB : cfc (dualOpMon h) B = cfc (fun t ↦ t * h t⁻¹) B := by
      refine cfc_congr fun x hx ↦ ?_
      rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr (hB.eigenvalues_pos i)))
    rw [heqA, heqB, ← posDef_rpow_half_mul_cfc_inv_mul hA h,
      ← posDef_rpow_half_mul_cfc_inv_mul hB h]
    let K : Matrix (Fin m) (Fin m) ℂ := A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))
    have hKh : Kᴴ = B ^ (-(1 / 2 : ℝ)) * A ^ (1 / 2 : ℝ) := by
      simp only [K, conjTranspose_mul, (hA.rpow_isHermitian _).eq, (hB.rpow_isHermitian _).eq]
    let T : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
      { toFun := fun X ↦ Kᴴ * X * K
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X ↦ by simp }
    have hT_pos : IsPositiveMap T := fun _ hX ↦ hX.conjTranspose_mul_mul_same K
    have hB_half_inv : B ^ (-(1 / 2 : ℝ)) * B * B ^ (-(1 / 2 : ℝ)) = 1 := by
      calc B ^ (-(1 / 2 : ℝ)) * B * B ^ (-(1 / 2 : ℝ))
          = B ^ (-(1 / 2 : ℝ)) * B ^ (1 : ℝ) * B ^ (-(1 / 2 : ℝ)) := by rw [hB.rpow_one]
        _ = B ^ (-(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) := by rw [hB.rpow_mul_rpow, hB.rpow_mul_rpow]
        _ = 1 := by norm_num [hB.rpow_zero]
    have hT_sub : T 1 ≤ 1 := by
      change Kᴴ * 1 * K ≤ 1
      rw [Matrix.mul_one, hKh, Matrix.mul_assoc, ← Matrix.mul_assoc (A ^ (1 / 2 : ℝ)),
        hA.rpow_half_mul_rpow_half, ← Matrix.mul_assoc, ← hB_half_inv]
      have hsub : (B - A).PosSemidef := Matrix.le_iff.mp hAB
      have hconj := hsub.conjTranspose_mul_mul_same (B ^ (-(1 / 2 : ℝ)))
      rw [(hB.rpow_isHermitian _).eq, Matrix.mul_sub, Matrix.sub_mul] at hconj
      exact Matrix.le_iff.mpr hconj
    have hTAinv : T A⁻¹ = B⁻¹ := by
      change Kᴴ * A⁻¹ * K = B⁻¹
      rw [hKh, posDef_inv_eq_rpow_neg_one hA, posDef_inv_eq_rpow_neg_one hB]
      calc B ^ (-(1 / 2 : ℝ)) * A ^ (1 / 2 : ℝ) * A ^ (-1 : ℝ) *
              (A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)))
          = B ^ (-(1 / 2 : ℝ)) * (A ^ (1 / 2 : ℝ) * A ^ (-1 : ℝ) * A ^ (1 / 2 : ℝ)) *
              B ^ (-(1 / 2 : ℝ)) := by simp only [Matrix.mul_assoc]
        _ = B ^ (-(1 / 2 : ℝ)) * 1 * B ^ (-(1 / 2 : ℝ)) := by
              rw [hA.rpow_mul_rpow, hA.rpow_mul_rpow]; norm_num [hA.rpow_zero]
        _ = B ^ (-1 : ℝ) := by
              rw [Matrix.mul_one, hB.rpow_mul_rpow]; norm_num
    have hj := hh.jensen_subunital (by rw [hh0]) hT_pos hT_sub hA.inv.posSemidef
    rw [hTAinv] at hj
    have hconj := (Matrix.le_iff.mp hj).conjTranspose_mul_mul_same (B ^ (1 / 2 : ℝ))
    rw [(hB.rpow_isHermitian _).eq, Matrix.mul_sub, Matrix.sub_mul] at hconj
    have hL : B ^ (1 / 2 : ℝ) * T (cfc h A⁻¹) * B ^ (1 / 2 : ℝ) =
        A ^ (1 / 2 : ℝ) * cfc h A⁻¹ * A ^ (1 / 2 : ℝ) := by
      change B ^ (1 / 2 : ℝ) * (Kᴴ * cfc h A⁻¹ * K) * B ^ (1 / 2 : ℝ) = _
      rw [hKh]
      calc B ^ (1 / 2 : ℝ) * (B ^ (-(1 / 2 : ℝ)) * A ^ (1 / 2 : ℝ) * cfc h A⁻¹ *
              (A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)))) * B ^ (1 / 2 : ℝ)
          = (B ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) * (A ^ (1 / 2 : ℝ) * cfc h A⁻¹ *
              A ^ (1 / 2 : ℝ)) * (B ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ)) := by
              simp only [Matrix.mul_assoc]
        _ = A ^ (1 / 2 : ℝ) * cfc h A⁻¹ * A ^ (1 / 2 : ℝ) := by
              rw [hB.rpow_mul_rpow_neg, hB.rpow_neg_mul_rpow, Matrix.one_mul, Matrix.mul_one]
    rw [hL] at hconj
    exact Matrix.le_iff.mpr hconj
  intro m A B hA hB hspecA hspecB hAB
  have hA_psd : A.PosSemidef := hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    hspecA (hA.eigenvalues_mem_spectrum_real i)
  have hB_psd : B.PosSemidef := hB.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
    hspecB (hB.eigenvalues_mem_spectrum_real i)
  have hcont := hh.dual_continuousOn_Ici hh0
  refine le_of_tendsto_of_tendsto (tendsto_cfc_add_inv_nat hcont hA_psd)
    (tendsto_cfc_add_inv_nat hcont hB_psd) (Filter.Eventually.of_forall fun k ↦ ?_)
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hAk : (A + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
    rw [add_comm]; exact (PosDef.one.smul hk).add_posSemidef hA_psd
  have hBk : (B + (1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
    rw [add_comm]; exact (PosDef.one.smul hk).add_posSemidef hB_psd
  exact hposDef m _ _ hAk hBk (le_add_right_matrix hAB)

end Duality

end Matrix
