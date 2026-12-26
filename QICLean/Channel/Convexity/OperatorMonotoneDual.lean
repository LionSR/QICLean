/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Convexity.OperatorConvexJensen
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.Order.LoewnerInverse
import QICLean.Channel.Convexity.KrausTheorem
import QICLean.Channel.Convexity.OperatorMonotoneJensen
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Closure properties, operator concavity, and duality for operator-monotone functions

This file develops the algebraic and duality properties of operator-monotone functions on
`[0, ∞)` needed for Hansen's Krein--Milman proof of Loewner's theorem:

1. Closure of `IsOperatorMonotoneOn` under pointwise limits, restriction, congruence, affine
   combinations, and translations.
2. Operator concavity of every operator-monotone function on `[0, ∞)`
   (`Matrix.IsOperatorMonotoneOn.isOperatorConvexOn_neg`) and on every interval unbounded above,
   with Wolf's Corollary 5.3(1) there.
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

private theorem le_add_right_matrix {n : Type*}
    {A B C : Matrix n n ℂ} (hAB : A ≤ B) : A + C ≤ B + C := by
  rw [Matrix.le_iff] at hAB ⊢
  simpa [add_sub_add_right_eq_sub] using hAB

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

section Resolvent

private theorem posDef_add_const_smul_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) {c : ℝ} (hpos : ∀ x ∈ spectrum ℝ M, 0 < x + c) :
    (M + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
  have hH : (M + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, hM.eq]
  rw [hH.posDef_iff_eigenvalues_pos]
  intro i
  have hmem : hH.eigenvalues i ∈ spectrum ℝ (M + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
    hH.eigenvalues_mem_spectrum_real i
  have hspec := spectrum_add_smul_one_subset (A := M) (I := spectrum ℝ M) Set.Subset.rfl
    (J := {y : ℝ | 0 < y}) (fun x hx ↦ hpos x hx)
  exact hspec hmem

private theorem cfc_neg_inv_add_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian)
    {c : ℝ} (hpos : ∀ x ∈ spectrum ℝ M, 0 < x + c) :
    cfc (fun x : ℝ ↦ -(x + c)⁻¹) M = -(M + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ := by
  rw [cfc_neg (fun x : ℝ ↦ (x + c)⁻¹) M,
    hM.cfc_inv_add_smul_one fun x hx ↦ (hpos x hx).ne']

/-- The shifted negative reciprocal `x ↦ -(x + c)⁻¹` is operator monotone on any set `I ⊆ ℝ`
where `x + c > 0`. -/
theorem isOperatorMonotoneOn_neg_inv_add {I : Set ℝ} {c : ℝ}
    (hc : ∀ x ∈ I, 0 < x + c) :
    IsOperatorMonotoneOn I (fun x : ℝ ↦ -(x + c)⁻¹) := by
  intro d A B hA hB hspA hspB hAB
  have hApos : ∀ x ∈ spectrum ℝ A, 0 < x + c := fun x hx ↦ hc x (hspA hx)
  have hBpos : ∀ x ∈ spectrum ℝ B, 0 < x + c := fun x hx ↦ hc x (hspB hx)
  rw [cfc_neg_inv_add_eq hA hApos, cfc_neg_inv_add_eq hB hBpos]
  have hle_shift : A + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤
      B + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.le_iff] at hAB ⊢
    simpa [add_sub_add_right_eq_sub] using hAB
  have hinv := PosDef.inv_le_inv_of_le (posDef_add_const_smul_one hA hApos)
    (posDef_add_const_smul_one hB hBpos) hle_shift
  rw [Matrix.le_iff] at hinv ⊢
  simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hinv

end Resolvent

/-! ### Operator concavity of operator-monotone functions -/

section OperatorConcavity

/-- Every operator-monotone function on `[0, ∞)` is operator concave on `[0, ∞)`, i.e.,
`x ↦ -h x` is operator convex on `[0, ∞)`. -/
theorem IsOperatorMonotoneOn.isOperatorConvexOn_neg {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h) :
    IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x ↦ -h x) := by
  have key : IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x ↦ -(h x + -h 0)) := by
    refine isOperatorConvexOn_of_proj_le Set.self_mem_Ici fun d P A hP hPP hA hspA ↦ ?_
    have h1 := (hh.add_const (-h 0)).jensen_subunital (add_neg_cancel _).ge
      (T := LinearMap.mulLeftRight ℂ (Pᴴ, P)) (fun M hM ↦ hM.conjTranspose_mul_mul_same P)
      (by
        simpa [hP.eq, hPP] using (show IsStarProjection P from ⟨hPP, hP⟩).le_one)
      (hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
        hspA (hA.eigenvalues_mem_spectrum_real i))
    simpa only [cfc_neg, Matrix.mul_neg, Matrix.neg_mul, neg_le_neg_iff,
      LinearMap.mulLeftRight_apply, hP.eq] using h1
  convert key.add_const (-h 0) using 2 with x
  ring

private theorem conjTranspose_mul_cfc_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℂ) (f : ℝ → ℝ) :
    Cᴴ * cfc f (C * Cᴴ) * C = cfc (fun x ↦ x * f x) (Cᴴ * C) := by
  have hC : (Cᴴ * C).IsHermitian := isHermitian_conjTranspose_mul_self C
  rw [Matrix.mul_assoc, ConditionalMovement.QuantumSSA.cfc_intertwine
    (isHermitian_mul_conjTranspose_self C) hC C (Matrix.mul_assoc _ _ _) f, ← Matrix.mul_assoc,
    cfc_mul (fun x ↦ x) f _ (Matrix.finite_real_spectrum.continuousOn _)
      (Matrix.finite_real_spectrum.continuousOn _), cfc_id' ℝ _ hC.isSelfAdjoint]

/-- If `h` is operator monotone on `[0, ∞)`, then `x ↦ x * h x` is operator convex on `[0, ∞)`.
For `A = Cᴴ C ≥ 0` and a projection `P`, both sides of the projection inequality have the form
`P Cᴴ h(·) C P`, with the arguments `C P Cᴴ ≤ C Cᴴ`. -/
theorem IsOperatorMonotoneOn.isOperatorConvexOn_id_mul {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h) :
    IsOperatorConvexOn (Set.Ici (0 : ℝ)) (fun x ↦ x * h x) := by
  refine isOperatorConvexOn_of_proj_le Set.self_mem_Ici fun d P A hP hPP hA hspA ↦ ?_
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦
      hspA (hA.eigenvalues_mem_spectrum_real i)).nonneg
  rw [star_eq_conjTranspose, ← conjTranspose_mul_cfc_mul_self C h,
    show P * (Cᴴ * C) * P = (C * P)ᴴ * (C * P) by
      simp only [conjTranspose_mul, hP.eq, Matrix.mul_assoc],
    ← conjTranspose_mul_cfc_mul_self (C * P) h,
    show P * (Cᴴ * cfc h (C * Cᴴ) * C) * P = (C * P)ᴴ * cfc h (C * Cᴴ) * (C * P) by
      simp only [conjTranspose_mul, hP.eq, Matrix.mul_assoc], Matrix.le_iff, ← Matrix.sub_mul,
    ← Matrix.mul_sub]
  have hle : C * P * (C * P)ᴴ ≤ C * Cᴴ := by
    have h1 := (Matrix.le_iff.mp
      (show IsStarProjection P from ⟨hPP, hP⟩).le_one).mul_mul_conjTranspose_same C
    rw [Matrix.le_iff]
    convert h1 using 1
    rw [conjTranspose_mul, hP.eq, Matrix.mul_assoc C P, ← Matrix.mul_assoc P P, hPP,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc C P]
  exact (Matrix.le_iff.mp (hh d _ _ (isHermitian_mul_conjTranspose_self _)
    (isHermitian_mul_conjTranspose_self _)
    (fun x hx ↦ spectrum_nonneg_of_nonneg (posSemidef_self_mul_conjTranspose _).nonneg hx)
    (fun x hx ↦ spectrum_nonneg_of_nonneg (posSemidef_self_mul_conjTranspose _).nonneg hx)
    hle)).conjTranspose_mul_mul_same _

/-- Every operator-monotone function on an interval unbounded above is operator concave there. -/
theorem IsOperatorMonotoneOn.isOperatorConvexOn_neg_of_isUpperSet {I : Set ℝ} {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn I h) (hI : IsUpperSet I) :
    IsOperatorConvexOn I (fun x ↦ -h x) := by
  intro m A B hA hB hspecA hspecB t ht
  rcases (spectrum ℝ A ∪ spectrum ℝ B).eq_empty_or_nonempty with h0 | hne
  · have : IsEmpty (Fin m) := ⟨fun i ↦ by
      have := Set.mem_union_left (spectrum ℝ B) (hA.eigenvalues_mem_spectrum_real i)
      simp [h0] at this⟩
    exact le_of_eq (Subsingleton.elim _ _)
  · obtain ⟨c, hc, hmin⟩ := Set.exists_min_image _ id
      (A.finite_real_spectrum.union B.finite_real_spectrum) hne
    have hcI : c ∈ I := hc.elim (@hspecA c) (@hspecB c)
    have h1 : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (fun x ↦ h (x + c)) :=
      hh.comp_add_const fun x (hx : 0 ≤ x) ↦ hI (le_add_of_nonneg_left hx) hcI
    have h2 : IsOperatorConvexOn (Set.Ici c) (fun x ↦ -h (x + -c + c)) :=
      h1.isOperatorConvexOn_neg.comp_add_const fun x (hx : c ≤ x) ↦
        show 0 ≤ x + -c by linarith
    simp only [neg_add_cancel_right] at h2
    exact h2 m A B hA hB (Set.subset_union_left.trans hmin)
      (Set.subset_union_right.trans hmin) t ht

/-- **Wolf Corollary 5.3(1), Equation (5.37), on an interval unbounded above.**
For operator-monotone `f` on such an interval `I ∋ 0` with `f 0 ≥ 0`, positive `T_i` with
`∑ i, T i 1 ≤ 1`, and Hermitian `A_i` with spectra in `I`,
`∑ i, T i (cfc f (A i)) ≤ cfc f (∑ i, T i (A i))`.

**Corrected (false-source, interval unbounded above):** Wolf states this for every interval
`I ∋ 0`. It fails on `(-∞, 0]` and on every `[0, a]` with `a > 0`; see
`docs/paper-gaps/wolf_ch5_thm513_and_perspective_domain.tex`. -/
theorem IsOperatorMonotoneOn.jensen_sum_subunital_of_isUpperSet {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn I f) (hI : IsUpperSet I) (h0 : (0 : ℝ) ∈ I) (hf0 : 0 ≤ f 0)
    {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {T : ι → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hT : ∀ i, IsPositiveMap (T i)) (hSub : ∑ i, T i 1 ≤ 1)
    {A : ι → Matrix m m ℂ} (hA : ∀ i, (A i).IsHermitian) (hspA : ∀ i, spectrum ℝ (A i) ⊆ I) :
    ∑ i, T i (cfc f (A i)) ≤ cfc f (∑ i, T i (A i)) := by
  have h := (hf.isOperatorConvexOn_neg_of_isUpperSet hI).jensen_sum_subunital h0
    (neg_nonpos.mpr hf0) hT hSub hA hspA
  simpa [cfc_neg, Finset.sum_neg_distrib] using h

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
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have h1 := (hh.isOperatorConvexOn_neg.convexOn (convex_Ici 0)).2 Set.self_mem_Ici
    (Set.mem_Ici.mpr hy.le) (sub_nonneg.mpr ((div_le_one hy).mpr hxy)) (div_pos hx hy).le
    (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, hh0, neg_zero, mul_neg, neg_le_neg_iff,
    div_mul_cancel₀ x hy.ne'] at h1
  change h y / y ≤ h x / x
  rw [le_div_iff₀ hx]
  exact (by ring : h y / y * x = x / y * h y).trans_le h1

/-- For an operator-monotone function `h` on `[0, ∞)` with `h 0 = 0`, `h s / s` tends to
`sInf {h t / t | t > 0}` as `s → +∞`. -/
private theorem tendsto_slope_atTop {h : ℝ → ℝ}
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
private theorem IsOperatorMonotoneOn.dual_continuousOn_Ici {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0) :
    ContinuousOn (dualOpMon h) (Set.Ici (0 : ℝ)) := by
  have hpos {t : ℝ} (ht : 0 < t) : dualOpMon h t = t * h t⁻¹ := ite_eq_right ht.not_ge
  intro x hx
  rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with rfl | hx
  · refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    rw [ContinuousWithinAt, show dualOpMon h 0 = _ from ite_eq_left le_rfl]
    refine ((tendsto_slope_atTop hh hh0).comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hpos ht, Function.comp_apply, div_inv_eq_mul, mul_comm]
  · have h1 : ContinuousAt h x⁻¹ := hh.continuousOn_Ioi.continuousAt (Ioi_mem_nhds (inv_pos.mpr hx))
    exact ((continuousAt_id.mul (h1.comp (continuousAt_inv₀ hx.ne'))).congr
      (eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ (hpos ht).symm)).continuousWithinAt

/-- If `Cᴴ C ≤ Dᴴ D` and `D` is invertible, then `K = C D⁻¹` is a contraction: `Kᴴ K ≤ 1`. This is
the congruence of the Hansen--Pedersen argument. -/
theorem conjTranspose_mul_self_mul_inv_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {C D : Matrix n n ℂ} (hD : IsUnit D) (h : Cᴴ * C ≤ Dᴴ * D) :
    (C * D⁻¹)ᴴ * (C * D⁻¹) ≤ 1 := by
  have h1 := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same D⁻¹
  have h2 : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD)
  rw [Matrix.le_iff]
  convert h1 using 1
  rw [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul]
  congr 1
  · rw [← Matrix.mul_assoc, ← conjTranspose_mul, h2, conjTranspose_one, Matrix.one_mul, h2]
  · simp only [Matrix.mul_assoc]

private theorem conjTranspose_mul_cfc_inv_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℂ} (hC : IsUnit C) (h : ℝ → ℝ) :
    Cᴴ * cfc h (C * Cᴴ)⁻¹ * C = cfc (dualOpMon h) (Cᴴ * C) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hdet' := (Matrix.isUnit_iff_isUnit_det Cᴴ).mp hC.star
  have hpos : (Cᴴ * C).PosDef := isStrictlyPositive_iff_posDef.mp
    (CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mpr ⟨C, hC, rfl⟩)
  have h1 : (C * Cᴴ)⁻¹ * C = C * (Cᴴ * C)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul C hdet,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hdet, Matrix.mul_one, Matrix.one_mul]
  have hc (f : ℝ → ℝ) (s : Set ℝ) (hs : s.Finite) : ContinuousOn f s := hs.continuousOn f
  rw [Matrix.mul_assoc, ConditionalMovement.QuantumSSA.cfc_intertwine
    (isHermitian_mul_conjTranspose_self C).inv hpos.isHermitian.inv C h1 h, ← Matrix.mul_assoc]
  nth_rw 1 [← cfc_id' ℝ (Cᴴ * C) hpos.isHermitian.isSelfAdjoint]
  rw [Matrix.nonsing_inv_eq_ringInverse, ← cfc_ringInverse_id (R := ℝ) (Cᴴ * C) hpos.isUnit,
    ← cfc_comp' h (fun x : ℝ ↦ x⁻¹) _ (hc _ _ (Matrix.finite_real_spectrum.image _))
      (hc _ _ Matrix.finite_real_spectrum) hpos.isHermitian.isSelfAdjoint,
    ← cfc_mul _ _ _ (hc _ _ Matrix.finite_real_spectrum) (hc _ _ Matrix.finite_real_spectrum)]
  refine cfc_congr fun x hx ↦ ?_
  rw [hpos.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact (ite_eq_right (not_le.mpr (hpos.eigenvalues_pos i))).symm

/-- **Duality of operator-monotone functions:** If `h` is operator monotone on `[0, ∞)` with
`h 0 = 0`, then `dualOpMon h` (`t ↦ t * h(t⁻¹)` for `t > 0`, extended continuously at `0`) is
operator monotone on `[0, ∞)`. -/
theorem IsOperatorMonotoneOn.dual {h : ℝ → ℝ}
    (hh : IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0) :
    IsOperatorMonotoneOn (Set.Ici (0 : ℝ)) (dualOpMon h) := by
  have hposDef : ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ),
      A.PosDef → B.PosDef → A ≤ B → cfc (dualOpMon h) A ≤ cfc (dualOpMon h) B := by
    intro m A B hA hB hAB
    obtain ⟨C, hC, rfl⟩ :=
      CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hA.isStrictlyPositive
    obtain ⟨D, hD, rfl⟩ :=
      CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hB.isStrictlyPositive
    simp only [star_eq_conjTranspose] at hAB ⊢
    rw [← conjTranspose_mul_cfc_inv_mul_self hC, ← conjTranspose_mul_cfc_inv_mul_self hD]
    have hC' := (Matrix.isUnit_iff_isUnit_det C).mp hC
    have hD' := (Matrix.isUnit_iff_isUnit_det D).mp hD
    have hCs := (Matrix.isUnit_iff_isUnit_det Cᴴ).mp hC.star
    -- `K = C D⁻¹` is a contraction, and `Kᴴ (C Cᴴ)⁻¹ K = (D Dᴴ)⁻¹`
    set K := C * D⁻¹
    have hKD : K * D = C := Matrix.nonsing_inv_mul_cancel_right _ C hD'
    have hK : Kᴴ * 1 * K ≤ 1 := by
      rw [Matrix.mul_one]
      exact conjTranspose_mul_self_mul_inv_le_one hD hAB
    have hKC : Kᴴ * (C * Cᴴ)⁻¹ * K = (D * Dᴴ)⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul, ← conjTranspose_nonsing_inv D]
      calc (D⁻¹)ᴴ * Cᴴ * (Cᴴ⁻¹ * C⁻¹) * (C * D⁻¹)
          = (D⁻¹)ᴴ * (Cᴴ * Cᴴ⁻¹) * (C⁻¹ * C) * D⁻¹ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.mul_nonsing_inv _ hCs, Matrix.nonsing_inv_mul C hC',
              Matrix.mul_one, Matrix.mul_one]
    have hj := hh.jensen_subunital hh0.ge (T := LinearMap.mulLeftRight ℂ (Kᴴ, K))
      (fun M hM ↦ hM.conjTranspose_mul_mul_same K) hK
      (posSemidef_self_mul_conjTranspose C).inv
    simp only [LinearMap.mulLeftRight_apply, hKC] at hj
    have h1 := (Matrix.le_iff.mp hj).conjTranspose_mul_mul_same D
    rw [Matrix.le_iff]
    convert h1 using 1
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc Cᴴ * cfc h (C * Cᴴ)⁻¹ * C = (K * D)ᴴ * cfc h (C * Cᴴ)⁻¹ * (K * D) := by rw [hKD]
      _ = _ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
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
