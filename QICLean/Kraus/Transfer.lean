/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Word
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import QICLean.Algebra.Matrix.MatrixTracePairing
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QICLean.Channel.TransferMatrix.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import QICLean.Kraus.Injectivity
public import QICLean.Channel.Irreducible.Basic
public import QICLean.Channel.Basic
public import QICLean.Channel.FixedPoint.Stationary.SupportInvariance
import QICLean.Kraus.Tactic.Attr
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Transfer maps of finite Kraus families

This file proves basic properties of the finite-family transfer operator `Kraus.mapLM`:
the evaluation formula, gauge covariance, and preservation of positive semidefiniteness.
These results connect the family-level definitions to channel-theoretic arguments.

It also contains the following results.

* `Kraus.sum_normSq_trace_conjTranspose_mul_evalWord`: trace-pairing identity for finite Kraus
  families.

Moved from TNLean, `TNLean/MPS/MPU/Index/GeneralIndexContinuity.lean` at commit `021ba0bd19`
(Apache-2.0).

## Main results

* `Kraus.injective_implies_irreducibleCP`: injectivity implies
  irreducibility of the transfer map, which is completely positive.
-/

@[expose] public section

section Transfer

section Transfer

open scoped Matrix ComplexOrder BigOperators

namespace Kraus

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
@[kraus_transfer]
lemma transferMap_apply (A : ι → Matrix n n ℂ) (X : Matrix n n ℂ) :
    mapLM A X = ∑ i, A i * X * (A i)ᴴ := by
  rw [mapLM_apply, map_apply]

/-- Gauge covariance of the transfer map. -/
lemma transferMap_gauge_conj (A : ι → Matrix n n ℂ) (X : GL n ℂ) (Y : Matrix n n ℂ) :
    mapLM (fun i => (X : Matrix n n ℂ) * A i * (X⁻¹ : Matrix n n ℂ)) Y
      = (X : Matrix n n ℂ)
          * mapLM A ((X⁻¹ : Matrix n n ℂ) * Y * ((X⁻¹ : Matrix n n ℂ)ᴴ))
          * (X : Matrix n n ℂ)ᴴ := by
  classical
  simp [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- Positivity of the transfer map: it maps PSD matrices to PSD matrices.

This is a local family-specific auxiliary lemma; later chapters subsume it under the
abstract completely-positive / positive-map framework. -/
lemma transferMap_pos (A : ι → Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : X.PosSemidef) : (mapLM A X).PosSemidef := by
  classical
  simpa [transferMap_apply] using
    Matrix.posSemidef_sum (s := Finset.univ) (x := fun i => A i * X * (A i)ᴴ) (by
      intro i _; simpa [Matrix.mul_assoc] using hX.mul_mul_conjTranspose_same (B := A i))

end Kraus

section MapIterate

/-!
# Iterates of a finite Kraus map

The `N`-fold iterate of the Kraus map associated with a finite matrix family is the Kraus
map whose operators are the products indexed by words of length `N`. This is the
finite-family form of the composition rule for Kraus representations.

## Main declaration

* `Kraus.mapLM_pow_apply` — expansion of an iterated finite Kraus map as a sum over words.
-/

open scoped Matrix BigOperators

namespace Kraus

variable {ι : Type*} [Fintype ι] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The `N`-fold iterate of a finite Kraus map is the sum over all Kraus words of
length `N`. -/
theorem mapLM_pow_apply (K : ι → Mat) (N : ℕ) :
    ∀ X : Mat,
      ((mapLM K) ^ N) X =
        ∑ σ : Fin N → ι,
          Kraus.evalWord K (List.ofFn σ) * X *
            (Kraus.evalWord K (List.ofFn σ))ᴴ := by
  induction N with
  | zero =>
      intro X
      simp [Finset.univ_unique]
  | succ n ih =>
      intro X
      rw [pow_succ']
      change mapLM K (((mapLM K) ^ n) X) = _
      rw [ih]
      simp only [mapLM_apply, map_apply, map_sum]
      rw [Finset.sum_comm]
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).sum_comp]
      rw [Fintype.sum_prod_type]
      congr 1
      funext i
      apply Finset.sum_congr rfl
      intro τ _
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end Kraus

end MapIterate

end Transfer

section TracePairing

/-!
## Trace-pairing identity for finite Kraus families

The traces of `B†` against the words of length `n`, computed from the `n`-th power
of the transfer map.
-/

open scoped Matrix BigOperators ComplexConjugate ComplexOrder NNReal
open Matrix

namespace Kraus

variable {ι : Type*} [Fintype ι] {D : ℕ}

/-- **Trace-pairing identity for transfer-map powers.**

The sum of squared absolute traces `∑_σ |tr(B† A_σ)|²` equals the `.re` of a
bilinear form in `B` built from the iterated transfer map and matrix units.

This identity is used in the proof of Proposition 3(c)→(b) of arXiv:0909.5347. -/
theorem sum_normSq_trace_conjTranspose_mul_evalWord
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (n : ℕ)
    (B : Matrix (Fin D) (Fin D) ℂ) :
    (∑ σ : Fin n → ι,
        ‖Matrix.trace (Bᴴ * Kraus.evalWord K (List.ofFn σ))‖ ^ 2 : ℝ) =
      (∑ i : Fin D, ∑ k : Fin D,
        (Bᴴ * ((mapLM K) ^ n)
          (Matrix.single i k 1) * B) i k).re := by
  -- Rewrite LHS: ‖z‖² = (z * star z).re since z * star z = ↑(‖z‖²)
  have hlhs : (∑ σ : Fin n → ι,
      ‖Matrix.trace (Bᴴ * Kraus.evalWord K (List.ofFn σ))‖ ^ 2 : ℝ) =
    (∑ σ : Fin n → ι,
      Matrix.trace (Bᴴ * Kraus.evalWord K (List.ofFn σ)) *
        star (Matrix.trace (Bᴴ * Kraus.evalWord K (List.ofFn σ)))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq (Matrix.trace (Bᴴ * Kraus.evalWord K (List.ofFn σ)))]
    simpa using
      (congrArg Complex.re
        (Complex.mul_conj (Matrix.trace (Bᴴ * Kraus.evalWord K (List.ofFn σ))))).symm
  rw [hlhs]
  have hcomplex :
      (∑ σ : Fin n → ι,
          Matrix.trace (Bᴴ * Kraus.evalWord K (List.ofFn σ)) *
            star (Matrix.trace (Bᴴ * Kraus.evalWord K (List.ofFn σ)))) =
        ∑ i : Fin D, ∑ k : Fin D,
          (Bᴴ * ((mapLM K) ^ n)
            (Matrix.single i k 1) * B) i k := by
    -- Expand E^n(e_{ik}) = ∑_σ A_σ * e_{ik} * A_σᴴ.
    simp only [mapLM_pow_apply K n]
    -- Push B† and B through the σ-sum and extract entries.
    have hpush : ∀ (i k : Fin D),
        (Bᴴ * (∑ σ : Fin n → ι,
          Kraus.evalWord K (List.ofFn σ) * Matrix.single i k (1 : ℂ) *
            (Kraus.evalWord K (List.ofFn σ))ᴴ) * B) i k =
        ∑ σ : Fin n → ι,
          (Bᴴ * Kraus.evalWord K (List.ofFn σ)) i i *
            ((Kraus.evalWord K (List.ofFn σ))ᴴ * B) k k := by
      intro i k
      have hdist : Bᴴ * (∑ σ : Fin n → ι,
          Kraus.evalWord K (List.ofFn σ) * Matrix.single i k 1 *
            (Kraus.evalWord K (List.ofFn σ))ᴴ) * B =
          ∑ σ : Fin n → ι,
            Bᴴ * Kraus.evalWord K (List.ofFn σ) * Matrix.single i k 1 *
              ((Kraus.evalWord K (List.ofFn σ))ᴴ * B) := by
        rw [Matrix.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [Matrix.mul_assoc]
      rw [hdist, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      exact entry_mul_single_mul
        (Bᴴ * Kraus.evalWord K (List.ofFn σ))
        ((Kraus.evalWord K (List.ofFn σ))ᴴ * B) i k
    simp_rw [hpush]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hfactor :
        ∑ i : Fin D, ∑ k : Fin D,
          (Bᴴ * Kraus.evalWord K (List.ofFn σ)) i i *
            ((Kraus.evalWord K (List.ofFn σ))ᴴ * B) k k =
        (∑ i, (Bᴴ * Kraus.evalWord K (List.ofFn σ)) i i) *
          (∑ k, ((Kraus.evalWord K (List.ofFn σ))ᴴ * B) k k) := by
      simpa using (Fintype.sum_mul_sum
        (f := fun i : Fin D => (Bᴴ * Kraus.evalWord K (List.ofFn σ)) i i)
        (g := fun k : Fin D => ((Kraus.evalWord K (List.ofFn σ))ᴴ * B) k k)).symm
    rw [hfactor]
    change Matrix.trace (Bᴴ * Kraus.evalWord K (List.ofFn σ)) *
      star (Matrix.trace (Bᴴ * Kraus.evalWord K (List.ofFn σ))) =
      Matrix.trace (Bᴴ * Kraus.evalWord K (List.ofFn σ)) *
        Matrix.trace ((Kraus.evalWord K (List.ofFn σ))ᴴ * B)
    apply congrArg (Matrix.trace (Bᴴ * Kraus.evalWord K (List.ofFn σ)) * ·)
    rw [← Matrix.trace_conjTranspose (Bᴴ * Kraus.evalWord K (List.ofFn σ))]
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact congrArg Complex.re hcomplex

end Kraus

end TracePairing

section

open scoped Matrix ComplexOrder BigOperators MatrixOrder

namespace Matrix

variable {m : ℕ}

/-- Two positive definite matrices are simultaneously brought to normal form by
one congruence: there is an invertible `S` with `Sᴴ S = L` and `S R Sᴴ`
positive definite and diagonal. Take `S = Uᴴ L^{1/2}` for a unitary `U`
diagonalizing `L^{1/2} R L^{1/2}`.

Source: arXiv:1703.09188, Proposition IV.5, lines 798--804 (the
square-root gauge of the reduced representative). The unitary diagonalization of
the right fixed point is implicit there; it is the step that reaches canonical form II
as defined at lines 272--294. -/
theorem PosDef.exists_congruence_isDiag {L R : Matrix (Fin m) (Fin m) ℂ}
    (hL : L.PosDef) (hR : R.PosDef) :
    ∃ S : Matrix (Fin m) (Fin m) ℂ, IsUnit S ∧ Sᴴ * S = L ∧
      (S * R * Sᴴ).PosDef ∧ (S * R * Sᴴ).IsDiag := by
  classical
  set G := CFC.sqrt L with hGdef
  have hGh : Gᴴ = G := conjTranspose_cfc_sqrt L
  have hGG : G * G = L := CFC.sqrt_mul_sqrt_self L hL.posSemidef.nonneg
  have hGu : IsUnit G := (isUnit_iff_isUnit_det G).2 hL.isUnit_det_cfc_sqrt
  have hM : (G * R * G).PosDef := by
    simpa only [hGh] using hR.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hGu)
  let U := hM.isHermitian.eigenvectorUnitary
  have hUU : (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.property
  have hdiag := hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hdiag
  refine ⟨star (U : Matrix (Fin m) (Fin m) ℂ) * G, ?_, ?_, ?_, ?_⟩
  · exact Unitary.isUnit_coe.star.mul hGu
  · rw [conjTranspose_mul, hGh, star_eq_conjTranspose, conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix (Fin m) (Fin m) ℂ),
      hUU, Matrix.one_mul, hGG]
  · have hS : IsUnit (star (U : Matrix (Fin m) (Fin m) ℂ) * G) :=
      Unitary.isUnit_coe.star.mul hGu
    exact hR.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hS)
  · have : star (U : Matrix (Fin m) (Fin m) ℂ) * G * R *
        (star (U : Matrix (Fin m) (Fin m) ℂ) * G)ᴴ =
        star (U : Matrix (Fin m) (Fin m) ℂ) * (G * R * G) * U := by
      rw [conjTranspose_mul, hGh, star_eq_conjTranspose, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [this, hdiag]
    exact isDiag_diagonal _

end Matrix

namespace Kraus

open Matrix

variable {ι : Type*} [Fintype ι] {D : ℕ}

/-- A Kraus family whose transfer matrix is a rank-one matrix `|ρ)(Φ|` with
`(Φ|ρ) = 1` has transfer map `X ↦ tr(L X) R` with positive semidefinite
`L` and `R`. The factors are `L = ∑ₐ Aₐ† Aₐ` and
`R = tr(L)⁻¹ T(1) = tr(L)⁻¹ ∑ₐ Aₐ Aₐ†`.

Source: arXiv:1703.09188, Proposition IV.5, lines 747--752. -/
theorem exists_posSemidef_trace_pair_of_transferMatrix_eq_vecMulVec
    (A : ι → Matrix (Fin D) (Fin D) ℂ) (ρ Φ : Fin D × Fin D → ℂ)
    (hE : transferMatrix (mapLM A) = Matrix.vecMulVec ρ Φ)
    (hpair : Φ ⬝ᵥ ρ = 1) :
    ∃ L R : Matrix (Fin D) (Fin D) ℂ, L.PosSemidef ∧ R.PosSemidef ∧
      ∀ X, mapLM A X = Matrix.trace (L * X) • R := by
  -- With `ρ = vec X₀` the map is `X ↦ (Φ ⬝ᵥ vec X) • X₀`.
  let X₀ : Matrix (Fin D) (Fin D) ℂ := of fun i j ↦ ρ (j, i)
  have hX (X) : mapLM A X = (Φ ⬝ᵥ X.vec) • X₀ := vec_inj.1 <| by
    rw [← transferMatrix_mulVec_eq, hE, vecMulVec_mulVec, op_smul_eq_smul]
    rfl
  have hX₀ : mapLM A X₀ = X₀ := by
    rw [hX, show X₀.vec = ρ from rfl, hpair, one_smul]
  -- Taking traces, `(Φ ⬝ᵥ vec X) tr X₀ = tr (L X)` for `L = ∑ Aᵢᴴ Aᵢ`.
  set L := ∑ a, (A a)ᴴ * A a
  have hL : L.PosSemidef := posSemidef_sum _ fun a _ ↦ posSemidef_conjTranspose_mul_self (A a)
  have htr (X) : (Φ ⬝ᵥ X.vec) * X₀.trace = (L * X).trace := by
    rw [← smul_eq_mul, ← trace_smul, ← hX, transferMap_apply, trace_sum, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [trace_mul_comm, ← Matrix.mul_assoc]
  -- If `tr L = 0`, then `L = 0`, so every `Aᵢ` and hence `X₀` vanishes.
  have hne : L.trace ≠ 0 := by
    intro h0
    have hA (a) : A a = 0 := conjTranspose_eq_zero.1 <|
      Matrix.eq_zero_of_sum_mul_conjTranspose_eq_zero (fun a ↦ (A a)ᴴ)
        (by simpa only [conjTranspose_conjTranspose] using hL.trace_eq_zero_iff.1 h0) a
    have h : X₀ = 0 := by
      rw [← hX₀]
      simp [hA]
    have hρ : ρ = 0 := congrArg vec h
    simp [hρ] at hpair
  refine ⟨L, L.trace⁻¹ • mapLM A 1, hL, ?_, fun X ↦ ?_⟩
  · refine PosSemidef.smul ?_ (inv_nonneg.2 hL.trace_nonneg)
    rw [transferMap_apply]
    exact posSemidef_sum _ fun a _ ↦ by simpa using posSemidef_self_mul_conjTranspose (A a)
  · have h1 := htr 1
    rw [Matrix.mul_one] at h1
    rw [hX, hX 1, smul_smul, smul_smul, ← htr]
    congr 1
    field_simp
    rw [← h1]
    ring

end Kraus

end

end Transfer

section CPPrimitive

/-! ## Injectivity implies irreducibility of the transfer map

The general definitions (`IsOrthogonalProjection`, `IsIrreducibleMap`)
are stated in `QICLean.Channel.Irreducible.Basic`. The
supporting sum-of-squares matrix lemma
`Matrix.eq_zero_of_sum_mul_conjTranspose_eq_zero` is stated in `QICLean.Algebra.Matrix.MatrixAux`.

This file proves the finite-Kraus-family-specific connection: injectivity of a
finite matrix family implies irreducibility of its transfer map.

Key results:
- `injective_implies_irreducibleCP`: injectivity of a finite matrix family implies
  irreducibility of its transfer map.
-/

open scoped Matrix ComplexOrder BigOperators

namespace Kraus

variable {ι : Type*} [Fintype ι] {D : ℕ}

/-! ### Connection to injectivity -/

/-- If a finite matrix family `A` is injective (its matrices span the full matrix algebra),
then its transfer map `E_A` is irreducible.

**Proof.** Suppose `P` is a non-trivial projection with
`P · E_A(P X P) · P = E_A(P X P)` for all `X`. Expanding
`E_A(Y) = ∑ᵢ Aᵢ Y Aᵢ†`, the invariance condition gives
`(1 - P) Aᵢ P = 0` for all `i`, i.e., each `Aᵢ` maps `Im(P)` into `Im(P)`.
Since the `{Aᵢ}` span all of `M_D(ℂ)`, the linear map `M ↦ (1-P)MP` vanishes
on all matrices. Testing with single-entry matrices forces either `P = 0` or `P = 1`. -/
theorem injective_implies_irreducibleCP (A : ι → Matrix (Fin D) (Fin D) ℂ)
    (hA : IsInjective A) :
    IsIrreducibleMap (mapLM A) := by
  intro P hProj hInv
  have h_on_A := invariance_implies_lowerZero A P hProj hInv
  have hle : Submodule.span ℂ (Set.range A) ≤
      LinearMap.ker ((LinearMap.mulRight ℂ P).comp (LinearMap.mulLeft ℂ (1 - P))) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 h_on_A)
  exact proj_zero_or_one_of_sandwich P fun M ↦ hle (hA ▸ Submodule.mem_top)

/-! ### Iterated transfer map

The iterated finite Kraus map identity is `Kraus.mapLM_pow_apply` in
`QICLean.Kraus.Transfer`.

The channel property of a trace-preserving finite Kraus map is
`Kraus.isChannel_mapLM` in `QICLean.Channel.KrausMap.KrausMap`. -/

end Kraus

end CPPrimitive
