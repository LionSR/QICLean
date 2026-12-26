/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Wigner.ProjectivePureState
import QICLean.Analysis.Order.DensityMatrix

/-!
# Linear maps that preserve pure states and their orthogonality

A complex-linear map `T` of `M_d(ℂ)` that sends pure states to pure states and orthogonal pure
states to orthogonal ones is `X ↦ U X U†` or `X ↦ U Xᵀ U†` for a unitary `U`.

By the spectral theorem `T (A²) = T(A)²` for Hermitian `A`, hence `T (AB + BA) = T A T B + T B T A`
and `T (ABC + CBA) = T A T B T C + T C T B T A`. Let `J` be the matrix all of whose entries are `1`.
It is a multiple of a pure state, so `T J = w w†` for a vector `w`. The vectors `T(E_ii) w` are the
columns of a unitary `V` with `V E_ii V† = T(E_ii)`, and since `E_ii J E_jj = E_ij`, the map
`S X = V† (T X) V` fixes every `E_ii` and every `E_ij + E_ji`. The anticommutators then give
`S(E_ij) = E_ij` or `S(E_ij) = E_ji`, and the first case for one pair `i ≠ j` implies it for all.

## Main declaration

* `Projectivization.exists_unitary_conj_or_transpose_of_map_pureStateMatrix`
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix ComplexOrder

namespace Projectivization
open Matrix

/-- A linear map of matrices that respects the anticommutator and fixes the diagonal matrix units
and the sums `E_ij + E_ji` is the identity or the transposition. -/
private theorem eq_self_or_transpose_of_map_anticommutator {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hS : ∀ A B, S (A * B + B * A) = S A * S B + S B * S A)
    (hE : ∀ i, S (single i i 1) = single i i 1)
    (hsym : ∀ i j, i ≠ j → S (single i j 1 + single j i 1) = single i j 1 + single j i 1) :
    (∀ X, S X = X) ∨ ∀ X, S X = Xᵀ := by
  have hext (g : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
      (h : ∀ i j, i ≠ j → S (single i j 1) = g (single i j 1))
      (h' : ∀ i, g (single i i 1) = single i i 1) (X : Matrix n n ℂ) : S X = g X := by
    rw [matrix_eq_sum_single X]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_one (X i j), ← smul_eq_mul, ← smul_single, map_smul, map_smul]
    by_cases hij : i = j
    · rw [← hij, hE, h']
    · rw [h i j hij]
  -- each off-diagonal matrix unit is fixed or transposed
  have hunit (i j : n) (hij : i ≠ j) :
      S (single i j 1) = single i j 1 ∨ S (single i j 1) = single j i 1 := by
    have h1 := hS (single i i 1) (single i j 1)
    have h2 := hS (single j j 1) (single i j 1)
    have h3 := hS (single i j 1) (single i j 1)
    have h4 := hS (single i j 1) (single j i 1)
    have h5 := hsym i j hij
    rw [map_add] at h5
    rw [eq_sub_of_add_eq' h5] at h4
    set M := S (single i j 1)
    simp only [hE, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm, mul_one,
      add_zero, zero_add, map_zero, map_add] at h1 h2 h3 h4
    have hl (k : n) (N : Matrix n n ℂ) (a b : n) :
        (single k k (1 : ℂ) * N) a b = if a = k then N a b else 0 := by
      split_ifs with h <;> simp [h]
    have hr (k : n) (N : Matrix n n ℂ) (a b : n) :
        (N * single k k (1 : ℂ)) a b = if b = k then N a b else 0 := by
      split_ifs with h <;> simp [h]
    have hM : M = M i j • single i j 1 + M j i • single j i 1 := by
      ext a b
      have h1 := congrFun (congrFun h1 a) b
      have h2 := congrFun (congrFun h2 a) b
      change M a b = _ at h1 h2
      simp only [Matrix.add_apply, hl, hr, Matrix.smul_apply, single_apply, smul_eq_mul]
        at h1 h2 ⊢
      grind
    have h0 : M i j * M j i = 0 := by
      have := congrFun (congrFun h3 i) i
      rw [hM] at this
      simpa [mul_add, add_mul, hij, hij.symm, ← two_mul] using this.symm
    have h1 : M i j + M j i = 1 := by
      have := congrFun (congrFun h4 i) i
      rw [hM] at this
      simpa [mul_add, add_mul, mul_sub, sub_mul, hij, hij.symm, h0] using this.symm
    rw [hM]
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inr (by rw [h, show M j i = 1 by linear_combination h1 - h]; simp)
    · exact Or.inl (by rw [h, show M i j = 1 by linear_combination h1 - h]; simp)
  by_cases h : ∃ i j, i ≠ j ∧ S (single i j 1) = single i j 1
  · obtain ⟨i, j, hij, h⟩ := h
    have hstep (i j k : n) (hij : i ≠ j) (hik : i ≠ k) (h : S (single i j 1) = single i j 1) :
        S (single i k 1) = single i k 1 := by
      by_cases hjk : j = k
      · rwa [← hjk]
      have := hS (single i j 1) (single j k 1 + single k j 1)
      rw [hsym j k hjk, h] at this
      simpa [mul_add, add_mul, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk] using this
    have hswap (i j : n) (hij : i ≠ j) (h : S (single i j 1) = single i j 1) :
        S (single j i 1) = single j i 1 := by
      simpa [map_add, h] using hsym i j hij
    refine Or.inl (hext LinearMap.id (fun k l hkl ↦ ?_) fun _ ↦ rfl)
    by_cases hki : i = k
    · subst hki; exact hstep i j l hij hkl h
    · exact hstep k i l (Ne.symm hki) hkl (hswap i k hki (hstep i j k hij hki h))
  · push Not at h
    refine Or.inr (hext (transposeLinearEquiv n n ℂ ℂ).toLinearMap (fun i j hij ↦ ?_) fun i ↦ ?_)
    · simpa using (hunit i j hij).resolve_left (h i j hij)
    · simp

variable {d : ℕ}

private theorem exists_pureStateMatrix_eq_vecMulVec (p : ℙ ℂ (Fin d → ℂ)) :
    ∃ w : Fin d → ℂ, pureStateMatrix p = vecMulVec w (star w) := by
  induction p using Projectivization.ind with
  | h v hv =>
    have h0 : 0 ≤ star v ⬝ᵥ v := dotProduct_star_self_nonneg v
    obtain ⟨r, hr, hrv⟩ : ∃ r : ℝ, 0 ≤ r ∧ (r : ℂ) = star v ⬝ᵥ v :=
      ⟨_, (Complex.nonneg_iff.1 h0).1, Complex.ext rfl (Complex.nonneg_iff.1 h0).2⟩
    refine ⟨((√r)⁻¹ : ℂ) • v, ?_⟩
    rw [pureStateMatrix_mk, normalizedPureStateMatrix, ← hrv, star_smul, smul_vecMulVec,
      vecMulVec_smul, smul_smul]
    congr 1
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]

/-- The ray of the `i`-th standard basis vector. -/
private noncomputable def basisRay (i : Fin d) : ℙ ℂ (Fin d → ℂ) :=
  Projectivization.mk ℂ (Pi.single i 1) (by simp)

private theorem pureStateMatrix_basisRay (i : Fin d) :
    pureStateMatrix (basisRay i) = single i i 1 := by
  rw [basisRay, pureStateMatrix_mk, normalizedPureStateMatrix]
  ext a b
  by_cases ha : i = a <;> by_cases hb : i = b <;>
    simp [vecMulVec_apply, single_apply, Pi.single_apply, eq_comm, ha, hb]

/-- A linear map that sends pure states to pure states and orthogonal pure states to orthogonal
ones respects the anticommutator. -/
private theorem map_anticommutator_of_pureStateMatrix
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (himage : ∀ p, ∃ q, pureStateMatrix q = T (pureStateMatrix p))
    (horth : ∀ p q, pureStateMatrix p * pureStateMatrix q = 0 →
      T (pureStateMatrix p) * T (pureStateMatrix q) = 0)
    (A B : Matrix (Fin d) (Fin d) ℂ) : T (A * B + B * A) = T A * T B + T B * T A := by
  -- squares of Hermitian matrices, by the spectral decomposition
  have hsq (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) : T (A * A) = T A * T A := by
    set U := hA.eigenvectorUnitary
    let P (i : Fin d) := pureStateMatrix (unitaryAction U (basisRay i))
    have hP (i j : Fin d) : P i * P j = if i = j then P i else 0 := by
      have hU : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * U = 1 := Unitary.coe_star_mul_self U
      simp only [P, pureStateMatrix_unitaryAction, pureStateMatrix_basisRay]
      calc _ = (U : Matrix (Fin d) (Fin d) ℂ) * (single i i (1 : ℂ) *
            ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * U) * single j j (1 : ℂ)) *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hU, Matrix.mul_one]
          split_ifs with h
          · simp [h]
          · simp [h]
    have hTP (i j : Fin d) : T (P i) * T (P j) = if i = j then T (P i) else 0 := by
      split_ifs with h
      · obtain ⟨q, hq⟩ := himage (unitaryAction U (basisRay i))
        rw [← h, ← hq, (isOrthogonalProjection_pureStateMatrix q).2]
      · exact horth _ _ (by simpa [h] using hP i j)
    have hAP : A = ∑ i, (hA.eigenvalues i : ℂ) • P i := by
      conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← sum_single_eq_diagonal,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [P, pureStateMatrix_unitaryAction, pureStateMatrix_basisRay]
      rw [← smul_mul_assoc, ← mul_smul_comm, smul_single, smul_eq_mul, mul_one]
      rfl
    rw [hAP]
    simp [Finset.sum_mul_sum, map_sum, hP, hTP, smul_smul]
  have hherm (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
      T (A * B + B * A) = T A * T B + T B * T A := by
    have h := hsq (A + B) (hA.add hB)
    simp only [add_mul, mul_add, map_add, hsq A hA, hsq B hB] at h ⊢
    linear_combination (norm := abel) h
  let L (X : Matrix (Fin d) (Fin d) ℂ) := LinearMap.mulLeft ℂ X + LinearMap.mulRight ℂ X
  have h1 (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) : T ∘ₗ L A = L (T A) ∘ₗ T :=
    linearMap_ext_of_posSemidef fun B hB ↦ hherm A B hA hB.1
  have h2 : T ∘ₗ L B = L (T B) ∘ₗ T := linearMap_ext_of_posSemidef fun A hA ↦ by
    have := LinearMap.congr_fun (h1 A hA.1) B
    simpa [L, add_comm] using this
  have := LinearMap.congr_fun h2 A
  simpa [L, add_comm] using this

/-- A linear map of `M_d(ℂ)` that sends pure states to pure states and orthogonal pure states to
orthogonal ones is a unitary conjugation, possibly after transposition. -/
theorem exists_unitary_conj_or_transpose_of_map_pureStateMatrix
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (himage : ∀ p, ∃ q, pureStateMatrix q = T (pureStateMatrix p))
    (horth : ∀ p q, pureStateMatrix p * pureStateMatrix q = 0 →
      T (pureStateMatrix p) * T (pureStateMatrix q) = 0) :
    ∃ U : Matrix.unitaryGroup (Fin d) ℂ,
      (∀ X, T X = (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) ∨
      ∀ X, T X = (U : Matrix (Fin d) (Fin d) ℂ) * Xᵀ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  have hT := map_anticommutator_of_pureStateMatrix T himage horth
  have htriple (A B C : Matrix (Fin d) (Fin d) ℂ) :
      T (A * B * C + C * B * A) = T A * T B * T C + T C * T B * T A := by
    refine smul_right_injective _ (two_ne_zero' ℂ) ?_
    change (2 : ℂ) • _ = (2 : ℂ) • _
    have h : (2 : ℂ) • (A * B * C + C * B * A) = ((A * B + B * A) * C + C * (A * B + B * A)) +
        ((C * B + B * C) * A + A * (C * B + B * C)) -
        ((A * C + C * A) * B + B * (A * C + C * A)) := by
      rw [two_smul]; noncomm_ring
    rw [← map_smul, h, map_sub, map_add, hT, hT, hT, hT, hT, hT, two_smul]
    noncomm_ring
  have htr (X : Matrix (Fin d) (Fin d) ℂ) : (T X).trace = X.trace := by
    refine LinearMap.congr_fun (linearMap_eq_of_eq_on_pureStateMatrix
      (traceLinearMap (Fin d) ℂ ℂ ∘ₗ T) (traceLinearMap (Fin d) ℂ ℂ) fun p ↦ ?_) X
    obtain ⟨q, hq⟩ := himage p
    simp [← hq, trace_pureStateMatrix]
  rcases d with _ | d
  · exact ⟨1, Or.inl fun X ↦ Subsingleton.elim _ _⟩
  let P (i : Fin (d + 1)) := T (single i i 1)
  have hPherm (i) : (P i)ᴴ = P i := by
    obtain ⟨q, hq⟩ := himage (basisRay i)
    rw [pureStateMatrix_basisRay] at hq
    simp only [P, ← hq, (isOrthogonalProjection_pureStateMatrix q).1.eq]
  have hPmul (i j) (hij : i ≠ j) : P i * P j = 0 := by
    have := horth (basisRay i) (basisRay j)
    simp only [pureStateMatrix_basisRay] at this
    exact this (single_mul_single_of_ne _ _ _ _ hij _)
  -- the image of the matrix all of whose entries are `1` is `d w w†`
  let J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := vecMulVec 1 1
  obtain ⟨w, hw⟩ : ∃ w, T J = vecMulVec w (star w) := by
    have h1 : (1 : Fin (d + 1) → ℂ) ≠ 0 := one_ne_zero
    obtain ⟨q, hq⟩ := himage (Projectivization.mk ℂ 1 h1)
    obtain ⟨w, hw⟩ := exists_pureStateMatrix_eq_vecMulVec q
    have hJ : J = ((√(d + 1 : ℝ) : ℝ) * (√(d + 1 : ℝ) : ℝ) : ℂ) •
        pureStateMatrix (Projectivization.mk ℂ 1 h1) := by
      rw [pureStateMatrix_mk, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
        show ((d + 1 : ℝ) : ℂ) = star (1 : Fin (d + 1) → ℂ) ⬝ᵥ 1 by simp,
        star_dot_self_smul_normalizedPureStateMatrix _ h1, star_one]
    refine ⟨((√(d + 1 : ℝ) : ℝ) : ℂ) • w, ?_⟩
    rw [hJ, map_smul, ← hq, hw, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
    simp
  have hEJ (i j) : single i i (1 : ℂ) * J * single j j 1 = single i j 1 := by
    simp [J, single_mul_mul_single]
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := of fun a i ↦ (P i *ᵥ w) a
  have hV (i j) : V * single i j 1 * Vᴴ = P i * T J * P j := by
    have h (i) : V *ᵥ Pi.single i 1 = P i *ᵥ w := by ext a; simp [V]
    have h' (i) : Pi.single i 1 ᵥ* Vᴴ = star (P i *ᵥ w) := by
      rw [← h, star_mulVec, ← Pi.single_star, star_one]
    have h'' : star w ᵥ* P j = star (P j *ᵥ w) := by rw [star_mulVec, hPherm]
    rw [hw, mul_vecMulVec, vecMulVec_mul, h'', ← h', ← h,
      ← vecMulVec_mul, ← mul_vecMulVec, single_eq_single_vecMulVec_single]
  have hdiag (i) : V * single i i 1 * Vᴴ = P i := by
    have := htriple (single i i 1) J (single i i 1)
    rw [hEJ, ← two_smul ℂ, ← two_smul ℂ, map_smul] at this
    rw [hV]
    exact (smul_right_injective _ (two_ne_zero' ℂ) this).symm
  have hVV : Vᴴ * V = 1 := by
    ext i j
    have h : (Vᴴ * V) i j = (V * single j i 1 * Vᴴ).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
      simp [trace_single_mul]
    rw [h]
    by_cases hij : i = j
    · rw [← hij, hdiag, htr]; simp
    · rw [hV, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPmul i j hij]
      simp [hij]
  have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hVV
  let S := LinearMap.mulLeft ℂ Vᴴ ∘ₗ LinearMap.mulRight ℂ V ∘ₗ T
  have hST (X) : S X = Vᴴ * (T X * V) := rfl
  have hTS (X) : T X = V * S X * Vᴴ := by
    rw [hST, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVV', Matrix.one_mul, Matrix.mul_assoc, hVV',
      Matrix.mul_one]
  have hfix (X) (h : V * X * Vᴴ = T X) : S X = X := by
    rw [hST, ← h, Matrix.mul_assoc (V * X), hVV, Matrix.mul_one, ← Matrix.mul_assoc, hVV,
      Matrix.one_mul]
  refine ⟨⟨V, mem_unitaryGroup_iff.2 hVV'⟩, ?_⟩
  refine (eq_self_or_transpose_of_map_anticommutator S (fun A B ↦ ?_) (fun i ↦ hfix _ (hdiag i))
    fun i j _ ↦ hfix _ ?_).imp (fun h X ↦ ?_) fun h X ↦ ?_
  · simp only [hST, hT]
    calc _ = Vᴴ * (T A * 1 * T B + T B * 1 * T A) * V := by noncomm_ring
      _ = _ := by rw [← hVV']; noncomm_ring
  · rw [mul_add, add_mul, hV, hV, ← htriple, hEJ, hEJ]
  · rw [hTS, h]
  · rw [hTS, h]

end Projectivization
