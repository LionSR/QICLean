/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourReduction
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourDegenerateNormalForm
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourHermitianPoly
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourNonscalar
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourBiquadratic
import QICLean.Kraus.Wielandt.ConfusabilityGramReflection

/-!
# Complete elementary closure of the degenerate \(4\mathrm{B}\)-\(0\mathrm{a}\) branch at \((8, 4)\)

Combines the Hermitian degenerate normal form (`ConfusabilityGramEightFourDegenerateNormalForm`)
with the Hermitian quartic singularity and quadratic eigenvector tools
(`ConfusabilityGramEightFourHermitianPoly`) to close the degenerate \(4\mathrm{B}\)-\(0\mathrm{a}\)
branch (\(M \equiv 0\)) completely and retire the entire \(4\mathrm{B}\)-\(0\mathrm{a}\)
(\(\dim S_U \le 1 \wedge \dim S_V \le 1\)) case of the \((8, 4)\) Gram-span problem:

1. **Quadratic--quartic Hermitian factorization (`Kraus.quad_eval_hermitian_factor_eq`):**
   for \(M(s) = -(A + (c/s) D^{-1})\), Equation (I) implies the exact matrix identity
   \(s \bigl(s^2 M(s)^2 + (g_2 s^2 - c) M(s) + (-s^3 - g_1 s^2 + g_0 s - g_2 c) I_4\bigr)
   = H_0 + s H_1 + s^2 H_2 + s^3 H_3 - s^4 I_4\), where \(H_0, H_1, H_2, H_3\) are Hermitian
   and \(H_0 = c^2 D^{-1} > 0\).
2. **Degenerate \(4\mathrm{B}\)-\(0\mathrm{a}\) closure
   (`Kraus.not_degenerate_biquadratic_of_eq_eight_four`):** extracting a positive singular point
   \(s_0 > 0\) of \(H(s)\), an eigenvector \(w \neq 0\) of \(M(s_0)\) with eigenvalue \(x_1\)
   solving the quadratic factor, and dividing by the strictly nonzero diagonal matrix
   \(c I_4 + (c/s_0) D\) (since \(c \neq 0\), \(s_0 > 0\), \(t_j > 0\)) produces a nonzero element
   of \(K\) killing \(P^{-1} w \neq 0\), contradicting constant rank \(4\).
3. **Complete \(4\mathrm{B}\)-\(0\mathrm{a}\) closure
   (`Kraus.not_oneDim_quotient_of_eq_eight_four`):** combining the non-degenerate closure
   (`eq_degenerate_biquadratic_of_eq_eight_four`) with the degenerate closure eliminates every
   \((8, 4)\) configuration with \(\dim S_U \le 1\) and \(\dim S_V \le 1\).
4. **Upgraded \((8, 4)\) surviving frontier
   (`Kraus.exists_nonscalar_distinct_twoDimQuotient_of_gramSpan_le_four_of_eq_eight_four`):**
   every surviving \(4\)-dimensional constant-rank-\(4\) subspace \(K \subseteq M_{8 \times 4}
   (\mathbb{C})\) with \(\dim_{\mathbb{C}} T \le 4\) avoiding ranks \(1\) and \(2\) must have
   \(\dim_{\mathbb{C}} T = 4\), pairwise distinct positive eigenvalues of \(P\), a non-scalar
   quotient pencil, and \(\dim S_U = 2 \vee \dim S_V = 2\).

**Scope restriction (general dimension \(D \ge 6\)):** completely closes the
\(4\mathrm{B}\)-\(0\mathrm{a}\) (\(\dim S_U \le 1 \wedge \dim S_V \le 1\)) branch of the
\((8, 4)\) Gram-span obstruction; see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.quad_eval_hermitian_factor_eq`
* `Kraus.not_degenerate_biquadratic_of_eq_eight_four`
* `Kraus.not_oneDim_quotient_of_eq_eight_four`
* `Kraus.exists_nonscalar_distinct_twoDimQuotient_of_gramSpan_le_four_of_eq_eight_four`

## References

* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Kraus

local notation "Mat4" => Matrix (Fin 4) (Fin 4) ℂ
local notation "Mat84" => Matrix (Fin 8) (Fin 4) ℂ

/-! ### Exact quadratic--quartic Hermitian factorization -/

/-- **Quadratic--quartic Hermitian factorization identity.** Given Equation (I) for \(A^2\),
the matrix \(M(s) = -(A + (c/s) D^{-1})\) satisfies
\(s \bigl(s^2 M(s)^2 + (g_2 s^2 - c) M(s) + (-s^3 - g_1 s^2 + g_0 s - g_2 c) I_4\bigr)
= H_0 + s H_1 + s^2 H_2 + s^3 H_3 - s^4 I_4\) for every real \(s \neq 0\). -/
lemma quad_eval_hermitian_factor_eq {p : Fin 4 → ℝ} {A : Mat4} {g₀ g₁ g₂ c s : ℝ} (hs : s ≠ 0)
    (hI : let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
      let Dtinv : Mat4 := diagonal fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)
      A * A = -Dt + (g₀ : ℂ) • Dtinv + (g₁ : ℂ) • (1 : Mat4) + (g₂ : ℂ) • A +
        (c : ℂ) • (Dtinv * A * Dtinv)) :
    let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
    let Dtinv : Mat4 := diagonal fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)
    let M : Mat4 := -(A + ((c / s : ℝ) : ℂ) • Dtinv)
    let H₀ : Mat4 := ((c ^ 2 : ℝ) : ℂ) • Dtinv
    let H₁ : Mat4 := ((-(g₂ * c) : ℝ) : ℂ) • (1 : Mat4) + ((c ^ 2 : ℝ) : ℂ) • (Dtinv * Dtinv) +
      (c : ℂ) • A
    let H₂ : Mat4 := (g₀ : ℂ) • (1 : Mat4) + ((-(g₂ * c) : ℝ) : ℂ) • Dtinv +
      (c : ℂ) • (A * Dtinv + Dtinv * A)
    let H₃ : Mat4 := -Dt + (g₀ : ℂ) • Dtinv + (c : ℂ) • (Dtinv * A * Dtinv)
    (s : ℂ) • (((s : ℂ) ^ 2) • (M * M) + ((g₂ : ℂ) * (s : ℂ) ^ 2 - (c : ℂ)) • M +
      (-((s : ℂ) ^ 3) - (g₁ : ℂ) * (s : ℂ) ^ 2 + (g₀ : ℂ) * (s : ℂ) - (g₂ : ℂ) * (c : ℂ)) •
        (1 : Mat4)) =
      H₀ + (s : ℂ) • H₁ + ((s : ℂ) ^ 2) • H₂ + ((s : ℂ) ^ 3) • H₃ - ((s : ℂ) ^ 4) • (1 : Mat4) := by
  intro Dt Dtinv M H₀ H₁ H₂ H₃
  change A * A = -Dt + (g₀ : ℂ) • Dtinv + (g₁ : ℂ) • (1 : Mat4) + (g₂ : ℂ) • A +
    (c : ℂ) • (Dtinv * A * Dtinv) at hI
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hM2 : M * M = A * A + ((c / s : ℝ) : ℂ) • (A * Dtinv + Dtinv * A) +
      (((c / s : ℝ) ^ 2 : ℝ) : ℂ) • (Dtinv * Dtinv) := by
    simp only [M, neg_mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_pow,
      Complex.ofReal_div]
    ring
  rw [hM2, hI]
  ext i j
  simp only [M, H₀, H₁, H₂, H₃, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_mul]
  field_simp [hsC]
  ring

/-! ### Closure of the degenerate \(4\mathrm{B}\)-\(0\mathrm{a}\) branch -/

private theorem not_degenerate_biquadratic_of_kernel_witness
    {Ksub : Submodule ℂ Mat84} (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    {P Pinv Dt Dtinv A : Mat4} {ω x₁ y₀ : ℂ} {α : ℝ} {w : Fin 4 → ℂ}
    (hA₀ : stackMat4 1 0 ∈ Ksub) (hA₁ : stackMat4 0 P ∈ Ksub)
    (hB₂' : stackMat4 (ω • Dt) (A * P) ∈ Ksub)
    (hB₃' : stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv) ∈ Ksub)
    (hliA : LinearIndependent ℂ ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv])
    (hP_adj : Pᴴ = P) (hPP : P * P = Dt) (hPPinv : P * Pinv = 1)
    (hPinvPinv : Pinv * Pinv = Dtinv) (hPDt : Dt * Pinv = Pinv * Dt) (hωn' : ω * star ω = 1)
    (hwne : w ≠ 0) (hAw : A *ᵥ w = -(x₁ • w) - (α : ℂ) • (Dtinv *ᵥ w))
    (htop_vec : (α : ℂ) • (A *ᵥ (Dtinv *ᵥ w)) = (y₀ • (1 : Mat4) + Dt) *ᵥ w) :
    False := by
  let x₀ : ℂ := ω * y₀
  let lam : ℂ := (α : ℂ) * ω
  let C : Mat84 := x₀ • stackMat4 1 0 + x₁ • stackMat4 0 P + stackMat4 (ω • Dt) (A * P) +
    lam • stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv)
  have hCmem : C ∈ Ksub := Ksub.add_mem (Ksub.add_mem (Ksub.add_mem
    (Ksub.smul_mem x₀ hA₀) (Ksub.smul_mem x₁ hA₁)) hB₂') (Ksub.smul_mem lam hB₃')
  have hCne : C ≠ 0 := fun h0 ↦ by
    have hbot : (stackMat4 0 P)ᴴ * C = 0 := by rw [h0, Matrix.mul_zero]
    have hval : (stackMat4 0 P)ᴴ * C = (α : ℂ) • (1 : Mat4) + x₁ • Dt +
        (1 : ℂ) • (P * A * P) + (0 : ℂ) • (Pinv * A * Pinv) := by
      simp only [C, Matrix.mul_add, Matrix.mul_smul, stackMat4_conjTranspose_mul,
        conjTranspose_zero, Matrix.zero_mul, zero_add, hP_adj, Matrix.mul_zero, smul_zero,
        hPP, Matrix.mul_assoc, hPPinv, smul_smul, one_smul, zero_smul, add_zero]
      have hlw : lam * star ω = (α : ℂ) := by dsimp only [lam]; rw [mul_assoc, hωn', mul_one]
      rw [hlw]; abel
    rw [hval] at hbot
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hliA ![(α : ℂ), x₁, 1, 0]
      (by simpa [Fin.sum_univ_four, add_assoc] using hbot) 2)
  let v : Fin 4 → ℂ := Pinv *ᵥ w
  have hvne : v ≠ 0 := fun h0 ↦ hwne <| by
    have := congrArg (P *ᵥ ·) h0
    rwa [mulVec_mulVec, hPPinv, one_mulVec, mulVec_zero] at this
  have hCv : C *ᵥ v = 0 := by
    have hCeq : C = stackMat4 (x₀ • (1 : Mat4) + ω • Dt - lam • (Pinv * A * Pinv))
        (x₁ • P + A * P + (α : ℂ) • Pinv) := by
      have hωc : ω * star ω = 1 := hωn'
      ext i j; by_cases hi : i.val < 4
      · simp [C, stackMat4, hi]; ring
      · simp only [C, stackMat4, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, hi,
          ↓reduceDIte, Matrix.zero_apply, smul_eq_mul, mul_zero, zero_add]
        dsimp only [lam]
        linear_combination (α : ℂ) * Pinv ⟨i.val - 4, by omega⟩ j * hωc
    rw [hCeq]
    have htop0 : (x₀ • (1 : Mat4) + ω • Dt - lam • (Pinv * A * Pinv)) *ᵥ v = 0 := by
      have hstep : (x₀ • (1 : Mat4) + ω • Dt - lam • (Pinv * A * Pinv)) *ᵥ (Pinv *ᵥ w) =
          ω • (Pinv *ᵥ ((y₀ • (1 : Mat4) + Dt) *ᵥ w - (α : ℂ) • (A *ᵥ (Dtinv *ᵥ w)))) := by
        rw [sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
          mulVec_mulVec w Dt Pinv, hPDt, ← mulVec_mulVec w Pinv Dt,
          mulVec_mulVec w (Pinv * A * Pinv) Pinv, Matrix.mul_assoc (Pinv * A), hPinvPinv,
          Matrix.mul_assoc Pinv A Dtinv, ← mulVec_mulVec w Pinv (A * Dtinv),
          ← mulVec_mulVec w A Dtinv, mulVec_sub, add_mulVec, smul_mulVec, one_mulVec,
          mulVec_add, mulVec_smul, mulVec_smul]
        ext i
        simp only [x₀, lam, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [show v = Pinv *ᵥ w from rfl, hstep, htop_vec, sub_self, mulVec_zero, smul_zero]
    have hbot0 : (x₁ • P + A * P + (α : ℂ) • Pinv) *ᵥ v = 0 := by
      have hstep : (x₁ • P + A * P + (α : ℂ) • Pinv) *ᵥ (Pinv *ᵥ w) =
          x₁ • w + A *ᵥ w + (α : ℂ) • (Dtinv *ᵥ w) := by
        rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, mulVec_mulVec w P Pinv, hPPinv,
          one_mulVec, mulVec_mulVec w (A * P) Pinv, Matrix.mul_assoc, hPPinv, Matrix.mul_one,
          mulVec_mulVec w Pinv Pinv, hPinvPinv]
      rw [show v = Pinv *ᵥ w from rfl, hstep, hAw]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      ring
    ext i; by_cases hi : i.val < 4
    · have := congrFun htop0 ⟨i.val, hi⟩
      simpa [mulVec, dotProduct, stackMat4, hi] using this
    · have := congrFun hbot0 ⟨i.val - 4, by omega⟩
      simpa [mulVec, dotProduct, stackMat4, hi] using this
  have hC4 : C.rank = 4 := hrank C hCmem hCne
  have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  rw [Matrix.finrank_range_mulVecLin] at hrn
  have hker0 : LinearMap.ker C.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact hvne ((Submodule.mem_bot ℂ).mp (hker0 ▸ (show v ∈ LinearMap.ker C.mulVecLin from hCv)))

/-- **Closure of the degenerate \(4\mathrm{B}\)-\(0\mathrm{a}\) (\(M \equiv 0\)) branch at
\((8, 4)\).** No constant-rank-\(4\) subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) with
\(4\)-dimensional rank-\(\ge 3\) Gram span can satisfy the degenerate normal-form equations
output by `eq_degenerate_biquadratic_of_eq_eight_four`. -/
theorem not_degenerate_biquadratic_of_eq_eight_four {Ksub : Submodule ℂ Mat84}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) = 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank)
    {p : Fin 4 → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_inj : Function.Injective p)
    {L N : Mat4} {β' : ℂ}
    (hA₀ : stackMat4 1 0 ∈ Ksub)
    (hA₁ : stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ Ksub)
    (hB₂ : stackMat4 (diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ))
      (diagonal (fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)) * L) ∈ Ksub)
    (hB₃ : stackMat4 N (diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)) ∈ Ksub)
    (hli : LinearIndependent ℂ ![(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ), L, N])
    (hβ'n : star β' * β' = 1)
    (hL_adj : Lᴴ - β' • L ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))
    (hN_adj : Nᴴ - star β' • N ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))
    (hG23 : diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) * N +
      Lᴴ * diagonal (fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)) ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4)) :
    False := by
  let P : Mat4 := diagonal fun j ↦ (p j : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
  let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
  let Dtinv : Mat4 := diagonal fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)
  have ht_pos : ∀ j : Fin 4, 0 < p j ^ 2 := fun j ↦ sq_pos_of_pos (hp_pos j)
  have hPinvP : Pinv * P = 1 := diagonal_inv_mul_ofReal fun j ↦ (hp_pos j).ne'
  have hPPinv : P * Pinv = 1 := mul_eq_one_comm.mp hPinvP
  have hP_adj : Pᴴ = P := diagonal_conjTranspose_ofReal p
  have hPP : P * P = Dt := by simp only [P, Dt, diagonal_mul_diagonal, sq, Complex.ofReal_mul]
  have hPinvPinv : Pinv * Pinv = Dtinv := by
    simp only [Pinv, Dtinv, diagonal_mul_diagonal, sq, Complex.ofReal_mul, mul_inv]
  have hDt_adj : Dtᴴ = Dt := diagonal_conjTranspose_ofReal fun j ↦ p j ^ 2
  have hDtinv_adj : Dtinvᴴ = Dtinv := diagonal_conjTranspose_ofReal fun j ↦ (p j ^ 2)⁻¹
  have hDtinvDt : Dtinv * Dt = 1 := diagonal_inv_mul_ofReal fun j ↦ (ht_pos j).ne'
  have hDtDtinv : Dt * Dtinv = 1 := mul_eq_one_comm.mp hDtinvDt
  obtain ⟨A, ω, g₀, g₁, g₂, c, h₀, h₁, h₂, h₃, hA_adj, hωn, hB₂', hB₃', hliA, hI, hII, hconn⟩ :=
    exists_hermitian_degenerate_normalForm hT4 hTno2 hp_pos hp_inj hA₀ hA₁ hB₂ hB₃ hli
      hβ'n hL_adj hN_adj hG23
  change stackMat4 (ω • Dt) (A * P) ∈ Ksub at hB₂'
  change stackMat4 (-(Pinv * A * Pinv)) (star ω • Pinv) ∈ Ksub at hB₃'
  change LinearIndependent ℂ ![(1 : Mat4), Dt, P * A * P, Pinv * A * Pinv] at hliA
  change A * A = -Dt + (g₀ : ℂ) • Dtinv + (g₁ : ℂ) • (1 : Mat4) + (g₂ : ℂ) • A +
    (c : ℂ) • (Dtinv * A * Dtinv) at hI
  have hc_ne : c ≠ 0 :=
    (g3_ne_zero_of_hermitian_degenerate_normalForm hp_pos hp_inj hA_adj hI hII hconn).2
  have hωn' : ω * star ω = 1 := by rw [mul_comm, hωn]
  -- Build Hermitian quartic pencil H(s) = H₀ + s H₁ + s² H₂ + s³ H₃ - s⁴ I with H₀ > 0
  let H₀ : Mat4 := ((c ^ 2 : ℝ) : ℂ) • Dtinv
  let H₁ : Mat4 := ((-(g₂ * c) : ℝ) : ℂ) • (1 : Mat4) + ((c ^ 2 : ℝ) : ℂ) • (Dtinv * Dtinv) +
    (c : ℂ) • A
  let H₂ : Mat4 := (g₀ : ℂ) • (1 : Mat4) + ((-(g₂ * c) : ℝ) : ℂ) • Dtinv +
    (c : ℂ) • (A * Dtinv + Dtinv * A)
  let H₃ : Mat4 := -Dt + (g₀ : ℂ) • Dtinv + (c : ℂ) • (Dtinv * A * Dtinv)
  have hH₀ : H₀.IsHermitian := by
    change H₀ᴴ = H₀
    simp only [H₀, conjTranspose_smul, hDtinv_adj, Complex.star_def, Complex.conj_ofReal]
  have hH₁ : H₁.IsHermitian := by
    change H₁ᴴ = H₁
    simp only [H₁, conjTranspose_add, conjTranspose_smul, conjTranspose_one, conjTranspose_mul,
      hDtinv_adj, hA_adj, Complex.star_def, Complex.conj_ofReal]
  have hH₂ : H₂.IsHermitian := by
    change H₂ᴴ = H₂
    simp only [H₂, conjTranspose_add, conjTranspose_smul, conjTranspose_one, conjTranspose_mul,
      hDtinv_adj, hA_adj, Complex.star_def, Complex.conj_ofReal]
    rw [add_comm (Dtinv * A)]
  have hH₃ : H₃.IsHermitian := by
    change H₃ᴴ = H₃
    simp only [H₃, conjTranspose_add, conjTranspose_neg, conjTranspose_smul, conjTranspose_mul,
      hDt_adj, hDtinv_adj, hA_adj, Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  let Tmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4 ↦ p j ^ 2)
  have hTmax_pos : 0 < Tmax := lt_of_lt_of_le (ht_pos 0)
    (Finset.le_sup' (fun j : Fin 4 ↦ p j ^ 2) (Finset.mem_univ 0))
  let δ : ℝ := c ^ 2 / Tmax
  have hδ_pos : 0 < δ := div_pos (sq_pos_of_ne_zero hc_ne) hTmax_pos
  have hpos : ∀ v : Fin 4 → ℂ, δ * (∑ k : Fin 4, ‖v k‖ ^ 2) ≤ (star v ⬝ᵥ H₀ *ᵥ v).re := by
    intro v
    have hre : (star v ⬝ᵥ H₀ *ᵥ v).re = ∑ k : Fin 4, (c ^ 2 / p k ^ 2) * ‖v k‖ ^ 2 := by
      have hC : star v ⬝ᵥ H₀ *ᵥ v = ((∑ k : Fin 4, (c ^ 2 / p k ^ 2) * ‖v k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [H₀, Dtinv, smul_mulVec, mulVec_diagonal, dotProduct, Pi.star_apply,
          Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
          Complex.ofReal_pow, div_eq_mul_inv]
        exact Finset.sum_congr rfl fun k _ ↦ by
          have hnk : star (v k) * v k = ((‖v k‖ : ℂ) ^ 2) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.ofReal_pow]
          rw [← hnk]; ring
      rw [hC, Complex.ofReal_re]
    rw [hre, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact div_le_div_of_nonneg_left (sq_nonneg c) (ht_pos k)
      (Finset.le_sup' (fun j : Fin 4 ↦ p j ^ 2) (Finset.mem_univ k))
  obtain ⟨s₀, hs₀_pos, u, hune, hHu⟩ :=
    exists_pos_singular_of_hermitian_quartic hH₀ hH₁ hH₂ hH₃ hδ_pos hpos
  let α : ℝ := c / s₀
  let M : Mat4 := -(A + (α : ℂ) • Dtinv)
  have hfac := quad_eval_hermitian_factor_eq (p := p) (A := A) (g₀ := g₀) (g₁ := g₁) (g₂ := g₂)
    (c := c) (s := s₀) hs₀_pos.ne' hI
  have hquad_u : (((s₀ : ℂ) ^ 2) • (M * M) + ((g₂ : ℂ) * (s₀ : ℂ) ^ 2 - (c : ℂ)) • M +
      (-((s₀ : ℂ) ^ 3) - (g₁ : ℂ) * (s₀ : ℂ) ^ 2 + (g₀ : ℂ) * (s₀ : ℂ) - (g₂ : ℂ) * (c : ℂ)) •
        (1 : Mat4)) *ᵥ u = 0 := by
    have h1 := congrArg (· *ᵥ u) hfac
    rw [hHu, smul_mulVec] at h1
    exact (smul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hs₀_pos.ne')
  obtain ⟨x₁, w, hwne, hMw, hroot⟩ := exists_eigenvector_root_of_quad_eval_mulVec_eq_zero
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs₀_pos.ne')) hune hquad_u
  -- Construct nonzero C ∈ Ksub annihilating v = P⁻¹ w ≠ 0
  have hAw : A *ᵥ w = -(x₁ • w) - (α : ℂ) • (Dtinv *ᵥ w) := by
    have h1 : -(A *ᵥ w) - (α : ℂ) • (Dtinv *ᵥ w) = x₁ • w := by
      simpa only [M, neg_add, neg_mulVec, add_mulVec, smul_mulVec, sub_eq_add_neg] using hMw
    ext i; have hi := congrFun h1 i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi
  let y₀ : ℂ := x₁ ^ 2 + (g₂ : ℂ) * x₁ - (g₁ : ℂ) - (s₀ : ℂ)
  have htop_vec : (α : ℂ) • (A *ᵥ (Dtinv *ᵥ w)) = (y₀ • (1 : Mat4) + Dt) *ᵥ w := by
    have hAA1 : (A * A) *ᵥ w = x₁ ^ 2 • w + ((α : ℂ) * x₁) • (Dtinv *ᵥ w) -
        (α : ℂ) • (A *ᵥ (Dtinv *ᵥ w)) := by
      rw [← mulVec_mulVec, hAw, mulVec_sub, mulVec_neg, mulVec_smul, mulVec_smul, hAw]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hAA2 : (A * A) *ᵥ w = -(Dt *ᵥ w) + ((g₁ : ℂ) - (g₂ : ℂ) * x₁) • w +
        ((g₀ : ℂ) - (g₂ : ℂ) * (α : ℂ)) • (Dtinv *ᵥ w) +
        (c : ℂ) • (Dtinv *ᵥ (A *ᵥ (Dtinv *ᵥ w))) := by
      conv_lhs => rw [hI]
      simp only [add_mulVec, neg_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hAw]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hbal : ((c : ℂ) • Dtinv + (α : ℂ) • (1 : Mat4)) *ᵥ (A *ᵥ (Dtinv *ᵥ w)) =
        (Dt + (x₁ ^ 2 + (g₂ : ℂ) * x₁ - (g₁ : ℂ)) • (1 : Mat4) +
          ((α : ℂ) * x₁ + (g₂ : ℂ) * (α : ℂ) - (g₀ : ℂ)) • Dtinv) *ᵥ w := by
      have heq := hAA1.symm.trans hAA2
      ext i; have hi := congrFun heq i
      simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination -hi
    have hmulDt : ((c : ℂ) • (1 : Mat4) + (α : ℂ) • Dt) *ᵥ (A *ᵥ (Dtinv *ᵥ w)) =
        (Dt * Dt + (x₁ ^ 2 + (g₂ : ℂ) * x₁ - (g₁ : ℂ)) • Dt +
          ((α : ℂ) * x₁ + (g₂ : ℂ) * (α : ℂ) - (g₀ : ℂ)) • (1 : Mat4)) *ᵥ w := by
      have h1 := congrArg (Dt *ᵥ ·) hbal
      rw [mulVec_mulVec (A *ᵥ (Dtinv *ᵥ w)) Dt, mulVec_mulVec w Dt, Matrix.mul_add,
        Matrix.mul_smul, Matrix.mul_smul, hDtDtinv, Matrix.mul_one, Matrix.mul_add, Matrix.mul_add,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hDtDtinv] at h1
      exact h1
    have hαs : (α : ℂ) * (s₀ : ℂ) = (c : ℂ) := by
      simp only [α, Complex.ofReal_div]
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs₀_pos.ne')
    have hconst : (c : ℂ) * y₀ = (α : ℂ) * ((α : ℂ) * x₁ + (g₂ : ℂ) * (α : ℂ) - (g₀ : ℂ)) := by
      have hs2 : ((s₀ : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs₀_pos.ne')
      have hmul : ((s₀ : ℂ) ^ 2) * ((c : ℂ) * y₀ -
          (α : ℂ) * ((α : ℂ) * x₁ + (g₂ : ℂ) * (α : ℂ) - (g₀ : ℂ))) = 0 := by
        dsimp only [y₀]
        linear_combination (c : ℂ) * hroot - ((α : ℂ) * x₁ + (g₂ : ℂ) * (α : ℂ)) * (s₀ : ℂ) * hαs -
          (c : ℂ) * (x₁ + (g₂ : ℂ)) * hαs + (g₀ : ℂ) * (s₀ : ℂ) * hαs
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hs2)
    have hdiag_kill : ((c : ℂ) • (1 : Mat4) + (α : ℂ) • Dt) *ᵥ
        ((α : ℂ) • (A *ᵥ (Dtinv *ᵥ w)) - (y₀ • (1 : Mat4) + Dt) *ᵥ w) = 0 := by
      rw [mulVec_sub, mulVec_smul, hmulDt, mulVec_mulVec, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul, hconst]
      ext i
      simp only [Matrix.one_mul, Matrix.smul_mul, add_mulVec, smul_mulVec, one_mulVec,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      dsimp only [y₀]
      linear_combination (Dt *ᵥ w) i * hαs
    ext i
    have hi := congrFun hdiag_kill i
    have hdiag_i : (((c : ℂ) • (1 : Mat4) + (α : ℂ) • Dt) *ᵥ
        ((α : ℂ) • (A *ᵥ (Dtinv *ᵥ w)) - (y₀ • (1 : Mat4) + Dt) *ᵥ w)) i =
        ((c + α * p i ^ 2 : ℝ) : ℂ) *
          (((α : ℂ) • (A *ᵥ (Dtinv *ᵥ w)) - (y₀ • (1 : Mat4) + Dt) *ᵥ w) i) := by
      simp only [add_mulVec, smul_mulVec, one_mulVec, mulVec_diagonal, Dt, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    rw [hdiag_i, Pi.zero_apply] at hi
    have hdi_ne : ((c + α * p i ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      have hfac : c + α * p i ^ 2 = c * (1 + p i ^ 2 / s₀) := by dsimp only [α]; field_simp
      rw [hfac]
      exact mul_ne_zero hc_ne (by linarith [div_pos (ht_pos i) hs₀_pos])
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hdi_ne)
  have hPDt : Dt * Pinv = Pinv * Dt := by
    simp only [Dt, Pinv, diagonal_mul_diagonal]
    congr 1
    funext j
    ring
  exact not_degenerate_biquadratic_of_kernel_witness hrank hA₀ hA₁ hB₂' hB₃' hliA hP_adj hPP hPPinv
    hPinvPinv hPDt hωn' hwne hAw htop_vec

/-! ### Complete closure of \(4\mathrm{B}\)-\(0\mathrm{a}\) and upgraded \((8, 4)\) frontier -/

/-- **Complete closure of the \(4\mathrm{B}\)-\(0\mathrm{a}\) (\(\dim S_U \le 1 \wedge \dim S_V
\le 1\)) branch at \((8, 4)\).** No \(4\)-dimensional constant-rank-\(4\) subspace
\(K \subseteq M_{8 \times 4}(\mathbb{C})\) in normalized form
\([I_4; 0], [0; P], [U_2; V_2], [U_3; V_3]\) (with positive pairwise distinct diagonal entries of
\(P\) and \(4\)-dimensional rank-\(\ge 3\) Gram span) can have both
\(\operatorname{span}\{U_2, U_3\}\) and \(\operatorname{span}\{P V_2, P V_3\}\) at most
\(1\)-dimensional modulo \(\operatorname{span}\{I_4, P^2\}\). -/
theorem not_oneDim_quotient_of_eq_eight_four {Ksub : Submodule ℂ Mat84}
    (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) = 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank)
    {p : Fin 4 → ℝ} (hp_pos : ∀ j, 0 < p j) (hp_inj : Function.Injective p)
    {U₂ V₂ U₃ V₃ : Mat4}
    (hA₀ : stackMat4 1 0 ∈ Ksub)
    (hA₁ : stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ Ksub)
    (hA₂ : stackMat4 U₂ V₂ ∈ Ksub) (hA₃ : stackMat4 U₃ V₃ ∈ Ksub)
    (hli : LinearIndependent ℂ
      ![stackMat4 1 0, stackMat4 0 (diagonal fun j ↦ (p j : ℂ)),
        stackMat4 U₂ V₂, stackMat4 U₃ V₃])
    (hU_dep : ∃ a₂ a₃ : ℂ, (a₂ ≠ 0 ∨ a₃ ≠ 0) ∧ a₂ • U₂ + a₃ • U₃ ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))
    (hV_dep : ∃ b₂ b₃ : ℂ, (b₂ ≠ 0 ∨ b₃ ≠ 0) ∧
      b₂ • (diagonal (fun j ↦ (p j : ℂ)) * V₂) + b₃ • (diagonal (fun j ↦ (p j : ℂ)) * V₃) ∈
      Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4)) :
    False := by
  obtain ⟨L, N, β', hB₂, hB₃, hliT, hβ'n, hL_adj, hN_adj, hG23⟩ :=
    eq_degenerate_biquadratic_of_eq_eight_four hrank hT4 hTno2 hp_pos hp_inj
      hA₀ hA₁ hA₂ hA₃ hli hU_dep hV_dep
  exact not_degenerate_biquadratic_of_eq_eight_four hrank hT4 hTno2 hp_pos hp_inj
    hA₀ hA₁ hB₂ hB₃ hliT hβ'n hL_adj hN_adj hG23

/-- **Upgraded surviving \((8, 4), \dim T \le 4\) Gram-span frontier.** Any \(4\)-dimensional
constant-rank-\(4\) subspace \(K \subseteq M_{8 \times 4}(\mathbb{C})\) whose Gram span \(T\) has
\(\dim_{\mathbb{C}} T \le 4\) and avoids ranks \(1\) and \(2\) must satisfy
\(\dim_{\mathbb{C}} T = 4\), transform to a normalized basis
\([I_4; 0], [0; P], [U_2; V_2], [U_3; V_3]\) with strictly positive pairwise distinct eigenvalues
of \(P\) and a non-scalar quotient pencil, and satisfy
\(\dim S_U = 2 \vee \dim S_V = 2\) modulo \(\operatorname{span}\{I_4, P^2\}\) (retiring the entire
\(4\mathrm{B}\)-\(0\mathrm{a}\) branch). -/
theorem exists_nonscalar_distinct_twoDimQuotient_of_gramSpan_le_four_of_eq_eight_four
    {Ksub : Submodule ℂ Mat84}
    (hdim : Module.finrank ℂ Ksub = 4) (hrank : ∀ A ∈ Ksub, A ≠ 0 → A.rank = 4)
    (hT4 : Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) ≤ 4)
    (hTno2 : ∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B},
      X ≠ 0 → 3 ≤ X.rank) :
    Module.finrank ℂ
      (Submodule.span ℂ {X : Mat4 | ∃ A ∈ Ksub, ∃ B ∈ Ksub, X = Aᴴ * B}) = 4 ∧
    ∃ K' : Submodule ℂ Mat84, ∃ p : Fin 4 → ℝ, ∃ U₂ V₂ U₃ V₃ : Mat4,
      Module.finrank ℂ K' = 4 ∧
      (∀ A ∈ K', A ≠ 0 → A.rank = 4) ∧
      Module.finrank ℂ
        (Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B}) = 4 ∧
      (∀ X ∈ Submodule.span ℂ {X : Mat4 | ∃ A ∈ K', ∃ B ∈ K', X = Aᴴ * B},
        X ≠ 0 → 3 ≤ X.rank) ∧
      (∀ j, 0 < p j) ∧ Function.Injective p ∧
      stackMat4 1 0 ∈ K' ∧ stackMat4 0 (diagonal fun j ↦ (p j : ℂ)) ∈ K' ∧
      stackMat4 U₂ V₂ ∈ K' ∧ stackMat4 U₃ V₃ ∈ K' ∧
      LinearIndependent ℂ
        ![stackMat4 1 0, stackMat4 0 (diagonal fun j ↦ (p j : ℂ)),
          stackMat4 U₂ V₂, stackMat4 U₃ V₃] ∧
      (∀ lam : ℂ,
        ¬ (diagonal (fun j ↦ (p j : ℂ)) * V₂ - lam • U₂ ∈
            Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4) ∧
           diagonal (fun j ↦ (p j : ℂ)) * V₃ - lam • U₃ ∈
            Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))) ∧
      ¬ ((∃ a₂ a₃ : ℂ, (a₂ ≠ 0 ∨ a₃ ≠ 0) ∧ a₂ • U₂ + a₃ • U₃ ∈
            Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4)) ∧
         (∃ b₂ b₃ : ℂ, (b₂ ≠ 0 ∨ b₃ ≠ 0) ∧
            b₂ • (diagonal (fun j ↦ (p j : ℂ)) * V₂) +
              b₃ • (diagonal (fun j ↦ (p j : ℂ)) * V₃) ∈
            Submodule.span ℂ ({(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)} : Set Mat4))) := by
  obtain ⟨hTeq4, K', p, U₂, V₂, U₃, V₃, hK'dim, hK'rank, hT'eq4, hT'no2, hp_pos, hp_inj,
    hA₀, hA₁, hA₂, hA₃, hli, hnonscalar⟩ :=
    exists_nonscalar_distinct_nonscalarPencil_of_gramSpan_le_four_of_eq_eight_four
      hdim hrank hT4 hTno2
  exact ⟨hTeq4, K', p, U₂, V₂, U₃, V₃, hK'dim, hK'rank, hT'eq4, hT'no2, hp_pos, hp_inj,
    hA₀, hA₁, hA₂, hA₃, hli, hnonscalar,
    fun ⟨hU_dep, hV_dep⟩ ↦ not_oneDim_quotient_of_eq_eight_four
      hK'rank hT'eq4 hT'no2 hp_pos hp_inj hA₀ hA₁ hA₂ hA₃ hli hU_dep hV_dep⟩

end Kraus

end
