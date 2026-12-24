/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import QICLean.Init.EmptyIndex
import QICLean.Kraus.Wielandt.ConfusabilityGramEightFourDimThreeScalar
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import QICLean.Kraus.Wielandt.ConfusabilityGramReflection

/-!
# Weighted-master closure for the non-scalar \(\dim K = 3, \dim T \le 3\) branch at \((8, 4)\)

Establishes the fiber-\(\le 2\) partition theorem, Laurent fiber ceiling, and diagonal-weight
commutator reduction that close the non-scalar master equation in the
\(\dim_{\mathbb{C}} K = 3, \dim_{\mathbb{C}} T \le 3\) Gram-span obstruction at \((8, 4)\):

1. **Fiber-\(\le 2\) partition (`Kraus.exists_two_two_partition_of_fiber_le_two`):** any
   function on \(\operatorname{Fin} 4\) whose fibers have size at most \(2\) admits a
   \(2 + 2\) partition separating all cross-block values.
2. **Laurent fiber ceiling (`Kraus.laurent_fiber_le_two`):** for pairwise distinct positive
   \(t_0, \dots, t_3\) and \((A, C) \neq (0, 0)\), the function
   \(j \mapsto A t_j + B_0 + C t_j^{-1}\) takes no value three times.
3. **Weighted-master commutator identity (`Kraus.weighted_master_eq_X_add_I_comm`):** rescaling
   the diagonal-weight quadratic equation by \(D^{1/2} = \operatorname{diag}(|a|^2 +
   |b|^2 t_j^{-1})^{1/2}\) casts it into \(X^2 + i [X, -J] = \Delta\).
4. **Weighted-master closure (`Kraus.not_nonscalar_weighted_master_of_eq_eight_four`):**
   combining `commute_and_sq_eq_of_add_I_comm_eq_diag`, the Laurent fiber ceiling, the
   \(2 + 2\) block rank drop, and the exact perfect-square factorization \(B_0 = r_0^2\) in
   the vanishing case closes the non-scalar weighted master equation.

**Scope restriction (general dimension \(D \ge 6\)):** establishes the non-scalar weighted-master
obstruction for the \(\dim_{\mathbb{C}} K \ge 3, \dim_{\mathbb{C}} T \le 3\) Gram-span
bound at \((8, 4)\); see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_two_two_partition_of_fiber_le_two`
* `Kraus.laurent_fiber_le_two`
* `Kraus.weighted_master_eq_X_add_I_comm`
* `Kraus.not_nonscalar_weighted_master_of_eq_eight_four`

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

/-! ### Fiber-\(\le 2\) partition and Laurent fiber ceiling on \(\operatorname{Fin} 4\) -/

/-- **Fiber-\(\le 2\) partition of \(\operatorname{Fin} 4\).** If
\(\varphi : \operatorname{Fin} 4 \to \alpha\) takes no value on three distinct indices, then
there is a \(2 + 2\) partition \(\{a, b\} \sqcup \{c, d\}\) of \(\operatorname{Fin} 4\) such
that \(\varphi(i) \neq \varphi(j)\) across the two blocks. -/
theorem exists_two_two_partition_of_fiber_le_two {α : Type*} (φ : Fin 4 → α)
    (hfiber : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ¬ (φ a = φ b ∧ φ a = φ c)) :
    ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∀ i j : Fin 4,
        ((i = a ∨ i = b) ∧ (j = c ∨ j = d)) ∨ ((i = c ∨ i = d) ∧ (j = a ∨ j = b)) →
          φ i ≠ φ j := by
  by_cases hpair : ∃ a b : Fin 4, a ≠ b ∧ φ a = φ b
  · obtain ⟨a, b, hab, hφab⟩ := hpair
    have hex : ∀ u v : Fin 4, u ≠ v →
        ∃ c d : Fin 4, u ≠ c ∧ u ≠ d ∧ v ≠ c ∧ v ≠ d ∧ c ≠ d := by decide
    obtain ⟨c, d, hac, had, hbc, hbd, hcd⟩ := hex a b hab
    have hac' : φ a ≠ φ c := fun h ↦ hfiber a b c hab hac hbc ⟨hφab, h⟩
    have had' : φ a ≠ φ d := fun h ↦ hfiber a b d hab had hbd ⟨hφab, h⟩
    refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
    rintro i j (⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩)
    · exact hac'
    · exact had'
    · rw [← hφab]; exact hac'
    · rw [← hφab]; exact had'
    · exact hac'.symm
    · rw [← hφab]; exact hac'.symm
    · exact had'.symm
    · rw [← hφab]; exact had'.symm
  · push Not at hpair
    refine ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    rintro i j (⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩) <;>
      exact hpair _ _ (by decide)

/-- **Laurent fiber ceiling on \(\operatorname{Fin} 4\).** For pairwise distinct positive reals
\(t_0, t_1, t_2, t_3\) and \((A, C) \neq (0, 0)\), the Laurent function
\(j \mapsto A t_j + B_0 + C t_j^{-1}\) takes no value on three distinct indices. -/
theorem laurent_fiber_le_two {t : Fin 4 → ℝ} (ht_pos : ∀ j, 0 < t j)
    (ht_inj : Function.Injective t) {A B₀ C : ℝ} (hAC : A ≠ 0 ∨ C ≠ 0) :
    ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ¬ (A * t a + B₀ + C * (t a)⁻¹ = A * t b + B₀ + C * (t b)⁻¹ ∧
         A * t a + B₀ + C * (t a)⁻¹ = A * t c + B₀ + C * (t c)⁻¹) := by
  rintro a b c hab hac hbc ⟨h1, h2⟩
  set v : ℝ := A * t a + B₀ + C * (t a)⁻¹
  have hquad : ∀ k : Fin 4, A * t k + B₀ + C * (t k)⁻¹ = v →
      A * t k ^ 2 + (B₀ - v) * t k + C = 0 := fun k hk ↦ by
    have htk : t k ≠ 0 := (ht_pos k).ne'
    have := congrArg (· * t k) hk
    have hinv : (t k)⁻¹ * t k = 1 := inv_mul_cancel₀ htk
    linear_combination this - C * hinv
  have hqa := hquad a rfl
  have hqb := hquad b h1.symm
  have hqc := hquad c h2.symm
  have htab : t a - t b ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (ht_inj h)
  have htac : t a - t c ≠ 0 := sub_ne_zero.mpr fun h ↦ hac (ht_inj h)
  have htbc : t b - t c ≠ 0 := sub_ne_zero.mpr fun h ↦ hbc (ht_inj h)
  have hlin1 : A * (t a + t b) + (B₀ - v) = 0 := by
    have : (t a - t b) * (A * (t a + t b) + (B₀ - v)) = 0 := by linear_combination hqa - hqb
    exact (mul_eq_zero.mp this).resolve_left htab
  have hlin2 : A * (t a + t c) + (B₀ - v) = 0 := by
    have : (t a - t c) * (A * (t a + t c) + (B₀ - v)) = 0 := by linear_combination hqa - hqc
    exact (mul_eq_zero.mp this).resolve_left htac
  have hA0 : A = 0 := by
    have : A * (t b - t c) = 0 := by linear_combination hlin1 - hlin2
    exact (mul_eq_zero.mp this).resolve_right htbc
  have hBv0 : B₀ - v = 0 := by linear_combination hlin1 - (t a + t b) * hA0
  have hC0 : C = 0 := by linear_combination hqa - t a ^ 2 * hA0 - t a * hBv0
  rcases hAC with hA | hC
  · exact hA hA0
  · exact hC hC0

/-! ### Non-scalar weighted-master closure at \(\dim K = 3, \dim T \le 3\) -/

/-- **Weighted-master commutator identity.** Rescaling the non-scalar quadratic Gram equation
by \(D^{1/2} = \operatorname{diag}(|a|^2 + |b|^2 t_j^{-1})^{1/2}\) transforms it into
\(X^2 + i [X, -J] = \Delta\) for Hermitian \(X = D^{1/2} M D^{1/2} + R\) and real diagonal
\(J, \Delta\). -/
theorem weighted_master_eq_X_add_I_comm {p : Fin 4 → ℝ} (hp : ∀ j, 0 < p j)
    {M : Mat4} (hMh : Mᴴ = M) {α β a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) {c₀ c₁ c₂ : ℝ}
    (hmaster :
      let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
      let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
      (α • Dt + a • M)ᴴ * (α • Dt + a • M) +
        (β • Pinv + b • (Pinv * M))ᴴ * (β • Pinv + b • (Pinv * M)) =
        (c₀ : ℂ) • (1 : Mat4) + (c₁ : ℂ) • Dt + (c₂ : ℂ) • M) :
    let t : Fin 4 → ℝ := fun j ↦ p j ^ 2
    let d : Fin 4 → ℝ := fun j ↦ ‖a‖ ^ 2 + ‖b‖ ^ 2 * (t j)⁻¹
    let sd : Fin 4 → ℝ := fun j ↦ Real.sqrt (d j)
    let r : Fin 4 → ℝ := fun j ↦
      (star α * a).re * t j + (star β * b).re * (t j)⁻¹ - c₂ / 2
    let q : Fin 4 → ℝ := fun j ↦ (star α * a).im * t j + (star β * b).im * (t j)⁻¹
    let s : Fin 4 → ℝ := fun j ↦ c₀ + c₁ * t j - ‖α‖ ^ 2 * t j ^ 2 - ‖β‖ ^ 2 * (t j)⁻¹
    let Dhalf : Mat4 := diagonal fun j ↦ (sd j : ℂ)
    let Rmat : Mat4 := diagonal fun j ↦ (r j : ℂ)
    let Jmat : Mat4 := diagonal fun j ↦ (q j : ℂ)
    let Δmat : Mat4 := diagonal fun j ↦ ((d j * s j + r j ^ 2 : ℝ) : ℂ)
    let X : Mat4 := Dhalf * M * Dhalf + Rmat
    X * X + Complex.I • (X * (-Jmat) - (-Jmat) * X) = Δmat := by
  intro t d sd r q s Dhalf Rmat Jmat Δmat X
  let Dt : Mat4 := diagonal fun j ↦ ((t j : ℝ) : ℂ)
  let Dtinv : Mat4 := diagonal fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)
  let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
  change (α • Dt + a • M)ᴴ * (α • Dt + a • M) +
    (β • Pinv + b • (Pinv * M))ᴴ * (β • Pinv + b • (Pinv * M)) =
    (c₀ : ℂ) • (1 : Mat4) + (c₁ : ℂ) • Dt + (c₂ : ℂ) • M at hmaster
  have ht_pos : ∀ j, 0 < t j := fun j ↦ sq_pos_of_pos (hp j)
  have hd_pos : ∀ j, 0 < d j := fun j ↦ by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr ha))
        (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (ht_pos j).le))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hb)) (inv_pos.mpr (ht_pos j)))
  have hsd_sq : ∀ j, sd j ^ 2 = d j := fun j ↦ Real.sq_sqrt (hd_pos j).le
  have hDt_h : Dtᴴ = Dt := diagonal_conjTranspose_ofReal t
  have hDtinv_h : Dtinvᴴ = Dtinv := diagonal_conjTranspose_ofReal fun j ↦ (t j)⁻¹
  have hPinv_h : Pinvᴴ = Pinv := diagonal_conjTranspose_ofReal fun j ↦ (p j)⁻¹
  have hPinv2 : Pinv * Pinv = Dtinv := by
    simp only [Pinv, Dtinv, t, diagonal_mul_diagonal, sq, Complex.ofReal_mul, mul_inv]
  have hR_h : Rmatᴴ = Rmat := diagonal_conjTranspose_ofReal r
  have hJ_h : Jmatᴴ = Jmat := diagonal_conjTranspose_ofReal q
  let Dmat : Mat4 := diagonal fun j ↦ (d j : ℂ)
  have hDhalf_sq : Dhalf * Dhalf = Dmat := by
    simp only [Dhalf, Dmat, diagonal_mul_diagonal]
    congr 1; funext j; rw [← Complex.ofReal_mul, ← sq, hsd_sq]
  have hnormC : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let Z : Mat4 := Rmat + Complex.I • Jmat
  let Smat : Mat4 := diagonal fun j ↦ (s j : ℂ)
  have hZ_eq : Z = (star α * a) • Dt + (star β * b) • Dtinv -
      ((c₂ / 2 : ℝ) : ℂ) • (1 : Mat4) := by
    ext i j; by_cases hij : i = j
    · subst hij
      have h1 : ((star α * a).re : ℂ) + Complex.I * ((star α * a).im : ℂ) = star α * a := by
        rw [mul_comm Complex.I]; exact Complex.re_add_im (star α * a)
      have h2 : ((star β * b).re : ℂ) + Complex.I * ((star β * b).im : ℂ) = star β * b := by
        rw [mul_comm Complex.I]; exact Complex.re_add_im (star β * b)
      simp only [Z, Rmat, Jmat, Dt, Dtinv, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        diagonal_apply_eq, one_apply_eq, smul_eq_mul, mul_one, r, q, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv]
      linear_combination (t i : ℂ) * h1 + ((t i : ℂ)⁻¹) * h2
    · simp [Z, Rmat, Jmat, Dt, Dtinv, diagonal_apply_ne _ hij, one_apply_ne hij]
  have hZh_eq : Zᴴ = Rmat - Complex.I • Jmat := by
    simp only [Z, conjTranspose_add, conjTranspose_smul, hR_h, hJ_h, Complex.star_def,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hZh_alt : Zᴴ = (star a * α) • Dt + (star b * β) • Dtinv -
      ((c₂ / 2 : ℝ) : ℂ) • (1 : Mat4) := by
    rw [hZ_eq]
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, hDt_h, hDtinv_h,
      conjTranspose_one, star_mul', star_star]
    simp only [Complex.star_def, Complex.conj_ofReal, mul_comm α, mul_comm β]
  have hquad_eq : M * Dmat * M + Z * M + M * Zᴴ = Smat := by
    have hD_exp : Dmat = ((‖a‖ ^ 2 : ℝ) : ℂ) • (1 : Mat4) + ((‖b‖ ^ 2 : ℝ) : ℂ) • Dtinv := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Dmat, Dtinv, d]
      · simp [Dmat, Dtinv, diagonal_apply_ne _ hij, one_apply_ne hij]
    have hS_exp : Smat = (c₀ : ℂ) • (1 : Mat4) + (c₁ : ℂ) • Dt -
        ((‖α‖ ^ 2 : ℝ) : ℂ) • (Dt * Dt) - ((‖β‖ ^ 2 : ℝ) : ℂ) • Dtinv := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Smat, Dt, Dtinv, s, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          diagonal_apply_eq, one_apply_eq, diagonal_mul_diagonal, smul_eq_mul, mul_one,
          Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]; ring
      · simp [Smat, Dt, Dtinv, diagonal_apply_ne _ hij, one_apply_ne hij, diagonal_mul_diagonal]
    have hU'sq : (α • Dt + a • M)ᴴ * (α • Dt + a • M) =
        ((‖α‖ ^ 2 : ℝ) : ℂ) • (Dt * Dt) + (star α * a) • (Dt * M) +
        (star a * α) • (M * Dt) + ((‖a‖ ^ 2 : ℝ) : ℂ) • (M * M) := by
      simp only [conjTranspose_add, conjTranspose_smul, hDt_h, hMh, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, ← hnormC]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hV'sq : (β • Pinv + b • (Pinv * M))ᴴ * (β • Pinv + b • (Pinv * M)) =
        ((‖β‖ ^ 2 : ℝ) : ℂ) • Dtinv + (star β * b) • (Dtinv * M) +
        (star b * β) • (M * Dtinv) + ((‖b‖ ^ 2 : ℝ) : ℂ) • (M * Dtinv * M) := by
      simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_mul, hPinv_h, hMh,
        Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ← hnormC]
      have h1 : Pinv * (Pinv * M) = Dtinv * M := by rw [← Matrix.mul_assoc, hPinv2]
      have h2 : M * Pinv * Pinv = M * Dtinv := by rw [Matrix.mul_assoc, hPinv2]
      have h3 : M * Pinv * (Pinv * M) = M * Dtinv * M := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pinv Pinv, hPinv2, ← Matrix.mul_assoc]
      rw [hPinv2, h1, h2, h3]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hMDM : M * Dmat * M = ((‖a‖ ^ 2 : ℝ) : ℂ) • (M * M) +
        ((‖b‖ ^ 2 : ℝ) : ℂ) • (M * Dtinv * M) := by
      rw [hD_exp]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hU'sq, hV'sq] at hmaster
    rw [hMDM, hZh_alt, hZ_eq, hS_exp]
    ext i j
    have hij := congrFun (congrFun hmaster i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      at hij ⊢
    linear_combination hij
  have hdiag_comm : ∀ f g : Fin 4 → ℂ, diagonal f * diagonal g = diagonal g * diagonal f :=
    fun f g ↦ by simp only [diagonal_mul_diagonal]; congr 1; funext j; ring
  have hDR : Dhalf * Rmat = Rmat * Dhalf := hdiag_comm _ _
  have hDJ : Dhalf * Jmat = Jmat * Dhalf := hdiag_comm _ _
  have hDZ : Dhalf * Z = Z * Dhalf := by
    simp only [Z, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hDR, hDJ]
  have hDZh : Dhalf * Zᴴ = Zᴴ * Dhalf := by
    rw [hZh_eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hDR, hDJ]
  have hDS : Dhalf * Smat * Dhalf = diagonal fun j ↦ ((d j * s j : ℝ) : ℂ) := by
    simp only [Dhalf, Smat, diagonal_mul_diagonal]
    congr 1; funext j; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_right_comm, ← sq,
      hsd_sq]
  let Mtilde : Mat4 := Dhalf * M * Dhalf
  have hMtilde_eq : Mtilde * Mtilde + Z * Mtilde + Mtilde * Zᴴ =
      diagonal fun j ↦ ((d j * s j : ℝ) : ℂ) := by
    have hconj := congrArg (fun Y ↦ Dhalf * Y * Dhalf) hquad_eq
    rw [hDS] at hconj
    have hterm1 : Dhalf * (M * Dmat * M) * Dhalf = Mtilde * Mtilde := by
      rw [← hDhalf_sq]; simp only [Mtilde, Matrix.mul_assoc]
    have hterm2 : Dhalf * (Z * M) * Dhalf = Z * Mtilde := by
      calc Dhalf * (Z * M) * Dhalf = (Dhalf * Z) * M * Dhalf := by simp only [Matrix.mul_assoc]
        _ = (Z * Dhalf) * M * Dhalf := by rw [hDZ]
        _ = Z * Mtilde := by simp only [Mtilde, Matrix.mul_assoc]
    have hterm3 : Dhalf * (M * Zᴴ) * Dhalf = Mtilde * Zᴴ := by
      calc Dhalf * (M * Zᴴ) * Dhalf = Dhalf * M * (Zᴴ * Dhalf) := by simp only [Matrix.mul_assoc]
        _ = Dhalf * M * (Dhalf * Zᴴ) := by rw [← hDZh]
        _ = Mtilde * Zᴴ := by simp only [Mtilde, Matrix.mul_assoc]
    have hsum : Dhalf * (M * Dmat * M + Z * M + M * Zᴴ) * Dhalf =
        Mtilde * Mtilde + Z * Mtilde + Mtilde * Zᴴ := by
      simp only [Matrix.mul_add, Matrix.add_mul, hterm1, hterm2, hterm3]
    exact hsum.symm.trans hconj
  have hRJ : Rmat * Jmat = Jmat * Rmat := hdiag_comm _ _
  have hΔ_eq : Δmat = diagonal (fun j ↦ ((d j * s j : ℝ) : ℂ)) + Rmat * Rmat := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Δmat, Rmat, diagonal_mul_diagonal, sq]
    · simp [Δmat, Rmat, diagonal_mul_diagonal, diagonal_apply_ne _ hij]
  rw [hΔ_eq, ← hMtilde_eq]
  have hX_def : X = Mtilde + Rmat := rfl
  rw [hX_def, hZh_eq]
  simp only [Z, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, hRJ]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem weighted_scalar_square_eigenvector_or_diagonal
    {t sd : Fin 4 → ℝ} (ht_pos : ∀ j, 0 < t j) (hsd_pos : ∀ j, 0 < sd j)
    {M : Mat4} {α β a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) {c₀ c₁ c₂ : ℝ}
    (hsd_sq : ∀ j, sd j ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 * (t j)⁻¹)
    (hAC : (‖a‖ ^ 2 * c₁ - ‖b‖ ^ 2 * ‖α‖ ^ 2 - c₂ * (star α * a).re = 0) ∧
      (‖b‖ ^ 2 * c₀ - ‖a‖ ^ 2 * ‖β‖ ^ 2 - c₂ * (star β * b).re = 0))
    (hY : (star α * a).im = 0 ∧ (star β * b).im = 0)
    (hXsq_B0 :
      let Dhalf : Mat4 := diagonal fun j ↦ (sd j : ℂ)
      let Rmat : Mat4 := diagonal fun j ↦
        (((star α * a).re * t j + (star β * b).re * (t j)⁻¹ - c₂ / 2 : ℝ) : ℂ)
      let X : Mat4 := Dhalf * M * Dhalf + Rmat
      let B₀ : ℝ := ‖a‖ ^ 2 * c₀ + ‖b‖ ^ 2 * c₁ +
        2 * ((star α * a).re * (star β * b).re + (star α * a).im * (star β * b).im) + c₂ ^ 2 / 4
      X * X = (B₀ : ℂ) • (1 : Mat4)) :
    let Dt : Mat4 := diagonal fun j ↦ (t j : ℂ)
    let Dtinv : Mat4 := diagonal fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)
    (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ ∃ μ ν : ℂ, (α • Dt + a • M) *ᵥ v = μ • v ∧
       (β • Dtinv + b • (Dtinv * M)) *ᵥ v = ν • v) ∨
      (∀ i j : Fin 4, i ≠ j → M i j = 0) := by
  let Dt : Mat4 := diagonal fun j ↦ (t j : ℂ)
  let Dtinv : Mat4 := diagonal fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)
  have hDtinvDt : Dtinv * Dt = 1 := diagonal_inv_mul_ofReal fun j ↦ (ht_pos j).ne'
  let d : Fin 4 → ℝ := fun j ↦ ‖a‖ ^ 2 + ‖b‖ ^ 2 * (t j)⁻¹
  let x₁ : ℝ := (star α * a).re; let y₁ : ℝ := (star α * a).im
  let x₂ : ℝ := (star β * b).re; let y₂ : ℝ := (star β * b).im
  let r : Fin 4 → ℝ := fun j ↦ x₁ * t j + x₂ * (t j)⁻¹ - c₂ / 2
  let Dhalf : Mat4 := diagonal fun j ↦ (sd j : ℂ)
  let Rmat : Mat4 := diagonal fun j ↦ (r j : ℂ)
  let X : Mat4 := Dhalf * M * Dhalf + Rmat
  let A : ℝ := ‖a‖ ^ 2 * c₁ - ‖b‖ ^ 2 * ‖α‖ ^ 2 - c₂ * x₁
  let B₀ : ℝ := ‖a‖ ^ 2 * c₀ + ‖b‖ ^ 2 * c₁ + 2 * (x₁ * x₂ + y₁ * y₂) + c₂ ^ 2 / 4
  let C : ℝ := ‖b‖ ^ 2 * c₀ - ‖a‖ ^ 2 * ‖β‖ ^ 2 - c₂ * x₂
  change A = 0 ∧ C = 0 at hAC
  change y₁ = 0 ∧ y₂ = 0 at hY
  change X * X = (B₀ : ℂ) • (1 : Mat4) at hXsq_B0
  have hnormC : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  by_cases ha0 : a = 0
  · have hbne : b ≠ 0 := hab.resolve_left (not_not.mpr ha0)
    have hα0 : α = 0 := by
      have hA0 : A = 0 := hAC.1
      simp only [A, ha0, norm_zero, zero_pow two_ne_zero, zero_mul, zero_sub, x₁, mul_zero,
        Complex.zero_re, mul_zero, sub_zero, neg_eq_zero, mul_eq_zero] at hA0
      have hbn : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hbne)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hA0.resolve_left hbn))
    obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue
      (β • Dtinv + b • (Dtinv * M)).mulVecLin
    obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
    exact Or.inl ⟨v, hv.2, 0, ν, by simp [hα0, ha0], hv.apply_eq_smul⟩
  · by_cases hb0 : b = 0
    · have hβ0 : β = 0 := by
        have hC0 : C = 0 := hAC.2
        simp only [C, hb0, norm_zero, zero_pow two_ne_zero, zero_mul, zero_sub, x₂, mul_zero,
          Complex.zero_re, mul_zero, sub_zero, neg_eq_zero, mul_eq_zero] at hC0
        have han : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hC0.resolve_left han))
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (α • Dt + a • M).mulVecLin
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      exact Or.inl ⟨v, hv.2, μ, 0, hv.apply_eq_smul, by simp [hβ0, hb0]⟩
    · -- Both a ≠ 0 and b ≠ 0: α = u a, β = w b, B₀ = r₀² exact square!
      have han_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
      have hbn_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb0)
      let u : ℝ := x₁ / ‖a‖ ^ 2
      let w : ℝ := x₂ / ‖b‖ ^ 2
      have hα_eq : α = (u : ℂ) * a := by
        have h1 : star α * a = (x₁ : ℂ) :=
          Complex.ext rfl (by rw [Complex.ofReal_im]; exact hY.1)
        have h2 : star a * α = (x₁ : ℂ) := by
          have := congrArg star h1; simpa [star_mul', mul_comm] using this
        have h3 : star a * α = star a * ((u : ℂ) * a) := by
          rw [h2, mul_left_comm, hnormC a]
          simp only [u, Complex.ofReal_div]
          rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr han_pos.ne')]
        exact mul_left_cancel₀ (star_ne_zero.mpr ha0) h3
      have hβ_eq : β = (w : ℂ) * b := by
        have h1 : star β * b = (x₂ : ℂ) :=
          Complex.ext rfl (by rw [Complex.ofReal_im]; exact hY.2)
        have h2 : star b * β = (x₂ : ℂ) := by
          have := congrArg star h1; simpa [star_mul', mul_comm] using this
        have h3 : star b * β = star b * ((w : ℂ) * b) := by
          rw [h2, mul_left_comm, hnormC b]
          simp only [w, Complex.ofReal_div]
          rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hbn_pos.ne')]
        exact mul_left_cancel₀ (star_ne_zero.mpr hb0) h3
      have hx₁_eq : x₁ = u * ‖a‖ ^ 2 := by simp only [u]; field_simp [han_pos.ne']
      have hx₂_eq : x₂ = w * ‖b‖ ^ 2 := by simp only [w]; field_simp [hbn_pos.ne']
      have hαn : ‖α‖ ^ 2 = u ^ 2 * ‖a‖ ^ 2 := by
        rw [hα_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hβn : ‖β‖ ^ 2 = w ^ 2 * ‖b‖ ^ 2 := by
        rw [hβ_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hc₁_eq : c₁ = ‖b‖ ^ 2 * u ^ 2 + c₂ * u := by
        have hA0 : A = 0 := hAC.1
        simp only [A, hαn, hx₁_eq] at hA0
        have : ‖a‖ ^ 2 * (c₁ - (‖b‖ ^ 2 * u ^ 2 + c₂ * u)) = 0 := by linear_combination hA0
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left han_pos.ne')
      have hc₀_eq : c₀ = ‖a‖ ^ 2 * w ^ 2 + c₂ * w := by
        have hC0 : C = 0 := hAC.2
        simp only [C, hβn, hx₂_eq] at hC0
        have : ‖b‖ ^ 2 * (c₀ - (‖a‖ ^ 2 * w ^ 2 + c₂ * w)) = 0 := by linear_combination hC0
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hbn_pos.ne')
      let r₀ : ℝ := ‖a‖ ^ 2 * w + ‖b‖ ^ 2 * u + c₂ / 2
      have hB₀_sq : B₀ = r₀ ^ 2 := by
        simp only [B₀, r₀, hc₀_eq, hc₁_eq, hx₁_eq, hx₂_eq, hY.1, hY.2]; ring
      have hXplus : X + (r₀ : ℂ) • (1 : Mat4) =
          Dhalf * (M + (u : ℂ) • Dt + (w : ℂ) • (1 : Mat4)) * Dhalf := by
        have hdiag : Rmat + (r₀ : ℂ) • (1 : Mat4) =
            Dhalf * ((u : ℂ) • Dt + (w : ℂ) • (1 : Mat4)) * Dhalf := by
          ext i j; by_cases hij : i = j
          · subst hij
            have hti : t i ≠ 0 := (ht_pos i).ne'
            have hr_eq : r i + r₀ = d i * (u * t i + w) := by
              simp only [r, r₀, d, hx₁_eq, hx₂_eq]; field_simp [hti]; ring
            simp only [Rmat, Dhalf, Dt, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq,
              one_apply_eq, diagonal_mul, mul_diagonal, smul_eq_mul, mul_one]
            rw [← Complex.ofReal_add, hr_eq, ← (show sd i ^ 2 = d i from hsd_sq i)]
            push_cast; ring
          · simp [Rmat, Dhalf, Dt, diagonal_mul, mul_diagonal, diagonal_apply_ne _ hij,
              one_apply_ne hij]
        calc X + (r₀ : ℂ) • (1 : Mat4)
            = Dhalf * M * Dhalf + (Rmat + (r₀ : ℂ) • (1 : Mat4)) := by simp only [X, add_assoc]
          _ = Dhalf * M * Dhalf + Dhalf * ((u : ℂ) • Dt + (w : ℂ) • (1 : Mat4)) * Dhalf := by
              rw [hdiag]
          _ = Dhalf * (M + (u : ℂ) • Dt + (w : ℂ) • (1 : Mat4)) * Dhalf := by
              simp only [Matrix.mul_add, Matrix.add_mul, add_assoc]
      have hfac : (X - (r₀ : ℂ) • (1 : Mat4)) * (X + (r₀ : ℂ) • (1 : Mat4)) = 0 := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.one_mul, Matrix.mul_one, hXsq_B0, hB₀_sq, Complex.ofReal_pow]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul]
        ring
      by_cases hsing : ∃ z : Fin 4 → ℂ, z ≠ 0 ∧ (X + (r₀ : ℂ) • (1 : Mat4)) *ᵥ z = 0
      · obtain ⟨z, hzne, hz0⟩ := hsing
        let v : Fin 4 → ℂ := Dhalf *ᵥ z
        have hvne : v ≠ 0 := fun h0 ↦ hzne <| funext fun j ↦ by
          have hj := congrFun h0 j
          simp only [v, Dhalf, mulVec_diagonal, Pi.zero_apply] at hj
          exact (mul_eq_zero.mp hj).resolve_left (Complex.ofReal_ne_zero.mpr (hsd_pos j).ne')
        have hMv_eq : (M + (u : ℂ) • Dt + (w : ℂ) • (1 : Mat4)) *ᵥ v = 0 := by
          rw [hXplus, ← mulVec_mulVec, ← mulVec_mulVec] at hz0
          ext j; have hj := congrFun hz0 j
          simp only [Dhalf, mulVec_diagonal, Pi.zero_apply] at hj
          exact (mul_eq_zero.mp hj).resolve_left (Complex.ofReal_ne_zero.mpr (hsd_pos j).ne')
        have hMv : M *ᵥ v = -((u : ℂ) • (Dt *ᵥ v)) - (w : ℂ) • v := by
          ext j; have hj := congrFun hMv_eq j
          simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply,
            Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
          linear_combination hj
        have hUv : (α • Dt + a • M) *ᵥ v = (-(a * (w : ℂ))) • v := by
          rw [hα_eq, add_mulVec, smul_mulVec, smul_mulVec, hMv]
          ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
            smul_eq_mul]; ring
        have hVv : (β • Dtinv + b • (Dtinv * M)) *ᵥ v = (-(b * (u : ℂ))) • v := by
          rw [hβ_eq, add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, hMv]
          simp only [mulVec_sub, mulVec_neg, mulVec_smul, mulVec_mulVec, hDtinvDt, one_mulVec]
          ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
            smul_eq_mul]; ring
        exact Or.inl ⟨v, hvne, _, _, hUv, hVv⟩
      · push Not at hsing
        have hker0 : LinearMap.ker (X + (r₀ : ℂ) • (1 : Mat4)).mulVecLin = ⊥ := by
          rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]
          by_contra hzne; exact hsing z hzne hz
        have hsurj : Function.Surjective (X + (r₀ : ℂ) • (1 : Mat4)).mulVecLin :=
          LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by
            have hrn := LinearMap.finrank_range_add_finrank_ker
              (X + (r₀ : ℂ) • (1 : Mat4)).mulVecLin
            rw [hker0, finrank_bot, add_zero] at hrn; exact hrn))
        have hX_eq_r0 : X = (r₀ : ℂ) • (1 : Mat4) := by
          have hsub0 : X - (r₀ : ℂ) • (1 : Mat4) = 0 := by
            ext i j
            obtain ⟨z, hz⟩ := hsurj (Pi.single j (1 : ℂ))
            have hmv : (X - (r₀ : ℂ) • (1 : Mat4)) *ᵥ Pi.single j (1 : ℂ) = 0 := by
              rw [← hz, mulVecLin_apply, mulVec_mulVec, hfac, zero_mulVec]
            simpa [mulVec_single_one] using congrFun hmv i
          exact sub_eq_zero.mp hsub0
        have hMdiag : ∀ i j : Fin 4, i ≠ j → M i j = 0 := fun i j hij ↦ by
          have h1 := congrFun (congrFun hX_eq_r0 i) j
          simp only [X, Dhalf, Rmat, Matrix.add_apply, Matrix.smul_apply, diagonal_mul,
            mul_diagonal, diagonal_apply_ne _ hij, one_apply_ne hij, add_zero, smul_eq_mul,
            mul_zero] at h1
          have h2 := (mul_eq_zero.mp h1).resolve_right
            (Complex.ofReal_ne_zero.mpr (hsd_pos j).ne')
          exact (mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr (hsd_pos i).ne')
        exact Or.inr hMdiag

/-- **Weighted-master closure for non-scalar \(\dim K = 3, \dim T \le 3\) at \((8, 4)\).**
No Hermitian \(M\) linearly independent of \(\{I_4, \operatorname{diag}(p_j^2)\}\) whose
span avoids ranks \(1\) and \(2\) can satisfy the shifted diagonal-weight Gram equation
without admitting a common eigenvector of \((\alpha P^2 + a M, \beta P^{-2} + b P^{-2} M)\). -/
theorem not_nonscalar_weighted_master_of_eq_eight_four {p : Fin 4 → ℝ} (hp : ∀ j, 0 < p j)
    (hp_inj : Function.Injective p) {M : Mat4} (hMh : Mᴴ = M)
    {α β a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) {c₀ c₁ c₂ : ℝ}
    (hli : LinearIndependent ℂ ![(1 : Mat4), diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ), M])
    (hno2 : ∀ x y z : ℂ,
      x • (1 : Mat4) + y • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) + z • M ≠ 0 →
      3 ≤ (x • (1 : Mat4) + y • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) + z • M).rank)
    (hno_common : ∀ v : Fin 4 → ℂ, v ≠ 0 → ∀ μ ν : ℂ,
      ¬ ((α • diagonal (fun j ↦ ((p j ^ 2 : ℝ) : ℂ)) + a • M) *ᵥ v = μ • v ∧
         (β • diagonal (fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)) +
           b • (diagonal (fun j ↦ (((p j ^ 2)⁻¹ : ℝ) : ℂ)) * M)) *ᵥ v = ν • v))
    (hmaster :
      let Dt : Mat4 := diagonal fun j ↦ ((p j ^ 2 : ℝ) : ℂ)
      let Pinv : Mat4 := diagonal fun j ↦ (((p j)⁻¹ : ℝ) : ℂ)
      (α • Dt + a • M)ᴴ * (α • Dt + a • M) +
        (β • Pinv + b • (Pinv * M))ᴴ * (β • Pinv + b • (Pinv * M)) =
        (c₀ : ℂ) • (1 : Mat4) + (c₁ : ℂ) • Dt + (c₂ : ℂ) • M) : False := by
  let t : Fin 4 → ℝ := fun j ↦ p j ^ 2
  have ht_pos : ∀ j, 0 < t j := fun j ↦ sq_pos_of_pos (hp j)
  have ht_inj : Function.Injective t := fun i j hij ↦ hp_inj (by
    dsimp only [t] at hij; nlinarith [hp i, hp j])
  let Dt : Mat4 := diagonal fun j ↦ ((t j : ℝ) : ℂ)
  let Dtinv : Mat4 := diagonal fun j ↦ (((t j)⁻¹ : ℝ) : ℂ)
  let d : Fin 4 → ℝ := fun j ↦ ‖a‖ ^ 2 + ‖b‖ ^ 2 * (t j)⁻¹
  have hd_pos : ∀ j, 0 < d j := fun j ↦ by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr ha))
        (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (ht_pos j).le))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hb)) (inv_pos.mpr (ht_pos j)))
  let sd : Fin 4 → ℝ := fun j ↦ Real.sqrt (d j)
  have hsd_pos : ∀ j, 0 < sd j := fun j ↦ Real.sqrt_pos.mpr (hd_pos j)
  have hsd_sq : ∀ j, sd j ^ 2 = d j := fun j ↦ Real.sq_sqrt (hd_pos j).le
  let x₁ : ℝ := (star α * a).re; let y₁ : ℝ := (star α * a).im
  let x₂ : ℝ := (star β * b).re; let y₂ : ℝ := (star β * b).im
  let r : Fin 4 → ℝ := fun j ↦ x₁ * t j + x₂ * (t j)⁻¹ - c₂ / 2
  let q : Fin 4 → ℝ := fun j ↦ y₁ * t j + y₂ * (t j)⁻¹
  let s : Fin 4 → ℝ := fun j ↦ c₀ + c₁ * t j - ‖α‖ ^ 2 * t j ^ 2 - ‖β‖ ^ 2 * (t j)⁻¹
  let Dhalf : Mat4 := diagonal fun j ↦ (sd j : ℂ)
  let Rmat : Mat4 := diagonal fun j ↦ (r j : ℂ)
  let Jmat : Mat4 := diagonal fun j ↦ (q j : ℂ)
  let Δmat : Mat4 := diagonal fun j ↦ ((d j * s j + r j ^ 2 : ℝ) : ℂ)
  let X : Mat4 := Dhalf * M * Dhalf + Rmat
  have hDhalf_h : Dhalfᴴ = Dhalf := diagonal_conjTranspose_ofReal sd
  have hR_h : Rmatᴴ = Rmat := diagonal_conjTranspose_ofReal r
  have hJ_h : Jmatᴴ = Jmat := diagonal_conjTranspose_ofReal q
  have hX_h : Xᴴ = X := by
    simp only [X, conjTranspose_add, conjTranspose_mul, hDhalf_h, hMh, hR_h, Matrix.mul_assoc]
  have hnormC : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hX_master : X * X + Complex.I • (X * (-Jmat) - (-Jmat) * X) = Δmat :=
    weighted_master_eq_X_add_I_comm hp hMh hab hmaster
  have hΔJ : Δmat * (-Jmat) = (-Jmat) * Δmat := by
    simp only [Matrix.mul_neg, Matrix.neg_mul, Δmat, Jmat, diagonal_mul_diagonal]
    congr 2; funext j; ring
  have hnegJ_h : (-Jmat)ᴴ = -Jmat := by simp [hJ_h]
  obtain ⟨hXnegJ, hXsq⟩ := commute_and_sq_eq_of_add_I_comm_eq_diag hX_h hnegJ_h hΔJ hX_master
  have hXJ : X * Jmat = Jmat * X := by
    simpa only [Matrix.mul_neg, Matrix.neg_mul, neg_inj] using hXnegJ
  -- Compute F = X² + J² = diag(A t_j + B₀ + C t_j⁻¹)
  let A : ℝ := ‖a‖ ^ 2 * c₁ - ‖b‖ ^ 2 * ‖α‖ ^ 2 - c₂ * x₁
  let B₀ : ℝ := ‖a‖ ^ 2 * c₀ + ‖b‖ ^ 2 * c₁ + 2 * (x₁ * x₂ + y₁ * y₂) + c₂ ^ 2 / 4
  let C : ℝ := ‖b‖ ^ 2 * c₀ - ‖a‖ ^ 2 * ‖β‖ ^ 2 - c₂ * x₂
  let f : Fin 4 → ℝ := fun j ↦ A * t j + B₀ + C * (t j)⁻¹
  have hf_eq : ∀ j : Fin 4, d j * s j + r j ^ 2 + q j ^ 2 = f j := fun j ↦ by
    have hxy1 : x₁ ^ 2 + y₁ ^ 2 = ‖α‖ ^ 2 * ‖a‖ ^ 2 := by
      have h1 : x₁ ^ 2 + y₁ ^ 2 = ‖star α * a‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x₁, y₁, sq]
      rw [h1, norm_mul, norm_star, mul_pow]
    have hxy2 : x₂ ^ 2 + y₂ ^ 2 = ‖β‖ ^ 2 * ‖b‖ ^ 2 := by
      have h2 : x₂ ^ 2 + y₂ ^ 2 = ‖star β * b‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x₂, y₂, sq]
      rw [h2, norm_mul, norm_star, mul_pow]
    have htj : t j ≠ 0 := (ht_pos j).ne'
    simp only [d, s, r, q, f, A, B₀, C]
    field_simp [htj]
    linear_combination 16 * (t j ^ 4 * hxy1 + hxy2)
  let Fmat : Mat4 := diagonal fun j ↦ (f j : ℂ)
  have hF_eq : Fmat = X * X + Jmat * Jmat := by
    rw [hXsq]; ext i j; by_cases hij : i = j
    · subst hij
      simp only [Fmat, Δmat, Jmat, Matrix.add_apply, diagonal_apply_eq, diagonal_mul_diagonal,
        ← hf_eq, Complex.ofReal_add, Complex.ofReal_pow]; ring
    · simp [Fmat, Δmat, Jmat, diagonal_mul_diagonal, diagonal_apply_ne _ hij]
  have hXF : X * Fmat = Fmat * X := by
    calc X * Fmat = X * (X * X) + X * (Jmat * Jmat) := by rw [hF_eq, Matrix.mul_add]
      _ = (X * X) * X + (Jmat * Jmat) * X := by
          rw [Matrix.mul_assoc X X X, ← Matrix.mul_assoc X Jmat, hXJ, Matrix.mul_assoc, hXJ,
            ← Matrix.mul_assoc Jmat Jmat X]
      _ = Fmat * X := by rw [hF_eq]; exact (Matrix.add_mul (X * X) (Jmat * Jmat) X).symm
  have hM_zero_of_comm : ∀ g : Fin 4 → ℝ,
      X * diagonal (fun j ↦ (g j : ℂ)) = diagonal (fun j ↦ (g j : ℂ)) * X →
      ∀ i j : Fin 4, g i ≠ g j → M i j = 0 := fun g hXg i j hgij ↦ by
    have hij := congrFun (congrFun hXg i) j
    simp only [mul_diagonal, diagonal_mul] at hij
    have hXij : X i j = (sd i : ℂ) * M i j * (sd j : ℂ) := by
      have hne : i ≠ j := fun h ↦ hgij (h ▸ rfl)
      simp [X, Dhalf, Rmat, diagonal_mul, mul_diagonal, diagonal_apply_ne _ hne]
    rw [hXij] at hij
    have hsub : (((g j - g i : ℝ) : ℂ)) * ((sd i : ℂ) * M i j * (sd j : ℂ)) = 0 := by
      rw [Complex.ofReal_sub]; linear_combination hij
    have hprod := (mul_eq_zero.mp hsub).resolve_left
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hgij.symm))
    have h1 := (mul_eq_zero.mp hprod).resolve_right (Complex.ofReal_ne_zero.mpr (hsd_pos j).ne')
    exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr (hsd_pos i).ne')
  have hkill_part : ∀ (a₀ b₀ c₀' d₀ : Fin 4),
      a₀ ≠ b₀ → a₀ ≠ c₀' → a₀ ≠ d₀ → b₀ ≠ c₀' → b₀ ≠ d₀ → c₀' ≠ d₀ →
      (∀ i j : Fin 4,
        ((i = a₀ ∨ i = b₀) ∧ (j = c₀' ∨ j = d₀)) ∨ ((i = c₀' ∨ i = d₀) ∧ (j = a₀ ∨ j = b₀)) →
          M i j = 0) → False := fun a₀ b₀ c₀' d₀ hab' hac' had' hbc' hbd' hcd' hM0 ↦ by
    obtain ⟨x, y, z, hne, hrk⟩ := exists_rank_le_two_of_two_blockDiag_two_two (A := Dt) (B := M)
      hab' hac' had' hbc' hbd' hcd' hli
      (fun i j hij ↦ diagonal_apply_ne _ fun h ↦ by
        rcases hij with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
          first | exact absurd h (by assumption) | exact absurd h.symm (by assumption)) hM0
    have hge3 := hno2 x y z hne
    change 3 ≤ (x • (1 : Mat4) + y • Dt + z • M).rank at hge3
    omega
  by_cases hAC : A ≠ 0 ∨ C ≠ 0
  · obtain ⟨a₀, b₀, c₀', d₀, hab', hac', had', hbc', hbd', hcd', hsep⟩ :=
      exists_two_two_partition_of_fiber_le_two f (laurent_fiber_le_two ht_pos ht_inj hAC)
    exact hkill_part a₀ b₀ c₀' d₀ hab' hac' had' hbc' hbd' hcd' fun i j hij ↦
      hM_zero_of_comm f hXF i j (hsep i j hij)
  · push Not at hAC
    by_cases hY : y₁ ≠ 0 ∨ y₂ ≠ 0
    · have hq_eq : q = fun j ↦ y₁ * t j + 0 + y₂ * (t j)⁻¹ := by funext j; simp [q]
      obtain ⟨a₀, b₀, c₀', d₀, hab', hac', had', hbc', hbd', hcd', hsep⟩ :=
        exists_two_two_partition_of_fiber_le_two q (by
          rw [hq_eq]; exact laurent_fiber_le_two ht_pos ht_inj hY)
      exact hkill_part a₀ b₀ c₀' d₀ hab' hac' had' hbc' hbd' hcd' fun i j hij ↦
        hM_zero_of_comm q hXJ i j (hsep i j hij)
    · push Not at hY
      -- Degenerate vanishing case: A = C = y₁ = y₂ = 0 ⇒ X² = B₀ I₄ = r₀² I₄
      have hJ0 : Jmat = 0 := by ext i j; by_cases hij : i = j <;> simp [Jmat, q, hY.1, hY.2, hij]
      have hXsq_B0 : X * X = (B₀ : ℂ) • (1 : Mat4) := by
        have h1 : X * X = Fmat := by rw [hF_eq, hJ0, mul_zero, add_zero]
        rw [h1]; ext i j; by_cases hij : i = j
        · subst hij; simp [Fmat, f, hAC.1, hAC.2]
        · simp [Fmat, diagonal_apply_ne _ hij, one_apply_ne hij]
      rcases weighted_scalar_square_eigenvector_or_diagonal ht_pos hsd_pos hab
          hsd_sq hAC hY hXsq_B0 with ⟨v, hv, μ, ν, hUv, hVv⟩ | hMdiag
      · exact hno_common v hv μ ν ⟨hUv, hVv⟩
      · exact hkill_part 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) fun i j hij ↦ hMdiag i j (by
            rcases hij with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> decide)

end Kraus

end
