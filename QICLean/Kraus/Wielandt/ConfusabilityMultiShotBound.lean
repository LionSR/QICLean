/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Kraus.Wielandt.ConfusabilitySpan
public import QICLean.Kraus.Wielandt.ConfusabilityHigherCodim
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Multi-shot zero-error capacity vanishing from rectangular determinantal compression

This file applies the rectangular two-sided rank-nullity identity
(`Kraus.finrank_map_add_finrank_inf_range_rect_eq`) and sharp rectangular determinantal
compression (`Kraus.finrank_le_mul_sub_of_le_range_rectTwoSidedMul`), both in
`QICLean/Kraus/Wielandt/ConfusabilityDeterminantalBound.lean`, to rectangular reshapings
\(X, Y \in M_{D \times D^k}(\mathbb{C})\) of \((k + 1)\)-copy orthogonal pure states, yielding
an inductive multi-shot obstruction for any positivity-improving finite Kraus family \(K\) on
\(M_D(\mathbb{C})\) (without assuming trace preservation):

1. **Inductive multi-shot witness bounds:** if \(E_K\) is positivity-improving, admits no
   \(k\)-shot zero-error bit, and admits a \((k + 1)\)-shot zero-error bit, then reshaping the
   \((k + 1)\)-copy orthogonal vectors along the first tensor factor yields nonzero
   \(X, Y \in M_{D \times D^k}(\mathbb{C})\) whose ranks \(x = \operatorname{rank}(X)\) and
   \(y = \operatorname{rank}(Y)\) satisfy \(xy \le (x - 1)(y - 1) + (x - 2)(y - 2)\),
   \(x, y \ge 4\), \(\max(x, y) \ge 5\), \(x + y \ge 10\), \(xy \ge 25\), and
   \(\dim_{\mathbb{C}} S(K)^\perp \ge 9\).
2. **All-shot and regularized vanishing through codimension 8:** induction on \(k\) closes all
   tensor powers \(k \ge 1\) (and hence \(C_0(E_K) = 0\)) for every positivity-improving finite
   Kraus family \(K\) with \(\operatorname{codim}_{\mathbb{C}} S(K) \le 8\) in any dimension,
   without assuming trace preservation.

**Scope restriction (general dimension \(D \ge 6\)):** for positivity-improving families the
regularized zero-error capacity is proved to vanish unconditionally when \(D \le 5\), and two-shot
zero-error bits are excluded unconditionally when \(D \le 7\); in higher dimension both are proved
only under the hypotheses of the theorems. See `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_reshaped_succShot_rank_bounds`: inductive \((k + 1)\)-shot witness rank and
  codimension lower bounds (\(\max(x, y) \ge 5\), \(x + y \ge 10\), \(xy \ge 25\),
  \(\dim_{\mathbb{C}} S(K)^\perp \ge 9\)).
* `Kraus.not_hasKShotZeroErrorBit_of_codim_le_eight`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_codim_le_eight`: unconditional all-shot and
  regularized zero-error vanishing through codimension 8 in all dimensions.

## References

* H. Flanders, *On spaces of linear transformations with bounded rank*, J. London Math. Soc.
  37 (1962), 10--16.
* R. Westwick, *Spaces of matrices of fixed rank*, Linear and Multilinear Algebra 20 (1987),
  171--174.
* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* T. S. Cubitt, J. Chen, A. W. Harrow, *Superactivation of the asymptotic zero-error classical
  capacity of a quantum channel*, arXiv:0906.2547.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Kraus

/-! ### Inductive multi-shot reshaping and witness rank bounds -/

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

private lemma rank_arithmetic_of_succShot_ineq {x y w : ℕ}
    (hxpos : 1 ≤ x) (hypos : 1 ≤ y)
    (hineq : x * y ≤ (x - 1) * (y - 1) + (x - 2) * (y - 2))
    (hcod : x * y ≤ (x - 1) * (y - 1) + w) :
    4 ≤ x ∧ 4 ≤ y ∧ 5 ≤ max x y ∧ 10 ≤ x + y ∧ 25 ≤ x * y ∧ 9 ≤ w := by
  have hx3 : 3 ≤ x := by
    by_contra hlt
    have h0 : (x - 2) * (y - 2) = 0 := by
      have : x - 2 = 0 := by omega
      rw [this, zero_mul]
    rw [h0, add_zero] at hineq
    have hz : (x : ℤ) * y ≤ ((x : ℤ) - 1) * ((y : ℤ) - 1) := by
      zify [hxpos, hypos] at hineq; exact hineq
    linarith
  have hy3 : 3 ≤ y := by
    by_contra hlt
    have h0 : (x - 2) * (y - 2) = 0 := by
      have : y - 2 = 0 := by omega
      rw [this, mul_zero]
    rw [h0, add_zero] at hineq
    have hz : (x : ℤ) * y ≤ ((x : ℤ) - 1) * ((y : ℤ) - 1) := by
      zify [hxpos, hypos] at hineq; exact hineq
    linarith
  set a : ℕ := x - 3
  set b : ℕ := y - 3
  have hquad : 4 ≤ a * b := by
    have hz : (x : ℤ) * y ≤
        ((x : ℤ) - 1) * ((y : ℤ) - 1) + ((x : ℤ) - 2) * ((y : ℤ) - 2) := by
      zify [show 1 ≤ x by omega, show 1 ≤ y by omega,
        show 2 ≤ x by omega, show 2 ≤ y by omega] at hineq
      exact hineq
    have ha' : (a : ℤ) = (x : ℤ) - 3 := by omega
    have hb' : (b : ℤ) = (y : ℤ) - 3 := by omega
    zify; rw [ha', hb']; linarith
  have ha1 : 1 ≤ a := by
    by_contra h0; have : a = 0 := by omega
    rw [this, zero_mul] at hquad; omega
  have hb1 : 1 ≤ b := by
    by_contra h0; have : b = 0 := by omega
    rw [this, mul_zero] at hquad; omega
  have hx4 : 4 ≤ x := by omega
  have hy4 : 4 ≤ y := by omega
  have hmax : 5 ≤ max x y := by
    by_contra hlt
    have hm4 : max x y ≤ 4 := by omega
    have hx4' : x ≤ 4 := (le_max_left _ _).trans hm4
    have hy4' : y ≤ 4 := (le_max_right _ _).trans hm4
    have : a * b ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsum : 10 ≤ x + y := by
    by_contra hlt
    have hsq : (a + b) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have ham : 4 * (a * b) ≤ (a + b) ^ 2 := by
      zify; linarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    omega
  have hprod : 25 ≤ x * y := by
    have hx : x = a + 3 := by omega
    have hy : y = b + 3 := by omega
    have hab : 4 ≤ a + b := by omega
    rw [hx, hy]; linarith
  have hw9 : 9 ≤ w := by
    have hz : (x : ℤ) * y ≤ ((x : ℤ) - 1) * ((y : ℤ) - 1) + (w : ℤ) := by
      zify [hxpos, hypos] at hcod; exact hcod
    have hsumz : (10 : ℤ) ≤ (x : ℤ) + (y : ℤ) := by exact_mod_cast hsum
    have : (9 : ℤ) ≤ (w : ℤ) := by linarith
    exact_mod_cast this
  exact ⟨hx4, hy4, hmax, hsum, hprod, hw9⟩

/-- **Inductive multi-shot witness rank and codimension lower bounds (all dimensions, without trace
preservation).** If \(E_K\) is positivity-improving and admits a \((k + 1)\)-shot zero-error bit
while admitting no \(k\)-shot zero-error bit, then reshaping the \((k + 1)\)-copy orthogonal pure
states along the first tensor factor produces nonzero matrices
\(X, Y \in M_{D \times D^k}(\mathbb{C})\) whose ranks \(x = \operatorname{rank}(X)\) and
\(y = \operatorname{rank}(Y)\) satisfy \(xy \le (x - 1)(y - 1) + (x - 2)(y - 2)\),
\(x, y \ge 4\), \(\max(x, y) \ge 5\), \(x + y \ge 10\), \(xy \ge 25\), and
\(\dim_{\mathbb{C}} S(K)^\perp \ge 9\). -/
theorem exists_reshaped_succShot_rank_bounds {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) {k : ℕ}
    (hprev : ¬ HasKShotZeroErrorBit k (mapLM K))
    (hbit : HasKShotZeroErrorBit (k + 1) (mapLM K)) :
    ∃ X Y : Matrix (Fin D) (Fin (D ^ k)) ℂ,
      X ≠ 0 ∧ Y ≠ 0 ∧
      X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + (X.rank - 2) * (Y.rank - 2) ∧
      4 ≤ X.rank ∧ 4 ≤ Y.rank ∧ 5 ≤ max X.rank Y.rank ∧
      10 ≤ X.rank + Y.rank ∧ 25 ≤ X.rank * Y.rank ∧
      9 ≤ Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K (k + 1)).mp hbit
  let e : (Fin k → Fin D) ≃ Fin (D ^ k) := Fintype.equivFinOfCardEq (by simp)
  let Y : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun a t ↦ φ (Fin.cons a (e.symm t))
  let X : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun c s ↦ ψ (Fin.cons c (e.symm s))
  have hne_of : ∀ f : (Fin (k + 1) → Fin D) → ℂ,
      f ≠ 0 → (Matrix.of fun a t ↦ f (Fin.cons a (e.symm t))) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      have h := congrFun (congrFun h0 (x 0)) (e (Fin.tail x))
      simpa [Fin.cons_self_tail] using h
  have hYne : Y ≠ 0 := hne_of φ hφ
  have hXne : X ≠ 0 := hne_of ψ hψ
  set S := confusabilitySpan K
  let W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S
  have hW₁_rank : ∀ A ∈ S, Yᴴ * A * X ≠ 0 → 1 < (Yᴴ * A * X).rank := by
    intro A hA hne
    by_contra hle
    have hrank1 : (Yᴴ * A * X).rank = 1 := by
      have := Matrix.one_le_rank_of_ne_zero hne
      omega
    obtain ⟨u, w, hu, hw, hZeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one _ hrank1
    apply hprev
    rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
    refine ⟨fun b ↦ star (u (e b)), fun d ↦ w (e d), ?_, ?_, fun M hM ↦ ?_⟩
    · intro h0; apply hu; funext t
      have := congrFun h0 (e.symm t)
      simpa using this
    · intro h0; apply hw; funext s
      have := congrFun h0 (e.symm s)
      simpa using this
    · rw [← vecMulVec_trace_transpose_eq e u w M, ← hZeq, succShot_trace_eq e φ ψ A M]
      exact horth (Fin.cons A M) (Fin.cases hA hM)
  have hW₂_rank : ∀ Z ∈ W, Z ∈ LinearMap.range (rectTwoSidedMul X Yᴴ) → Z ≠ 0 →
      2 < Z.rank := fun Z hZ _ hne ↦ by
    have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ)
    omega
  have hineq := rank_mul_rank_le_of_rank_gt S X Y hW₁_rank hW₂_rank
  have hcod : X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + Module.finrank ℂ W := by
    have hsum : Module.finrank ℂ (S.map (rectTwoSidedMul Yᴴ X)) +
        Module.finrank ℂ (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) =
        X.rank * Y.rank := finrank_map_add_finrank_inf_range_rect_eq S X Y
    have hW₁ := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (t := 1)
      (U := S.map (rectTwoSidedMul Yᴴ X)) (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩)
      (by rintro _ ⟨A, hA, rfl⟩ hne; exact hW₁_rank A hA hne)
    have hW₂ := Submodule.finrank_mono
      (inf_le_left : (W ⊓ LinearMap.range (rectTwoSidedMul X Yᴴ) : Submodule ℂ Mat) ≤ W)
    rw [Matrix.rank_conjTranspose, mul_comm] at hW₁
    omega
  obtain ⟨hx4, hy4, hmax, hsum, hprod, hw9⟩ :=
    rank_arithmetic_of_succShot_ineq (Matrix.one_le_rank_of_ne_zero hXne)
      (Matrix.one_le_rank_of_ne_zero hYne) hineq hcod
  exact ⟨X, Y, hXne, hYne, hineq, hx4, hy4, hmax, hsum, hprod, hw9⟩

/-! ### Unconditional all-shot and regularized vanishing through codimension 8 -/

/-- **All-shot zero-error vanishing through codimension 8 (all dimensions, without trace
preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(D^2 \le \dim_{\mathbb{C}} S(K) + 8\), then \(E_K\) transmits no \(k\)-shot zero-error bit for
any \(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_codim_le_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 8) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  induction k with
  | zero => exact not_hasKShotZeroErrorBit_zero (mapLM K)
  | succ k ih =>
      intro hbit
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hw9⟩ :=
        exists_reshaped_succShot_rank_bounds K hPI ih hbit
      have h1 := LinearMap.BilinForm.finrank_orthogonal
        (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
      have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
      omega

/-- **Regularized zero-error vanishing through codimension 8 (all dimensions, without trace
preservation).** If \(E_K\) is positivity-improving on \(M_D(\mathbb{C})\) and
\(D^2 \le \dim_{\mathbb{C}} S(K) + 8\), then \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_codim_le_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 8) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_codim_le_eight K hPI hcodim k hbit

end Kraus

end
