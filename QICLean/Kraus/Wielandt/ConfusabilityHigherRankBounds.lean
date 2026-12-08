/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityKrausRankBound

/-!
# Rank-four-avoiding multi-shot and two-shot zero-error vanishing

For a finite Kraus family \(K = (K_i)_{i \in \iota}\) on \(M_D(\mathbb{C})\) (without assuming
trace preservation or positivity improvement beyond the rank obstruction), this file upgrades the
inductive multi-shot and two-shot rectangular determinantal bounds whenever every nonzero matrix
in \(W = S(K)^\perp\) satisfies \(\operatorname{rank}(Z) \ge 4\):

1. **Inductive \((k + 1)\)-shot rank-four-avoiding bounds:** reshaping a \((k + 1)\)-copy
   orthogonal witness when no \(k\)-shot zero-error bit exists produces nonzero
   \(X, Y \in M_{D \times D^k}(\mathbb{C})\) satisfying
   \(xy \le (x - 1)(y - 1) + \min\bigl(\dim_{\mathbb{C}} W,\; (x - 3)_+(y - 3)_+\bigr)\),
   hence \((x - 4)(y - 4) \ge 6\), \(x, y \ge 5\), \(\max(x, y) \ge 7\), \(x + y \ge 13\),
   \(xy \ge 42\), and \(\dim_{\mathbb{C}} S(K)^\perp \ge 12\). By induction on \(k\), this closes
   all-shot and regularized zero-error vanishing for all \(D \le 6\) and through codimension \(11\)
   in every dimension.
2. **Two-shot rank-four-avoiding bounds:** reshaping a two-shot witness produces nonzero
   \(X, Y \in M_D(\mathbb{C})\) satisfying
   \(xy \le 2(x - 3)_+(y - 3)_+\) and \(xy \le 2\dim_{\mathbb{C}} W\), hence
   \((x - 6)(y - 6) \ge 18\), \(x, y \ge 7\), \(\max(x, y) \ge 11\), \(x + y \ge 21\),
   \(xy \ge 108\), and \(\dim_{\mathbb{C}} S(K)^\perp \ge 54\). This closes two-shot zero-error
   vanishing for all \(D \le 10\) and through codimension \(53\) in every dimension.

**Scope restriction (general dimension \(D \ge 6\)):** the results here close all-shot vanishing
for \(D \le 6\) and codimension \(\le 11\) and two-shot vanishing for \(D \le 10\) and
codimension \(\le 53\) whenever \(S(K^{[n]})^\perp\) avoids rank \(3\). The remaining open
cases in dimensions \(D \ge 6\) (for \(k \ge 3\)) and \(D \ge 8\) (for \(k = 2\)) therefore
require \(S(K^{[n]})^\perp\) to contain rank-\(3\) elements whenever \(D \le 6\) (for all-shot)
or \(D \le 10\) (for two-shot); see `docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_reshaped_succShot_rank_bounds_of_rank_ge_four`: inductive \((k + 1)\)-shot rank
  and codimension lower bounds when \(S(K)^\perp\) avoids rank \(\le 3\).
* `Kraus.not_hasKShotZeroErrorBit_of_rank_ge_four_of_le_six`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_rank_ge_four_of_le_six`,
  `Kraus.not_hasKShotZeroErrorBit_of_rank_ge_four_of_codim_le_eleven`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_rank_ge_four_of_codim_le_eleven`:
  all-shot and regularized vanishing for \(D \le 6\) and codimension \(\le 11\).
* `Kraus.rank_bounds_of_twoShot_ortho_of_rank_ge_four`,
  `Kraus.not_hasKShotZeroErrorBit_two_of_rank_ge_four_of_le_ten`,
  `Kraus.not_hasKShotZeroErrorBit_two_of_rank_ge_four_of_codim_le_fiftyThree`:
  two-shot rank-product bounds and vanishing for \(D \le 10\) and codimension \(\le 53\).

## References

* H. Flanders, *On spaces of linear transformations with bounded rank*, J. London Math. Soc.
  37 (1962), 10--16.
* R. Westwick, *Spaces of matrices of fixed rank*, Linear and Multilinear Algebra 20 (1987),
  171--174.
* R. Duan, *Super-Activation of Zero-Error Capacity of Noisy Quantum Channels*,
  arXiv:0906.2527, Lemma 1.
* M. Sanz, D. Pérez-García, M. M. Wolf, J. I. Cirac, *A quantum version of Wielandt's
  inequality*, arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`).
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Kraus

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Local helpers -/

private lemma one_le_rank_of_ne_zero₃ {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra h0
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
  apply hM; ext a j
  have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 :=
    (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hz a

private lemma not_hasKShotZeroErrorBit_zero₃ (E : Mat →ₗ[ℂ] Mat) :
    ¬ HasKShotZeroErrorBit 0 E := by
  rintro ⟨ρ₀, ρ₁, _, h0t, _, h1t, horth⟩
  have hmap : ∀ X : Matrix (Fin 0 → Fin D) (Fin 0 → Fin D) ℂ,
      tensorPowLinearMap E 0 X = X := fun X ↦ by
    ext x y
    have hx : x = default := Subsingleton.elim _ _
    have hy : y = default := Subsingleton.elim _ _
    subst hx hy
    change (∑ a : Fin 0 → Fin D, ∑ b : Fin 0 → Fin D, X a b * 1) = X default default; simp
  rw [hmap, hmap] at horth
  have hmul : (ρ₀ * ρ₁).trace = ρ₀.trace * ρ₁.trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hmul, h0t, h1t, mul_one] at horth; exact one_ne_zero horth

private lemma succShot_trace_eq₃ {k : ℕ} (e : (Fin k → Fin D) ≃ Fin (D ^ k))
    (φ ψ : (Fin (k + 1) → Fin D) → ℂ) (A : Mat) (M : Fin k → Mat) :
    let Y : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun a t ↦ φ (Fin.cons a (e.symm t))
    let X : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun c s ↦ ψ (Fin.cons c (e.symm s))
    let B : Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ :=
      Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s)
    (Yᴴ * A * X * Bᵀ).trace =
      dotProduct (star φ) (tensorPowMatrix (Fin.cons A M) *ᵥ ψ) := by
  intro Y X B
  let eProd : Fin D × Fin (D ^ k) ≃ (Fin (k + 1) → Fin D) :=
    { toFun := fun p ↦ Fin.cons p.1 (e.symm p.2)
      invFun := fun x ↦ (x 0, e (Fin.tail x))
      left_inv := fun ⟨a, t⟩ ↦ by simp [Fin.tail_cons]
      right_inv := fun x ↦ by simp [Fin.cons_self_tail] }
  rw [dotProduct, ← eProd.sum_comp, Fintype.sum_prod_type]
  simp_rw [Matrix.mulVec, dotProduct, ← eProd.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Matrix.of_apply, eProd, Equiv.coe_fn_mk, tensorPowMatrix_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum, Y, X, B]
  conv_rhs =>
    rw [Finset.sum_comm]; arg 2; ext t; rw [Finset.sum_comm]; arg 2; ext c; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma vecMulVec_trace_transpose_eq₃ {k : ℕ} (e : (Fin k → Fin D) ≃ Fin (D ^ k))
    (u w : Fin (D ^ k) → ℂ) (M : Fin k → Mat) :
    let B : Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ :=
      Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s)
    (vecMulVec u w * Bᵀ).trace =
      dotProduct (star fun b ↦ star (u (e b))) (tensorPowMatrix M *ᵥ fun d ↦ w (e d)) := by
  intro B
  rw [dotProduct, ← e.symm.sum_comp]
  simp_rw [Matrix.mulVec, dotProduct, ← e.symm.sum_comp]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, vecMulVec_apply, Pi.star_apply, star_star, Equiv.apply_symm_apply,
    Finset.mul_sum, B]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma rank_arith_succShot_ge_four {x y w : ℕ} (hxpos : 1 ≤ x) (hypos : 1 ≤ y)
    (hineq : x * y ≤ (x - 1) * (y - 1) + (x - 3) * (y - 3))
    (hcod : x * y ≤ (x - 1) * (y - 1) + w) :
    6 ≤ (x - 4) * (y - 4) ∧ 5 ≤ x ∧ 5 ≤ y ∧ 7 ≤ max x y ∧
      13 ≤ x + y ∧ 42 ≤ x * y ∧ 12 ≤ w := by
  have hx4 : 4 ≤ x := by
    by_contra hlt
    rw [show x - 3 = 0 by omega, zero_mul, add_zero] at hineq
    zify [hxpos, hypos] at hineq; nlinarith
  have hy4 : 4 ≤ y := by
    by_contra hlt
    rw [show y - 3 = 0 by omega, mul_zero, add_zero] at hineq
    zify [hxpos, hypos] at hineq; nlinarith
  set a : ℕ := x - 4; set b : ℕ := y - 4
  have hquad : 6 ≤ a * b := by
    zify [show 1 ≤ x by omega, show 1 ≤ y by omega, show 3 ≤ x by omega,
      show 3 ≤ y by omega] at hineq
    have ha' : (a : ℤ) = (x : ℤ) - 4 := by omega
    have hb' : (b : ℤ) = (y : ℤ) - 4 := by omega
    zify; rw [ha', hb']; nlinarith
  have ha1 : 1 ≤ a := by by_contra h0; rw [show a = 0 by omega, zero_mul] at hquad; omega
  have hb1 : 1 ≤ b := by by_contra h0; rw [show b = 0 by omega, mul_zero] at hquad; omega
  have hmax : 7 ≤ max x y := by
    by_contra hlt
    have hm6 : max x y ≤ 6 := by omega
    have : a * b ≤ 2 * 2 := Nat.mul_le_mul (by have := (le_max_left x y).trans hm6; omega)
      (by have := (le_max_right x y).trans hm6; omega)
    omega
  have hsum : 13 ≤ x + y := by
    by_contra hlt
    have hsq : (a + b) ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have ham : 4 * (a * b) ≤ (a + b) ^ 2 := by zify; nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    omega
  have hprod : 42 ≤ x * y := by
    have hx : x = a + 4 := by omega
    have hy : y = b + 4 := by omega
    have hab : 5 ≤ a + b := by omega
    rw [hx, hy]; nlinarith
  have hw12 : 12 ≤ w := by
    zify [hxpos, hypos] at hcod
    have hsumz : (13 : ℤ) ≤ (x : ℤ) + (y : ℤ) := by exact_mod_cast hsum
    exact_mod_cast (show (12 : ℤ) ≤ (w : ℤ) by nlinarith)
  exact ⟨hquad, by omega, by omega, hmax, hsum, hprod, hw12⟩

/-! ### All-shot and regularized vanishing when \(S(K)^\perp\) avoids rank at most three -/

/-- **Inductive multi-shot witness bounds when \(S(K)^\perp\) avoids rank at most three (all
dimensions, without trace preservation).** If every nonzero \(Z \in S(K)^\perp\) has
\(\operatorname{rank}(Z) \ge 4\), and \(E_K\) admits a \((k + 1)\)-shot zero-error bit while
admitting no \(k\)-shot zero-error bit, then reshaping along the first copy produces nonzero
\(X, Y \in M_{D \times D^k}(\mathbb{C})\) with \((x - 4)(y - 4) \ge 6\), \(\max(x, y) \ge 7\),
\(x + y \ge 13\), \(xy \ge 42\), and \(\dim_{\mathbb{C}} S(K)^\perp \ge 12\). -/
theorem exists_reshaped_succShot_rank_bounds_of_rank_ge_four {ι : Type*} [Fintype ι]
    (K : ι → Mat)
    (hrank4 : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      Z ≠ 0 → 4 ≤ Z.rank)
    {k : ℕ} (hprev : ¬ HasKShotZeroErrorBit k (mapLM K))
    (hbit : HasKShotZeroErrorBit (k + 1) (mapLM K)) :
    ∃ X Y : Matrix (Fin D) (Fin (D ^ k)) ℂ,
      X ≠ 0 ∧ Y ≠ 0 ∧
      X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + (X.rank - 3) * (Y.rank - 3) ∧
      6 ≤ (X.rank - 4) * (Y.rank - 4) ∧
      5 ≤ X.rank ∧ 5 ≤ Y.rank ∧ 7 ≤ max X.rank Y.rank ∧
      13 ≤ X.rank + Y.rank ∧ 42 ≤ X.rank * Y.rank ∧
      12 ≤ Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K (k + 1)).mp hbit
  let e : (Fin k → Fin D) ≃ Fin (D ^ k) := Fintype.equivFinOfCardEq (by simp)
  let Y : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun a t ↦ φ (Fin.cons a (e.symm t))
  let X : Matrix (Fin D) (Fin (D ^ k)) ℂ := Matrix.of fun c s ↦ ψ (Fin.cons c (e.symm s))
  have hne_of : ∀ f : (Fin (k + 1) → Fin D) → ℂ,
      f ≠ 0 → (Matrix.of fun a t ↦ f (Fin.cons a (e.symm t))) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      simpa [Fin.cons_self_tail] using congrFun (congrFun h0 (x 0)) (e (Fin.tail x))
  have hYne : Y ≠ 0 := hne_of φ hφ
  have hXne : X ≠ 0 := hne_of ψ hψ
  set S := confusabilitySpan K
  set W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S
  let Φ := rectTwoSidedMul Yᴴ X
  let Ψ := rectTwoSidedMul X Yᴴ
  let W₁ : Submodule ℂ (Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ) := S.map Φ
  let W₂ : Submodule ℂ Mat := W ⊓ LinearMap.range Ψ
  have hdim_sum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = X.rank * Y.rank :=
    finrank_map_add_finrank_inf_range_rect_eq S X Y
  have hW₁_rank : ∀ Q ∈ W₁, Q ≠ 0 → 1 < Q.rank := by
    rintro _ ⟨A, hA, rfl⟩ hne; by_contra hle
    have hpos : 1 ≤ (Φ A).rank := one_le_rank_of_ne_zero₃ hne
    obtain ⟨u, w, hu, hw, hQeq⟩ := Matrix.exists_eq_vecMulVec_of_rank_eq_one (Φ A) (by omega)
    apply hprev; rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
    refine ⟨fun b ↦ star (u (e b)), fun d ↦ w (e d),
      fun h0 ↦ hu <| funext fun t ↦ by simpa using congrFun h0 (e.symm t),
      fun h0 ↦ hw <| funext fun s ↦ by simpa using congrFun h0 (e.symm s),
      fun M hM ↦ ?_⟩
    rw [← vecMulVec_trace_transpose_eq₃ e u w M, ← hQeq]
    change (Yᴴ * A * X *
      (Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s))ᵀ).trace = 0
    rw [succShot_trace_eq₃ e φ ψ A M]; exact horth (Fin.cons A M) (Fin.cases hA hM)
  have hW₁_le : Module.finrank ℂ W₁ ≤ (X.rank - 1) * (Y.rank - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Yᴴ) (B := X) (t := 1)
      (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩) hW₁_rank
    rwa [Matrix.rank_conjTranspose, mul_comm] at h
  have hW₂_le_det : Module.finrank ℂ W₂ ≤ (X.rank - 3) * (Y.rank - 3) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := X) (B := Yᴴ) (t := 3)
      inf_le_right fun Z hZ hne ↦ by have := hrank4 Z hZ.1 hne; omega
    rwa [Matrix.rank_conjTranspose] at h
  have hW₂_le_W : Module.finrank ℂ W₂ ≤ Module.finrank ℂ W :=
    Submodule.finrank_mono inf_le_left
  have hineq : X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + (X.rank - 3) * (Y.rank - 3) := by
    omega
  have hcodW : X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + Module.finrank ℂ W := by omega
  obtain ⟨hquad, hx5, hy5, hmax, hsum, hprod, hw12⟩ :=
    rank_arith_succShot_ge_four (one_le_rank_of_ne_zero₃ hXne) (one_le_rank_of_ne_zero₃ hYne)
      hineq hcodW
  exact ⟨X, Y, hXne, hYne, hineq, hquad, hx5, hy5, hmax, hsum, hprod, hw12⟩

/-- **All-shot zero-error vanishing for \(D \le 6\) when \(S(K)^\perp\) avoids rank at most three
(without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_of_rank_ge_four_of_le_six (hD : D ≤ 6)
    {ι : Type*} [Fintype ι] (K : ι → Mat)
    (hrank4 : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      Z ≠ 0 → 4 ≤ Z.rank)
    (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  induction k with
  | zero => exact not_hasKShotZeroErrorBit_zero₃ (mapLM K)
  | succ k ih =>
      intro hbit
      obtain ⟨X, Y, _, _, _, _, _, _, hmax, _, _, _⟩ :=
        exists_reshaped_succShot_rank_bounds_of_rank_ge_four K hrank4 ih hbit
      have hmax_le : max X.rank Y.rank ≤ 6 :=
        max_le ((Matrix.rank_le_height X).trans hD) ((Matrix.rank_le_height Y).trans hD)
      omega

/-- **Regularized zero-error vanishing for \(D \le 6\) when \(S(K)^\perp\) avoids rank at most
three (without trace preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_rank_ge_four_of_le_six (hD : D ≤ 6)
    {ι : Type*} [Fintype ι] (K : ι → Mat)
    (hrank4 : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      Z ≠ 0 → 4 ≤ Z.rank) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_rank_ge_four_of_le_six hD K hrank4 k hbit

/-- **All-shot zero-error vanishing through codimension \(11\) when \(S(K)^\perp\) avoids rank at
most three (all dimensions, without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_of_rank_ge_four_of_codim_le_eleven {ι : Type*} [Fintype ι]
    (K : ι → Mat)
    (hrank4 : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      Z ≠ 0 → 4 ≤ Z.rank)
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 11) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  induction k with
  | zero => exact not_hasKShotZeroErrorBit_zero₃ (mapLM K)
  | succ k ih =>
      intro hbit
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hw12⟩ :=
        exists_reshaped_succShot_rank_bounds_of_rank_ge_four K hrank4 ih hbit
      have h1 := LinearMap.BilinForm.finrank_orthogonal
        (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
      have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
      omega

/-- **Regularized zero-error vanishing through codimension \(11\) when \(S(K)^\perp\) avoids rank
at most three (all dimensions, without trace preservation).** -/
theorem not_hasRegularizedZeroErrorCapacity_of_rank_ge_four_of_codim_le_eleven
    {ι : Type*} [Fintype ι] (K : ι → Mat)
    (hrank4 : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      Z ≠ 0 → 4 ≤ Z.rank)
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 11) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_rank_ge_four_of_codim_le_eleven K hrank4 hcodim k hbit

/-! ### Two-shot vanishing when \(S(K)^\perp\) avoids rank at most three -/

private lemma exists_reshaped_twoShot_ortho₃ {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hbit : HasKShotZeroErrorBit 2 (mapLM K)) :
    ∃ X Y : Mat, X ≠ 0 ∧ Y ≠ 0 ∧
      ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
        (Yᴴ * A * X * Bᵀ).trace = 0 := by
  obtain ⟨φ, ψ, hφ, hψ, horth⟩ :=
    (hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow K 2).mp hbit
  let Y : Mat := Matrix.of fun a b ↦ φ ![a, b]
  let X : Mat := Matrix.of fun c d ↦ ψ ![c, d]
  have hne_of : ∀ f : (Fin 2 → Fin D) → ℂ,
      f ≠ 0 → (Matrix.of fun a b ↦ f ![a, b]) ≠ 0 :=
    fun f hf h0 ↦ hf <| funext fun x ↦ by
      rw [show x = ![x 0, x 1] by ext j; fin_cases j <;> rfl]
      exact congrFun (congrFun h0 (x 0)) (x 1)
  refine ⟨X, Y, hne_of ψ hψ, hne_of φ hφ, fun A hA B hB ↦ ?_⟩
  exact (twoShot_trace_eq φ ψ A B).trans (horth ![A, B] (fun j ↦ by fin_cases j <;> simpa))

/-- **Two-shot witness rank and codimension bounds when \(S(K)^\perp\) avoids rank at most three
(all dimensions, without trace preservation).** If every nonzero \(Z \in S(K)^\perp\) has
\(\operatorname{rank}(Z) \ge 4\) and nonzero \(X, Y \in M_D(\mathbb{C})\) satisfy
\(\operatorname{tr}(Y^\dagger A X B^T) = 0\) for all \(A, B \in S(K)\), then
\(xy \le 2(x - 3)(y - 3)\), \((x - 6)(y - 6) \ge 18\), \(\max(x, y) \ge 11\), \(x + y \ge 21\),
\(xy \ge 108\), and \(\dim_{\mathbb{C}} S(K)^\perp \ge 54\). -/
theorem rank_bounds_of_twoShot_ortho_of_rank_ge_four {ι : Type*}
    (K : ι → Mat)
    (hrank4 : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      Z ≠ 0 → 4 ≤ Z.rank)
    {X Y : Mat} (hXne : X ≠ 0) (hYne : Y ≠ 0)
    (horth : ∀ A ∈ confusabilitySpan K, ∀ B ∈ confusabilitySpan K,
      (Yᴴ * A * X * Bᵀ).trace = 0) :
    X.rank * Y.rank ≤ 2 * ((X.rank - 3) * (Y.rank - 3)) ∧
      18 ≤ (X.rank - 6) * (Y.rank - 6) ∧
      7 ≤ X.rank ∧ 7 ≤ Y.rank ∧ 11 ≤ max X.rank Y.rank ∧
      21 ≤ X.rank + Y.rank ∧ 108 ≤ X.rank * Y.rank ∧
      54 ≤ Module.finrank ℂ
        ((Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K)) := by
  set S := confusabilitySpan K
  set W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S
  let Φ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ Yᴴ).comp (LinearMap.mulRight ℂ X)
  let Ψ : Mat →ₗ[ℂ] Mat := (LinearMap.mulLeft ℂ X).comp (LinearMap.mulRight ℂ Yᴴ)
  let W₁ : Submodule ℂ Mat := S.map Φ
  let W₂ : Submodule ℂ Mat := W ⊓ LinearMap.range Ψ
  have hdim_sum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = X.rank * Y.rank :=
    finrank_map_add_finrank_inf_range_eq S X Y
  let transEquiv := Matrix.transposeLinearEquiv (Fin D) (Fin D) ℂ ℂ
  have hW₁_le_WT : W₁ ≤ W.map transEquiv.toLinearMap := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨(Φ A)ᵀ, ?_, Matrix.transpose_transpose (Φ A)⟩
    change (Φ A)ᵀ ∈ (Matrix.traceBilinForm (Fin D)).orthogonal S
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro B hB; rw [Matrix.traceBilinForm_apply]
    have ht : (B * (Φ A)ᵀ).trace = (Φ A * Bᵀ).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [ht]; change (Yᴴ * (A * X) * Bᵀ).trace = 0
    rw [← Matrix.mul_assoc Yᴴ A X]; exact horth A hA B hB
  have hW₁_rank : ∀ Z ∈ W₁, Z ≠ 0 → 3 < Z.rank := by
    rintro Z hZ hne
    obtain ⟨M, hMW, rfl⟩ := hW₁_le_WT hZ
    have hMne : M ≠ 0 := fun h0 ↦ hne (by simp [transEquiv, h0])
    have h4 := hrank4 M hMW hMne
    simpa [transEquiv, Matrix.rank_transpose] using (show 3 < M.rank by omega)
  have hW₂_rank : ∀ Z ∈ W₂, Z ≠ 0 → 3 < Z.rank := fun Z hZ hne ↦ by
    have := hrank4 Z hZ.1 hne; omega
  have hW₁_le_det : Module.finrank ℂ W₁ ≤ (X.rank - 3) * (Y.rank - 3) := by
    have h := finrank_le_mul_sub_of_le_range_mulLeft_mulRight (A := Yᴴ) (B := X) (r := 3)
      (by rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩) hW₁_rank
    rwa [Matrix.rank_conjTranspose, mul_comm] at h
  have hW₂_le_det : Module.finrank ℂ W₂ ≤ (X.rank - 3) * (Y.rank - 3) := by
    have h := finrank_le_mul_sub_of_le_range_mulLeft_mulRight (A := X) (B := Yᴴ) (r := 3)
      inf_le_right hW₂_rank
    rwa [Matrix.rank_conjTranspose] at h
  have hW₁_le_W : Module.finrank ℂ W₁ ≤ Module.finrank ℂ W :=
    (Submodule.finrank_mono hW₁_le_WT).trans_eq (LinearEquiv.finrank_map_eq transEquiv W)
  have hW₂_le_W : Module.finrank ℂ W₂ ≤ Module.finrank ℂ W :=
    Submodule.finrank_mono inf_le_left
  have hineq : X.rank * Y.rank ≤ 2 * ((X.rank - 3) * (Y.rank - 3)) := by omega
  have hXpos := one_le_rank_of_ne_zero₃ hXne
  have hYpos := one_le_rank_of_ne_zero₃ hYne
  have hX4 : 4 ≤ X.rank := by
    by_contra hlt; rw [show X.rank - 3 = 0 by omega, zero_mul, mul_zero] at hineq; nlinarith
  have hY4 : 4 ≤ Y.rank := by
    by_contra hlt; rw [show Y.rank - 3 = 0 by omega, mul_zero, mul_zero] at hineq; nlinarith
  have hquad_int : (18 : ℤ) ≤ ((X.rank : ℤ) - 6) * ((Y.rank : ℤ) - 6) := by
    have hz : (X.rank : ℤ) * Y.rank ≤ 2 * (((X.rank : ℤ) - 3) * ((Y.rank : ℤ) - 3)) := by
      zify [show 3 ≤ X.rank by omega, show 3 ≤ Y.rank by omega] at hineq; exact hineq
    nlinarith
  have hX7 : 7 ≤ X.rank := by
    by_contra hlt
    have h1 : (X.rank : ℤ) - 6 ≤ 0 := by omega
    have h2 : (-2 : ℤ) ≤ (X.rank : ℤ) - 6 := by omega
    have h3 : (-2 : ℤ) ≤ (Y.rank : ℤ) - 6 := by omega
    by_cases hy : (Y.rank : ℤ) ≤ 6 <;> nlinarith
  have hY7 : 7 ≤ Y.rank := by
    by_contra hlt
    have h1 : (Y.rank : ℤ) - 6 ≤ 0 := by omega
    have h2 : (-2 : ℤ) ≤ (Y.rank : ℤ) - 6 := by omega
    have h3 : (1 : ℤ) ≤ (X.rank : ℤ) - 6 := by omega
    nlinarith
  set a : ℕ := X.rank - 6; set b : ℕ := Y.rank - 6
  have hquad : 18 ≤ a * b := by
    have ha' : (a : ℤ) = (X.rank : ℤ) - 6 := by omega
    have hb' : (b : ℤ) = (Y.rank : ℤ) - 6 := by omega
    zify; rw [ha', hb']; exact hquad_int
  have hmax : 11 ≤ max X.rank Y.rank := by
    by_contra hlt
    have hm10 : max X.rank Y.rank ≤ 10 := by omega
    have : a * b ≤ 4 * 4 := Nat.mul_le_mul
      (by have := (le_max_left X.rank Y.rank).trans hm10; omega)
      (by have := (le_max_right X.rank Y.rank).trans hm10; omega)
    omega
  have hsum : 21 ≤ X.rank + Y.rank := by
    by_contra hlt
    have hsq : (a + b) ^ 2 ≤ 8 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have ham : 4 * (a * b) ≤ (a + b) ^ 2 := by zify; nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    omega
  have hprod : 108 ≤ X.rank * Y.rank := by
    have hx : X.rank = a + 6 := by omega
    have hy : Y.rank = b + 6 := by omega
    have hab : 9 ≤ a + b := by omega
    rw [hx, hy]; nlinarith
  exact ⟨hineq, hquad, hX7, hY7, hmax, hsum, hprod, by omega⟩

/-- **Two-shot zero-error vanishing for \(D \le 10\) when \(S(K)^\perp\) avoids rank at most three
(without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_rank_ge_four_of_le_ten (hD : D ≤ 10)
    {ι : Type*} [Fintype ι] (K : ι → Mat)
    (hrank4 : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      Z ≠ 0 → 4 ≤ Z.rank) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho₃ K hbit
  have h11 := (rank_bounds_of_twoShot_ortho_of_rank_ge_four K hrank4 hXne hYne horth).2.2.2.2.1
  have hmax_le : max X.rank Y.rank ≤ 10 :=
    max_le ((Matrix.rank_le_width X).trans hD) ((Matrix.rank_le_width Y).trans hD)
  omega

/-- **Two-shot zero-error vanishing through codimension \(53\) when \(S(K)^\perp\) avoids rank at
most three (all dimensions, without trace preservation).** -/
theorem not_hasKShotZeroErrorBit_two_of_rank_ge_four_of_codim_le_fiftyThree
    {ι : Type*} [Fintype ι] (K : ι → Mat)
    (hrank4 : ∀ Z ∈ (Matrix.traceBilinForm (Fin D)).orthogonal (confusabilitySpan K),
      Z ≠ 0 → 4 ≤ Z.rank)
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan K) + 53) :
    ¬ HasKShotZeroErrorBit 2 (mapLM K) := by
  intro hbit
  obtain ⟨X, Y, hXne, hYne, horth⟩ := exists_reshaped_twoShot_ortho₃ K hbit
  have h54 :=
    (rank_bounds_of_twoShot_ortho_of_rank_ge_four K hrank4 hXne hYne horth).2.2.2.2.2.2.2
  have h1 := LinearMap.BilinForm.finrank_orthogonal
    (Matrix.traceBilinForm_nondegenerate (n := Fin D)) (confusabilitySpan K)
  have htot : Module.finrank ℂ Mat = D ^ 2 := by rw [Module.finrank_matrix]; simp [sq]
  omega

end Kraus

end
