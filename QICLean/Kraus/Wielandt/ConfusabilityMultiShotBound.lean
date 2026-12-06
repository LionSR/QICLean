/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Kraus.Wielandt.ConfusabilityDeterminantalBound

/-!
# Multi-shot zero-error capacity vanishing from rectangular determinantal compression

This file applies the rectangular two-sided rank-nullity identity
(`Kraus.finrank_map_add_finrank_inf_range_rect_eq` in
`QICLean/Kraus/Wielandt/ConfusabilityHigherCodim.lean`) and sharp rectangular determinantal
compression (`Kraus.finrank_le_mul_sub_of_le_range_rectTwoSidedMul` in
`QICLean/Kraus/Wielandt/ConfusabilityDeterminantalBound.lean`) to rectangular reshapings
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
2. **Unconditional all-shot and regularized vanishing for \(D \le 4\) and through
   codimension 8:** induction on \(k\) closes all tensor powers \(k \ge 1\) (and hence
   \(C_0(E_K) = 0\)) for every positivity-improving finite Kraus family \(K\) with \(D \le 4\) or
   with \(\operatorname{codim}_{\mathbb{C}} S(K) \le 8\) in any dimension, without assuming trace
   preservation. Passing to blocked powers upgrades the unconditional regularized zero-error
   dichotomy at the exact positivity-improving index \(q(E)\) to all \(1 \le D \le 4\).

**Scope restriction (general dimension \(D \ge 5\)):** the all-shot vanishing theorems proved here
close every positivity-improving map unconditionally for \(D \le 4\) and through
\(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \le 8\) in every dimension (without trace
preservation), while `QICLean/Kraus/Wielandt/ConfusabilityDeterminantalBound.lean` closes \(k = 2\)
for \(D \le 6\) and through \(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \le 23\). Multi-shot
vanishing for \(k \ge 3\) when \(D \ge 5\) with non-commuting \(S(K^{[n]})^\perp\) of dimension at
least 9, together with \(k = 2\) when \(D \ge 7\) and
\(\operatorname{codim}_{\mathbb{C}} S(K^{[n]}) \ge 24\), remains open; see
`docs/paper-gaps/spwc10_zero_error_capacity.tex`.

## Main results

* `Kraus.exists_reshaped_succShot_rank_bounds`: inductive \((k + 1)\)-shot witness rank and
  codimension lower bounds (\(\max(x, y) \ge 5\), \(x + y \ge 10\), \(xy \ge 25\),
  \(\dim_{\mathbb{C}} S(K)^\perp \ge 9\)).
* `Kraus.not_hasKShotZeroErrorBit_of_le_four`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_four`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_pow_of_isPositivityImproving_of_le_four`:
  unconditional all-shot and regularized zero-error vanishing for \(D \le 4\).
* `Kraus.regularizedZeroError_dichotomy_positivityImprovingIndex_of_le_four`: unconditional
  regularized zero-error dichotomy at the exact index \(q(E)\) for \(1 \le D \le 4\).
* `Kraus.not_hasKShotZeroErrorBit_of_codim_le_eight`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_of_codim_le_eight`,
  `Kraus.not_hasRegularizedZeroErrorCapacity_pow_of_codim_le_eight`: unconditional all-shot and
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

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder BigOperators
open Matrix

namespace Kraus

/-! ### Inductive multi-shot reshaping and witness rank bounds -/

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

private lemma not_hasKShotZeroErrorBit_zero (E : Mat →ₗ[ℂ] Mat) :
    ¬ HasKShotZeroErrorBit 0 E := by
  rintro ⟨ρ₀, ρ₁, _, h0t, _, h1t, horth⟩
  have hmap : ∀ X : Matrix (Fin 0 → Fin D) (Fin 0 → Fin D) ℂ,
      tensorPowLinearMap E 0 X = X := fun X ↦ by
    ext x y
    have hx : x = default := Subsingleton.elim _ _
    have hy : y = default := Subsingleton.elim _ _
    subst hx hy
    change (∑ a : Fin 0 → Fin D, ∑ b : Fin 0 → Fin D, X a b * 1) = X default default
    simp
  rw [hmap, hmap] at horth
  have hmul : (ρ₀ * ρ₁).trace = ρ₀.trace * ρ₁.trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hmul, h0t, h1t, mul_one] at horth
  exact one_ne_zero horth

private lemma exists_vecMulVec_of_rank_le_one {N : ℕ} {Z : Matrix (Fin N) (Fin N) ℂ}
    (hZne : Z ≠ 0) (hZle : Z.rank ≤ 1) :
    ∃ u w : Fin N → ℂ, u ≠ 0 ∧ w ≠ 0 ∧ Z = vecMulVec u w := by
  classical
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, Z i₀ j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hZne (Matrix.ext h)
  let u : Fin N → ℂ := Z.col j₀
  have hu : u ≠ 0 := fun h0 ↦ hij (congrFun h0 i₀)
  have hu_mem : u ∈ LinearMap.range Z.mulVecLin :=
    ⟨Pi.single j₀ (1 : ℂ), by ext i; simp [u]⟩
  have hle : ℂ ∙ u ≤ LinearMap.range Z.mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
  have heq : ℂ ∙ u = LinearMap.range Z.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hu]; exact hZle)
  have hcol : ∀ j : Fin N, ∃ c : ℂ, c • u = Z.col j := fun j ↦
    Submodule.mem_span_singleton.mp (heq ▸ ⟨Pi.single j (1 : ℂ), by ext i; simp⟩)
  choose w hw using hcol
  have hZeq : Z = vecMulVec u w := by
    ext i j
    have h := congrFun (hw j) i
    simpa [vecMulVec_apply, mul_comm] using h.symm
  have hwne : w ≠ 0 := fun h0 ↦ hZne (by rw [hZeq, h0]; ext i j; simp [vecMulVec_apply])
  exact ⟨u, w, hu, hwne, hZeq⟩

private lemma succShot_trace_eq {k : ℕ} (e : (Fin k → Fin D) ≃ Fin (D ^ k))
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
    rw [Finset.sum_comm]
    arg 2; ext t; rw [Finset.sum_comm]
    arg 2; ext c; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma vecMulVec_trace_transpose_eq {k : ℕ} (e : (Fin k → Fin D) ≃ Fin (D ^ k))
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
    nlinarith
  have hy3 : 3 ≤ y := by
    by_contra hlt
    have h0 : (x - 2) * (y - 2) = 0 := by
      have : y - 2 = 0 := by omega
      rw [this, mul_zero]
    rw [h0, add_zero] at hineq
    have hz : (x : ℤ) * y ≤ ((x : ℤ) - 1) * ((y : ℤ) - 1) := by
      zify [hxpos, hypos] at hineq; exact hineq
    nlinarith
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
    zify; rw [ha', hb']; nlinarith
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
      zify; nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    omega
  have hprod : 25 ≤ x * y := by
    have hx : x = a + 3 := by omega
    have hy : y = b + 3 := by omega
    have hab : 4 ≤ a + b := by omega
    rw [hx, hy]; nlinarith
  have hw9 : 9 ≤ w := by
    have hz : (x : ℤ) * y ≤ ((x : ℤ) - 1) * ((y : ℤ) - 1) + (w : ℤ) := by
      zify [hxpos, hypos] at hcod; exact hcod
    have hsumz : (10 : ℤ) ≤ (x : ℤ) + (y : ℤ) := by exact_mod_cast hsum
    have : (9 : ℤ) ≤ (w : ℤ) := by nlinarith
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
  have hrank_pos : ∀ {M : Matrix (Fin D) (Fin (D ^ k)) ℂ}, M ≠ 0 → 1 ≤ M.rank := by
    intro M hM; by_contra h0
    have hbot : LinearMap.range M.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (show M.rank = 0 by omega)
    apply hM; ext a j
    have hz : M *ᵥ Pi.single j (1 : ℂ) = 0 := by
      have hm : M *ᵥ Pi.single j (1 : ℂ) ∈ (⊥ : Submodule ℂ (Fin D → ℂ)) :=
        hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j 1)
      rwa [Submodule.mem_bot] at hm
    simpa [Matrix.mulVec_single_one] using congrFun hz a
  set S := confusabilitySpan K
  let W : Submodule ℂ Mat := (Matrix.traceBilinForm (Fin D)).orthogonal S
  let Φ := rectTwoSidedMul Yᴴ X
  let Ψ := rectTwoSidedMul X Yᴴ
  let W₁ : Submodule ℂ (Matrix (Fin (D ^ k)) (Fin (D ^ k)) ℂ) := S.map Φ
  let W₂ : Submodule ℂ Mat := W ⊓ LinearMap.range Ψ
  have hdim_sum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = X.rank * Y.rank :=
    finrank_map_add_finrank_inf_range_rect_eq S X Y
  have hW₁_le_range : W₁ ≤ LinearMap.range Φ := by
    rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩
  have hW₁_rank : ∀ Z ∈ W₁, Z ≠ 0 → 1 < Z.rank := by
    rintro _ ⟨A, hA, rfl⟩ hne
    by_contra hle
    obtain ⟨u, w, hu, hw, hZeq⟩ := exists_vecMulVec_of_rank_le_one hne (by omega)
    apply hprev
    rw [hasKShotZeroErrorBit_mapLM_iff_exists_ortho_tensorPow]
    refine ⟨fun b ↦ star (u (e b)), fun d ↦ w (e d), ?_, ?_, fun M hM ↦ ?_⟩
    · intro h0; apply hu; funext t
      have := congrFun h0 (e.symm t)
      simpa using this
    · intro h0; apply hw; funext s
      have := congrFun h0 (e.symm s)
      simpa using this
    · rw [← vecMulVec_trace_transpose_eq e u w M, ← hZeq]
      change (Yᴴ * A * X *
        (Matrix.of fun t s ↦ tensorPowMatrix M (e.symm t) (e.symm s))ᵀ).trace = 0
      rw [succShot_trace_eq e φ ψ A M]
      exact horth (Fin.cons A M) (Fin.cases hA hM)
  have hW₂_rank : ∀ Z ∈ W₂, Z ≠ 0 → 2 < Z.rank := fun Z hZ hne ↦ by
    have h3 := rank_ge_three_of_mem_orthogonal_confusabilitySpan K hPI hne
      ((LinearMap.BilinForm.mem_orthogonal_iff).mp hZ.1)
    omega
  have hYh_rank : Yᴴ.rank = Y.rank := Matrix.rank_conjTranspose Y
  have hW₁_le : Module.finrank ℂ W₁ ≤ (X.rank - 1) * (Y.rank - 1) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := Yᴴ) (B := X) (t := 1)
      hW₁_le_range hW₁_rank
    rwa [hYh_rank, mul_comm] at h
  have hW₂_le_det : Module.finrank ℂ W₂ ≤ (X.rank - 2) * (Y.rank - 2) := by
    have h := finrank_le_mul_sub_of_le_range_rectTwoSidedMul (A := X) (B := Yᴴ) (t := 2)
      inf_le_right hW₂_rank
    rwa [hYh_rank] at h
  have hW₂_le_W : Module.finrank ℂ W₂ ≤ Module.finrank ℂ W :=
    Submodule.finrank_mono inf_le_left
  have hineq : X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + (X.rank - 2) * (Y.rank - 2) := by
    omega
  have hcod : X.rank * Y.rank ≤ (X.rank - 1) * (Y.rank - 1) + Module.finrank ℂ W := by omega
  obtain ⟨hx4, hy4, hmax, hsum, hprod, hw9⟩ :=
    rank_arithmetic_of_succShot_ineq (hrank_pos hXne) (hrank_pos hYne) hineq hcod
  exact ⟨X, Y, hXne, hYne, hineq, hx4, hy4, hmax, hsum, hprod, hw9⟩

/-! ### Unconditional all-shot vanishing and dichotomy for \(D \le 4\) -/

/-- **Unconditional all-shot zero-error vanishing for \(D \le 4\) (without trace preservation).**
Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with \(D \le 4\)
transmits no \(k\)-shot zero-error bit for any \(k \in \mathbb{N}\). -/
theorem not_hasKShotZeroErrorBit_of_le_four (hD : D ≤ 4)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) (k : ℕ) :
    ¬ HasKShotZeroErrorBit k (mapLM K) := by
  induction k with
  | zero => exact not_hasKShotZeroErrorBit_zero (mapLM K)
  | succ k ih =>
      intro hbit
      obtain ⟨X, Y, _, _, _, _, _, hmax, _, _, _⟩ :=
        exists_reshaped_succShot_rank_bounds K hPI ih hbit
      have hXle : X.rank ≤ D := Matrix.rank_le_height X
      have hYle : Y.rank ≤ D := Matrix.rank_le_height Y
      have hmax_le : max X.rank Y.rank ≤ 4 := max_le (hXle.trans hD) (hYle.trans hD)
      omega

/-- **Unconditional regularized zero-error vanishing for \(D \le 4\) (without trace
preservation).** Every positivity-improving finite Kraus family \(K\) on \(M_D(\mathbb{C})\) with
\(D \le 4\) has zero regularized zero-error classical capacity: \(C_0(E_K) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_four (hD : D ≤ 4)
    {ι : Type*} [Fintype ι] (K : ι → Mat) (hPI : IsPositivityImproving (mapLM K)) :
    ¬ HasRegularizedZeroErrorCapacity (mapLM K) := by
  rintro ⟨k, _, hbit⟩
  exact not_hasKShotZeroErrorBit_of_le_four hD K hPI k hbit

/-- Blocked-power form of
`not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_four`: if \(D \le 4\) and
\(E_K^n\) is positivity-improving (without assuming trace preservation), then
\(C_0(E_K^n) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_isPositivityImproving_of_le_four (hD : D ≤ 4)
    {ι : Type*} [Fintype ι] (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n)) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_isPositivityImproving_of_le_four hD (block K n) hPI

open Classical in
/-- **Unconditional regularized zero-error dichotomy at the exact positivity-improving index
\(q(E)\) for \(D \le 4\).** For a trace-preserving finite Kraus family of Kraus rank
\(r = \dim_{\mathbb{C}} S_1(K)\) (`Module.finrank ℂ (wordSpan K 1)`) on \(M_D(\mathbb{C})\)
with \(1 \le D \le 4\) whose channel \(E\) has a full-rank fixed point, either every power
\(E^n\) has nonzero regularized zero-error classical capacity, or \(E\) is irreducible and
primitive with \(q(E) \le i(K) \le (D^2 - r + 1) D^2\), \(E^{q(E)}\) is positivity-improving,
and every power \(E^n\) with \(n \ge q(E)\) satisfies \(C_0(E^n) = 0\).
Source: arXiv:0909.5347, Theorem 2 (lines 736--771 of `main.tex`), proved unconditionally for
\(D \le 4\). -/
theorem regularizedZeroError_dichotomy_positivityImprovingIndex_of_le_four
    [NeZero D] (hD : D ≤ 4) {ι : Type*} [Fintype ι]
    (K : ι → Mat) (hTP : IsTP K)
    {ρ : Mat} (hρ : IsUnit ρ) (hρfix : mapLM K ρ = ρ) :
    (∀ n : ℕ, HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) ∨
      (IsIrreducibleMap (mapLM K) ∧
        IsPrimitive (mapLM K) ∧
        IsPositivityImproving ((mapLM K) ^ positivityImprovingIndex (mapLM K)) ∧
        positivityImprovingIndex (mapLM K) ≤ wielandtIndex K ∧
        wielandtIndex K ≤ (D ^ 2 - krausRank K + 1) * D ^ 2 ∧
        ∀ n ≥ positivityImprovingIndex (mapLM K),
          ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n)) :=
  regularizedZeroError_dichotomy_positivityImprovingIndex_of K hTP hρ hρfix fun _ hPIn ↦
    not_hasRegularizedZeroErrorCapacity_pow_of_isPositivityImproving_of_le_four hD K hPIn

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

/-- Blocked-power form of `not_hasRegularizedZeroErrorCapacity_of_codim_le_eight`: if \(E_K^n\) is
positivity-improving and \(D^2 \le \dim_{\mathbb{C}} S(K^{[n]}) + 8\), then
\(C_0(E_K^n) = 0\). -/
theorem not_hasRegularizedZeroErrorCapacity_pow_of_codim_le_eight {ι : Type*} [Fintype ι]
    (K : ι → Mat) {n : ℕ}
    (hPI : IsPositivityImproving ((mapLM K) ^ n))
    (hcodim : D ^ 2 ≤ Module.finrank ℂ (confusabilitySpan (block K n)) + 8) :
    ¬ HasRegularizedZeroErrorCapacity ((mapLM K) ^ n) := by
  rw [← transferMap_block K n] at hPI ⊢
  exact not_hasRegularizedZeroErrorCapacity_of_codim_le_eight (block K n) hPI hcodim

end Kraus

end
