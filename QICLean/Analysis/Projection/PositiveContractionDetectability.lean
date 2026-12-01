/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QICLean.Analysis.Projection.DetectabilityLemma

/-!
# Positive-contraction detectability lemma

Let `k_0, …, k_{m-1}` be positive contractions (`0 ≤ k_i ≤ 1`) on a complex Hilbert space `E`, and
put `G_i = (1 - k_i)^{1/2}`, `K_i = k_i^{1/2}`, and `D = G_{m-1} ⋯ G_0`. Unlike
`QICLean.Analysis.Projection.DetectabilityLemma`, the operators `k_i` need not be orthogonal
projections; when they are, `G_i = 1 - k_i` and `D = complementProd k m`.

Following the norm-loss argument of Anshu, Arad and Vidick (*Simple proof of the detectability
lemma and spectral gap amplification*, Phys. Rev. B 93, 205142 (2016)) and Section 10 of the
two-dimensional area-law manuscript (OpenAI, September 24, 2026):

* With `v_i = G_{i-1} ⋯ G_0 x` and `u_i = ‖K_i v_i‖`, telescoping gives
  `∑_{i < m} u_i² = ‖x‖² - ‖D x‖²`.
* For `0 ≤ A ≤ 1`, `(1 - (1 - A)^{1/2})² ≤ A`, so `‖(1 - G_j) v_j‖ ≤ u_j` and induction gives
  `‖K_i v_n‖ ≤ u_i + ∑_{i < j < n, ¬Commute (k i) (k j)} u_j`.
* If each `k_i` fails to commute with at most `d` of the others, Cauchy–Schwarz and double counting
  yield `Re ⟨D x, (∑_{i < m} k_i) (D x)⟩ ≤ (d + 1)² (‖x‖² - ‖D x‖²)`.
* For an orthogonal projection `P` with `k_i P = 0` and `g • (1 - P) ≤ ∑_{i < m} k_i` (`0 ≤ g`),
  `D P = P = P D` and `‖D ^ t * (1 - P)‖ ≤ (1 + g / (d + 1)²)^{-t/2}` for every `t : ℕ`, with an
  analogous geometric contraction on `Ω^⊥` for any common ground vector `Ω`.

## Main declarations

* `ContinuousLinearMap.sqrtComplementProd`: the sweep `(1 - k_{n-1})^{1/2} ⋯ (1 - k_0)^{1/2}`.
* `ContinuousLinearMap.sqrtComplementProd_eq_complementProd`: projection specialization.
* `ContinuousLinearMap.norm_sub_cfcSqrt_one_sub_apply_le`: `‖(1 - (1 - A)^{1/2}) x‖ ≤ ‖A^{1/2} x‖`.
* `ContinuousLinearMap.re_inner_sum_sqrtComplementProd_le`: the positive-contraction detectability
  lemma.
* `ContinuousLinearMap.norm_pow_sqrtComplementProd_mul_one_sub_le`: operator-norm sweep contraction
  `‖D ^ t * (1 - P)‖ ≤ (1 + g / (d + 1)²)^{-t/2}`.
* `ContinuousLinearMap.norm_pow_sqrtComplementProd_le_of_gap`: geometric contraction on `Ω^⊥`.
-/

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The square-root sweep `(1 - k_{n-1})^{1/2} ⋯ (1 - k_0)^{1/2}`, in which `(1 - k_0)^{1/2}` acts
first. -/
noncomputable def sqrtComplementProd (k : ℕ → E →L[ℂ] E) : ℕ → E →L[ℂ] E
  | 0 => 1
  | n + 1 => CFC.sqrt (1 - k n) * sqrtComplementProd k n

@[simp]
theorem sqrtComplementProd_zero (k : ℕ → E →L[ℂ] E) : sqrtComplementProd k 0 = 1 := rfl

theorem sqrtComplementProd_succ (k : ℕ → E →L[ℂ] E) (n : ℕ) :
    sqrtComplementProd k (n + 1) = CFC.sqrt (1 - k n) * sqrtComplementProd k n := rfl

theorem sqrtComplementProd_succ_apply (k : ℕ → E →L[ℂ] E) (n : ℕ) (x : E) :
    sqrtComplementProd k (n + 1) x = CFC.sqrt (1 - k n) (sqrtComplementProd k n x) := rfl

/-- When each factor `k i` (`i < m`) is an orthogonal projection, `sqrtComplementProd` coincides
with `complementProd`. -/
theorem sqrtComplementProd_eq_complementProd {k : ℕ → E →L[ℂ] E} {m : ℕ}
    (hk : ∀ i < m, IsStarProjection (k i)) :
    sqrtComplementProd k m = complementProd k m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sqrtComplementProd_succ, complementProd_succ,
      ih fun i hi ↦ hk i (Nat.lt_succ_of_lt hi)]
    have hq : IsStarProjection (1 - k m) := (hk m m.lt_succ_self).one_sub
    have hsq : CFC.sqrt (1 - k m) = 1 - k m :=
      CFC.sqrt_unique hq.isIdempotentElem.eq
        (nonneg_iff_isPositive.mpr (IsPositive.of_isStarProjection hq))
    rw [hsq]

section PositiveContraction

variable {A : E →L[ℂ] E}

/-- For a positive operator `A ≥ 0`, `Re ⟨x, A x⟩ = ‖A^{1/2} x‖²`. -/
theorem re_inner_apply_eq_norm_sq_cfcSqrt (hA : 0 ≤ A) (x : E) :
    RCLike.re ⟪x, A x⟫_ℂ = ‖CFC.sqrt A x‖ ^ 2 := by
  have hsq : A x = CFC.sqrt A (CFC.sqrt A x) :=
    congrArg (fun T : E →L[ℂ] E ↦ T x) (CFC.sqrt_mul_sqrt_self A hA).symm
  have hsym : ⟪CFC.sqrt A x, CFC.sqrt A x⟫_ℂ = ⟪x, CFC.sqrt A (CFC.sqrt A x)⟫_ℂ :=
    (CFC.sqrt_nonneg A).isSelfAdjoint.isSymmetric x (CFC.sqrt A x)
  rw [hsq, ← hsym, inner_self_eq_norm_sq]

/-- For a positive contraction `0 ≤ A ≤ 1`, the square roots `G = (1 - A)^{1/2}` and `K = A^{1/2}`
satisfy the Pythagorean identity `‖G x‖² = ‖x‖² - ‖K x‖²`. -/
theorem norm_sq_cfcSqrt_one_sub (h0 : 0 ≤ A) (h1 : A ≤ 1) (x : E) :
    ‖CFC.sqrt (1 - A) x‖ ^ 2 = ‖x‖ ^ 2 - ‖CFC.sqrt A x‖ ^ 2 := by
  rw [← re_inner_apply_eq_norm_sq_cfcSqrt (sub_nonneg.mpr h1) x,
    ← re_inner_apply_eq_norm_sq_cfcSqrt h0 x, sub_apply, one_apply_eq_self, inner_sub_right,
    map_sub, inner_self_eq_norm_sq]

/-- The square root of a positive contraction is a contraction: `‖A^{1/2} x‖ ≤ ‖x‖`. -/
theorem norm_cfcSqrt_apply_le (h0 : 0 ≤ A) (h1 : A ≤ 1) (x : E) :
    ‖CFC.sqrt A x‖ ≤ ‖x‖ := by
  have h := norm_sq_cfcSqrt_one_sub h0 h1 x
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x)
    (by nlinarith [sq_nonneg ‖CFC.sqrt (1 - A) x‖])

/-- Operator lift of `(1 - √(1 - t))² ≤ t` on `[0, 1]`: for `0 ≤ A ≤ 1`,
`‖(1 - (1 - A)^{1/2}) x‖ ≤ ‖A^{1/2} x‖`. -/
theorem norm_sub_cfcSqrt_one_sub_apply_le (h0 : 0 ≤ A) (h1 : A ≤ 1) (x : E) :
    ‖(1 - CFC.sqrt (1 - A)) x‖ ≤ ‖CFC.sqrt A x‖ := by
  set G := CFC.sqrt (1 - A)
  have hG_le : ∀ y : E, ‖G y‖ ≤ ‖y‖ :=
    norm_cfcSqrt_apply_le (sub_nonneg.mpr h1) (sub_le_self 1 h0)
  have hre_le : ∀ y : E, RCLike.re ⟪y, G y⟫_ℂ ≤ ‖y‖ ^ 2 := fun y ↦ calc
    RCLike.re ⟪y, G y⟫_ℂ ≤ ‖⟪y, G y⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖y‖ * ‖G y‖ := norm_inner_le_norm y (G y)
    _ ≤ ‖y‖ * ‖y‖ := mul_le_mul_of_nonneg_left (hG_le y) (norm_nonneg y)
    _ = ‖y‖ ^ 2 := (sq ‖y‖).symm
  set H := CFC.sqrt G
  have hG0 : 0 ≤ G := CFC.sqrt_nonneg (1 - A)
  have hHH : H * H = G := CFC.sqrt_mul_sqrt_self G hG0
  have hH_norm : ‖H x‖ ^ 2 = RCLike.re ⟪x, G x⟫_ℂ :=
    (re_inner_apply_eq_norm_sq_cfcSqrt hG0 x).symm
  have hHGH : RCLike.re ⟪H x, G (H x)⟫_ℂ = ‖G x‖ ^ 2 := by
    have hmul : CFC.sqrt G * G * H = G * G := by
      change H * G * H = G * G; rw [← hHH]; simp [mul_assoc]
    have hstep : ⟪H x, G (H x)⟫_ℂ = ⟪G x, G x⟫_ℂ := by
      have h1 : ⟪H x, G (H x)⟫_ℂ = ⟪x, H (G (H x))⟫_ℂ :=
        (CFC.sqrt_nonneg G).isSelfAdjoint.isSymmetric x (G (H x))
      have h2 : ⟪G x, G x⟫_ℂ = ⟪x, G (G x)⟫_ℂ :=
        (CFC.sqrt_nonneg (1 - A)).isSelfAdjoint.isSymmetric x (G x)
      rw [h1, h2, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hmul, mul_apply_eq_comp]
    rw [hstep, inner_self_eq_norm_sq]
  have hdiff : ‖G x‖ ^ 2 ≤ RCLike.re ⟪x, G x⟫_ℂ := by rw [← hHGH, ← hH_norm]; exact hre_le (H x)
  have hexp : ‖(1 - G) x‖ ^ 2 = ‖x‖ ^ 2 - 2 * RCLike.re ⟪x, G x⟫_ℂ + ‖G x‖ ^ 2 := by
    rw [sub_apply, one_apply_eq_self, norm_sub_sq (𝕜 := ℂ)]
  have hK : ‖CFC.sqrt A x‖ ^ 2 = ‖x‖ ^ 2 - ‖G x‖ ^ 2 := by
    linarith [norm_sq_cfcSqrt_one_sub h0 h1 x]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by linarith)

/-- If `0 ≤ A ≤ 1` and `A x = 0`, then `(1 - A)^{1/2} x = x`. -/
theorem cfcSqrt_one_sub_apply_eq_self_of_apply_eq_zero (h0 : 0 ≤ A) (h1 : A ≤ 1)
    {x : E} (hx : A x = 0) : CFC.sqrt (1 - A) x = x := by
  have hK0 : ‖CFC.sqrt A x‖ = 0 := by
    have h := re_inner_apply_eq_norm_sq_cfcSqrt h0 x
    rw [hx, inner_zero_right, map_zero] at h
    exact sq_eq_zero_iff.mp h.symm
  have hsub : ‖(1 - CFC.sqrt (1 - A)) x‖ = 0 :=
    le_antisymm ((norm_sub_cfcSqrt_one_sub_apply_le h0 h1 x).trans_eq hK0) (norm_nonneg _)
  have hzero : x - CFC.sqrt (1 - A) x = 0 := by
    simpa [sub_apply, one_apply_eq_self] using norm_eq_zero.mp hsub
  exact (sub_eq_zero.mp hzero).symm

end PositiveContraction

section Detectability

variable {k : ℕ → E →L[ℂ] E}

/-- For positive contractions `k_0, …, k_{m-1}`, the squared norms `‖K_i v_i‖²` removed at each
step telescope to `‖x‖² - ‖D x‖²`. -/
theorem sum_norm_sq_cfcSqrt_sqrtComplementProd {m : ℕ}
    (hk0 : ∀ i < m, 0 ≤ k i) (hk1 : ∀ i < m, k i ≤ 1) (x : E) :
    ∑ i ∈ Finset.range m, ‖CFC.sqrt (k i) (sqrtComplementProd k i x)‖ ^ 2 =
      ‖x‖ ^ 2 - ‖sqrtComplementProd k m x‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun i hi ↦ hk0 i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hk1 i (Nat.lt_succ_of_lt hi)),
      sqrtComplementProd_succ_apply,
      norm_sq_cfcSqrt_one_sub (hk0 m m.lt_succ_self) (hk1 m m.lt_succ_self)]
    ring

private lemma commute_cfcSqrt_one_sub {A B : E →L[ℂ] E} (h : Commute A B) :
    Commute (CFC.sqrt A) (CFC.sqrt (1 - B)) :=
  (((Commute.one_left _).sub_left h.symm).cfcₙ_nnreal NNReal.sqrt).symm.cfcₙ_nnreal NNReal.sqrt

open scoped Classical in
/-- Per-term norm bound along a sweep of positive contractions: for `i < n`,
`‖K_i v_n‖ ≤ ‖K_i v_i‖ + ∑_{i < j < n, ¬Commute (k i) (k j)} ‖K_j v_j‖`.
Source: Anshu, Arad and Vidick, Phys. Rev. B 93, 205142 (2016); OpenAI 2026 area-law manuscript,
Section 10. -/
theorem norm_cfcSqrt_apply_sqrtComplementProd_le {i n : ℕ}
    (hk0 : ∀ j < n, 0 ≤ k j) (hk1 : ∀ j < n, k j ≤ 1) (x : E) (hin : i < n) :
    ‖CFC.sqrt (k i) (sqrtComplementProd k n x)‖ ≤
      ‖CFC.sqrt (k i) (sqrtComplementProd k i x)‖ +
        ∑ j ∈ (Finset.range n).filter (fun j ↦ i < j ∧ ¬Commute (k i) (k j)),
          ‖CFC.sqrt (k j) (sqrtComplementProd k j x)‖ := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hk0' : ∀ j < n, 0 ≤ k j := fun j hj ↦ hk0 j (Nat.lt_succ_of_lt hj)
    have hk1' : ∀ j < n, k j ≤ 1 := fun j hj ↦ hk1 j (Nat.lt_succ_of_lt hj)
    have hn0 : 0 ≤ 1 - k n := sub_nonneg.mpr (hk1 n n.lt_succ_self)
    have hn1 : 1 - k n ≤ 1 := sub_le_self 1 (hk0 n n.lt_succ_self)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hin with hin' | rfl
    · rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hc : Commute (k i) (k n)
      · simp only [hc, not_true_eq_false, and_false, ↓reduceIte]
        have hswap : CFC.sqrt (k i) (sqrtComplementProd k (n + 1) x) =
            CFC.sqrt (1 - k n) (CFC.sqrt (k i) (sqrtComplementProd k n x)) := by
          rw [sqrtComplementProd_succ_apply, ← mul_apply_eq_comp,
            (commute_cfcSqrt_one_sub hc).eq, mul_apply_eq_comp]
        rw [hswap]
        exact (norm_cfcSqrt_apply_le hn0 hn1 _).trans (ih hk0' hk1' hin')
      · simp only [hin', hc, not_false_eq_true, and_self, ↓reduceIte]
        rw [Finset.sum_insert (by simp)]
        set vn := sqrtComplementProd k n x
        have hsplit : CFC.sqrt (k i) (sqrtComplementProd k (n + 1) x) =
            CFC.sqrt (k i) vn - CFC.sqrt (k i) ((1 - CFC.sqrt (1 - k n)) vn) := by
          rw [sqrtComplementProd_succ_apply, sub_apply, one_apply_eq_self, map_sub, sub_sub_cancel]
        have hstep : ‖CFC.sqrt (k i) ((1 - CFC.sqrt (1 - k n)) vn)‖ ≤ ‖CFC.sqrt (k n) vn‖ :=
          (norm_cfcSqrt_apply_le (hk0 i (Nat.lt_succ_of_lt hin'))
              (hk1 i (Nat.lt_succ_of_lt hin')) _).trans
            (norm_sub_cfcSqrt_one_sub_apply_le (hk0 n n.lt_succ_self) (hk1 n n.lt_succ_self) vn)
        rw [hsplit]
        linarith [norm_sub_le (CFC.sqrt (k i) vn) (CFC.sqrt (k i) ((1 - CFC.sqrt (1 - k n)) vn)),
          ih hk0' hk1' hin']
    · have hswap : CFC.sqrt (k i) (sqrtComplementProd k (i + 1) x) =
          CFC.sqrt (1 - k i) (CFC.sqrt (k i) (sqrtComplementProd k i x)) := by
        rw [sqrtComplementProd_succ_apply, ← mul_apply_eq_comp,
          (commute_cfcSqrt_one_sub (Commute.refl (k i))).eq, mul_apply_eq_comp]
      rw [hswap]
      have hnonneg : 0 ≤ ∑ j ∈ (Finset.range (i + 1)).filter
            (fun j ↦ i < j ∧ ¬Commute (k i) (k j)),
          ‖CFC.sqrt (k j) (sqrtComplementProd k j x)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith [norm_cfcSqrt_apply_le hn0 hn1 (CFC.sqrt (k i) (sqrtComplementProd k i x))]

open scoped Classical in
/-- **Positive-contraction detectability lemma** (Anshu, Arad and Vidick, Phys. Rev. B 93, 205142
(2016); OpenAI 2026 area-law manuscript, Section 10). Let `k_0, …, k_{m-1}` be positive
contractions (`0 ≤ k_i ≤ 1`) on a complex Hilbert space, each failing to commute with at most `d`
of the others, and let `D = (1 - k_{m-1})^{1/2} ⋯ (1 - k_0)^{1/2}`. Then
`Re ⟨D x, (∑_{i < m} k_i) (D x)⟩ ≤ (d + 1)² (‖x‖² - ‖D x‖²)` for every vector `x`. -/
theorem re_inner_sum_sqrtComplementProd_le {m d : ℕ}
    (hk0 : ∀ i < m, 0 ≤ k i) (hk1 : ∀ i < m, k i ≤ 1)
    (hd : ∀ i < m,
      ((Finset.range m).filter (fun j ↦ j ≠ i ∧ ¬Commute (k i) (k j))).card ≤ d)
    (x : E) :
    RCLike.re ⟪sqrtComplementProd k m x,
        (∑ i ∈ Finset.range m, k i) (sqrtComplementProd k m x)⟫_ℂ ≤
      ((d : ℝ) + 1) ^ 2 * (‖x‖ ^ 2 - ‖sqrtComplementProd k m x‖ ^ 2) := by
  set φ := sqrtComplementProd k m x
  set u : ℕ → ℝ := fun j ↦ ‖CFC.sqrt (k j) (sqrtComplementProd k j x)‖
  set S : ℕ → Finset ℕ := fun i ↦
    insert i ((Finset.range m).filter (fun j ↦ i < j ∧ ¬Commute (k i) (k j)))
  have hS_sub : ∀ i ∈ Finset.range m, S i ⊆ Finset.range m := fun i hi j hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hi
    · exact (Finset.mem_filter.mp hj').1
  have hS_card : ∀ i < m, (S i).card ≤ d + 1 := fun i hi ↦ by
    have h1 : ((Finset.range m).filter (fun j ↦ i < j ∧ ¬Commute (k i) (k j))).card ≤ d :=
      (Finset.card_le_card fun j hj ↦ by
        obtain ⟨hj, hij, hc⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hj, hij.ne', hc⟩).trans (hd i hi)
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h1 1)
  have hS_card' : ∀ j < m, ((Finset.range m).filter (fun i ↦ j ∈ S i)).card ≤ d + 1 :=
    fun j hj ↦ by
      have hsub : (Finset.range m).filter (fun i ↦ j ∈ S i) ⊆
          insert j ((Finset.range m).filter (fun i ↦ i ≠ j ∧ ¬Commute (k j) (k i))) := by
        intro i hi
        obtain ⟨him, hji⟩ := Finset.mem_filter.mp hi
        rcases Finset.mem_insert.mp hji with rfl | hji'
        · exact Finset.mem_insert_self j _
        · obtain ⟨-, hij, hc⟩ := Finset.mem_filter.mp hji'
          exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨him, hij.ne, fun hc' ↦ hc hc'.symm⟩)
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hd j hj) 1))
  have hH : RCLike.re ⟪φ, (∑ i ∈ Finset.range m, k i) φ⟫_ℂ =
      ∑ i ∈ Finset.range m, ‖CFC.sqrt (k i) φ‖ ^ 2 := by
    rw [sum_apply, inner_sum, map_sum]
    exact Finset.sum_congr rfl fun i hi ↦
      re_inner_apply_eq_norm_sq_cfcSqrt (hk0 i (Finset.mem_range.mp hi)) φ
  have hterm : ∀ i ∈ Finset.range m,
      ‖CFC.sqrt (k i) φ‖ ^ 2 ≤ ((d : ℝ) + 1) * ∑ j ∈ S i, u j ^ 2 := by
    intro i him
    have hi := Finset.mem_range.mp him
    have hle : ‖CFC.sqrt (k i) φ‖ ≤ ∑ j ∈ S i, u j := by
      rw [show S i = insert i ((Finset.range m).filter (fun j ↦ i < j ∧ ¬Commute (k i) (k j)))
        from rfl, Finset.sum_insert (by simp)]
      exact norm_cfcSqrt_apply_sqrtComplementProd_le hk0 hk1 x hi
    calc ‖CFC.sqrt (k i) φ‖ ^ 2 ≤ (∑ j ∈ S i, u j) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ (S i).card * ∑ j ∈ S i, u j ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ ((d : ℝ) + 1) * ∑ j ∈ S i, u j ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card i hi)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hswap : ∑ i ∈ Finset.range m, ∑ j ∈ S i, u j ^ 2 =
      ∑ j ∈ Finset.range m, ((Finset.range m).filter (fun i ↦ j ∈ S i)).card * u j ^ 2 := by
    have hSi : ∀ i ∈ Finset.range m, ∑ j ∈ S i, u j ^ 2 =
        ∑ j ∈ Finset.range m, if j ∈ S i then u j ^ 2 else 0 := fun i hi ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hS_sub i hi)]
    rw [Finset.sum_congr rfl hSi, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc RCLike.re ⟪φ, (∑ i ∈ Finset.range m, k i) φ⟫_ℂ
      = ∑ i ∈ Finset.range m, ‖CFC.sqrt (k i) φ‖ ^ 2 := hH
    _ ≤ ∑ i ∈ Finset.range m, ((d : ℝ) + 1) * ∑ j ∈ S i, u j ^ 2 := Finset.sum_le_sum hterm
    _ = ((d : ℝ) + 1) * ∑ j ∈ Finset.range m,
          ((Finset.range m).filter (fun i ↦ j ∈ S i)).card * u j ^ 2 := by
        rw [← Finset.mul_sum, hswap]
    _ ≤ ((d : ℝ) + 1) * ∑ j ∈ Finset.range m, ((d : ℝ) + 1) * u j ^ 2 := by
        gcongr with j hj
        exact_mod_cast hS_card' j (Finset.mem_range.mp hj)
    _ = ((d : ℝ) + 1) ^ 2 * (‖x‖ ^ 2 - ‖φ‖ ^ 2) := by
        rw [← Finset.mul_sum, ← mul_assoc, ← sq,
          sum_norm_sq_cfcSqrt_sqrtComplementProd hk0 hk1 x]

end Detectability

section SweepContraction

variable {k : ℕ → E →L[ℂ] E}

/-- A sweep of positive contractions fixes every vector annihilated by its terms. -/
theorem sqrtComplementProd_apply_of_forall_apply_eq_zero {m : ℕ} {Ω : E}
    (hk0 : ∀ i < m, 0 ≤ k i) (hk1 : ∀ i < m, k i ≤ 1) (hΩ : ∀ i < m, k i Ω = 0) :
    sqrtComplementProd k m Ω = Ω := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sqrtComplementProd_succ_apply,
      ih (fun i hi ↦ hk0 i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hk1 i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hΩ i (Nat.lt_succ_of_lt hi)),
      cfcSqrt_one_sub_apply_eq_self_of_apply_eq_zero
        (hk0 m m.lt_succ_self) (hk1 m m.lt_succ_self) (hΩ m m.lt_succ_self)]

/-- A sweep of positive contractions annihilating `Ω` preserves the inner product with `Ω`. -/
theorem inner_sqrtComplementProd_of_forall_apply_eq_zero {m : ℕ} {Ω : E}
    (hk0 : ∀ i < m, 0 ≤ k i) (hk1 : ∀ i < m, k i ≤ 1) (hΩ : ∀ i < m, k i Ω = 0) (v : E) :
    ⟪Ω, sqrtComplementProd k m v⟫_ℂ = ⟪Ω, v⟫_ℂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hsym : ⟪CFC.sqrt (1 - k m) Ω, sqrtComplementProd k m v⟫_ℂ =
        ⟪Ω, CFC.sqrt (1 - k m) (sqrtComplementProd k m v)⟫_ℂ :=
      (CFC.sqrt_nonneg (1 - k m)).isSelfAdjoint.isSymmetric Ω (sqrtComplementProd k m v)
    rw [sqrtComplementProd_succ_apply, ← hsym,
      cfcSqrt_one_sub_apply_eq_self_of_apply_eq_zero
        (hk0 m m.lt_succ_self) (hk1 m m.lt_succ_self) (hΩ m m.lt_succ_self),
      ih (fun i hi ↦ hk0 i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hk1 i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hΩ i (Nat.lt_succ_of_lt hi))]

/-- If `k_i P = 0` for every `i < m`, then `D P = P`. -/
theorem sqrtComplementProd_mul_eq_self_of_mul_eq_zero {m : ℕ} {P : E →L[ℂ] E}
    (hk0 : ∀ i < m, 0 ≤ k i) (hk1 : ∀ i < m, k i ≤ 1) (hkP : ∀ i < m, k i * P = 0) :
    sqrtComplementProd k m * P = P := by
  ext x
  exact sqrtComplementProd_apply_of_forall_apply_eq_zero hk0 hk1
    fun i hi ↦ congrArg (fun T : E →L[ℂ] E ↦ T x) (hkP i hi)

/-- If `P` is self-adjoint and `k_i P = 0` for every `i < m`, then `P D = P`. -/
theorem mul_sqrtComplementProd_eq_self_of_mul_eq_zero {m : ℕ} {P : E →L[ℂ] E}
    (hk0 : ∀ i < m, 0 ≤ k i) (hk1 : ∀ i < m, k i ≤ 1)
    (hP : IsSelfAdjoint P) (hkP : ∀ i < m, k i * P = 0) :
    P * sqrtComplementProd k m = P := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hGP : CFC.sqrt (1 - k m) * P = P := by
      ext x
      exact cfcSqrt_one_sub_apply_eq_self_of_apply_eq_zero
        (hk0 m m.lt_succ_self) (hk1 m m.lt_succ_self)
        (congrArg (fun T : E →L[ℂ] E ↦ T x) (hkP m m.lt_succ_self))
    have hPG : P * CFC.sqrt (1 - k m) = P := by
      have hstar := congrArg star hGP
      rwa [star_mul, hP.star_eq, (CFC.sqrt_nonneg (1 - k m)).isSelfAdjoint.star_eq] at hstar
    rw [sqrtComplementProd_succ, ← mul_assoc, hPG,
      ih (fun i hi ↦ hk0 i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hk1 i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hkP i (Nat.lt_succ_of_lt hi))]

omit [CompleteSpace E] in
private lemma norm_pow_le_of_one_step {D : E →L[ℂ] E} {Q : E → Prop} {d : ℕ} {g : ℝ}
    (hg : 0 ≤ g) (hQ : ∀ w, Q w → Q (D w))
    (hone_sq : ∀ w, Q w →
      (((d : ℝ) + 1) ^ 2 + g) * ‖D w‖ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 * ‖w‖ ^ 2)
    (t : ℕ) {v : E} (hv : Q v) :
    ‖(D ^ t) v‖ ≤ (√(1 + g / ((d : ℝ) + 1) ^ 2))⁻¹ ^ t * ‖v‖ := by
  set θ := (√(1 + g / ((d : ℝ) + 1) ^ 2))⁻¹ with hθ
  have hd1 : (0 : ℝ) < ((d : ℝ) + 1) ^ 2 := by positivity
  have hs : (0 : ℝ) < √(1 + g / ((d : ℝ) + 1) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hone : ∀ w : E, Q w → ‖D w‖ ≤ θ * ‖w‖ := fun w hw ↦ by
    have h2 : (√(1 + g / ((d : ℝ) + 1) ^ 2) * ‖D w‖) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity),
        show (1 + g / ((d : ℝ) + 1) ^ 2) * ‖D w‖ ^ 2 =
          ((((d : ℝ) + 1) ^ 2 + g) * ‖D w‖ ^ 2) / ((d : ℝ) + 1) ^ 2 by field_simp,
        div_le_iff₀ hd1]
      linarith [hone_sq w hw]
    rw [hθ, inv_mul_eq_div, le_div_iff₀ hs, mul_comm]
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg w) two_ne_zero).mp h2
  have hQt : ∀ n : ℕ, Q ((D ^ n) v) := fun n ↦ by
    induction n with
    | zero => simpa using hv
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hQ _ ih
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (hone _ (hQt t)).trans (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hs.le))

open scoped Classical in
/-- **One sweep of positive contractions contracts `ker P`.** If `P` is self-adjoint with
`k_i P = 0` for `i < m`, each `k_i` fails to commute with at most `d` of the others, and
`g ‖v‖² ≤ Re ⟨v, (∑_{i < m} k_i) v⟩` whenever `P v = 0`, then
`((d + 1)² + g) ‖D v‖² ≤ (d + 1)² ‖v‖²` for every `v` with `P v = 0`. -/
theorem norm_sq_sqrtComplementProd_le_of_gap_proj {m d : ℕ} {P : E →L[ℂ] E}
    (hk0 : ∀ i < m, 0 ≤ k i) (hk1 : ∀ i < m, k i ≤ 1)
    (hP : IsSelfAdjoint P) (hkP : ∀ i < m, k i * P = 0)
    (hd : ∀ i < m,
      ((Finset.range m).filter (fun j ↦ j ≠ i ∧ ¬Commute (k i) (k j))).card ≤ d)
    {g : ℝ}
    (hgap : ∀ v : E, P v = 0 →
      g * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, (∑ i ∈ Finset.range m, k i) v⟫_ℂ)
    {v : E} (hv : P v = 0) :
    (((d : ℝ) + 1) ^ 2 + g) * ‖sqrtComplementProd k m v‖ ^ 2 ≤
      ((d : ℝ) + 1) ^ 2 * ‖v‖ ^ 2 := by
  have hPD : P (sqrtComplementProd k m v) = 0 := by
    rw [← mul_apply_eq_comp, mul_sqrtComplementProd_eq_self_of_mul_eq_zero hk0 hk1 hP hkP, hv]
  have hlow := hgap _ hPD
  have hDL := re_inner_sum_sqrtComplementProd_le hk0 hk1 hd v
  linarith

open scoped Classical in
/-- **Positive-contraction sweep contraction in operator norm** (Anshu, Arad and Vidick,
Phys. Rev. B 93, 205142 (2016); OpenAI 2026 area-law manuscript, Section 10). Let
`k_0, …, k_{m-1}` be positive contractions (`0 ≤ k_i ≤ 1`) on a complex Hilbert space, each
failing to commute with at most `d` of the others, and let `P` be an orthogonal projection with
`k_i P = 0` for all `i < m` and `g • (1 - P) ≤ ∑_{i < m} k_i` for `0 ≤ g`. Then
`D = (1 - k_{m-1})^{1/2} ⋯ (1 - k_0)^{1/2}` satisfies
`‖D ^ t * (1 - P)‖ ≤ (1 + g / (d + 1)²)^{-t/2}` for every `t : ℕ`. -/
theorem norm_pow_sqrtComplementProd_mul_one_sub_le {m d : ℕ} {P : E →L[ℂ] E}
    (hk0 : ∀ i < m, 0 ≤ k i) (hk1 : ∀ i < m, k i ≤ 1)
    (hP : IsStarProjection P) (hkP : ∀ i < m, k i * P = 0)
    (hd : ∀ i < m,
      ((Finset.range m).filter (fun j ↦ j ≠ i ∧ ¬Commute (k i) (k j))).card ≤ d)
    {g : ℝ} (hg : 0 ≤ g) (hgap : g • (1 - P) ≤ ∑ i ∈ Finset.range m, k i) (t : ℕ) :
    ‖sqrtComplementProd k m ^ t * (1 - P)‖ ≤ (√(1 + g / ((d : ℝ) + 1) ^ 2))⁻¹ ^ t := by
  have hgap_ker : ∀ v : E, P v = 0 →
      g * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, (∑ i ∈ Finset.range m, k i) v⟫_ℂ := by
    intro v hv
    have hpos : (∑ i ∈ Finset.range m, k i - g • (1 - P)).IsPositive :=
      nonneg_iff_isPositive.mp (sub_nonneg.mpr hgap)
    have h0 := hpos.re_inner_nonneg_right v
    have h1Pv : (1 - P) v = v := by rw [sub_apply, one_apply_eq_self, hv, sub_zero]
    rw [sub_apply, smul_apply, h1Pv, inner_sub_right, ← Complex.coe_smul, inner_smul_right,
      map_sub, sub_nonneg] at h0
    simpa [RCLike.re_to_complex, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K,
      ← Complex.ofReal_pow] using h0
  have hQ : ∀ w : E, P w = 0 → P (sqrtComplementProd k m w) = 0 := fun w hw ↦ by
    rw [← mul_apply_eq_comp,
      mul_sqrtComplementProd_eq_self_of_mul_eq_zero hk0 hk1 hP.isSelfAdjoint hkP, hw]
  refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hPw : P ((1 - P) x) = 0 := by
    rw [sub_apply, one_apply_eq_self, map_sub, IsStarProjection.apply_apply_self hP, sub_self]
  have hvec := norm_pow_le_of_one_step hg hQ
    (fun w hw ↦ norm_sq_sqrtComplementProd_le_of_gap_proj hk0 hk1 hP.isSelfAdjoint hkP hd
      hgap_ker hw) t hPw
  rw [mul_apply_eq_comp]
  exact hvec.trans (mul_le_mul_of_nonneg_left
    (IsStarProjection.norm_apply_le hP.one_sub x) (by positivity))

open scoped Classical in
/-- **Repeated sweeps of positive contractions contract `Ω^⊥` geometrically** (Anshu, Arad and
Vidick, Phys. Rev. B 93, 205142 (2016); OpenAI 2026 area-law manuscript, Section 10). Let
`k_0, …, k_{m-1}` be positive contractions annihilating `Ω`, each failing to commute with at most
`d` of the others, with `g ‖v‖² ≤ Re ⟨v, (∑_{i < m} k_i) v⟩` for every `v ⟂ Ω` and `0 ≤ g`. Then
`‖(D ^ t) v‖ ≤ (1 + g / (d + 1)²)^{-t/2} ‖v‖` for every `v ⟂ Ω` and `t : ℕ`. -/
theorem norm_pow_sqrtComplementProd_le_of_gap {m d : ℕ} {Ω : E}
    (hk0 : ∀ i < m, 0 ≤ k i) (hk1 : ∀ i < m, k i ≤ 1) (hΩ : ∀ i < m, k i Ω = 0)
    (hd : ∀ i < m,
      ((Finset.range m).filter (fun j ↦ j ≠ i ∧ ¬Commute (k i) (k j))).card ≤ d)
    {g : ℝ} (hg : 0 ≤ g)
    (hgap : ∀ v : E, ⟪Ω, v⟫_ℂ = 0 →
      g * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, (∑ i ∈ Finset.range m, k i) v⟫_ℂ)
    (t : ℕ) {v : E} (hv : ⟪Ω, v⟫_ℂ = 0) :
    ‖(sqrtComplementProd k m ^ t) v‖ ≤ (√(1 + g / ((d : ℝ) + 1) ^ 2))⁻¹ ^ t * ‖v‖ := by
  have hQ : ∀ w : E, ⟪Ω, w⟫_ℂ = 0 → ⟪Ω, sqrtComplementProd k m w⟫_ℂ = 0 := fun w hw ↦
    (inner_sqrtComplementProd_of_forall_apply_eq_zero hk0 hk1 hΩ w).trans hw
  refine norm_pow_le_of_one_step hg hQ (fun w hw ↦ ?_) t hv
  have hlow := hgap _ (hQ w hw)
  have hDL := re_inner_sum_sqrtComplementProd_le hk0 hk1 hd w
  linarith

end SweepContraction

end ContinuousLinearMap
