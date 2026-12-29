/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.FullDimension
public import QICLean.Channel.Entanglement.MaxEntangledOverlap
public import QICLean.Channel.Entanglement.BipartiteCopies
import QICLean.Algebra.Kronecker.KroneckerFactorPositivity

/-!
# Full dimension from local singlet fractions

For a product of independent pairs with local dimension d and
singlet fraction f (both allowed to vary), full Schmidt number
follows if the product of 1 + sqrt((d-1)(1-f)/f) is below two.
The proof gives a linear witness for each choice of metric, using
only the statistics of the commuting local singlet projections.
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension

open Finset
open scoped Matrix ComplexOrder MatrixOrder

/-- A square bipartite register of local dimension d. -/
abbrev Pair (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- A metric normalized to give weight one to the singlet. -/
def inverseTest (d : ℕ) (t : ℝ) : Pair d :=
  (t : ℂ) • 1 + ((1 - t : ℝ) : ℂ) • omegaProj d

/-- The dual metric, with weight t on the singlet. -/
def directTest (d : ℕ) (t : ℝ) : Pair d :=
  (1 - omegaProj d) + (t : ℂ) • omegaProj d

variable {d : ℕ} {t : ℝ}

private theorem inverse_hermitian (d : ℕ) (t : ℝ) :
    (inverseTest d t).IsHermitian := by
  rw [IsHermitian, inverseTest, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_one, omegaProj_conjTranspose]
  simp only [Complex.star_def, Complex.conj_ofReal]

private theorem direct_positive (d : ℕ) (ht : 0 ≤ t) : (directTest d t).PosSemidef :=
  (one_sub_omegaProj_posSemidef d).add ((omegaProj_posSemidef d).smul
    (show (0 : ℂ) ≤ t by exact_mod_cast ht))

private theorem inverse_mul (d : ℕ) (t : ℝ) :
    directTest d t * inverseTest d t = (t : ℂ) • 1 := by
  rw [directTest, inverseTest, add_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_smul, sub_mul, Matrix.one_mul, omegaProj_mul_self, sub_self, smul_zero,
    add_zero, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    omegaProj_mul_self, smul_smul, smul_smul, ← add_smul, smul_sub]
  push_cast
  rw [show (t : ℂ) * t + (1 - t) * t = t by ring, sub_add_cancel]

private theorem inverse_eye (hd : 0 < d) (t : ℝ) :
    inverseTest d t *ᵥ eye _ = eye _ := by
  have he : omegaProj d *ᵥ eye (Fin d) = eye _ := by
    funext ⟨i, j⟩
    rw [mulVec_apply, dotProduct, Fintype.sum_prod_type]
    simp only [eye, row_apply, omegaProj_apply_ite, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, ite_true, and_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (show (d : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hd.ne')]
  rw [inverseTest, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, he, ← add_smul,
    ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]

private theorem inverse_row (hd : 0 < d) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (i l : Fin d) :
    (d : ℝ) * ∑ j, ∑ k, ‖inverseTest d t (i, j) (k, l)‖ = 1 + (d - 1 : ℝ) * t := by
  have hne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he (j k : Fin d) : ‖inverseTest d t (i, j) (k, l)‖ =
      (if i = k ∧ j = l then t else 0) +
      (if i = j ∧ k = l then (1 - t) * (d : ℝ)⁻¹ else 0) := by
    have ht0 := ht.1.le
    have ht1 := sub_nonneg.mpr ht.2
    have h (a : ℝ) (ha : 0 ≤ a) : ‖(a : ℂ)‖ = a := by
      rw [Complex.norm_real, Real.norm_of_nonneg ha]
    simp only [inverseTest, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, omegaProj_apply_ite, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split <;> split <;> simp only [add_zero, zero_add, norm_zero, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_add] <;>
      apply h <;> positivity
  simp only [he, sum_add_distrib, ite_and, ← ite_sum_zero, sum_ite_eq, sum_ite_eq',
    mem_univ, ite_true]
  field_simp
  ring

theorem test_letter (hd : 0 < d) : test (Fin d) = (d : ℂ) • omegaProj d := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [test, vecMulVec_apply, eye, Pi.star_apply, apply_ite star, star_one, star_zero,
    Matrix.smul_apply, smul_eq_mul, omegaProj_apply_ite, mul_ite, mul_inv_cancel₀
      (show (d : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hd.ne'), mul_zero, ite_mul, one_mul, zero_mul,
    ite_and]
  by_cases h : i = j <;> simp [h]


section Product

variable {I : Type} [Fintype I] [DecidableEq I] (D : I → ℕ)

/-- Collect the local registers of one party into a word. -/
abbrev Word {I : Type} (D : I → ℕ) := (i : I) → Fin (D i)

/-- The party-major ordering of a product, with letters allowed
to have different dimensions. -/
def gather (A : ∀ i, Pair (D i)) : Matrix (Word D × Word D) (Word D × Word D) ℂ :=
  let e := (Equiv.arrowProdEquivProdArrow I (fun i ↦ Fin (D i)) (fun i ↦ Fin (D i))).symm
  (piKronecker A).submatrix e e

omit [DecidableEq I] in
theorem gather_apply (A : ∀ i, Pair (D i)) (x y : Word D × Word D) :
    gather D A x y = ∏ i, A i (x.1 i, x.2 i) (y.1 i, y.2 i) := rfl

theorem gather_mul (A F : ∀ i, Pair (D i)) :
    gather D A * gather D F = gather D (fun i ↦ A i * F i) := by
  unfold gather
  rw [submatrix_mul_equiv, piKronecker_mul]

theorem gather_trace (A : ∀ i, Pair (D i)) : trace (gather D A) = ∏ i, trace (A i) := by
  unfold gather
  rw [trace_submatrix_equiv, trace_piKronecker]

omit [DecidableEq I] in
theorem gather_test : gather D (fun i ↦ test (Fin (D i))) = test (Word D) := by
  ext ⟨x, y⟩ ⟨u, v⟩
  simp only [gather_apply, test, vecMulVec_apply, eye, Pi.star_apply, apply_ite star,
    star_one, star_zero, prod_mul_distrib, Fintype.prod_ite_zero, ← funext_iff, prod_const_one]

omit [DecidableEq I] in
theorem gather_posSemidef {A : ∀ i, Pair (D i)} (h : ∀ i, (A i).PosSemidef) :
    (gather D A).PosSemidef :=
  (PosSemidef.piKronecker h).submatrix _

private theorem gather_inverse (t : I → ℝ) :
    gather D (fun i ↦ directTest (D i) (t i)) * gather D (fun i ↦ inverseTest (D i) (t i)) =
    ((∏ i, t i : ℝ) : ℂ) • 1 := by
  rw [gather_mul]
  simp only [inverse_mul, gather, piKronecker_pi_smul, piKronecker_one,
    Complex.ofReal_prod]
  simp only [submatrix_smul, Pi.smul_apply, submatrix_one_equiv]

omit [DecidableEq I] in
private theorem gather_hermitian (t : I → ℝ) :
    (gather D (fun i ↦ inverseTest (D i) (t i))).IsHermitian := by
  rw [IsHermitian]
  unfold gather
  simp only [conjTranspose_submatrix, conjTranspose_piKronecker, (inverse_hermitian _ _).eq]

private theorem gather_eye (hd : ∀ i, 0 < D i) (t : I → ℝ) :
    gather D (fun i ↦ inverseTest (D i) (t i)) *ᵥ eye _ = eye _ := by
  let e := (Equiv.arrowProdEquivProdArrow I (fun i ↦ Fin (D i)) (fun i ↦ Fin (D i))).symm
  have h : eye (Word D) ∘ e.symm =
      fun x ↦ ∏ i, eye (Fin (D i)) (x i) := by
    funext x
    change (if (fun i ↦ (x i).1) = (fun i ↦ (x i).2) then (1 : ℂ) else 0) = _
    simp only [eye, Fintype.prod_ite_zero, prod_const_one, funext_iff]
  unfold gather
  rw [submatrix_mulVec_equiv, h, piKronecker_mulVec_prod]
  simp only [inverse_eye (hd _), ← h]
  funext i
  exact congrArg (eye (Word D)) (e.symm_apply_apply i)

/-- The multiplicative test parameter. -/
def score (t : I → ℝ) : ℝ := ∏ i, (1 + (D i - 1 : ℝ) * t i)

private theorem gather_row (hd : ∀ i, 0 < D i) {t : I → ℝ}
    (ht : ∀ i, t i ∈ Set.Ioc (0 : ℝ) 1) (x y : Word D) :
    Fintype.card (Word D) *
      (∑ u, ∑ v, ‖gather D (fun i ↦ inverseTest (D i) (t i)) (x, u) (v, y)‖) ≤ score D t := by
  let M (i : I) (a b : Fin (D i)) := ‖inverseTest (D i) (t i) (x i, a) (b, y i)‖
  have he (u : Word D) :
      ∑ v, ‖gather D (fun i ↦ inverseTest (D i) (t i)) (x, u) (v, y)‖ =
        ∏ i, ∑ b, M i (u i) b := by
    simp only [gather_apply, norm_prod, Fintype.prod_sum, M]
  have hh : Fintype.card (Word D) = ∏ i, D i := by
    simp only [Word, Fintype.card_pi, Fintype.card_fin]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun i a ↦ ∑ b, M i a b), hh, Nat.cast_prod, ← prod_mul_distrib]
  exact le_of_eq (prod_congr rfl fun i _ ↦ inverse_row (hd i) (ht i) (x i) (y i))


omit [DecidableEq I] in
private theorem score_one (hd : ∀ i, 0 < D i) {t : I → ℝ} (ht : ∀ i, 0 < t i) :
    1 ≤ score D t := by
  refine one_le_prod₀ ?_
  intro i _
  have h : 1 ≤ (D i : ℝ) := by exact_mod_cast hd i
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (ht i).le)

private theorem product_values (hd : ∀ i, 0 < D i) (t : I → ℝ)
    {f : I → ℝ} {ρ : ∀ i, Pair (D i)}
    (hρ : ∀ i, trace (ρ i) = 1) (hf : ∀ i, trace (omegaProj (D i) * ρ i) = (f i : ℂ)) :
    (trace (test (Word D) * gather D ρ)).re = (Fintype.card (Word D) : ℝ) * ∏ i, f i ∧
    (trace (gather D (fun i ↦ directTest (D i) (t i)) * gather D ρ)).re =
      ∏ i, (1 - f i + t i * f i) := by
  have hE : (trace (test (Word D) * gather D ρ)).re =
      (Fintype.card (Word D) : ℝ) * ∏ i, f i := by
    rw [← gather_test, gather_mul, gather_trace]
    simp only [test_letter (hd _), Matrix.smul_mul, trace_smul, hf, smul_eq_mul,
      prod_mul_distrib, Word, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod,
      ← Complex.ofReal_natCast, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hC : (trace (gather D (fun i ↦ directTest (D i) (t i)) * gather D ρ)).re =
      ∏ i, (1 - f i + t i * f i) := by
    rw [gather_mul, gather_trace]
    simp only [directTest, add_mul, sub_mul, Matrix.one_mul, Matrix.smul_mul, trace_add,
      trace_sub, trace_smul, hρ, hf, smul_eq_mul]
    rw [← Complex.ofReal_re (∏ i, (1 - f i + t i * f i))]
    push_cast
    rfl
  exact ⟨hE, hC⟩

omit [DecidableEq I] in
private theorem metric_le {t f : I → ℝ} (ht : ∀ i, t i ∈ Set.Ioc (0 : ℝ) 1)
    (hp : ∀ i, f i ∈ Set.Ioc (0 : ℝ) 1) (htf : ∀ i, 1 - f i ≤ (D i - 1 : ℝ) * f i * t i ^ 2) :
    ∏ i, (1 - f i + t i * f i) ≤ score D t * (∏ i, t i) * (∏ i, f i) := by
  unfold score
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ ↦ add_nonneg (sub_nonneg.mpr (hp i).2)
    (mul_nonneg (ht i).1.le (hp i).1.le)) ?_
  intro i _
  linarith [htf i]

omit [DecidableEq I] in
/-- A linear witness for every choice of positive parameters.
Only the single-pair traces and singlet fractions are needed. -/
theorem product_witness (hd : ∀ i, 0 < D i)
    {t f : I → ℝ} (ht : ∀ i, t i ∈ Set.Ioc (0 : ℝ) 1)
    {m k : ℕ} (e : Fin m ≃ Word D) {ρ : ∀ i, Pair (D i)}
    (hρ : ∀ i, trace (ρ i) = 1) (hf : ∀ i, trace (omegaProj (D i) * ρ i) = (f i : ℂ))
    (hr : HasSchmidtNumberLE k ((gather D ρ).submatrix (e.prodCongr e) (e.prodCongr e)))
    (hk : k < m) :
    score D t * (∏ i, t i) * (∏ i, f i) ≤
      (score D t - 1) * ∏ i, (1 - f i + t i * f i) := by
  classical
  obtain ⟨hE, hC⟩ := product_values D hd t hρ hf
  have h := deficient e hr hk (gather_posSemidef D fun i ↦ direct_positive _ (ht i).1.le)
    (gather_hermitian D t) (gather_eye D hd t) (gather_inverse D t)
    (prod_pos fun i _ ↦ (ht i).1)
    (zero_lt_one.trans_le (score_one D hd fun i ↦ (ht i).1)) (gather_row D hd ht)
  rw [hE, hC] at h
  have hm : 0 < (Fintype.card (Word D) : ℝ) := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
    exact_mod_cast Nat.zero_lt_of_lt hk
  apply le_of_mul_le_mul_left _ hm
  convert h using 1 <;> ring

omit [DecidableEq I] in
/-- A sufficient condition for full Schmidt number, using upper
bounds on the noise-to-singlet ratios. -/
theorem two_le_of_deficient (hd : ∀ i, 0 < D i)
    {t f : I → ℝ} (ht : ∀ i, t i ∈ Set.Ioc (0 : ℝ) 1)
    {m k : ℕ} (e : Fin m ≃ Word D) {ρ : ∀ i, Pair (D i)}
    (hρ : ∀ i, trace (ρ i) = 1) (hf : ∀ i, trace (omegaProj (D i) * ρ i) = (f i : ℂ))
    (hp : ∀ i, f i ∈ Set.Ioc (0 : ℝ) 1) (htf : ∀ i, 1 - f i ≤ (D i - 1 : ℝ) * f i * t i ^ 2)
    (hr : HasSchmidtNumberLE k ((gather D ρ).submatrix (e.prodCongr e) (e.prodCongr e)))
    (hk : k < m) : 2 ≤ score D t := by
  have h := product_witness D hd ht e hρ hf hr hk
  have hbound := metric_le D ht hp htf
  have h1 := score_one D hd fun i ↦ (ht i).1
  have h' := h.trans (mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr h1))
  have hpos := mul_pos (mul_pos (zero_lt_one.trans_le h1)
    (prod_pos (s := univ) fun i _ ↦ (ht i).1)) (prod_pos (s := univ) fun i _ ↦ (hp i).1)
  have hh := le_of_mul_le_mul_right (by simpa only [one_mul] using h' :
    1 * _ ≤ (score D t - 1) * _) hpos
  linarith


open Filter Topology

private theorem error_open (hd : ∀ i, 0 < D i)
    {t f : I → ℝ} (ht : ∀ i, t i ∈ Set.Ioc (0 : ℝ) 1)
    {k : ℕ} {ε : ℝ} {ρ : ∀ i, Pair (D i)}
    (hρ : ∀ i, trace (ρ i) = 1) (hf : ∀ i, trace (omegaProj (D i) * ρ i) = (f i : ℂ))
    (hp : ∀ i, f i ∈ Set.Ioc (0 : ℝ) 1) (htf : ∀ i, 1 - f i ≤ (D i - 1 : ℝ) * f i * t i ^ 2)
    (hr : EnsembleErrorLE k (gather D ρ) ε) (hk : k < Fintype.card (Word D)) :
    max 0 (2 - score D t) ^ 2 * (∏ i, f i) ≤ Fintype.card (Word D) * ε := by
  by_cases hu : score D t ≤ 2
  · have hv : 0 < ∏ i, t i := prod_pos fun i _ ↦ (ht i).1
    have h := near_deficient hr hk (gather_posSemidef D fun i ↦ direct_positive _ (ht i).1.le)
      (gather_hermitian D t) (gather_eye D hd t) (gather_inverse D t) hv
      (zero_lt_one.trans_le (score_one D hd fun i ↦ (ht i).1)) hu (gather_row D hd ht)
    obtain ⟨hE, hC⟩ := product_values D hd t hρ hf
    rw [hE, hC] at h
    have he : 0 < (Fintype.card (Word D) : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
    have hq := sub_nonneg.mpr hu
    rw [max_eq_right hq]
    apply le_of_mul_le_mul_left _ (mul_pos he hv)
    linear_combination h + (2 - score D t) * (Fintype.card (Word D) : ℝ) * metric_le D ht hp htf
  rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hu)), zero_pow (by decide : 2 ≠ 0), zero_mul]
  exact mul_nonneg (Nat.cast_nonneg _) hr.nonneg

/-- No deficient-rank approximation can have smaller error,
including in the presence of perfect letters. -/
theorem error_lower (hd : ∀ i, 0 < D i)
    {t f : I → ℝ} (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} {ε : ℝ} {ρ : ∀ i, Pair (D i)}
    (hρ : ∀ i, trace (ρ i) = 1) (hf : ∀ i, trace (omegaProj (D i) * ρ i) = (f i : ℂ))
    (hp : ∀ i, f i ∈ Set.Ioc (0 : ℝ) 1) (htf : ∀ i, 1 - f i ≤ (D i - 1 : ℝ) * f i * t i ^ 2)
    (hr : EnsembleErrorLE k (gather D ρ) ε) (hk : k < Fintype.card (Word D)) :
    max 0 (2 - score D t) ^ 2 * (∏ i, f i) ≤ Fintype.card (Word D) * ε := by
  let g (x : ℝ) := score D fun i ↦ max (t i) x
  have gc : Continuous g := by
    unfold g score
    exact continuous_finsetProd _ fun i _ ↦ continuous_const.add
      (continuous_const.mul (continuous_const.max continuous_id))
  have g0 : g 0 = score D t := by simp only [g, max_eq_left (ht _).1]
  rw [← g0]
  have he : Continuous (fun x ↦ max 0 (2 - g x) ^ 2 * ∏ i, f i) :=
    ((continuous_const.max (continuous_const.sub gc)).pow 2).mul continuous_const
  apply le_of_tendsto (((he.tendsto 0).mono_left nhdsWithin_le_nhds) :
    Tendsto _ (𝓝[>] (0 : ℝ)) _)
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with x hx
  apply error_open D hd (t := fun i ↦ max (t i) x) (fun i ↦
    ⟨hx.1.trans_le (le_max_right _ _), max_le (ht i).2 hx.2⟩) hρ hf hp _ hr hk
  intro i
  have h : 1 ≤ (D i : ℝ) := by exact_mod_cast hd i
  exact (htf i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ht i).1 (le_max_left _ _) _)
    (mul_nonneg (sub_nonneg.mpr h) (hp i).1.le))

omit [DecidableEq I] in
/-- Closed version, allowing perfect factors. No inverse or continuity of
a Schmidt-number functional at the boundary is assumed. -/
theorem obstruction (hd : ∀ i, 0 < D i)
    {t f : I → ℝ} (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    {m k : ℕ} (e : Fin m ≃ Word D) {ρ : ∀ i, Pair (D i)}
    (hρ : ∀ i, trace (ρ i) = 1) (hf : ∀ i, trace (omegaProj (D i) * ρ i) = (f i : ℂ))
    (hp : ∀ i, f i ∈ Set.Ioc (0 : ℝ) 1) (htf : ∀ i, 1 - f i ≤ (D i - 1 : ℝ) * f i * t i ^ 2)
    (hr : HasSchmidtNumberLE k ((gather D ρ).submatrix (e.prodCongr e) (e.prodCongr e)))
    (hk : k < m) : 2 ≤ score D t := by
  classical
  have hm := (Fintype.card_fin m).symm.trans (Fintype.card_congr e)
  have hh := error_lower D hd ht hρ hf hp htf (EnsembleErrorLE.of_number e hr) (hk.trans_eq hm)
  rw [mul_zero] at hh
  by_contra! hs
  exact (mul_pos (pow_pos (lt_max_of_lt_right (sub_pos.mpr hs)) 2)
    (prod_pos fun i _ ↦ (hp i).1)).not_ge hh

/-- The optimized metric on the complement of the singlet. -/
def ratio (d : ℕ) (f : ℝ) := Real.sqrt ((1 - f) / ((d - 1 : ℝ) * f))

theorem ratio_spec {d : ℕ} {f : ℝ} (hd : 1 < d) (hf : f ∈ Set.Ioc (0 : ℝ) 1)
    (hl : 1 ≤ d * f) :
    ratio d f ∈ Set.Icc (0 : ℝ) 1 ∧ 1 - f = (d - 1 : ℝ) * f * ratio d f ^ 2 := by
  have hd1 : 1 < (d : ℝ) := by exact_mod_cast hd
  have hp := mul_pos (sub_pos.mpr hd1) hf.1
  have hq := div_nonneg (sub_nonneg.mpr hf.2) hp.le
  have he : ratio d f ^ 2 = (1 - f) / ((d - 1 : ℝ) * f) := Real.sq_sqrt hq
  have hb : ratio d f ^ 2 ≤ 1 := by
    rw [he, div_le_iff₀ hp]
    linarith
  exact ⟨⟨Real.sqrt_nonneg _, by nlinarith⟩, by rw [he, mul_div_cancel₀ _ hp.ne']⟩

omit [DecidableEq I] in
/-- Product formula for the full-dimension test, including unit fractions. -/
theorem full (hd : ∀ i, 1 < D i) {f : I → ℝ} {m k : ℕ} (e : Fin m ≃ Word D)
    {ρ : ∀ i, Pair (D i)} (hρ : ∀ i, trace (ρ i) = 1)
    (hf : ∀ i, trace (omegaProj (D i) * ρ i) = (f i : ℂ))
    (hp : ∀ i, f i ∈ Set.Ioc (0 : ℝ) 1) (hl : ∀ i, 1 ≤ D i * f i)
    (hs : score D (fun i ↦ ratio (D i) (f i)) < 2)
    (hr : HasSchmidtNumberLE k ((gather D ρ).submatrix (e.prodCongr e) (e.prodCongr e))) :
    m ≤ k := by
  have a (i : I) := ratio_spec (hd i) (hp i) (hl i)
  exact le_of_not_gt fun hk ↦ hs.not_ge (obstruction D (fun i ↦ Nat.zero_lt_of_lt (hd i))
    (fun i ↦ (a i).1) e hρ hf hp (fun i ↦ (a i).2.le) hr hk)

omit [DecidableEq I] in
/-- Upper bound by the full local dimension. -/
theorem upper {m : ℕ} (e : Fin m ≃ Word D) {ρ : ∀ i, Pair (D i)}
    (hρ : ∀ i, (ρ i).PosSemidef) :
    HasSchmidtNumberLE m ((gather D ρ).submatrix (e.prodCongr e) (e.prodCongr e)) := by
  obtain ⟨j, u, he⟩ := posSemidef_iff_eq_sum_vecMulVec.mp
    ((gather_posSemidef D hρ).submatrix (e.prodCongr e))
  refine ⟨Fin j, inferInstance, u, fun i ↦ ?_, he⟩
  exact (rank_le_card_height (schmidtCoeffMatrix (u i))).trans_eq (Fintype.card_fin _)

end Product

end Matrix.FullDimension
