/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.OmittedWord
public import QICLean.Channel.Entanglement.SingletProduct
public import QICLean.Channel.Entanglement.DephasingCost

/-!
# Full coherence and Schmidt number of dephased products

At the top rank the product witness is exact for independently
dephased letters. The basis of the letter orthogonal to the
uniform vector can be chosen flat. The one omitted coordinate
then follows by a single phase choice on the product spectrum.
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension

open Finset
open scoped Matrix ComplexOrder

variable {d : ℕ} {f : ℝ}

/-- Eigenvalue in each direction perpendicular to the uniform vector. -/
def tailWeight (d : ℕ) (f : ℝ) := (1 - f) / (d - 1 : ℝ)

/-- A dephased letter in singlet-fraction coordinates. -/
def source (d : ℕ) (f : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  (tailWeight d f : ℂ) • 1 +
    ((f - tailWeight d f : ℝ) : ℂ) • of fun _ _ ↦ (d : ℂ)⁻¹

/-- Maximally correlated form. -/
def twinned (d : ℕ) (f : ℝ) : Pair d := correlated (source d f)

theorem twinned_eq (d : ℕ) (f : ℝ) :
    twinned d f = (tailWeight d f : ℂ) • correlated (1 : Matrix (Fin d) (Fin d) ℂ) +
    ((f - tailWeight d f : ℝ) : ℂ) • omegaProj d := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [twinned, correlated, source, of_apply, Matrix.add_apply, Matrix.smul_apply,
    omegaProj_apply_ite, smul_eq_mul, mul_ite, mul_zero]
  split <;> simp

theorem trace_twinned (hd : 1 < d) (f : ℝ) : trace (twinned d f) = 1 := by
  rw [twinned_eq, trace_add, trace_smul, trace_smul, trace_correlated, trace_one,
    Fintype.card_fin, trace_omegaProj (Nat.zero_lt_of_lt hd), smul_eq_mul, smul_eq_mul,
    mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  have h : (d - 1 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd.ne')
  rw [show tailWeight d f * d + (f - tailWeight d f) = 1 from by
    unfold tailWeight
    field_simp
    ring, Complex.ofReal_one]

theorem fraction_twinned (hd : 1 < d) (f : ℝ) :
    trace (omegaProj d * twinned d f) = (f : ℂ) := by
  have he : omegaProj d * correlated (1 : Matrix (Fin d) (Fin d) ℂ) = omegaProj d := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [correlated, of_apply, Matrix.one_apply, mul_ite, mul_zero, mul_one,
      ite_and, sum_ite_eq, mem_univ, ite_true]
    by_cases h : k = l <;> simp [h, omegaProj_apply_ite]
  rw [twinned_eq, mul_add, Matrix.mul_smul, Matrix.mul_smul, he, omegaProj_mul_self,
    ← add_smul, ← Complex.ofReal_add, add_sub_cancel, trace_smul,
    trace_omegaProj (Nat.zero_lt_of_lt hd), smul_eq_mul, mul_one]

private def lengths (x : Fin d) (f : ℝ) (j : Fin d) :=
  Real.sqrt f * (if j = x then 1 else ratio d f)

private theorem source_spectral {U : Matrix (Fin d) (Fin d) ℂ} {x : Fin d} (hd : 1 < d)
    (hp : f ∈ Set.Ioc (0 : ℝ) 1) (hl : 1 ≤ d * f) (h : Flat U) (hx : ∀ i j, U i x = U j x) :
    source d f = U * diagonal (fun i ↦ ((lengths x f i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
  have he : f * ratio d f ^ 2 = tailWeight d f := by
    have h' : (d - 1 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd.ne')
    rw [tailWeight, eq_div_iff h', (ratio_spec hd hp hl).2]
    ring
  have he' (i : Fin d) : ((lengths x f i ^ 2 : ℝ) : ℂ) =
      (tailWeight d f : ℂ) + if i = x then ((f - tailWeight d f : ℝ) : ℂ) else 0 := by
    rw [lengths, mul_pow, Real.sq_sqrt hp.1.le]
    split <;> simp [he]
  ext i j
  conv_rhs => rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, he', conjTranspose_apply, mul_add, add_mul, mul_ite,
    ite_mul, mul_zero, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have h1 := congrArg (fun M ↦ M i j) h.rows
  change (U * Uᴴ) i j = _ at h1
  rw [Matrix.mul_apply] at h1
  simp only [conjTranspose_apply] at h1
  have h2 : U i x * star (U j x) = (d : ℂ)⁻¹ := by
    rw [hx i j, h.flat, Fintype.card_fin]
  simp only [source, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
  rw [← h1, ← h2, Finset.mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ ↦ by ring
  ring

private theorem length_sum (x : Fin d) (f : ℝ) :
    ∑ j, lengths x f j = (1 + (d - 1 : ℝ) * ratio d f) * Real.sqrt f := by
  have h (j : Fin d) : lengths x f j = Real.sqrt f *
      (ratio d f + if j = x then 1 - ratio d f else 0) := by
    rw [lengths]
    split <;> simp
  simp only [h, ← Finset.mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
  ring

private theorem lengths_spec (hd : 1 < d) (hp : f ∈ Set.Ioc (0 : ℝ) 1)
    (hl : 1 ≤ d * f) (x j : Fin d) :
    lengths x f j ∈ Set.Icc (0 : ℝ) (lengths x f x) := by
  simp only [lengths, ite_true, mul_one]
  have h := (ratio_spec hd hp hl).1
  have h0 := Real.sqrt_nonneg f
  split
  · simpa only [mul_one] using (show Real.sqrt f ∈ Set.Icc (0 : ℝ) (Real.sqrt f)
      from ⟨h0, le_rfl⟩)
  exact ⟨mul_nonneg h0 h.1, mul_le_of_le_one_right h0 h.2⟩

variable {I : Type} [Fintype I] {D : I → ℕ} {F : I → ℝ}

theorem gather_twinned (D : I → ℕ) (F : I → ℝ) :
    gather D (fun i ↦ twinned (D i) (F i)) =
    correlated (piKronecker fun i ↦ source (D i) (F i)) := by
  ext ⟨x, y⟩ ⟨u, v⟩
  simp only [gather_apply, twinned, correlated, of_apply, piKronecker_apply,
    Fintype.prod_ite_zero, forall_and, ← funext_iff]

/-- Factor of the product with uniform residual size at the
one coordinate singled out by each column. -/
theorem source_factor [DecidableEq I] (hd : ∀ i, 1 < D i)
    (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1) (hl : ∀ i, 1 ≤ D i * F i) :
    ∃ B : Matrix (Word D) (Word D) ℂ,
      B * Bᴴ = piKronecker (fun i ↦ source (D i) (F i)) ∧
      ∀ j, ‖B j j‖ = max 0 (2 - score D (fun i ↦ ratio (D i) (F i))) *
        (∏ i, Real.sqrt (F i)) / (∏ i, (D i : ℝ)) := by
  choose U x hU hX using fun i ↦ exists_flat (Nat.zero_lt_of_lt (hd i))
  have he (i : I) := source_spectral (hd i) (hp i) (hl i) (hU i) (hX i)
  obtain ⟨B, hB, hh⟩ := Flat.factor_product U hU x
    (fun i j ↦ lengths_spec (hd i) (hp i) (hl i) (x i) j)
  refine ⟨B, by simpa only [he] using hB, fun j ↦ ?_⟩
  rw [hh]
  simp_rw [length_sum]
  simp only [lengths, ite_true, mul_one, prod_mul_distrib, score]
  rw [← sub_mul, max_mul_of_nonneg _ _ (prod_nonneg fun i _ ↦ Real.sqrt_nonneg (F i)),
    zero_mul]

/-- Exact condition for a decomposition missing at least one
word in each column. The missing word may depend on the column. -/
theorem omit_word (hd : ∀ i, 1 < D i) (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1)
    (hl : ∀ i, 1 ≤ D i * F i)
    (hs : 2 ≤ score D (fun i ↦ ratio (D i) (F i))) :
    HasCoherenceNumberLE ((∏ i, D i) - 1) (piKronecker fun i ↦ source (D i) (F i)) := by
  choose U x hU hX using fun i ↦ exists_flat (Nat.zero_lt_of_lt (hd i))
  have he (i : I) := source_spectral (hd i) (hp i) (hl i) (hU i) (hX i)
  simp_rw [he]
  refine Flat.omit_product U hU x (fun i j ↦ lengths_spec (hd i) (hp i) (hl i) (x i) j) ?_
  simp_rw [length_sum]
  simp only [lengths, ite_true, mul_one, prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right hs (prod_nonneg fun i _ ↦ Real.sqrt_nonneg (F i))

/-- Sharp full Schmidt-number threshold on the maximally correlated
family for heterogeneous alphabets. -/
theorem twinned_iff (hd : ∀ i, 1 < D i) (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1)
    (hl : ∀ i, 1 ≤ D i * F i) {m : ℕ} (e : Fin m ≃ Word D) :
    HasSchmidtNumberLE (m - 1) ((gather D (fun i ↦ twinned (D i) (F i))).submatrix
      (e.prodCongr e) (e.prodCongr e)) ↔ 2 ≤ score D (fun i ↦ ratio (D i) (F i)) := by
  classical
  have hm : m = ∏ i, D i := by
    rw [← Fintype.card_fin m, Fintype.card_congr e]
    simp only [Word, Fintype.card_pi, Fintype.card_fin]
  constructor
  · intro h
    have hm' : 0 < m := hm.symm ▸ prod_pos fun i _ ↦ Nat.zero_lt_of_lt (hd i)
    exact obstruction D (fun i ↦ Nat.zero_lt_of_lt (hd i)) (fun i ↦
      (ratio_spec (hd i) (hp i) (hl i)).1) e (fun i ↦ trace_twinned (hd i) _)
      (fun i ↦ fraction_twinned (hd i) _) hp (fun i ↦ (ratio_spec (hd i) (hp i) (hl i)).2.le)
      h (Nat.sub_lt hm' zero_lt_one)
  intro h
  rw [gather_twinned, correlated_iff, hm]
  exact omit_word hd hp hl h

/-- Equivalent sharp threshold for coherence number. -/
theorem source_iff (hd : ∀ i, 1 < D i) (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1)
    (hl : ∀ i, 1 ≤ D i * F i) :
    HasCoherenceNumberLE ((∏ i, D i) - 1) (piKronecker fun i ↦ source (D i) (F i)) ↔
      2 ≤ score D (fun i ↦ ratio (D i) (F i)) := by
  classical
  have e : Fintype.card (Word D) = ∏ i, D i := by
    simp only [Word, Fintype.card_pi, Fintype.card_fin]
  have h := twinned_iff hd hp hl (Fintype.equivFinOfCardEq e).symm
  rwa [gather_twinned, correlated_iff] at h


theorem two_fraction (hp : f ∈ Set.Ioc (0 : ℝ) 1) (hl : 1 ≤ 2 * f) :
    2 ≤ (1 + ratio 2 f) ^ 2 ↔ 2 * (2 * f - 1) ^ 2 ≤ 1 := by
  have h := ratio_spec (by decide : 1 < 2) hp (by simpa using hl)
  have h0 := h.1.1
  have he := h.2
  norm_num at he
  rw [← mul_le_mul_iff_right₀ hp.1]
  calc
    f * 2 ≤ f * (1 + ratio 2 f) ^ 2 ↔ 2 * f - 1 ≤ 2 * f * ratio 2 f := by
      constructor <;> intro h' <;> linarith
    _ ↔ (2 * f - 1) ^ 2 ≤ (2 * f * ratio 2 f) ^ 2 :=
      (sq_le_sq₀ (sub_nonneg.mpr hl) (mul_nonneg (by linarith) h0)).symm
    _ ↔ 2 * (2 * f - 1) ^ 2 ≤ 1 := by
      have eq : (2 * f * ratio 2 f) ^ 2 = 4 * f * (1 - f) := by
        rw [he]
        ring
      rw [eq]
      constructor <;> intro h' <;> linarith

end Matrix.FullDimension


namespace Matrix.Dephasing

open FullDimension Finset

variable {n d : ℕ} {p : ℝ} {a : Fin n → ℝ}

/-- Singlet fraction after dephasing. -/
def fraction (d : ℕ) (p : ℝ) := weight d p / d

theorem fraction_spec (hd : 1 < d) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    fraction d p ∈ Set.Ioc (0 : ℝ) 1 ∧ 1 ≤ d * fraction d p := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans hd'
  have hw := weight_ge_one hd hp.1
  rw [fraction, mul_div_cancel₀ _ hd0.ne']
  refine ⟨⟨div_pos (zero_lt_one.trans_le hw) hd0, ?_⟩, hw⟩
  rw [div_le_iff₀ hd0, weight]
  nlinarith [hp.2]

theorem source_fraction (hd : 1 < d) (p : ℝ) (i j : Fin d) :
    source d (fraction d p) i j = (((d : ℝ)⁻¹ * letter d p i j : ℝ) : ℂ) := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hd0 := (zero_lt_one.trans hd').ne'
  have hv := (sub_pos.mpr hd').ne'
  have he : tailWeight d (fraction d p) = (1 - p) / d := by
    rw [fraction, weight, tailWeight]
    field_simp
    ring
  simp only [source, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    of_apply, he, letter, mul_ite, mul_one, mul_zero, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  split <;> simp only [← Complex.ofReal_zero, ← Complex.ofReal_add, Complex.ofReal_inj,
    fraction, weight] <;> field_simp <;> ring

theorem state_eq_source (hd : 1 < d) (a : Fin n → ℝ) :
    state d a = piKronecker fun i ↦ source d (fraction d (a i)) := by
  ext x y
  simp only [state, product, of_apply, piKronecker_apply, source_fraction hd,
    ← Complex.ofReal_prod, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow]

theorem pairs_eq_twinned (hd : 1 < d) (a : Fin n → ℝ) :
    pairs d a = (gather (fun _ : Fin n ↦ d) (fun i ↦ twinned d (fraction d (a i)))).submatrix
      ((words d n).prodCongr (words d n)) ((words d n).prodCongr (words d n)) := by
  rw [pairs, state_eq_source hd, gather_twinned]

/-- Exact full-dimension test, complementing the tests at powers of d. -/
theorem coherence_threshold (hd : 1 < d) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) :
    HasCoherenceNumberLE (d ^ n - 1) (state d a) ↔
      2 ≤ ∏ i, (1 + (d - 1 : ℝ) * ratio d (fraction d (a i))) := by
  rw [state_eq_source hd]
  simpa only [score, prod_const, card_univ, Fintype.card_fin] using
    source_iff (D := fun _ : Fin n ↦ d) (F := fun i ↦ fraction d (a i)) (fun _ ↦ hd)
      (fun i ↦ (fraction_spec hd (ha i)).1) (fun i ↦ (fraction_spec hd (ha i)).2)

theorem schmidt_threshold (hd : 1 < d) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) :
    HasSchmidtNumberLE (d ^ n - 1) (pairs d a) ↔
      2 ≤ ∏ i, (1 + (d - 1 : ℝ) * ratio d (fraction d (a i))) :=
  (correlated_iff (words d n) _ _).trans (coherence_threshold hd ha)

/-- The intermediate rank missing from the tests at one, two
and four for two dephased qubits. -/
theorem two_coherence_three (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    HasCoherenceNumberLE 3 (state 2 (fun _ : Fin 2 ↦ p)) ↔ 2 * p ^ 2 ≤ 1 := by
  have hf := fraction_spec (by decide : 1 < 2) hp
  have hh := two_fraction hf.1 (by simpa using hf.2)
  have ha := coherence_threshold (a := fun _ : Fin 2 ↦ p) (by decide : 1 < 2) (fun _ ↦ hp)
  norm_num only [prod_const, card_univ, Fintype.card_fin, Nat.cast_ofNat, sub_self,
    Nat.reducePow, Nat.reduceSub, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at ha
  rw [show 2 * fraction 2 p - 1 = p by norm_num [fraction, weight]; ring] at hh
  exact ha.trans hh

theorem two_pairs_three (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    HasSchmidtNumberLE 3 (pairs 2 (fun _ : Fin 2 ↦ p)) ↔ 2 * p ^ 2 ≤ 1 :=
  (correlated_iff (words 2 2) _ _).trans (two_coherence_three hp)

end Matrix.Dephasing
