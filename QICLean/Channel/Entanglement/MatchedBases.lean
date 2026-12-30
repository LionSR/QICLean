/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.IndependentOperations
public import QICLean.Channel.Entanglement.DephasingThreshold
public import QICLean.Channel.Entanglement.IsotropicProduct

/-!
# Randomizing dephased pairs to isotropic pairs

No group integral or assumption on the local dimension is needed.
A flat unitary followed by independent fourth roots of unity,
mixed with the original basis, suffices on these inputs.
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension

open Finset QuantumInfo
open scoped Matrix Kronecker

namespace Matched

variable {d : ℕ}

private abbrev Phase := Bool × Bool

private def value : Phase → ℂ
  | (true, true) => 1
  | (false, true) => Complex.I
  | (false, false) => -1
  | (true, false) => -Complex.I

private def turn : Phase ≃ Phase where
  toFun p := (!p.2, p.1)
  invFun p := (p.2, !p.1)
  left_inv _ := by simp
  right_inv _ := by simp

private theorem step (p : Phase) : value (turn p) = Complex.I * value p := by
  rcases p with ⟨_|_, _|_⟩ <;> simp [turn, value, Complex.I_mul_I]

private theorem modulus (p : Phase) : value p * star (value p) = 1 := by
  rcases p with ⟨_|_, _|_⟩ <;>
    simp [value, Complex.conj_I, Complex.I_mul_I]

private abbrev Mask (d : ℕ) := Fin d → Phase

private def rotate (a : Fin d) : Mask d ≃ Mask d :=
  Equiv.piCongrRight fun i ↦ if i = a then turn else Equiv.refl _

private def tag (a i : Fin d) : ℂ := if i = a then Complex.I else 1

private theorem rotate_apply (a : Fin d) (s : Mask d) (i : Fin d) :
    value (rotate a s i) = tag a i * value (s i) := by
  change value ((if i = a then turn else Equiv.refl _) (s i)) = _
  unfold tag
  split <;> simp [step]

private def fixed (i j k l : Fin d) := (i = j ∧ k = l) ∨ (i = k ∧ j = l)

private def factor (i j k l : Fin d) (s : Mask d) :=
  (value (s i) * value (s l)) * star (value (s j) * value (s k))

private theorem fixed_factor {i j k l : Fin d} (h : fixed i j k l) (s : Mask d) :
    factor i j k l s = 1 := by
  have he : value (s i) * value (s l) = value (s j) * value (s k) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    exact mul_comm _ _
  rw [factor, he, star_mul, mul_assoc, ← mul_assoc (value (s k)), modulus, one_mul, modulus]

private theorem vanishes {i j k l : Fin d} (h : ¬fixed i j k l) :
    ∑ s, factor i j k l s = 0 := by
  by_contra hn
  have ht (a : Fin d) : tag a i * tag a l = tag a j * tag a k := by
    let q := (tag a i * tag a l) * star (tag a j * tag a k)
    have he (s : Mask d) : factor i j k l (rotate a s) = q * factor i j k l s := by
      simp only [q, factor, rotate_apply, star_mul]
      ring
    have hq : q = 1 := by
      apply mul_right_cancel₀ hn
      rw [one_mul, Finset.mul_sum]
      simp_rw [← he]
      exact Equiv.sum_comp _ _
    have h1 (x : Fin d) : star (tag a x) * tag a x = 1 := by
      unfold tag
      split <;> simp [Complex.conj_I, Complex.I_mul_I]
    calc
      _ = q * (tag a j * tag a k) := by
        unfold q
        rw [mul_assoc, star_mul, show star (tag a k) * star (tag a j) *
            (tag a j * tag a k) = (star (tag a j) * tag a j) * (star (tag a k) * tag a k) by ring,
          h1, h1, one_mul, mul_one]
      _ = _ := by rw [hq, one_mul]
  have hu : Complex.I ≠ 1 := by
    intro he
    have hh := Complex.I_sq
    rw [he] at hh
    norm_num at hh
  apply h
  by_cases hij : i = j
  · subst j
    left
    refine ⟨rfl, ?_⟩
    have hx := ht l
    by_contra hkl
    have hne : tag l i ≠ 0 := by unfold tag; split <;> simp
    exact hu (by simpa [tag, hkl] using mul_left_cancel₀ hne hx)
  by_cases hik : i = k
  · subst k
    right
    refine ⟨rfl, ?_⟩
    have hx := ht l
    rw [mul_comm (tag l j)] at hx
    by_contra hjl
    have hne : tag l i ≠ 0 := by unfold tag; split <;> simp
    exact hu (by simpa [tag, hjl] using mul_left_cancel₀ hne hx)
  have hx := ht i
  by_cases hli : l = i
  · norm_num [tag, Ne.symm hij, Ne.symm hik, hli, Complex.I_mul_I] at hx
  exact (hu (by simpa [tag, Ne.symm hij, Ne.symm hik, hli] using hx)).elim


private def basis (U : Matrix (Fin d) (Fin d) ℂ) (s : Mask d) :=
  diagonal (fun i ↦ value (s i)) * U

private theorem basis_unit {U : Matrix (Fin d) (Fin d) ℂ} (h : Flat U) (s : Mask d) :
    (basis U s)ᴴ * basis U s = 1 := by
  let V := diagonal (fun i ↦ value (s i))
  have hv : Vᴴ * V = 1 := by
    rw [mul_eq_one_comm]
    unfold V
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    simp only [Pi.star_apply, modulus, diagonal_one]
  change (V * U)ᴴ * (V * U) = 1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul, h.unit]

/-- Projector onto the diagonal subspace, before normalization. -/
def aligned (d : ℕ) := correlated (1 : Matrix (Fin d) (Fin d) ℂ)

private def changeBasis (U : Matrix (Fin d) (Fin d) ℂ) (A : Pair d) :=
  (U ⊗ₖ Uᴴᵀ) * A * (U ⊗ₖ Uᴴᵀ)ᴴ

private theorem change_singlet (hd : 0 < d) {U : Matrix (Fin d) (Fin d) ℂ}
    (h : Uᴴ * U = 1) : changeBasis U (omegaProj d) = omegaProj d := by
  have he : (U ⊗ₖ Uᴴᵀ) *ᵥ eye (Fin d) = eye _ := by
    funext ⟨i, j⟩
    rw [mulVec_apply, dotProduct, Fintype.sum_prod_type]
    simp only [row_apply, kroneckerMap_apply, eye, mul_ite, mul_one, mul_zero,
      sum_ite_eq, mem_univ, ite_true, transpose_apply]
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M ↦ M i j) (mul_eq_one_comm.mp h)
  apply smul_right_injective _ (Nat.cast_ne_zero.mpr hd.ne' : (d : ℂ) ≠ 0)
  dsimp only
  rw [changeBasis, ← Matrix.smul_mul, ← Matrix.mul_smul, ← test_letter hd, test,
    mul_vecMulVec_mul_conjTranspose, he]

private theorem change_entry (U : Matrix (Fin d) (Fin d) ℂ) (i j k l : Fin d) :
    changeBasis U (aligned d) (i, j) (k, l) =
    ∑ x, U i x * star (U j x) * star (U k x) * U l x := by
  rw [changeBasis, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    aligned, correlated, of_apply, Matrix.one_apply, conjTranspose_apply,
    transpose_apply, mul_ite, ite_and, mul_zero, mul_one, sum_ite_eq, sum_ite_eq',
    mem_univ, ite_true, ← ite_sum_zero, star_mul, star_star, ite_mul, zero_mul]
  refine sum_congr rfl fun _ _ ↦ ?_
  ring

private theorem change_phase (U : Matrix (Fin d) (Fin d) ℂ) (s : Mask d) (i j k l : Fin d) :
    changeBasis (basis U s) (aligned d) (i, j) (k, l) =
    factor i j k l s * changeBasis U (aligned d) (i, j) (k, l) := by
  rw [change_entry, change_entry, Finset.mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [factor, basis, diagonal_mul, star_mul]
  ring

private theorem change_fixed (hd : 0 < d) {U : Matrix (Fin d) (Fin d) ℂ} (h : Flat U)
    {i j k l : Fin d} (he : fixed i j k l) :
    changeBasis U (aligned d) (i, j) (k, l) = (d : ℂ)⁻¹ := by
  rw [change_entry]
  have hq (x : Fin d) : U i x * star (U j x) * star (U k x) * U l x =
      (d : ℂ)⁻¹ * (d : ℂ)⁻¹ := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [mul_assoc, mul_comm (star _), h.flat, h.flat, Fintype.card_fin]
    rw [mul_right_comm (U i x), mul_assoc, mul_comm (star _), h.flat, h.flat, Fintype.card_fin]
  simp only [hq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp


private theorem change_sum (hd : 0 < d) {U : Matrix (Fin d) (Fin d) ℂ} (h : Flat U) :
    ∑ s : Mask d, changeBasis (basis U s) (aligned d) =
      ((Fintype.card (Mask d) : ℂ) * (d : ℂ)⁻¹) •
        (1 + (d : ℂ) • omegaProj d - aligned d) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sum_apply, change_phase, ← Finset.sum_mul]
  conv_rhs => simp only [Matrix.smul_apply,
    smul_eq_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq,
    omegaProj_apply_ite, mul_ite, mul_inv_cancel₀ (show (d : ℂ) ≠ 0 from
      Nat.cast_ne_zero.mpr hd.ne'), mul_zero, aligned, correlated, of_apply]
  by_cases hq : fixed i j k l
  · rw [change_fixed hd h hq]
    simp only [fixed_factor hq, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    simp
  rw [vanishes hq, zero_mul]
  rw [fixed, not_or] at hq
  simp [hq.1, hq.2]

private def prob (d : ℕ) : Unit ⊕ Mask d → ℝ
  | .inl _ => (d + 1 : ℝ)⁻¹
  | .inr _ => (d + 1 : ℝ)⁻¹ * (d : ℝ) / Fintype.card (Mask d)

private theorem prob_nonneg (j : Unit ⊕ Mask d) : 0 ≤ prob d j := by
  cases j <;> unfold prob <;> positivity

private theorem total (d : ℕ) : ∑ j, prob d j = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [prob, sum_const, card_univ, nsmul_eq_mul]
  have hm : 0 < (Fintype.card (Mask d) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mul_div_cancel₀ _ hm.ne']
  field_simp
  ring

private def choice (U : Matrix (Fin d) (Fin d) ℂ) : Unit ⊕ Mask d → Matrix (Fin d) (Fin d) ℂ
  | .inl _ => 1
  | .inr s => basis U s

private theorem choice_unit {U : Matrix (Fin d) (Fin d) ℂ} (h : Flat U) (j : Unit ⊕ Mask d) :
    (choice U j)ᴴ * choice U j = 1 := by
  cases j with
  | inl _ => simp [choice]
  | inr s => exact basis_unit h s

/-- Finite shared random local changes of basis. -/
private def mix (U : Matrix (Fin d) (Fin d) ℂ) :
    SeparableOperation (Fin d) (Fin d) (Fin d) (Fin d) :=
  SeparableOperation.shared (prob d) (choice U)

private theorem mix_tp {U : Matrix (Fin d) (Fin d) ℂ} (h : Flat U) : (mix U).IsTP :=
  SeparableOperation.shared_tp prob_nonneg (total d) (choice_unit h)

private theorem mix_singlet (hd : 0 < d) {U : Matrix (Fin d) (Fin d) ℂ} (h : Flat U) :
    (mix U).map (omegaProj d) = omegaProj d := by
  rw [mix, SeparableOperation.shared_map prob_nonneg]
  change (∑ j, (prob d j : ℂ) • changeBasis (choice U j) (omegaProj d)) = _
  simp only [change_singlet hd (choice_unit h _), ← Finset.sum_smul,
    ← Complex.ofReal_sum, total, Complex.ofReal_one, one_smul]

private theorem mix_aligned (hd : 0 < d) {U : Matrix (Fin d) (Fin d) ℂ} (h : Flat U) :
    (mix U).map (aligned d) = (d + 1 : ℂ)⁻¹ • (1 + (d : ℂ) • omegaProj d) := by
  rw [mix, SeparableOperation.shared_map prob_nonneg]
  change (∑ j, (prob d j : ℂ) • changeBasis (choice U j) (aligned d)) = _
  have he : changeBasis 1 (aligned d) = aligned d := by
    rw [changeBasis, conjTranspose_one, transpose_one, one_kronecker_one,
      Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [prob, choice, he, ← Finset.smul_sum, change_sum hd h, smul_smul]
  push_cast
  have hm : (Fintype.card (Mask d) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [show (d + 1 : ℂ)⁻¹ * d / (Fintype.card (Mask d) : ℂ) *
      ((Fintype.card (Mask d) : ℂ) * (d : ℂ)⁻¹) = (d + 1 : ℂ)⁻¹ by field_simp]
  rw [← smul_add, add_sub_cancel]



private theorem mix_one {U : Matrix (Fin d) (Fin d) ℂ} (h : Flat U) :
    (mix U).map 1 = 1 := by
  have hu (j : Unit ⊕ Mask d) : changeBasis (choice U j) 1 = 1 := by
    let V := choice U j
    have hs : Vᴴ * V = 1 := choice_unit h j
    change (V ⊗ₖ Vᴴᵀ) * 1 * (V ⊗ₖ Vᴴᵀ)ᴴ = 1
    rw [Matrix.mul_one, mul_eq_one_comm, conjTranspose_kronecker, ← mul_kronecker_mul, hs,
      conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_conjTranspose,
      ← transpose_mul, hs, transpose_one, one_kronecker_one]
  rw [mix, SeparableOperation.shared_map prob_nonneg]
  change (∑ j, (prob d j : ℂ) • changeBasis (choice U j) 1) = _
  simp only [hu, ← Finset.sum_smul, ← Complex.ofReal_sum, total, Complex.ofReal_one, one_smul]

/-- A single trace-preserving separable operation, independent
of the fraction, converts every dephased pair into the isotropic
pair with the same singlet fraction. -/
theorem exists_mixer (hd : 1 < d) :
    ∃ S : SeparableOperation (Fin d) (Fin d) (Fin d) (Fin d), S.IsTP ∧ S.map 1 = 1 ∧
      S.map (omegaProj d) = omegaProj d ∧
      S.map (aligned d) = (d + 1 : ℂ)⁻¹ • (1 + (d : ℂ) • omegaProj d) ∧
      ∀ f, S.map (twinned d f) = isotropic d f := by
  obtain ⟨U, _, h, _⟩ := exists_flat (Nat.zero_lt_of_lt hd)
  have hf := mix_singlet (Nat.zero_lt_of_lt hd) h
  have hg := mix_aligned (Nat.zero_lt_of_lt hd) h
  refine ⟨mix U, mix_tp h, mix_one h, hf, hg, fun f ↦ ?_⟩
  rw [twinned_eq, map_add, map_smul, map_smul, hf]
  change (tailWeight d f : ℂ) • (mix U).map (aligned d) + _ = _
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hm := (sub_pos.mpr hd').ne'
  have hp : (d + 1 : ℝ) ≠ 0 := by linarith
  have hv : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have he : (tailWeight d f : ℂ) * (d + 1 : ℂ)⁻¹ =
      (((1 - f) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_inj, tailWeight]
    field_simp
    ring
  have ha : (((1 - f) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) * d +
      ((f - tailWeight d f : ℝ) : ℂ) = (f : ℂ) - (((1 - f) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.ofReal_inj, tailWeight]
    field_simp
    ring
  rw [hg, smul_smul, he, smul_add, smul_smul, add_assoc, ← add_smul, ha, sub_smul,
    isotropic, smul_sub]
  abel

/-- Independent randomizations on the word. Both parties keep
the same input and output dimensions. -/
theorem exists_product {I : Type} [Fintype I] [DecidableEq I] {D : I → ℕ}
    (hd : ∀ i, 1 < D i) :
    ∃ S : SeparableOperation (Word D) (Word D) (Word D) (Word D),
      S.IsTP ∧ ∀ F : I → ℝ, S.map (gather D (fun i ↦ twinned (D i) (F i))) =
        gather D fun i ↦ isotropic (D i) (F i) := by
  choose S hS hI hP hA hM using fun i ↦ exists_mixer (hd i)
  refine ⟨SeparableOperation.independent D S, SeparableOperation.independent_tp D S hS,
    fun F ↦ ?_⟩
  rw [SeparableOperation.independent_map]
  simp only [hM]

/-- The isotropic products are no harder to prepare than
the dephased products with matching singlet fractions. -/
theorem transfer {I : Type} [Fintype I] {D : I → ℕ} {F : I → ℝ} (hd : ∀ i, 1 < D i)
    {m k : ℕ} (e : Fin m ≃ Word D)
    (h : HasSchmidtNumberLE k ((gather D (fun i ↦ twinned (D i) (F i))).submatrix
      (e.prodCongr e) (e.prodCongr e))) :
    HasSchmidtNumberLE k ((gather D (fun i ↦ isotropic (D i) (F i))).submatrix
      (e.prodCongr e) (e.prodCongr e)) := by
  classical
  obtain ⟨S, _, he⟩ := exists_product hd
  rw [← he]
  exact S.schmidt_le e h

end Matched


/-- Exact characterization of the full-dimension threshold
for products of isotropic states, allowing unequal alphabets. -/
theorem isotropic_iff {I : Type} [Fintype I] {D : I → ℕ} {F : I → ℝ}
    (hd : ∀ i, 1 < D i) (hp : ∀ i, F i ∈ Set.Ioc (0 : ℝ) 1) (hl : ∀ i, 1 ≤ D i * F i)
    {m : ℕ} (e : Fin m ≃ Word D) :
    HasSchmidtNumberLE (m - 1) ((gather D (fun i ↦ isotropic (D i) (F i))).submatrix
      (e.prodCongr e) (e.prodCongr e)) ↔ 2 ≤ score D (fun i ↦ ratio (D i) (F i)) := by
  refine ⟨fun h ↦ le_of_not_gt fun hs ↦ ?_, fun h ↦
    Matched.transfer hd e ((twinned_iff hd hp hl e).mpr h)⟩
  have hm : 0 < m := by
    classical
    rw [← Fintype.card_fin m, Fintype.card_congr e]
    simp only [Word, Fintype.card_pi, Fintype.card_fin]
    exact prod_pos fun i _ ↦ Nat.zero_lt_of_lt (hd i)
  exact (Nat.sub_lt hm zero_lt_one).not_ge ((isotropic_full hd hp hl e hs).mp h)

/-- Exact two-qubit threshold in the normalization used in
the recurrence protocol and by Terhal and Horodecki. -/
theorem qubit_threshold {f : ℝ} (hp : f ∈ Set.Ioc (0 : ℝ) 1) (hl : 1 ≤ 2 * f)
    (e : Fin 4 ≃ (Fin 2 → Fin 2)) :
    HasSchmidtNumberLE 3 ((bipartiteCopies 2 (isotropicState2 f)).submatrix
      (e.prodCongr e) (e.prodCongr e)) ↔ 2 * (2 * f - 1) ^ 2 ≤ 1 := by
  rw [← isotropic_two, ← two_fraction hp hl]
  have h := isotropic_iff (D := fun _ : Fin 2 ↦ 2) (F := fun _ ↦ f)
    (by decide) (fun _ ↦ hp) (fun _ ↦ by simpa using hl) e
  norm_num [score] at h
  exact h

end Matrix.FullDimension
