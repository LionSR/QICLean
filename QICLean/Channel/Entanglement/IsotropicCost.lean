/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.MatchedBases

/-!
# Exact costs of independent isotropic states

The cost parameter of one isotropic letter is max(1,dF).
Products attain every power-of-d Schmidt budget above the product
of the letter costs, including arbitrary mixtures of entangled
and separable letters. Normalized singlet fractions are used.
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension

open Finset QuantumInfo Filter
open scoped Matrix Kronecker Topology ComplexOrder

open Matched

variable {d : ℕ} {f : ℝ}

/-- Preparing a classical joint distribution by product Kraus operators. -/
private def reset (p : Fin d × Fin d → ℝ) :
    SeparableOperation (Fin d) (Fin d) (Fin d) (Fin d) :=
  ⟨(Fin d × Fin d) × (Fin d × Fin d),
    fun j ↦ single j.1.1 j.2.1 (Real.sqrt (p j.1) : ℂ),
    fun j ↦ single j.1.2 j.2.2 1⟩

private theorem reset_map {p : Fin d × Fin d → ℝ} (hp : ∀ i, 0 ≤ p i) (A : Pair d) :
    (reset p).map A = trace A • diagonal (fun i ↦ (p i : ℂ)) := by
  have he (i j : Fin d × Fin d) :
      (reset p).toKrausFamily.op (i, j) * A * ((reset p).toKrausFamily.op (i, j))ᴴ =
      A j j • single i i (p i : ℂ) := by
    simp only [SeparableOperation.toKrausFamily_op, reset, single_kronecker_single, mul_one,
      conjTranspose_single, single_mul_mul_single, Complex.star_def, Complex.conj_ofReal,
      smul_single, smul_eq_mul, Prod.mk.eta]
    rw [mul_comm (Real.sqrt _ : ℂ), mul_assoc, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hp i)]
  change (∑ j : (Fin d × Fin d) × (Fin d × Fin d),
    (reset p).toKrausFamily.op j * A * ((reset p).toKrausFamily.op j)ᴴ) = _
  rw [Fintype.sum_prod_type]
  simp only [he, ← Finset.sum_smul, ← Finset.smul_sum, sum_single_eq_diagonal]
  rfl

open scoped MatrixOrder in
/-- A separable operation can discard an input and produce any separable
positive operator. The output trace need not be one. -/
theorem prepare_separable {σ : Pair d} (h : IsSeparable σ) :
    ∃ T : SeparableOperation (Fin d) (Fin d) (Fin d) (Fin d),
      ∀ A, T.map A = trace A • σ := by
  obtain ⟨ι, _, L, R, hp, rfl⟩ := h
  let S : SeparableOperation (Fin d) (Fin d) (Fin d) (Fin d) :=
    ⟨ι, fun i ↦ CFC.sqrt (L i), fun i ↦ CFC.sqrt (R i)⟩
  have hh (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) :
      CFC.sqrt M * 1 * (CFC.sqrt M)ᴴ = M := by
    rw [Matrix.mul_one, (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self M hM.nonneg]
  refine ⟨S.comp (reset fun _ ↦ 1), fun A ↦ ?_⟩
  rw [SeparableOperation.map_comp, reset_map (fun _ ↦ zero_le_one), map_smul,
    Complex.ofReal_one, diagonal_one, ← one_kronecker_one, SeparableOperation.map_kronecker]
  congr 1
  exact sum_congr rfl fun i _ ↦ congrArg₂ (· ⊗ₖ ·) (hh _ (hp i).1) (hh _ (hp i).2)

private theorem aligned_diagonal (d : ℕ) : aligned d =
    diagonal (fun i : Fin d × Fin d ↦ if i.1 = i.2 then (1 : ℂ) else 0) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [aligned, correlated, of_apply, Matrix.one_apply, diagonal_apply, Prod.mk.injEq]
  split_ifs <;> grind

/-- An isotropic state with dF at most one is freely preparable.
The operation discards any input, regardless of its trace. -/
theorem low_fraction (hd : 1 < d) (hf : 0 ≤ f) (hl : d * f ≤ 1) :
    ∃ T : SeparableOperation (Fin d) (Fin d) (Fin d) (Fin d), T.IsTP ∧
      ∀ A, T.map A = trace A • isotropic d f := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans hd'
  have hm := (sub_pos.mpr hd').ne'
  have hv : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hp : (d + 1 : ℝ) ≠ 0 := by linarith
  let q := (1 - d * f) / (d * (d - 1 : ℝ))
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hl)
    (mul_nonneg hd0.le (sub_nonneg.mpr hd'.le))
  let p (i : Fin d × Fin d) := if i.1 = i.2 then f else q
  have hn (i : Fin d × Fin d) : 0 ≤ p i := by unfold p; split <;> assumption
  obtain ⟨S, _, hI, _, hΔ, _⟩ := exists_mixer hd
  have hdg : diagonal (fun i ↦ (p i : ℂ)) =
      (q : ℂ) • 1 + ((f - q : ℝ) : ℂ) • aligned d := by
    rw [aligned_diagonal]
    ext i j
    simp only [diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, p, Complex.ofReal_sub]
    split_ifs <;> ring
  have hc : ((f - q : ℝ) : ℂ) * (d + 1 : ℂ)⁻¹ =
      (((1 - f) / ((d : ℝ) ^ 2 - 1) - q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_inj]
    unfold q
    field_simp
    ring
  have hb : (((1 - f) / ((d : ℝ) ^ 2 - 1) - q : ℝ) : ℂ) * d =
      (f : ℂ) - (((1 - f) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_inj]
    unfold q
    field_simp
    ring
  have he (A : Pair d) : (S.comp (reset p)).map A = trace A • isotropic d f := by
    rw [SeparableOperation.map_comp, reset_map hn, hdg, map_smul, map_add, map_smul,
      map_smul, hI, hΔ]
    congr 1
    rw [smul_smul, hc, smul_add, smul_smul, hb, ← add_assoc, ← add_smul,
      ← Complex.ofReal_add, add_sub_cancel, isotropic, smul_sub, sub_smul]
    abel
  refine ⟨S.comp (reset p), ?_, he⟩
  apply KrausFamily.isTP_iff_forall_trace_map.mpr
  intro A
  change trace ((S.comp (reset p)).map A) = trace A
  rw [he, trace_smul, trace_isotropic hd, smul_eq_mul, mul_one]


private theorem test_rank {X : Type} [Fintype X] [DecidableEq X] (x : X × X → ℂ) :
    (trace (test X * vecMulVec x (star x))).re ≤
      (schmidtRank x : ℝ) * (trace (vecMulVec x (star x))).re := by
  have ht : star (eye X) ⬝ᵥ x = trace (schmidtCoeffMatrix x) := by
    rw [dotProduct, Fintype.sum_prod_type, trace]
    simp only [eye, Pi.star_apply, apply_ite star, star_one, star_zero, ite_mul,
      one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rfl
  rw [trace_mul_vecMulVec_star, test, vecMulVec_mulVec,
    dotProduct_smul, op_smul_eq_mul, mul_comm (star x ⬝ᵥ eye X),
    Matrix.star_dotProduct x (eye X), Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, ht, trace_vecMulVec, dotProduct_comm,
    star_dotProduct_eq_trace_conjTranspose_mul]
  exact norm_trace_sq_le_rank_mul _

theorem test_bound {X : Type} [Fintype X] [DecidableEq X] {m k : ℕ} (e : Fin m ≃ X)
    {ρ : Matrix (X × X) (X × X) ℂ}
    (h : HasSchmidtNumberLE k (ρ.submatrix (e.prodCongr e) (e.prodCongr e))) :
    (trace (test X * ρ)).re ≤ k * ρ.trace.re := by
  obtain ⟨I, _, z, hz, rfl⟩ := (ensemble_iff e _ _).mp h
  simp only [trace_sum, Complex.re_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ (test_rank (z i)).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hz i)) ?_)
  exact Complex.nonneg_iff.mp (posSemidef_vecMulVec_self_star (z i)).trace_nonneg |>.1

/-- A singlet bound for products in arbitrary local dimensions. -/
theorem overlap_cost {I : Type} [Fintype I] {D : I → ℕ} {F : I → ℝ} (hd : ∀ i, 1 < D i)
    {m k : ℕ} (e : Fin m ≃ Word D) {ρ : ∀ i, Pair (D i)}
    (hρ : ∀ i, trace (ρ i) = 1) (hf : ∀ i, trace (omegaProj (D i) * ρ i) = (F i : ℂ))
    (h : HasSchmidtNumberLE k ((gather D ρ).submatrix (e.prodCongr e) (e.prodCongr e))) :
    ∏ i, ((D i : ℝ) * F i) ≤ k := by
  classical
  have hh := test_bound e h
  rw [← gather_test, gather_mul, gather_trace, gather_trace] at hh
  simp only [test_letter (Nat.zero_lt_of_lt (hd _)), Matrix.smul_mul, trace_smul, hf,
    smul_eq_mul, hρ, prod_const_one, Complex.one_re, mul_one, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_prod, Complex.ofReal_re] at hh
  exact hh

/-- Independent separable preprocessing can be different at each letter. -/
theorem preprocess {I : Type} [Fintype I] {D : I → ℕ} {m k : ℕ} (e : Fin m ≃ Word D)
    {ρ σ : ∀ i, Pair (D i)} (H : ∀ i, ∃ T :
      SeparableOperation (Fin (D i)) (Fin (D i)) (Fin (D i)) (Fin (D i)), T.map (ρ i) = σ i)
    (h : HasSchmidtNumberLE k ((gather D ρ).submatrix (e.prodCongr e) (e.prodCongr e))) :
    HasSchmidtNumberLE k ((gather D σ).submatrix (e.prodCongr e) (e.prodCongr e)) := by
  classical
  choose S hS using H
  have hh := (SeparableOperation.independent D S).schmidt_le e h
  rw [SeparableOperation.independent_map] at hh
  simpa only [hS] using hh

/-- Cost of one isotropic letter before rounding the dimension. -/
def costFactor (d : ℕ) (f : ℝ) := max 1 (d * f)

/-- Replacing letters below the separability threshold with letters
on the threshold cannot increase the preparation cost. -/
theorem raise_fraction (hd : 1 < d) (f : ℝ) :
    ∃ T : SeparableOperation (Fin d) (Fin d) (Fin d) (Fin d),
      T.map (isotropic d f) = isotropic d (costFactor d f / d) := by
  have h0 : 0 < (d : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hd
  by_cases h : d * f ≤ 1
  · rw [costFactor, max_eq_left h]
    obtain ⟨T, _, he⟩ := low_fraction hd (one_div_nonneg.mpr h0.le)
      (show d * (1 / (d : ℝ)) ≤ 1 by rw [mul_div_cancel₀ _ h0.ne'])
    exact ⟨T, by rw [he, trace_isotropic hd, one_smul]⟩
  rw [costFactor, max_eq_right (le_of_not_ge h), mul_div_cancel_left₀ _ h0.ne']
  exact ⟨SeparableOperation.id _ _, SeparableOperation.map_id _⟩

/-- For every collection of isotropic pairs the product lower bound
uses one, instead of dF, on each freely preparable letter. -/
theorem cost_lower {I : Type} [Fintype I] {D : I → ℕ} {F : I → ℝ} (hd : ∀ i, 1 < D i)
    {m k : ℕ} (e : Fin m ≃ Word D)
    (h : HasSchmidtNumberLE k ((gather D (fun i ↦ isotropic (D i) (F i))).submatrix
      (e.prodCongr e) (e.prodCongr e))) : ∏ i, costFactor (D i) (F i) ≤ k := by
  have hh := preprocess e (fun i ↦ raise_fraction (hd i) (F i)) h
  have h0 (i : I) : (D i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (hd i)).ne'
  simpa only [mul_div_cancel₀ _ (h0 _)] using
    overlap_cost hd e (fun i ↦ trace_isotropic (hd i) _)
      (fun i ↦ fraction_isotropic (hd i) _) hh


/-- Equivalent dephasing parameter, with zero for free letters. -/
def retention (d : ℕ) (f : ℝ) := (costFactor d f - 1) / (d - 1 : ℝ)

theorem retention_spec (hd : 1 < d) (hf : f ≤ 1) :
    retention d f ∈ Set.Icc (0 : ℝ) 1 ∧ Dephasing.weight d (retention d f) = costFactor d f := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hm := sub_pos.mpr hd'
  have hh : costFactor d f ≤ d := max_le hd'.le
    (mul_le_of_le_one_right (zero_lt_one.trans hd').le hf)
  refine ⟨⟨div_nonneg (sub_nonneg.mpr (le_max_left _ _)) hm.le, ?_⟩, ?_⟩
  · rw [retention, div_le_iff₀ hm]
    linarith
  rw [Dephasing.weight, retention, mul_div_cancel₀ _ hm.ne', add_sub_cancel]

theorem prepares (hd : 1 < d) (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    ∃ T : SeparableOperation (Fin d) (Fin d) (Fin d) (Fin d),
      T.map (twinned d (Dephasing.fraction d (retention d f))) = isotropic d f := by
  have h0 : 0 < (d : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hd
  by_cases h : d * f ≤ 1
  · obtain ⟨T, _, he⟩ := low_fraction hd hf.1 h
    exact ⟨T, by rw [he, trace_twinned hd, one_smul]⟩
  obtain ⟨S, _, _, _, _, he⟩ := exists_mixer hd
  refine ⟨S, ?_⟩
  rw [he, Dephasing.fraction, (retention_spec hd hf.2).2, costFactor,
    max_eq_right (le_of_not_ge h), mul_div_cancel_left₀ _ h0.ne']

/-- At all singlet fractions, a clipped dephased source gives an upper bound. -/
theorem prepare_product {I : Type} [Fintype I] {D : I → ℕ} {F : I → ℝ}
    (hd : ∀ i, 1 < D i) (hf : ∀ i, F i ∈ Set.Icc (0 : ℝ) 1)
    {m k : ℕ} (e : Fin m ≃ Word D)
    (h : HasSchmidtNumberLE k ((gather D (fun i ↦ twinned (D i)
      (Dephasing.fraction (D i) (retention (D i) (F i))))).submatrix
        (e.prodCongr e) (e.prodCongr e))) :
    HasSchmidtNumberLE k ((gather D (fun i ↦ isotropic (D i) (F i))).submatrix
      (e.prodCongr e) (e.prodCongr e)) :=
  preprocess e (fun i ↦ prepares (hd i) (hf i)) h

/-- Full-dimension test for the entire isotropic family. Fractions below
the separability threshold can be clipped to that threshold. -/
theorem isotropic_all {I : Type} [Fintype I] {D : I → ℕ} {F : I → ℝ}
    (hd : ∀ i, 1 < D i) (hf : ∀ i, F i ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (e : Fin m ≃ Word D) :
    HasSchmidtNumberLE (m - 1) ((gather D (fun i ↦ isotropic (D i) (F i))).submatrix
      (e.prodCongr e) (e.prodCongr e)) ↔
      2 ≤ score D (fun i ↦ ratio (D i) (costFactor (D i) (F i) / D i)) := by
  let g (i : I) := Dephasing.fraction (D i) (retention (D i) (F i))
  have hg (i : I) : g i = costFactor (D i) (F i) / D i := by
    unfold g
    rw [Dephasing.fraction, (retention_spec (hd i) (hf i).2).2]
  have hs (i : I) := Dephasing.fraction_spec (hd i) (retention_spec (hd i) (hf i).2).1
  simp_rw [← hg]
  constructor
  · intro h
    apply (isotropic_iff hd (F := g) (fun i ↦ (hs i).1) (fun i ↦ (hs i).2) e).mp
    simp_rw [hg]
    exact preprocess e (fun i ↦ raise_fraction (hd i) (F i)) h
  intro h
  exact prepare_product hd hf e
    ((twinned_iff hd (F := g) (fun i ↦ (hs i).1) (fun i ↦ (hs i).2) e).mpr h)

variable {n : ℕ} {F : Fin n → ℝ}

/-- Isotropic products in the common numbering of the word basis. -/
def block (d : ℕ) (F : Fin n → ℝ) : Pair (d ^ n) :=
  let e := (Dephasing.words d n).prodCongr (Dephasing.words d n)
  (gather (fun _ : Fin n ↦ d) (fun i ↦ isotropic d (F i))).submatrix e e

theorem block_copies (d n : ℕ) (f : ℝ) :
    block d (fun _ : Fin n ↦ f) = (bipartiteCopies n (isotropic d f)).submatrix
      ((Dephasing.words d n).prodCongr (Dephasing.words d n))
      ((Dephasing.words d n).prodCongr (Dephasing.words d n)) := rfl

theorem block_lower {k : ℕ} (hd : 1 < d) (h : HasSchmidtNumberLE k (block d F)) :
    ∏ i, costFactor d (F i) ≤ k :=
  cost_lower (D := fun _ : Fin n ↦ d) (F := F) (fun _ ↦ hd) (Dephasing.words d n) h

/-- Every d-dimensional letter budget meets the overlap bound exactly. -/
theorem block_iff (hd : 1 < d) (hf : ∀ i, F i ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    HasSchmidtNumberLE (d ^ r) (block d F) ↔ ∏ i, costFactor d (F i) ≤ (d : ℝ) ^ r := by
  refine ⟨fun h ↦ by simpa only [Nat.cast_pow] using block_lower hd h, fun h ↦ ?_⟩
  let a (i : Fin n) := retention d (F i)
  have hh : Dephasing.budget d a ≤ (d : ℝ) ^ r := by
    simpa only [Dephasing.budget, a, (retention_spec hd (hf _).2).2] using h
  have he := (Dephasing.schmidt_iff hd (a := a)
    (fun i ↦ (retention_spec hd (hf i).2).1) r).mpr hh
  rw [Dephasing.pairs_eq_twinned hd] at he
  exact prepare_product (D := fun _ : Fin n ↦ d) (F := F) (fun _ ↦ hd) hf
    (Dephasing.words d n) he

/-- Less than one letter of rounding overhead at arbitrary dimensions. -/
theorem block_bounds (hd : 1 < d) (hf : ∀ i, F i ∈ Set.Icc (0 : ℝ) 1) :
    let K := sInf {k | HasSchmidtNumberLE k (block d F)}
    ∏ i, costFactor d (F i) ≤ (K : ℝ) ∧ (K : ℝ) < d * ∏ i, costFactor d (F i) :=
  Dephasing.cost_bounds (S := {k | HasSchmidtNumberLE k (block d F)}) hd
    (one_le_prod₀ fun _ _ ↦ le_max_left _ _) (fun _ h ↦ block_lower hd h)
    (fun r ↦ (block_iff hd hf r).mpr)

/-- Asymptotic Schmidt characteristic, in bits, of every isotropic state. -/
theorem isotropic_rate (hd : 1 < d) (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ Real.logb 2
      (sInf {k | HasSchmidtNumberLE k (block d (fun _ : Fin n ↦ f))} : ℕ) / n)
      atTop (𝓝 (Real.logb 2 (max 1 (d * f)))) := by
  refine Dephasing.rate_of_bounds
    (K := fun n ↦ sInf {k | HasSchmidtNumberLE k (block d (fun _ : Fin n ↦ f))}) hd
    (zero_lt_one.trans_le (le_max_left _ _)) fun n ↦ ?_
  simpa only [costFactor, prod_const, card_univ, Fintype.card_fin] using
    block_bounds hd (F := fun _ : Fin n ↦ f) (fun _ ↦ hf)

end Matrix.FullDimension
