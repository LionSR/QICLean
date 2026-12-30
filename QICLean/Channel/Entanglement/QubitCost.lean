/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.QubitCanonicalCost

/-!
# Exact Schmidt budgets for arbitrary two-qubit states

The supremal filtered fraction controls every whole-qubit budget,
the full Schmidt number threshold and the asymptotic zero-error cost.
The letters may be independent and nonidentical. They need no symmetry,
full-rank assumption or positive lower bound on success probabilities.
-/

@[expose] public section

noncomputable section

namespace Matrix.FullDimension.Qubit

open Finset QuantumInfo Filter
open scoped Matrix Kronecker
open scoped Topology ComplexOrder

variable {n k : ℕ} {A : Fin n → Pair 2} {ρ : Pair 2} {f : ℝ}

/-- Independent qubit pairs in party-major order, with the same basis
numbering as for the dephased and isotropic products. -/
def word (A : Fin n → Pair 2) : Pair (2 ^ n) :=
  let e := (Dephasing.words 2 n).prodCongr (Dephasing.words 2 n)
  (gather (fun _ : Fin n ↦ 2) A).submatrix e e

theorem word_copies (n : ℕ) (ρ : Pair 2) :
    word (fun _ : Fin n ↦ ρ) = (bipartiteCopies n ρ).submatrix
      ((Dephasing.words 2 n).prodCongr (Dephasing.words 2 n))
      ((Dephasing.words 2 n).prodCongr (Dephasing.words 2 n)) := rfl

private theorem word_source (F : Fin n → ℝ) :
    word (fun i ↦ twinned 2 (F i)) = Dephasing.pairs 2 (fun i ↦ 2 * F i - 1) := by
  have he (i : Fin n) : Dephasing.fraction 2 (2 * F i - 1) = F i := by
    norm_num [Dephasing.fraction, Dephasing.weight]
  rw [Dephasing.pairs_eq_twinned (by decide)]
  simp_rw [he]
  rfl

private theorem to_word {F : Fin n → ℝ}
    (h : ∀ i, Produces (twinned 2 (F i)) (A i))
    (hs : HasSchmidtNumberLE k (Dephasing.pairs 2 (fun i ↦ 2 * F i - 1))) :
    HasSchmidtNumberLE k (word A) := by
  rw [← word_source F] at hs
  exact preprocess (D := fun _ : Fin n ↦ 2) (Dephasing.words 2 n)
    (ρ := fun i ↦ twinned 2 (F i)) (σ := A) h hs

private theorem from_word (hp : ∀ i, (A i).PosSemidef) (ht : ∀ i, trace (A i) = 1)
    (h : HasSchmidtNumberLE k (word A)) :
    HasSchmidtNumberLE k (block 2 (fun i ↦ best (A i))) :=
  preprocess_closure (D := fun _ : Fin n ↦ 2) (Dephasing.words 2 n)
    (A := A) (B := fun i ↦ isotropic 2 (best (A i)))
    (fun i ↦ approaches_best (hp i) (ht i)) h

private theorem above_floor (h : 1 / 2 ≤ f) : 1 ≤ (↑(2 : ℕ) : ℝ) * f := by
  norm_num
  linarith

private theorem positive_range (h : f ∈ Set.Icc (1 / 2 : ℝ) 1) :
    f ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) h.1, h.2⟩

private theorem valid_retention (h : f ∈ Set.Icc (1 / 2 : ℝ) 1) :
    2 * f - 1 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := h
  constructor <;> linarith

/-- The product of the single-letter filtered bounds is a lower
bound on every integer Schmidt budget. -/
theorem word_lower (hp : ∀ i, (A i).PosSemidef) (ht : ∀ i, trace (A i) = 1)
    (h : HasSchmidtNumberLE k (word A)) : ∏ i, 2 * best (A i) ≤ k := by
  have hh := block_lower (by decide : 1 < 2) (from_word hp ht h)
  have he (i : Fin n) : costFactor 2 (best (A i)) = 2 * best (A i) := by
    rw [costFactor, max_eq_right (above_floor (best_range (hp i)).1), Nat.cast_ofNat]
  simpa only [he] using hh

/-- Exact cost in qubits at every blocklength. -/
theorem word_iff (hp : ∀ i, (A i).PosSemidef) (ht : ∀ i, trace (A i) = 1) (r : ℕ) :
    HasSchmidtNumberLE (2 ^ r) (word A) ↔ ∏ i, 2 * best (A i) ≤ (2 : ℝ) ^ r := by
  refine ⟨fun h ↦ by simpa using word_lower hp ht h, fun h ↦ ?_⟩
  apply to_word (F := fun i ↦ best (A i)) (fun i ↦ prepares_best (hp i))
  apply (Dephasing.schmidt_iff (by decide : 1 < 2)
    (fun i ↦ valid_retention (best_range (hp i))) r).mpr
  norm_num [Dephasing.budget, Dephasing.weight]
  exact h

/-- Exact threshold for dropping below the full local dimension. -/
theorem word_deficient_iff (hp : ∀ i, (A i).PosSemidef) (ht : ∀ i, trace (A i) = 1) :
    HasSchmidtNumberLE (2 ^ n - 1) (word A) ↔
      2 ≤ ∏ i, (1 + Real.sqrt ((1 - best (A i)) / best (A i))) := by
  have hd : ∀ _ : Fin n, 1 < 2 := fun _ ↦ by decide
  have hl (i : Fin n) := above_floor (best_range (hp i)).1
  have hv (i : Fin n) := positive_range (best_range (hp i))
  let F (i : Fin n) := best (A i)
  have he : score (fun _ : Fin n ↦ 2) (fun i ↦ ratio 2 (F i)) =
      ∏ i, (1 + Real.sqrt ((1 - best (A i)) / best (A i))) := by
    norm_num [score, ratio, F]
  rw [← he]
  constructor
  · intro h
    exact (isotropic_iff (D := fun _ : Fin n ↦ 2) (F := F) hd hv hl
      (Dephasing.words 2 n)).mp (from_word hp ht h)
  intro h
  exact preprocess (D := fun _ : Fin n ↦ 2) (Dephasing.words 2 n)
    (ρ := fun i ↦ twinned 2 (F i)) (σ := A) (fun i ↦ prepares_best (hp i))
    ((twinned_iff (D := fun _ : Fin n ↦ 2) (F := F) hd hv hl (Dephasing.words 2 n)).mpr h)

/-- When the integer budget is arbitrary, the residual overhead is
strictly less than one bit. -/
theorem word_bounds (hp : ∀ i, (A i).PosSemidef) (ht : ∀ i, trace (A i) = 1) :
    let K := sInf {k | HasSchmidtNumberLE k (word A)}
    ∏ i, 2 * best (A i) ≤ (K : ℝ) ∧ (K : ℝ) < 2 * ∏ i, 2 * best (A i) := by
  have hh : 1 ≤ ∏ i, 2 * best (A i) :=
    one_le_prod₀ fun i _ ↦ by simpa using above_floor (best_range (hp i)).1
  simpa only [Nat.cast_ofNat] using Dephasing.cost_bounds
    (S := {k | HasSchmidtNumberLE k (word A)}) (by decide : 1 < 2) hh
    (fun _ h ↦ word_lower hp ht h) (fun r ↦ by
      simpa only [Nat.cast_ofNat, Set.mem_ofPred_eq] using (word_iff hp ht r).mpr)

/-- Regularized log Schmidt number in bits, for every two-qubit state. -/
theorem rate (hp : ρ.PosSemidef) (ht : trace ρ = 1) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (sInf
      {k | HasSchmidtNumberLE k (word (fun _ : Fin n ↦ ρ))} : ℕ) / n)
      atTop (𝓝 (Real.logb 2 (2 * best ρ))) := by
  refine Dephasing.rate_of_bounds
    (K := fun n ↦ sInf {k | HasSchmidtNumberLE k (word (fun _ : Fin n ↦ ρ))})
    (by decide : 1 < 2) (mul_pos (by norm_num) (positive_range (best_range hp)).1) fun n ↦ ?_
  simpa only [prod_const, card_univ, Fintype.card_fin, Nat.cast_ofNat] using
    word_bounds (A := fun _ : Fin n ↦ ρ) (fun _ ↦ hp) (fun _ ↦ ht)

/-- The only non-dyadic test for two identical letters. -/
theorem two_three (hp : ρ.PosSemidef) (ht : trace ρ = 1) :
    HasSchmidtNumberLE 3 (word (fun _ : Fin 2 ↦ ρ)) ↔ 2 * (2 * best ρ - 1) ^ 2 ≤ 1 := by
  have hh := word_deficient_iff (A := fun _ : Fin 2 ↦ ρ) (fun _ ↦ hp) (fun _ ↦ ht)
  have hf := two_fraction (positive_range (best_range hp))
    (by simpa using above_floor (best_range hp).1)
  norm_num [ratio] at hh hf
  exact hh.trans hf


/-- A rank argument across all powers gives a converse for the source.
Even taking closure at fixed input and normalized output cannot improve
the threshold for preparation from a dephased pair. -/
theorem approaches_source_iff (hp : ρ.PosSemidef) (ht : trace ρ = 1)
    (hf : f ∈ Set.Icc (1 / 2 : ℝ) 1) :
    Approaches (twinned 2 f) ρ ↔ best ρ ≤ f := by
  refine ⟨fun h ↦ ?_, fun h ↦ subset_closure
    ⟨prepares_of_bound hp hf.2 ((best_le_iff hp).mp h), ht⟩⟩
  by_contra! hg
  have hv : 1 ≤ (2 : ℝ) * f := by linarith [hf.1]
  have hp' := zero_lt_one.trans_le hv
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) (show 1 < (2 * best ρ) / (2 * f) by
    rw [one_lt_div hp']
    linarith)
  rw [div_pow, lt_div_iff₀ (pow_pos hp' _)] at hn
  let W := word (fun _ : Fin n ↦ ρ)
  have low (k : ℕ) (hk : HasSchmidtNumberLE k W) : (2 * best ρ) ^ n ≤ k := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using word_lower
      (A := fun _ : Fin n ↦ ρ) (fun _ ↦ hp) (fun _ ↦ ht) hk
  have high (r : ℕ) (hr : (2 * f) ^ n ≤ (↑(2 : ℕ) : ℝ) ^ r) :
      HasSchmidtNumberLE (2 ^ r) W := by
    apply preprocess_closure (D := fun _ : Fin n ↦ 2) (Dephasing.words 2 n)
      (A := fun _ ↦ twinned 2 f) (B := fun _ ↦ ρ) (fun _ ↦ h)
    change HasSchmidtNumberLE _ (word _)
    rw [word_source (fun _ : Fin n ↦ f)]
    apply (Dephasing.schmidt_iff (by decide : 1 < 2)
      (fun _ : Fin n ↦ valid_retention hf) r).mpr
    norm_num [Dephasing.budget, Dephasing.weight] at hr ⊢
    exact hr
  have hh := Dephasing.cost_bounds (S := {k | HasSchmidtNumberLE k W})
    (by decide : 1 < 2) (one_le_pow₀ hv : 1 ≤ (2 * f) ^ n)
    (fun k hk ↦ (pow_le_pow_left₀ hp'.le (by linarith : 2 * f ≤ 2 * best ρ) n).trans
      (low k hk)) high
  have he : Set.Nonempty {k | HasSchmidtNumberLE k W} := by
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt ((2 * f) ^ n)
      (show 1 < (↑(2 : ℕ) : ℝ) by norm_num)
    exact ⟨_, high r hr.le⟩
  have hz := (low _ (Nat.sInf_mem he)).trans_lt hh.2
  rw [Nat.cast_ofNat] at hz
  exact hz.not_ge hn.le

/-- Exact finite-branch synthesis and limiting synthesis have the same
criterion for a dephased source. -/
theorem produces_source_iff (hp : ρ.PosSemidef) (ht : trace ρ = 1)
    (hf : f ∈ Set.Icc (1 / 2 : ℝ) 1) :
    Produces (twinned 2 f) ρ ↔ best ρ ≤ f :=
  ⟨fun h ↦ (approaches_source_iff hp ht hf).mp (subset_closure ⟨h, ht⟩),
    fun h ↦ prepares_of_bound hp hf.2 ((best_le_iff hp).mp h)⟩

/-- The measured value on a diagonal Lorentz representative. -/
theorem mixture_iff {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hf : f ∈ Set.Icc (1 / 2 : ℝ) 1) :
    best (mixture w) ≤ f ↔ ∀ i, w i ≤ f := by
  have hp : (mixture w).PosSemidef := by
    exact posSemidef_sum _ fun i _ ↦ (posSemidef_vecMulVec_self_star _).smul
      (by exact_mod_cast hw i)
  have ht : trace (mixture w) = 1 := by
    simp only [mixture, trace_sum, trace_smul, trace_bellProj, smul_eq_mul, mul_one,
      ← Complex.ofReal_sum, hs, Complex.ofReal_one]
  exact ⟨fun h ↦ ((best_le_iff hp).mp h).cap hw hs, fun h ↦
    (produces_source_iff hp ht hf).mp (produces_mixture hf hw hs h)⟩

/-- Closed formula on the non-diagonal representative. -/
theorem exceptional_best {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    best (ChoiRectangular.choiMatrix (Wolf.nonDiagonalMap x)) = (1 + x) / 2 := by
  have hc := Wolf.nonDiagonalMap_isChannel hx.1 hx.2
  have hp := (ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef _).mp hc.cp
  have ht := ChoiRectangular.trace_choiMatrix_of_tracePreserving _ hc.tp
  have hf : (1 + x) / 2 ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  exact le_antisymm ((produces_source_iff hp ht hf).mp (prepares_exceptional hx hf.2 le_rfl))
    ((bound_best hp).exceptional hx (best_range hp).2)

end Matrix.FullDimension.Qubit
