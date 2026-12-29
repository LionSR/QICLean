/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Kraus.Wielandt.ExactLength.StrictPositivity
public import QICLean.Kraus.Wielandt.Stochastic
import QICLean.Channel.KrausMap.KrausMap
import Mathlib.Algebra.Order.Algebra

/-!
# What level populations miss

A coherent shift and reset and the matrix-unit channel obtained from its transition
probabilities give the same level populations on every input at every time.
The first full-rank output on all nonzero positive inputs occurs `d` steps later for
the coherent channel. The same delay holds for full Kraus rank.

The underlying graph is the classical Wielandt graph on `d + 1` vertices. The proof
of its exponent `d² + 1` uses the two return lengths `d` and `d + 1`.
-/

@[expose] public section

noncomputable section

namespace Kraus

open Matrix
open scoped Matrix ComplexConjugate

section PopulationMatrix

variable {ι : Type*} [Fintype ι] {D : ℕ}

/-- The transition matrix for measuring in the standard basis after applying a channel
to standard basis states. Columns label inputs. -/
def populationMatrix (K : ι → Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ ∑ b, Complex.normSq (K b i j)

/-- A trace-preserving family gives a column-stochastic transition matrix. -/
theorem populationMatrix_mem_colStochastic {K : ι → Matrix (Fin D) (Fin D) ℂ} (hK : IsTP K) :
    populationMatrix K ∈ colStochastic ℝ (Fin D) := by
  apply mem_colStochastic_iff_sum.mpr
  refine ⟨fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _, ?_⟩
  intro j
  have h := congrArg (fun M ↦ M j j) hK
  have hsq (z : ℂ) : conj z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    hsq, Matrix.one_apply_eq] at h
  apply Complex.ofReal_injective
  simp only [populationMatrix, of_apply, Complex.ofReal_sum, Complex.ofReal_one]
  rwa [Finset.sum_comm]

/-- If each row of each Kraus letter has at most one nonzero entry, measuring after
any number of steps gives the same distribution as dephasing after every step.
The input may contain arbitrary coherences. -/
theorem diag_mapLM_pow_eq_stochasticFamily_of_row_support
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hs : ∀ b i j l, K b i j ≠ 0 → K b i l ≠ 0 → j = l)
    (X : Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :
    diag ((mapLM K ^ n) X) = diag ((mapLM (stochasticFamily (populationMatrix K)) ^ n) X) := by
  have hn (i j : Fin D) : 0 ≤ populationMatrix K i j :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hstep (Y : Matrix (Fin D) (Fin D) ℂ) (i : Fin D) :
      mapLM K Y i i = ∑ j, (populationMatrix K i j : ℂ) * Y j j := by
    rw [mapLM_apply, map_apply, Matrix.sum_apply]
    simp only [populationMatrix, of_apply, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun j b ↦ (Complex.normSq (K b i j) : ℂ) * Y j j)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, conjTranspose_apply, Complex.star_def]
    by_cases h : K b i j = 0
    · simp [h]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun l _ hlj ↦ ?_)]
    · rw [← Complex.mul_conj, mul_right_comm]
    · rw [show K b i l = 0 from Classical.byContradiction fun hl ↦ hlj (hs b i l j hl h), zero_mul]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      stochasticFamily_mapLM _ hn]
    funext i
    simp only [diag_apply, diagonal_apply_eq, hstep]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg ((populationMatrix K i j : ℂ) * ·)
      (congrFun ih j)

end PopulationMatrix

variable {d : ℕ}

private theorem shiftReset_row_support (d : ℕ) (b : Bool) (i j l : Fin (d + 1))
    (hj : shiftReset d b i j ≠ 0) (hl : shiftReset d b i l ≠ 0) : j = l := by
  cases b with
  | false =>
    simp only [shiftReset, nilpotentShift_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hj hl
    omega
  | true =>
    have h (a : Fin (d + 1)) (ha : shiftReset d true i a ≠ 0) : a = 0 := by
      by_contra hn
      apply ha
      rw [shiftReset, Matrix.smul_apply, mul_single_apply_of_ne _ _ _ _ _ hn, smul_zero]
    exact (h j hj).trans (h l hl).symm

/-- The two channels agree on every output population for every time and input. -/
theorem shiftReset_diag_mapLM_pow (d n : ℕ) (X : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    diag ((mapLM (shiftReset d) ^ n) X) =
      diag ((mapLM (stochasticFamily (populationMatrix (shiftReset d))) ^ n) X) :=
  diag_mapLM_pow_eq_stochasticFamily_of_row_support _ (shiftReset_row_support d) X n

private theorem shiftReset_positive_iff (i j : Fin (d + 1)) :
    0 < populationMatrix (shiftReset d) i j ↔
      j.val = i.val + 1 ∨ (j.val = 0 ∧ (i.val = d ∨ i.val + 1 = d)) := by
  rw [populationMatrix, of_apply, Finset.sum_pos_iff_of_nonneg
    (fun _ _ ↦ Complex.normSq_nonneg _)]
  simp only [Finset.mem_univ, true_and, Complex.normSq_pos, Bool.exists_bool]
  have hc : (↑(Real.sqrt 2) : ℂ)⁻¹ ≠ 0 := by positivity
  by_cases hj : j = 0
  · subst j
    simp only [shiftReset, nilpotentShift_apply, Matrix.smul_apply, smul_eq_mul, ne_eq,
      mul_eq_zero, hc, false_or, mul_single_apply_same, mul_one, Matrix.sub_apply,
      Matrix.one_apply, Fin.val_last, Fin.val_zero, Fin.ext_iff]
    split_ifs <;> norm_num <;> first | contradiction | omega
  · have hj' : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [shiftReset, nilpotentShift_apply, mul_single_apply_of_ne _ _ _ _ _ hj, hj']

section Graph

variable {P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
  (hp : P ∈ colStochastic ℝ (Fin (d + 1)))
  (hedge : ∀ i j, 0 < P i j ↔ j.val = i.val + 1 ∨
    (j.val = 0 ∧ (i.val = d ∨ i.val + 1 = d)))

include hp in
private theorem join_paths {a b c : Fin (d + 1)} {r s : ℕ}
    (hr : 0 < (P ^ r) a b) (hs : 0 < (P ^ s) b c) :
    0 < (P ^ (r + s)) a c := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg
    (nonneg_of_mem_colStochastic (pow_mem hp r)) (nonneg_of_mem_colStochastic (pow_mem hp s)))
    ⟨b, Finset.mem_univ _, mul_pos hr hs⟩

include hp hedge in
private theorem descent (n : ℕ) (i j : Fin (d + 1)) (h : i.val + n = j.val) :
    0 < (P ^ n) i j := by
  induction n generalizing j with
  | zero =>
    rw [show i = j from Fin.ext (by omega), pow_zero, Matrix.one_apply_eq]
    exact zero_lt_one
  | succ n ih =>
    let a : Fin (d + 1) := ⟨i.val + n, by omega⟩
    refine join_paths hp (ih a rfl) ?_
    rw [pow_one]
    exact (hedge _ _).mpr (Or.inl h.symm)

include hp hedge in
private theorem return_path (hd : 0 < d) {t : ℕ}
    (ht : t ∈ AddSubmonoid.closure {d, d + 1}) : 0 < (P ^ t) 0 0 := by
  induction ht using AddSubmonoid.closure_induction with
  | mem t ht =>
    have hh : t = d ∨ t = d + 1 := by simpa using ht
    let a : Fin (d + 1) := ⟨t - 1, by omega⟩
    have hp' : 0 < (P ^ 1) a 0 := by
      rw [pow_one]
      exact (hedge _ _).mpr (Or.inr ⟨rfl, by unfold a; simp only; omega⟩)
    have h := join_paths hp (descent hp hedge (t - 1) 0 a (by simp [a])) hp'
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)] at h
  | zero => simp
  | add _ _ _ _ h₁ h₂ => exact join_paths hp h₁ h₂

private theorem loop_padding (hd : 0 < d) (i j : Fin (d + 1)) :
    ∃ a : Fin (d + 1), (a.val = d ∨ a.val + 1 = d) ∧ i.val ≤ a.val ∧
      ∃ t ∈ AddSubmonoid.closure {d, d + 1}, a.val - i.val + t + j.val = d ^ 2 := by
  have hprod : d * (d + 1) = d ^ 2 + d := by ring
  have hsq : d ≤ d ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hd
  by_cases h : j.val ≤ i.val
  · refine ⟨Fin.last d, Or.inl rfl, Nat.le_of_lt_succ i.isLt, d ^ 2 - (d - i.val + j.val),
      shiftReset_mem_return_times hd (by omega), ?_⟩
    simp only [Fin.val_last]
    omega
  by_cases he : j.val = i.val + 1
  · exact ⟨⟨d - 1, by omega⟩, Or.inr (by simp only; omega), by simp only; omega, d ^ 2 - d,
      shiftReset_mem_return_times hd (by omega), by simp only; omega⟩
  let r := d + i.val - j.val
  let Γ := AddSubmonoid.closure ({d, d + 1} : Set ℕ)
  have h₁ := Γ.nsmul_mem (show d ∈ Γ from AddSubmonoid.subset_closure (by simp)) (d - 2 - r)
  have h₂ := Γ.nsmul_mem (show d + 1 ∈ Γ from AddSubmonoid.subset_closure (by simp)) r
  rw [smul_eq_mul] at h₁ h₂
  refine ⟨Fin.last d, Or.inl rfl, Nat.le_of_lt_succ i.isLt, _, add_mem h₁ h₂, ?_⟩
  have hr : d - 2 - r + r + 2 = d := by unfold r; omega
  have hmul := congrArg (fun x ↦ x * d) hr
  simp only [Nat.add_mul, ← pow_two] at hmul
  rw [Nat.mul_add r, Nat.mul_one, Fin.val_last]
  unfold r at *
  omega

include hp hedge in
private theorem all_paths (hd : 0 < d) (i j : Fin (d + 1)) :
    0 < (P ^ (d ^ 2 + 1)) i j := by
  obtain ⟨a, ha, hi, t, ht, he⟩ := loop_padding hd i j
  have h₁ := descent hp hedge j.val 0 j (by simp)
  have h₂ := return_path hp hedge hd ht
  have h₃ : 0 < (P ^ 1) a 0 := by rw [pow_one]; exact (hedge _ _).mpr (Or.inr ⟨rfl, ha⟩)
  have h₄ := descent hp hedge (a.val - i.val) i a (by omega)
  rw [show d ^ 2 + 1 = (a.val - i.val + 1) + (t + j.val) by omega]
  exact join_paths hp (join_paths hp h₄ h₃) (join_paths hp h₂ h₁)

include hedge in
private theorem path_length (n : ℕ) (i j : Fin (d + 1)) (h : (P ^ n) i j ≠ 0)
    (hp' : ∀ a b, 0 ≤ P a b) :
    ∃ t ∈ AddSubmonoid.closure {d, d + 1}, i.val + n = j.val + t := by
  induction n generalizing i with
  | zero =>
    by_cases he : i = j
    · exact ⟨0, zero_mem _, by rw [he]⟩
    · simp [he] at h
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp ha
    obtain ⟨t, ht, he⟩ := ih a h₂
    rcases (hedge i a).mp (lt_of_le_of_ne (hp' _ _) (Ne.symm h₁)) with h | ⟨h, he'⟩
    · exact ⟨t, ht, by omega⟩
    have hm : i.val + 1 ∈ AddSubmonoid.closure {d, d + 1} := by
      apply AddSubmonoid.subset_closure
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    exact ⟨t + (i.val + 1), add_mem ht hm, by omega⟩

include hp hedge in
private theorem missed_path (hd : 0 < d) : (P ^ (d ^ 2)) (Fin.last d) (Fin.last d) = 0 := by
  have hh : 0 < d ^ 2 := by positivity
  by_contra h
  rw [← Nat.sub_add_cancel hh, pow_succ', Matrix.mul_apply] at h
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp ha
  have h := (hedge (Fin.last d) a).mp (lt_of_le_of_ne
    (nonneg_of_mem_colStochastic hp) (Ne.symm h₁))
  obtain ⟨t, ht, he⟩ := path_length hedge _ a (Fin.last d) h₂
    (fun _ _ ↦ nonneg_of_mem_colStochastic hp)
  have hprod : d * (d + 1) = d ^ 2 + d := by ring
  apply shiftReset_return_times_gap hd ht
  simp only [Fin.val_last] at h he
  omega

end Graph

/-- Both indices of the stochastic channel obtained by measuring the shift and reset
are the classical Wielandt exponent `d² + 1`. -/
theorem shiftReset_stochastic_indices (hd : 0 < d) :
    let L := stochasticFamily (populationMatrix (shiftReset d))
    wielandtIndex L = d ^ 2 + 1 ∧ positivityImprovingIndex (mapLM L) = d ^ 2 + 1 := by
  let P := populationMatrix (shiftReset d)
  let L := stochasticFamily P
  have hp : P ∈ colStochastic ℝ (Fin (d + 1)) :=
    populationMatrix_mem_colStochastic (shiftReset_isTP hd)
  have hn (i j : Fin (d + 1)) : 0 ≤ P i j := nonneg_of_mem_colStochastic hp
  have htp : IsTP L := stochasticFamily_isTP P hp
  have hW : wordSpan L (d ^ 2 + 1) = ⊤ :=
    (stochasticFamily_wordSpan_succ_eq_top_iff P hn _).mpr
      (all_paths hp shiftReset_positive_iff hd)
  have hI : IsPositivityImproving (mapLM L ^ (d ^ 2 + 1)) := by
    rw [isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan]
    exact vectorSpreadSpan_eq_top_of_wordSpan_eq_top _ hW
  have hnot : ¬ IsPositivityImproving (mapLM L ^ (d ^ 2)) := by
    intro h
    have hs : 1 ≤ d ^ 2 := Nat.succ_le_of_lt (by positivity)
    rw [isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan, ← Nat.sub_add_cancel hs] at h
    have hm := (stochasticFamily_vectorSpreadSpan_succ_iff P hn _).mp h
      (Fin.last d) (Fin.last d)
    rw [Nat.sub_add_cancel hs, missed_path hp shiftReset_positive_iff hd]
      at hm
    exact lt_irrefl _ hm
  constructor
  · refine le_antisymm (wielandtIndex_le_of_wordSpan_eq_top_of_isTP L htp hW)
      (Nat.succ_le_of_lt ?_)
    by_contra! h
    apply hnot
    rw [isPositivityImproving_mapLM_pow_iff_vectorSpreadSpan]
    exact vectorSpreadSpan_eq_top_of_wordSpan_eq_top _
      (hasFullWordSpanFrom_wielandtIndex L ⟨_, Nat.succ_pos _, hW⟩ _ h)
  · refine le_antisymm (positivityImprovingIndex_le _ hI) (Nat.succ_le_of_lt ?_)
    by_contra! h
    exact hnot ((isPositivityImproving_pow_positivityImprovingIndex ⟨_, hI⟩).pow_of_ge
      (isPositiveMap_mapLM L) (isTracePreservingMap_mapLM_of_isTP L htp) h)

/-- Coherence delays both strict positivity and injectivity by exactly `d` steps
on `d + 1` levels, although all output populations are the same at all times. -/
theorem shiftReset_population_delay (hd : 0 < d) :
    let K := shiftReset d
    let L := stochasticFamily (populationMatrix K)
    wielandtIndex K = wielandtIndex L + d ∧
      positivityImprovingIndex (mapLM K) = positivityImprovingIndex (mapLM L) + d := by
  obtain ⟨hW, hI⟩ := shiftReset_stochastic_indices hd
  dsimp only
  rw [shiftReset_wielandtIndex hd, shiftReset_positivityImprovingIndex hd, hW, hI]
  constructor <;> ring

end Kraus
