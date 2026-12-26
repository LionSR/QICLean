/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import QICLean.Analysis.Calculus.PowerSeriesPropagator
public import QICLean.Circuit.Protocol.ContractionWordDilation

/-!
# The truncated power series of a propagator as a word of local factors

Let `Y_P(h) = ∑_{n ≤ P} h^n Y_n` be the truncated power series of the propagator of the generator
`∑_j t^j A_j`, with `A_j = ∑_ℓ a_{j,ℓ}`, and let `e` be matrix units of a register commuting with
all `a_{j,ℓ}`. The recursion `(n + 1) Y_{n+1} = ∑_{j ≤ n} A_j Y_{n-j}` writes `Y_P(h)` as the corner
at the slot `0` of a product of factors `1 + e_{pq} x`, `p ≠ q`, each with `x` a multiple of the
identity or of one `a_{j,ℓ}`. When the norms of the `x` add up to at most `7/12`, the factors are
multiples of contractions with total normalization at most `2`, and the dilation of the word on a
second register has the corner `Y_P(h) / 2`.

## Main definitions

* `QuantumCircuit.unipotent`, `QuantumCircuit.unipotentWord` — the factors `1 + e_{pq} x`.
* `QuantumCircuit.seriesWord` — the factors of the truncated power series.
* `QuantumCircuit.normalizedWord` — the contractions, with their slots in the second register.

## Main results

* `QuantumCircuit.corner_seriesWord` — the corner of the word is the truncated power series.
* `QuantumCircuit.sum_norm_seriesWord_le` — the total weight of the word.
* `QuantumCircuit.corner_dilationWord_normalizedWord` — the corner of the unitary dilation.
-/

@[expose] public section

open Matrix PowerSeriesPropagator
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QuantumCircuit

variable {n Λ : Type*} [Fintype n] [DecidableEq n]

/-- The factor `1 + e_{pq} x`. -/
def unipotent (e : ℕ → ℕ → Matrix n n ℂ) (p : ℕ × ℕ × Matrix n n ℂ) : Matrix n n ℂ :=
  1 + e p.1 p.2.1 * p.2.2

/-- The product of the factors of a list. -/
def unipotentWord (e : ℕ → ℕ → Matrix n n ℂ) (l : List (ℕ × ℕ × Matrix n n ℂ)) : Matrix n n ℂ :=
  (l.map (unipotent e)).prod

variable {e : ℕ → ℕ → Matrix n n ℂ} {P : ℕ}

/-- Factors with one common first slot, different from the second slots, multiply by adding. -/
theorem unipotentWord_of_forall_fst_eq (he : IsMatrixUnits {n | n ≤ P} e) {p : ℕ}
    (l : List (ℕ × ℕ × Matrix n n ℂ)) (hl : ∀ t ∈ l, t.1 = p ∧ t.2.1 ≠ p)
    (hc : ∀ t ∈ l, ∀ i j, Commute (e i j) t.2.2) :
    unipotentWord e l = 1 + (l.map fun t ↦ e p t.2.1 * t.2.2).sum := by
  induction l with
  | nil => simp [unipotentWord]
  | cons t l ih =>
    have ih := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))
      (fun s hs ↦ hc s (List.mem_cons_of_mem _ hs))
    obtain ⟨h1, h2⟩ := hl t List.mem_cons_self
    have h3 : e p t.2.1 * t.2.2 * (l.map fun t ↦ e p t.2.1 * t.2.2).sum = 0 := by
      rw [← List.sum_map_mul_left]
      refine List.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc t.2.2, ← (hc t List.mem_cons_self p s.2.1).eq,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, he.mul_ne _ _ _ _ h2, Matrix.zero_mul,
        Matrix.zero_mul]
    rw [unipotentWord, List.map_cons, List.prod_cons, ← unipotentWord, ih, unipotent, h1,
      List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul _ _ (List.sum _), h3]
    simp only [Matrix.one_mul, Matrix.mul_one, add_zero]
    abel

/-! ### The word of the power series -/

/-- The factors computing the coefficient of order `k + 1` in the slot `k + 1`. -/
noncomputable def seriesStep (w h : ℝ) (a : ℕ → Λ → Matrix n n ℂ) (L : List Λ) (k : ℕ) :
    List (ℕ × ℕ × Matrix n n ℂ) :=
  (List.range (k + 1)).flatMap fun j ↦ L.map fun ℓ ↦
    (k + 1, k - j, ((h / w) ^ (j + 1) * ((k : ℝ) + 1)⁻¹) • a j ℓ)

/-- The factors of the coefficients of order at most `k`, the lowest order on the right. -/
noncomputable def seriesSteps (w h : ℝ) (a : ℕ → Λ → Matrix n n ℂ) (L : List Λ) :
    ℕ → List (ℕ × ℕ × Matrix n n ℂ)
  | 0 => []
  | k + 1 => seriesStep w h a L k ++ seriesSteps w h a L k

/-- The factors adding the slots `1, …, P` to the slot `0`. -/
noncomputable def readout (n : Type*) [DecidableEq n] (w : ℝ) (P : ℕ) :
    List (ℕ × ℕ × Matrix n n ℂ) :=
  (List.range P).map fun k ↦ (0, k + 1, w ^ (k + 1) • (1 : Matrix n n ℂ))

/-- The word of the truncated power series. -/
noncomputable def seriesWord (w h : ℝ) (a : ℕ → Λ → Matrix n n ℂ) (L : List Λ) (P : ℕ) :
    List (ℕ × ℕ × Matrix n n ℂ) :=
  readout n w P ++ seriesSteps w h a L P

variable {w h : ℝ} {a : ℕ → Λ → Matrix n n ℂ} {L : List Λ}

omit [Fintype n] [DecidableEq n] in
private theorem mem_seriesStep {k : ℕ} {t : ℕ × ℕ × Matrix n n ℂ}
    (ht : t ∈ seriesStep w h a L k) : ∃ j ≤ k, ∃ ℓ ∈ L,
      t = (k + 1, k - j, ((h / w) ^ (j + 1) * ((k : ℝ) + 1)⁻¹) • a j ℓ) := by
  obtain ⟨j, hj, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp ht
  exact ⟨j, Nat.lt_succ_iff.mp (List.mem_range.mp hj), ℓ, hℓ, rfl⟩

omit [Fintype n] [DecidableEq n] in
private theorem mem_seriesSteps {k : ℕ} {t : ℕ × ℕ × Matrix n n ℂ}
    (ht : t ∈ seriesSteps w h a L k) : ∃ i < k, t ∈ seriesStep w h a L i := by
  induction k with
  | zero => simp [seriesSteps] at ht
  | succ k ih =>
    rcases List.mem_append.mp ht with ht | ht
    · exact ⟨k, Nat.lt_succ_self k, ht⟩
    · obtain ⟨i, hi, h⟩ := ih ht
      exact ⟨i, hi.trans (Nat.lt_succ_self k), h⟩

omit [Fintype n] in
/-- Each factor of the word has two distinct slots at most `P` and acts by a multiple of the
identity or of one of the `a j ℓ`, `j < P`. -/
theorem mem_seriesWord {t : ℕ × ℕ × Matrix n n ℂ} (ht : t ∈ seriesWord w h a L P) :
    t.1 ≤ P ∧ t.2.1 ≤ P ∧ t.1 ≠ t.2.1 ∧
      ((∃ c : ℝ, t.2.2 = c • 1) ∨ ∃ c : ℝ, ∃ j < P, ∃ ℓ ∈ L, t.2.2 = c • a j ℓ) := by
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
    have := List.mem_range.mp hk
    exact ⟨Nat.zero_le _, this, by simp, Or.inl ⟨_, rfl⟩⟩
  · obtain ⟨i, hi, ht⟩ := mem_seriesSteps ht
    obtain ⟨j, hj, ℓ, hℓ, rfl⟩ := mem_seriesStep ht
    exact ⟨hi, by simp only; omega, by simp only; omega, Or.inr ⟨_, j, by omega, ℓ, hℓ, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem length_seriesStep (k : ℕ) :
    (seriesStep w h a L k).length = (k + 1) * L.length := by
  simp [seriesStep, List.length_flatMap, List.sum_replicate]

omit [Fintype n] in
theorem length_seriesWord_le : (seriesWord w h a L P).length ≤ P + P * P * L.length := by
  have h1 : ∀ k ≤ P, (seriesSteps w h a L k).length ≤ k * (P * L.length) := by
    intro k hk
    induction k with
    | zero => simp [seriesSteps]
    | succ k ih =>
      rw [seriesSteps, List.length_append, length_seriesStep]
      have := ih (Nat.le_of_succ_le hk)
      nlinarith [Nat.mul_le_mul_right L.length hk]
  rw [seriesWord, List.length_append, readout, List.length_map, List.length_range]
  have := h1 P le_rfl
  nlinarith

omit [DecidableEq n] in
private theorem commute_smul_real {x y : Matrix n n ℂ} (h : Commute x y) (c : ℝ) :
    Commute x (c • y) := h.smul_right c

private theorem seriesSteps_mul_corner (he : IsMatrixUnits {n | n ≤ P} e)
    (hc : ∀ j ℓ, ∀ i i', Commute (e i i') (a j ℓ)) {k : ℕ} (hk : k ≤ P) :
    unipotentWord e (seriesSteps w h a L k) * e 0 0 =
      ∑ i ∈ Finset.range (k + 1),
        e i 0 * ((h / w) ^ i • coeff (fun j ↦ (L.map (a j)).sum) i) := by
  set A : ℕ → Matrix n n ℂ := fun j ↦ (L.map (a j)).sum
  induction k with
  | zero => simp [seriesSteps, unipotentWord]
  | succ k ih =>
    have ih := ih (Nat.le_of_succ_le hk)
    have h1 : unipotentWord e (seriesStep w h a L k) = 1 + ∑ j ∈ Finset.range (k + 1),
        e (k + 1) (k - j) * (((h / w) ^ (j + 1) * ((k : ℝ) + 1)⁻¹) • A j) := by
      rw [unipotentWord_of_forall_fst_eq he (p := k + 1) _ (fun t ht ↦ ?_) (fun t ht ↦ ?_)]
      · congr 1
        rw [seriesStep, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map,
          Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
          List.map_map]
        congr 1
        refine List.map_congr_left fun j _ ↦ ?_
        simp only [Function.comp_apply, List.map_map, A]
        rw [List.smul_sum, List.map_map, ← List.sum_map_mul_left]
        rfl
      · obtain ⟨j, hj, ℓ, -, rfl⟩ := mem_seriesStep ht
        exact ⟨rfl, by simp only; omega⟩
      · obtain ⟨j, hj, ℓ, -, rfl⟩ := mem_seriesStep ht
        exact fun i i' ↦ commute_smul_real (hc j ℓ i i') _
    have hcA : ∀ j i i', Commute (e i i') (A j) := fun j i i' ↦ by
      refine Commute.list_sum_right _ _ fun x hx ↦ ?_
      obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hx
      exact hc j ℓ i i'
    rw [seriesSteps, unipotentWord, List.map_append, List.prod_append, ← unipotentWord,
      ← unipotentWord, Matrix.mul_assoc, ih, h1, Matrix.add_mul, Matrix.one_mul,
      Finset.sum_range_succ _ (k + 1)]
    congr 1
    rw [Finset.sum_mul, coeff_succ, smul_smul, Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mul_sum, Finset.sum_eq_single (k - j) (fun i _ hi ↦ ?_)
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (e _ _), Matrix.smul_mul,
        ← (hcA j (k - j) 0).eq, ← Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        he.mul_same _ _ _ (show k - j ≤ P by omega), Matrix.mul_assoc, smul_mul_smul_comm]
      congr 1
      rw [mul_assoc, mul_comm _ ((h / w) ^ (k - j)), ← mul_assoc, ← pow_add,
        show j + 1 + (k - j) = k + 1 by omega]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (e _ _), Matrix.smul_mul,
        ← (hcA j i 0).eq, ← Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        he.mul_ne _ _ _ _ hi.symm, Matrix.zero_mul, Matrix.zero_mul]

/-- **The truncated power series is the corner of a word of local factors.** -/
theorem corner_seriesWord (hw : w ≠ 0) (he : IsMatrixUnits {n | n ≤ P} e)
    (hc : ∀ j ℓ, ∀ i i', Commute (e i i') (a j ℓ)) :
    e 0 0 * unipotentWord e (seriesWord w h a L P) * e 0 0 =
      e 0 0 * partialSum (fun j ↦ (L.map (a j)).sum) P h := by
  have h0 : ∀ i, e i 0 * e 0 0 = e i 0 := fun i ↦ he.mul_same _ _ _ (Nat.zero_le P)
  have h1 : unipotentWord e (readout n w P) =
      1 + ∑ k ∈ Finset.range P, e 0 (k + 1) * (w ^ (k + 1) • (1 : Matrix n n ℂ)) := by
    rw [unipotentWord_of_forall_fst_eq he (p := 0) _ (fun t ht ↦ ?_) (fun t ht ↦ ?_)]
    · rw [readout, List.map_map, Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map,
        ← List.map_coe_finRange_eq_range, List.map_map]
      rfl
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
      exact ⟨rfl, by simp⟩
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
      exact fun i i' ↦ commute_smul_real (Commute.one_right _) _
  rw [Matrix.mul_assoc, seriesWord, unipotentWord, List.map_append, List.prod_append,
    ← unipotentWord, ← unipotentWord, Matrix.mul_assoc, seriesSteps_mul_corner he hc le_rfl, h1,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_add]
  set Z : ℕ → Matrix n n ℂ := fun i ↦ (h / w) ^ i • coeff (fun j ↦ (L.map (a j)).sum) i
  have h2 : e 0 0 * ∑ i ∈ Finset.range (P + 1), e i 0 * Z i = e 0 0 * Z 0 := by
    rw [Finset.mul_sum, Finset.sum_eq_single 0 (fun i _ hi ↦ ?_) (by simp)]
    · rw [← Matrix.mul_assoc, h0]
    · rw [← Matrix.mul_assoc, he.mul_ne _ _ _ _ hi.symm, Matrix.zero_mul]
  have h3 : e 0 0 * ((∑ k ∈ Finset.range P, e 0 (k + 1) * (w ^ (k + 1) • (1 : Matrix n n ℂ))) *
      ∑ i ∈ Finset.range (P + 1), e i 0 * Z i) =
        ∑ k ∈ Finset.range P, e 0 0 * (w ^ (k + 1) • Z (k + 1)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk := Finset.mem_range.mp hk
    rw [Finset.mul_sum, Finset.sum_eq_single (k + 1) (fun i _ hi ↦ ?_)
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Matrix.mul_assoc (e _ _),
        he.mul_same _ _ _ (show k + 1 ≤ P by omega)]
      simp only [Z, Matrix.mul_smul, ← Matrix.mul_assoc, h0]
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Matrix.mul_assoc (e _ _),
        he.mul_ne _ _ _ _ hi.symm, Matrix.zero_mul, smul_zero]
  have h4 : ∀ i, w ^ i • Z i = h ^ i • coeff (fun j ↦ (L.map (a j)).sum) i := fun i ↦ by
    rw [smul_smul, ← mul_pow, mul_div_cancel₀ _ hw]
  rw [h2, h3, partialSum, Finset.sum_range_succ', Matrix.mul_add, add_comm, Finset.mul_sum]
  simp only [h4]
  simp [Z]

/-! ### The weight of the word -/

/-- The sum of the norms of the operators in the factors. -/
noncomputable def weight (l : List (ℕ × ℕ × Matrix n n ℂ)) : ℝ :=
  (l.map fun t ↦ ‖t.2.2‖).sum

theorem weight_append (l l' : List (ℕ × ℕ × Matrix n n ℂ)) :
    weight (l ++ l') = weight l + weight l' := by
  simp [weight]

theorem weight_seriesWord_le {α γ : ℝ} {b : Λ → ℝ} (hb : ∀ ℓ, 0 ≤ b ℓ)
    (hα : (L.map b).sum ≤ α) (hγ : 0 ≤ γ) (hh : 0 ≤ h) (hγh : 4 * (γ * h) ≤ 1)
    (hα1 : 16 * (P * (α * h)) ≤ 1) (ha : ∀ j ℓ, ‖a j ℓ‖ ≤ b ℓ * γ ^ j) :
    weight (seriesWord (1 / 4) h a L P) ≤ 7 / 12 := by
  have hα0 : 0 ≤ α := (List.sum_nonneg fun x hx ↦ by
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hx; exact hb ℓ).trans hα
  have h1 : ∀ k, weight (seriesStep (1 / 4) h a L k) ≤ 4 * (α * h) := by
    intro k
    have e : weight (seriesStep (1 / 4) h a L k) = ∑ j ∈ Finset.range (k + 1),
        (L.map fun ℓ ↦ ‖((h / (1 / 4)) ^ (j + 1) * ((k : ℝ) + 1)⁻¹) • a j ℓ‖).sum := by
      rw [weight, seriesStep, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map,
        Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
        List.map_map]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_apply, List.map_map]
      rfl
    rw [e]
    calc _ ≤ ∑ _j ∈ Finset.range (k + 1), ((k : ℝ) + 1)⁻¹ * (4 * (α * h)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc _ ≤ (L.map fun ℓ ↦ (((k : ℝ) + 1)⁻¹ * (4 * h)) * b ℓ).sum := by
                refine List.sum_le_sum fun ℓ _ ↦ ?_
                rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                calc _ ≤ (h / (1 / 4)) ^ (j + 1) * ((k : ℝ) + 1)⁻¹ * (b ℓ * γ ^ j) := by
                      gcongr; exact ha j ℓ
                  _ = ((k : ℝ) + 1)⁻¹ * (4 * h) * b ℓ * (4 * (γ * h)) ^ j := by
                      rw [show h / (1 / 4) = 4 * h by ring, show 4 * (γ * h) = γ * (4 * h) by ring,
                        mul_pow γ, pow_succ]
                      ring
                  _ ≤ ((k : ℝ) + 1)⁻¹ * (4 * h) * b ℓ * 1 := by
                      have := hb ℓ
                      gcongr
                      exact pow_le_one₀ (by positivity) hγh
                  _ = _ := mul_one _
            _ = (((k : ℝ) + 1)⁻¹ * (4 * h)) * (L.map b).sum := List.sum_map_mul_left ..
            _ ≤ (((k : ℝ) + 1)⁻¹ * (4 * h)) * α := by gcongr
            _ = _ := by ring
      _ = 4 * (α * h) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
          push_cast
          rw [mul_inv_cancel₀ (by positivity), one_mul]
  have h2 : ∀ k : ℕ, weight (seriesSteps (1 / 4) h a L k) ≤ k * (4 * (α * h)) := by
    intro k
    induction k with
    | zero => simp [seriesSteps, weight]
    | succ k ih => rw [seriesSteps, weight_append]; push_cast; linarith [h1 k]
  have h3 : weight (readout n (1 / 4) P) ≤ 1 / 3 := by
    have e : weight (readout n (1 / 4) P) =
        ∑ k ∈ Finset.range P, ‖((1 / 4 : ℝ) ^ (k + 1)) • (1 : Matrix n n ℂ)‖ := by
      rw [weight, readout, List.map_map, Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map,
        ← List.map_coe_finRange_eq_range, List.map_map]
      rfl
    have h1n : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
      cases isEmpty_or_nonempty n
      · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]; exact zero_le_one
      · exact norm_one.le
    rw [e]
    calc _ ≤ ∑ k ∈ Finset.range P, 1 / 4 * (1 / 4 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity), pow_succ']
          exact mul_le_of_le_one_right (by positivity) h1n
      _ ≤ _ := by
          rw [← Finset.mul_sum, geom_sum_eq (by norm_num), ← le_div_iff₀' (by norm_num),
            div_le_iff_of_neg (by norm_num)]
          have : 0 ≤ (1 / 4 : ℝ) ^ P := by positivity
          linarith
  rw [seriesWord, weight_append]
  have := h2 P
  linarith

/-! ### Normalization and dilation -/

/-- The factors `1 + e_{pq} x` divided by `1 + ‖x‖`. -/
noncomputable def contractions (e : ℕ → ℕ → Matrix n n ℂ) (l : List (ℕ × ℕ × Matrix n n ℂ)) :
    List (Matrix n n ℂ) :=
  l.map fun t ↦ (1 + ‖t.2.2‖)⁻¹ • unipotent e t

/-- The product of the normalizations `1 + ‖x‖`. -/
noncomputable def normalization (l : List (ℕ × ℕ × Matrix n n ℂ)) : ℝ :=
  (l.map fun t ↦ 1 + ‖t.2.2‖).prod

theorem normalization_pos (l : List (ℕ × ℕ × Matrix n n ℂ)) : 0 < normalization l :=
  List.prod_pos fun x hx ↦ by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
    positivity

theorem normalization_le_exp (l : List (ℕ × ℕ × Matrix n n ℂ)) :
    normalization l ≤ Real.exp (weight l) := by
  induction l with
  | nil => simp [normalization, weight]
  | cons t l ih =>
    rw [normalization, List.map_cons, List.prod_cons, ← normalization, weight, List.map_cons,
      List.sum_cons, ← weight, Real.exp_add]
    have := normalization_pos l
    gcongr
    rw [add_comm]
    exact Real.add_one_le_exp _

theorem smul_prod_contractions (e : ℕ → ℕ → Matrix n n ℂ) (l : List (ℕ × ℕ × Matrix n n ℂ)) :
    normalization l • (contractions e l).prod = unipotentWord e l := by
  induction l with
  | nil => simp [normalization, contractions, unipotentWord]
  | cons t l ih =>
    rw [normalization, List.map_cons, List.prod_cons, ← normalization, contractions, List.map_cons,
      List.prod_cons, ← contractions, unipotentWord, List.map_cons, List.prod_cons,
      ← unipotentWord, ← ih, ← smul_mul_smul_comm, smul_smul, mul_inv_cancel₀ (by positivity),
      one_smul]

/-- The contractions of a word, followed by a scalar making the total normalization `1 / 2`, with
the slots `1, 2, …`. -/
noncomputable def normalizedWord (e : ℕ → ℕ → Matrix n n ℂ) (l : List (ℕ × ℕ × Matrix n n ℂ)) :
    List (ℕ × Matrix n n ℂ) :=
  ((contractions e l ++ [(normalization l / 2) • (1 : Matrix n n ℂ)]).zipIdx 1).map Prod.swap

theorem mem_normalizedWord {l : List (ℕ × ℕ × Matrix n n ℂ)} {p : ℕ × Matrix n n ℂ}
    (hp : p ∈ normalizedWord e l) : p.1 ≠ 0 ∧ p.1 ≤ l.length + 1 ∧
      (p.2 = (normalization l / 2) • 1 ∨ ∃ t ∈ l, p.2 = (1 + ‖t.2.2‖)⁻¹ • unipotent e t) := by
  obtain ⟨⟨C, i⟩, hq, rfl⟩ := List.mem_map.mp hp
  have h1 := List.le_snd_of_mem_zipIdx hq
  have h2 := List.snd_lt_add_of_mem_zipIdx hq
  have h3 := List.fst_mem_of_mem_zipIdx hq
  rw [List.length_append, contractions, List.length_map, List.length_singleton] at h2
  simp only [Prod.fst_swap, Prod.snd_swap] at h1 h2 h3 ⊢
  refine ⟨by omega, by omega, ?_⟩
  rcases List.mem_append.mp h3 with h3 | h3
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h3
    exact Or.inr ⟨t, ht, rfl⟩
  · exact Or.inl (List.mem_singleton.mp h3)

theorem length_normalizedWord (l : List (ℕ × ℕ × Matrix n n ℂ)) :
    (normalizedWord e l).length = l.length + 1 := by
  simp [normalizedWord, contractions]

/-- The members of the normalized word are contractions. -/
theorem norm_le_one_of_mem_normalizedWord (he : IsMatrixUnits {n | n ≤ P} e)
    {l : List (ℕ × ℕ × Matrix n n ℂ)} (hl : ∀ t ∈ l, t.1 ≤ P ∧ t.2.1 ≤ P)
    (hw : weight l ≤ 7 / 12) {p : ℕ × Matrix n n ℂ} (hp : p ∈ normalizedWord e l) :
    ‖p.2‖ ≤ 1 := by
  have h1n : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    cases isEmpty_or_nonempty n
    · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]; exact zero_le_one
    · exact norm_one.le
  obtain ⟨-, -, h | ⟨t, ht, h⟩⟩ := mem_normalizedWord hp
  · have h2 : normalization l ≤ 2 := by
      refine (normalization_le_exp l).trans ((Real.exp_le_exp.mpr hw).trans ?_)
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.log_two_gt_d9]
    have h3 := normalization_pos l
    rw [h, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) h1n).trans (by linarith)
  · rw [h, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity),
      mul_one]
    refine (norm_add_le _ _).trans (add_le_add h1n ((norm_mul_le _ _).trans ?_))
    exact mul_le_of_le_one_left (norm_nonneg _) (he.norm_le_one (hl t ht).1 (hl t ht).2)

/-- The members of the normalized word commute with whatever commutes with the matrix units and the
operators of the word. -/
theorem commute_of_mem_normalizedWord {l : List (ℕ × ℕ × Matrix n n ℂ)} {x : Matrix n n ℂ}
    (hxe : ∀ i j, Commute x (e i j)) (hxl : ∀ t ∈ l, Commute x t.2.2) {p : ℕ × Matrix n n ℂ}
    (hp : p ∈ normalizedWord e l) : Commute x p.2 := by
  obtain ⟨-, -, h | ⟨t, ht, h⟩⟩ := mem_normalizedWord hp
  · rw [h]; exact commute_smul_real (Commute.one_right _) _
  · rw [h]
    exact commute_smul_real ((Commute.one_right _).add_right ((hxe _ _).mul_right (hxl t ht))) _

/-- **The corner of the unitary dilation of a word is half the word.** -/
theorem corner_dilationWord_normalizedWord {f : ℕ → ℕ → Matrix n n ℂ} {I : Set ℕ}
    (hf : IsMatrixUnits I f) (h0 : 0 ∈ I) (l : List (ℕ × ℕ × Matrix n n ℂ))
    (hfe : ∀ i j i' j', Commute (f i j) (e i' j')) (hfl : ∀ t ∈ l, ∀ i j, Commute (f i j) t.2.2) :
    f 0 0 * dilationWord f 0 (normalizedWord e l) * f 0 0 =
      (1 / 2 : ℝ) • (f 0 0 * unipotentWord e l) := by
  rw [corner_dilationWord hf h0 _ (fun p hp ↦ (mem_normalizedWord hp).1) ?_ ?_]
  · have e1 : (normalizedWord e l).map Prod.snd =
        contractions e l ++ [(normalization l / 2) • (1 : Matrix n n ℂ)] := by
      rw [normalizedWord, List.map_map, show Prod.snd ∘ Prod.swap = Prod.fst from rfl,
        List.zipIdx_map_fst]
    rw [e1, List.prod_append, List.prod_singleton, ← smul_prod_contractions, ← Matrix.mul_smul,
      smul_smul, mul_smul_comm, mul_one, one_div_mul_eq_div]
  · rw [normalizedWord, List.map_map, show Prod.fst ∘ Prod.swap = Prod.snd from rfl,
      List.zipIdx_map_snd]
    exact List.nodup_range'
  · exact fun p hp i j ↦ commute_of_mem_normalizedWord (hfe i j) (fun t ht ↦ hfl t ht i j) hp

end QuantumCircuit
