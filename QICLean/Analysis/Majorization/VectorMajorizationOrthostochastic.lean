/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Majorization.VectorMajorization
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The orthostochastic characterization of majorization

For real vectors, `x ≺ y` holds exactly when `x = O^{∘2} y` for a real orthogonal matrix `O`,
that is, `xᵢ = ∑ⱼ Oᵢⱼ² yⱼ`. This is clause 3 of Wolf's Theorem 8.4.

The proof moves `y` towards `x` by plane rotations. After sorting both vectors decreasingly, let
`k` be the first coordinate in which the current average `z` of `y` lies below `x`; then `z i > x i`
for some `i < k`. A rotation of the rows `i` and `k` of `O` moves the two averages towards each
other, with the same sum, until one of them agrees with `x`. The prefix sums still dominate those
of `x`, and one more coordinate agrees.

## Main results

* `Majorization.VectorMajorized.exists_orthostochastic`: Horn's theorem.
* `Majorization.vectorMajorized_iff_exists_orthostochastic`: clause 3 of Wolf's Theorem 8.4.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Chapter 8, Theorem 8.4, local source
  `Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 220--251.
* A. Horn, *Doubly stochastic matrices and the diagonal of a rotation matrix*, Amer. J. Math.
  76 (1954), 620--630.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace Majorization

variable {d : ℕ}

/-- A strictly monotone map from `Fin m` to `Fin d` does not decrease indices. -/
private theorem val_le_of_strictMono {m : ℕ} {e : Fin m → Fin d} (he : StrictMono e)
    (k : Fin m) : k.val ≤ (e k).val := by
  suffices h : ∀ t : ℕ, ∀ k : Fin m, k.val = t → t ≤ (e k).val from h _ k rfl
  intro t
  induction t with
  | zero => intro _ _; exact Nat.zero_le _
  | succ t ih =>
    intro k hk
    have hlt : (⟨t, by omega⟩ : Fin m) < k := by
      change t < k.val; omega
    have h1 := ih ⟨t, by omega⟩ rfl
    have h2 : (e ⟨t, by omega⟩).val < (e k).val := he hlt
    omega

/-- For an antitone vector, the sum over any `m` coordinates is at most the sum of the first
`m` coordinates. -/
theorem sum_le_vectorPrefix_of_antitone {f : Fin d → ℝ} (hf : Antitone f) (S : Finset (Fin d)) :
    ∑ i ∈ S, f i ≤ vectorPrefix f S.card := by
  classical
  let e := S.orderEmbOfFin rfl
  have hS : ∑ i ∈ S, f i = ∑ k : Fin S.card, f (e k) := by
    rw [← Finset.sum_coe_sort S]
    exact (Fintype.sum_equiv (S.orderIsoOfFin rfl).toEquiv.symm _ _ (fun i ↦ by
      simp only [e]
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg (fun a : S ↦ f a) ((S.orderIsoOfFin rfl).apply_symm_apply i).symm)).trans rfl
  have hcard : S.card ≤ d := by simpa using Finset.card_le_univ S
  have hP : vectorPrefix f S.card = ∑ k : Fin S.card, f (Fin.castLE hcard k) := by
    unfold vectorPrefix
    refine Finset.sum_bij' (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun k _ ↦ Fin.castLE hcard k) (by simp) (fun k _ ↦ by simp) (by simp) (by simp)
      (fun i _ ↦ rfl)
  rw [hS, hP]
  refine Finset.sum_le_sum fun k _ ↦ hf ?_
  change (Fin.castLE hcard k).val ≤ (e k).val
  simpa using val_le_of_strictMono (S.orderEmbOfFin rfl).strictMono k

/-- For an arbitrary vector, the sum over any `m` coordinates is at most the sum of its `m`
largest coordinates. -/
theorem sum_le_vectorPrefix_decreasingSort (z : Fin d → ℝ) (S : Finset (Fin d)) :
    ∑ i ∈ S, z i ≤ vectorPrefix (decreasingSort z) S.card := by
  classical
  let π := decreasingPerm z
  have h := sum_le_vectorPrefix_of_antitone (antitone_decreasingSort z) (S.map π.symm.toEmbedding)
  rw [Finset.card_map] at h
  refine le_trans (le_of_eq ?_) h
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [decreasingSort, π]

/-- Reindexing an orthogonal matrix along two equivalences gives an orthogonal matrix. -/
theorem submatrix_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : O ∈ orthogonalGroup n ℝ) (e f : n ≃ n) :
    O.submatrix e f ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff] at hO ⊢
  rw [transpose_submatrix, submatrix_mul_equiv O Oᵀ e f e, hO, submatrix_one_equiv]

/-- Rotating two rows of an orthogonal matrix moves the two orthostochastic averages of `y` to any
pair of values between them with the same sum, and leaves the other averages unchanged. -/
private theorem exists_rotate_rows {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ orthogonalGroup (Fin d) ℝ) (y : Fin d → ℝ) {i k : Fin d} (hik : i ≠ k) {a : ℝ}
    (hka : ∑ j, O k j ^ 2 * y j ≤ a) (hai : a ≤ ∑ j, O i j ^ 2 * y j) :
    ∃ O' ∈ orthogonalGroup (Fin d) ℝ, ∑ j, O' i j ^ 2 * y j = a ∧
      ∑ j, O' k j ^ 2 * y j = ∑ j, O i j ^ 2 * y j + ∑ j, O k j ^ 2 * y j - a ∧
      ∀ r, r ≠ i → r ≠ k → ∑ j, O' r j ^ 2 * y j = ∑ j, O r j ^ 2 * y j := by
  let f : ℝ → ℝ := fun θ ↦ ∑ j, (Real.cos θ * O i j + Real.sin θ * O k j) ^ 2 * y j
  obtain ⟨θ, -, hθ⟩ : a ∈ f '' Set.Icc 0 (Real.pi / 2) :=
    intermediate_value_Icc' (by positivity) (by fun_prop) (by simpa [f] using ⟨hka, hai⟩)
  have hcs := Real.cos_sq_add_sin_sq θ
  set c := Real.cos θ
  set s := Real.sin θ
  let O' : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r ↦
    if r = i then c • O i + s • O k else if r = k then -s • O i + c • O k else O r
  have hi : O' i = c • O i + s • O k := ite_eq_left rfl
  have hk : O' k = -s • O i + c • O k := (ite_eq_right hik.symm).trans (ite_eq_left rfl)
  have hr (r : Fin d) (h₁ : r ≠ i) (h₂ : r ≠ k) : O' r = O r :=
    (ite_eq_right h₁).trans (ite_eq_right h₂)
  have hdot (p q : Fin d) : O p ⬝ᵥ O q = (1 : Matrix (Fin d) (Fin d) ℝ) p q :=
    congrFun (congrFun ((mem_orthogonalGroup_iff (Fin d) ℝ).mp hO) p) q
  refine ⟨O', (mem_orthogonalGroup_iff (Fin d) ℝ).mpr ?_, ?_, ?_, fun r h₁ h₂ ↦ by rw [hr r h₁ h₂]⟩
  · ext p q
    change O' p ⬝ᵥ O' q = _
    have hrow (r : Fin d) : r = i ∨ r = k ∨ r ≠ i ∧ i ≠ r ∧ r ≠ k ∧ k ≠ r := by tauto
    have hki := hik.symm
    clear_value O'
    rcases hrow p with rfl | rfl | ⟨hp₁, hp₂, hp₃, hp₄⟩ <;>
      rcases hrow q with rfl | rfl | ⟨hq₁, hq₂, hq₃, hq₄⟩ <;>
      simp only [*, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Matrix.one_apply, ne_eq, not_false_eq_true, ite_true, ite_false] <;>
      linarith
  · simpa [hi, f] using hθ
  · rw [← hθ, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (O i j ^ 2 + O k j ^ 2) * y j * hcs

/-- Horn's theorem for a decreasing vector `x`, starting from any orthostochastic average `z` of
`y` whose prefix sums dominate those of `x`. If `z ≠ x`, let `k` be the first index with
`z k < x k`; some `i < k` has `x i < z i`, and a rotation in the coordinates `i` and `k` makes one
of the two agree with `x`. -/
private theorem exists_orthostochastic_of_vectorPrefix_le {x y : Fin d → ℝ} (hx : Antitone x)
    {O : Matrix (Fin d) (Fin d) ℝ} (hO : O ∈ orthogonalGroup (Fin d) ℝ) {z : Fin d → ℝ}
    (hz : ∀ i, z i = ∑ j, O i j ^ 2 * y j)
    (hpre : ∀ t ≤ d, vectorPrefix x t ≤ vectorPrefix z t) (hsum : ∑ i, x i = ∑ i, z i) :
    ∃ O ∈ orthogonalGroup (Fin d) ℝ, ∀ i, x i = ∑ j, O i j ^ 2 * y j := by
  classical
  induction hn : #{j | z j ≠ x j} using Nat.strong_induction_on generalizing O z with
  | _ n ih =>
  by_cases hle : ∀ j, x j ≤ z j
  · have h := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp hsum
    exact ⟨O, hO, fun j ↦ (h j (Finset.mem_univ j)).trans (hz j)⟩
  push Not at hle
  obtain ⟨k, hk : z k < x k, hmin⟩ := wellFounded_lt.has_min {k | z k < x k} hle
  have hmin' (j : Fin d) (hj : j < k) : x j ≤ z j := not_lt.mp fun h ↦ hmin j h hj
  obtain ⟨i, hi, hzi⟩ : ∃ i < k, x i < z i := by
    by_contra! h
    refine absurd (hpre (k + 1) k.isLt) (not_le.mpr ?_)
    refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨k, by simp, hk⟩
    rcases (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2)).lt_or_eq with h' | rfl
    exacts [h j h', hk.le]
  let a : ℝ := max (x i) (z i + z k - x k)
  have hxik : x k ≤ x i := hx hi.le
  have hxa : x i ≤ a := le_max_left _ _
  have haz : a ≤ z i := max_le hzi.le (by linarith)
  obtain ⟨O', hO', hi', hk', hr'⟩ := exists_rotate_rows hO y hi.ne (a := a)
    (by rw [← hz]; linarith) (by rwa [← hz])
  rw [← hz, ← hz] at hk'
  let z' : Fin d → ℝ := fun r ↦ ∑ j, O' r j ^ 2 * y j
  have hzr (r : Fin d) (h₁ : r ≠ i) (h₂ : r ≠ k) : z' r = z r := (hr' r h₁ h₂).trans (hz r).symm
  have hz' (r : Fin d) :
      z' r = z r + ((if r = i then a - z i else 0) + if r = k then z i - a else 0) := by
    by_cases h₁ : r = i
    · subst h₁; simp [z', hi', hi.ne]
    by_cases h₂ : r = k
    · subst h₂; simp only [z', hk', h₁, ite_false, ite_true]; ring
    simp [hzr r h₁ h₂, h₁, h₂]
  have hprefix {t : ℕ} (ht : (k : ℕ) < t) : vectorPrefix z' t = vectorPrefix z t := by
    have h : (i : ℕ) < t := lt_trans hi ht
    simp [vectorPrefix, hz', Finset.sum_add_distrib, h, ht]
  refine ih _ ?_ hO' (z := z') (fun _ ↦ rfl) (fun t ht ↦ ?_) ?_ rfl
  · rw [← hn]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr ↦ ?_, fun h ↦ ?_⟩)
    · by_cases h₁ : r = i
      · simp [h₁, hzi.ne']
      by_cases h₂ : r = k
      · simp [h₂, hk.ne]
      simpa [hzr r h₁ h₂] using hr
    · rcases max_choice (x i) (z i + z k - x k) with h' | h'
      · have := (Finset.ext_iff.mp h i).mpr (by simp [hzi.ne'])
        exact (Finset.mem_filter.mp this).2 (hi'.trans h')
      · have := (Finset.ext_iff.mp h k).mpr (by simp [hk.ne])
        refine (Finset.mem_filter.mp this).2 (hk'.trans ?_)
        simp only [a, h']; ring
  · rcases lt_or_ge (k : ℕ) t with h | h
    · exact (hpre t ht).trans_eq (hprefix h).symm
    · refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : j < k := Fin.lt_def.mpr ((Finset.mem_filter.mp hj).2.trans_le h)
      by_cases h₁ : j = i
      · subst h₁; exact hxa.trans_eq hi'.symm
      · exact (hmin' j hjk).trans_eq (hzr j h₁ hjk.ne).symm
  · rw [hsum, ← vectorPrefix_dim z, ← vectorPrefix_dim z', hprefix k.isLt]

/-- **Horn's theorem.** If `x ≺ y`, then `xᵢ = ∑ⱼ Oᵢⱼ² yⱼ` for a real orthogonal matrix `O`.
Wolf, Theorem 8.4, clause 3. -/
theorem VectorMajorized.exists_orthostochastic {x y : Fin d → ℝ} (h : VectorMajorized x y) :
    ∃ O ∈ orthogonalGroup (Fin d) ℝ, ∀ i, x i = ∑ j, O i j ^ 2 * y j := by
  obtain ⟨O, hO, hOx⟩ := exists_orthostochastic_of_vectorPrefix_le (y := decreasingSort y)
    (antitone_decreasingSort x) (one_mem _) (z := decreasingSort y)
    (fun i ↦ by simp [Matrix.one_apply]) h.1
    (by rw [sum_decreasingSort, sum_decreasingSort, h.2])
  refine ⟨O.submatrix (decreasingPerm x).symm (decreasingPerm y).symm,
    submatrix_mem_orthogonalGroup hO _ _, fun i ↦ ?_⟩
  have h := hOx ((decreasingPerm x).symm i)
  simp only [decreasingSort, Function.comp_apply, Equiv.apply_symm_apply] at h
  rw [h]
  exact Fintype.sum_equiv (decreasingPerm y) _ _ fun j ↦ by simp

/-- **Wolf's Theorem 8.4, clause 3.** For real vectors, `x ≺ y` holds exactly when
`xᵢ = ∑ⱼ Oᵢⱼ² yⱼ` for some real orthogonal matrix `O`. Wolf, Chapter 8, Theorem 8.4; local source
`Notes/WolfNoteTexSource/ch08_distance_measures.tex`, lines 220--251. -/
theorem vectorMajorized_iff_exists_orthostochastic (x y : Fin d → ℝ) :
    VectorMajorized x y ↔
      ∃ O ∈ orthogonalGroup (Fin d) ℝ, ∀ i, x i = ∑ j, O i j ^ 2 * y j := by
  refine ⟨VectorMajorized.exists_orthostochastic, ?_⟩
  rintro ⟨O, hO, hx⟩
  have hrow : O * Oᵀ = 1 := (mem_orthogonalGroup_iff (Fin d) ℝ).mp hO
  have hcol : Oᵀ * O = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hO
  refine (vectorMajorized_iff_exists_doublyStochastic x y).mpr ⟨Matrix.of fun i j ↦ O i j ^ 2,
    ?_, ?_⟩
  · rw [mem_doublyStochastic]
    refine ⟨fun i j ↦ sq_nonneg _, ?_, ?_⟩
    · ext i
      have h := congrFun (congrFun hrow i) i
      simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at h
      simpa [mulVec, dotProduct, sq] using h
    · ext j
      have h := congrFun (congrFun hcol j) j
      simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at h
      simpa [vecMul, dotProduct, sq, mul_comm] using h
  · ext i
    simp [hx i, mulVec, dotProduct]

end Majorization
