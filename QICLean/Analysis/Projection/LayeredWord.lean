/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import QICLean.Analysis.Projection.SweepContraction

/-!
# Words of commuting layers and their light cone

A layer is a list of pairwise commuting operators `Q_e`, and a word is a list of layers. Let `x` be
fixed by every `Q_e` with `e ∉ M 0`, where `M 0 ⊆ M 1 ⊆ ⋯`, and let `Q_e` commute with `Q_f` if
`e ∉ M (j + 1)` and `f ∈ M j`. Then a word with `n` layers acts on `x` in the same way as the word
in which only the operators with `e ∈ M n` are kept: an operator outside the light cone commutes
with everything applied before it and fixes `x`. There is no error.

For a frustration-free Hamiltonian the operators are the projections onto the kernels of the local
terms, and repeated sweeps through all terms converge to the projection onto the ground space.

## Main definitions

* `LayeredWord.layer`, `LayeredWord.word`.

## Main results

* `LayeredWord.word_apply_eq` — the light cone.
* `LayeredWord.norm_word_sub_le` — convergence of the sweeps.
-/

@[expose] public section

open scoped InnerProductSpace

namespace LayeredWord

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [DecidableEq ι]

/-- The product of the operators of a layer whose index is in `K`. -/
def layer (Q : ι → E →L[𝕜] E) (K : Finset ι) (l : List ι) : E →L[𝕜] E :=
  ((l.filter (· ∈ K)).map Q).prod

/-- The product of the layers, in which the last layer of the list acts first. -/
def word (Q : ι → E →L[𝕜] E) (K : Finset ι) (w : List (List ι)) : E →L[𝕜] E :=
  (w.map (layer Q K)).prod

variable {Q : ι → E →L[𝕜] E}

theorem layer_cons (K : Finset ι) (e : ι) (l : List ι) :
    layer Q K (e :: l) = (if e ∈ K then Q e else 1) * layer Q K l := by
  by_cases h : e ∈ K <;> simp [layer, h]

theorem word_cons (K : Finset ι) (l : List ι) (w : List (List ι)) :
    word Q K (l :: w) = layer Q K l * word Q K w := by simp [word]

theorem commute_layer {K : Finset ι} {l : List ι} {T : E →L[𝕜] E}
    (h : ∀ e ∈ l, e ∈ K → Commute T (Q e)) : Commute T (layer Q K l) := by
  refine Commute.list_prod_right _ _ fun S hS ↦ ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hS
  obtain ⟨h1, h2⟩ := List.mem_filter.mp he
  exact h e h1 (by simpa using h2)

theorem layer_apply_eq_self {K : Finset ι} {l : List ι} {x : E} (h : ∀ e ∈ l, e ∈ K → Q e x = x) :
    layer Q K l x = x := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [layer_cons, mul_apply_eq_comp, ih fun f hf ↦ h f (List.mem_cons_of_mem _ hf)]
    split_ifs with he
    · exact h e List.mem_cons_self he
    · rfl

/-- A layer of commuting operators factorizes. -/
theorem layer_eq_mul {K M : Finset ι} (hM : M ⊆ K) {l : List ι}
    (hl : ∀ e ∈ l, ∀ f ∈ l, Commute (Q e) (Q f)) :
    layer Q K l = layer Q M l * layer Q (K \ M) l := by
  induction l with
  | nil => simp [layer]
  | cons e l ih =>
    have h1 := ih fun a ha b hb ↦ hl a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have h2 : Commute (Q e) (layer Q M l) := commute_layer fun f hf _ ↦
      hl e List.mem_cons_self f (List.mem_cons_of_mem _ hf)
    rw [layer_cons, layer_cons, layer_cons, h1]
    by_cases hK : e ∈ K <;> by_cases hM' : e ∈ M
    · simp [hK, hM', mul_assoc]
    · simp only [hK, hM', ite_true, ite_false, Finset.mem_sdiff, not_false_eq_true, and_self,
        one_mul]
      rw [← mul_assoc, h2.eq, mul_assoc]
    · exact absurd (hM hM') hK
    · simp [hK, hM']

/-- **The light cone of a word of commuting layers.** -/
theorem word_apply_eq {M : ℕ → Finset ι} (hM : Monotone M)
    (hc : ∀ j, ∀ e ∉ M (j + 1), ∀ f ∈ M j, Commute (Q e) (Q f)) {x : E}
    (hx : ∀ e ∉ M 0, Q e x = x) : (w : List (List ι)) →
    (∀ l ∈ w, ∀ e ∈ l, ∀ f ∈ l, Commute (Q e) (Q f)) → ∀ {K : Finset ι}, M w.length ⊆ K →
      word Q K w x = word Q (M w.length) w x
  | [], _, _, _ => rfl
  | l :: w, hw, K, hK => by
    have ih := fun {K : Finset ι} (h : M w.length ⊆ K) ↦ word_apply_eq hM hc hx w
      (fun l hl ↦ hw l (List.mem_cons_of_mem _ hl)) h
    have hsub : M w.length ⊆ M (l :: w).length := hM (Nat.le_succ _)
    rw [word_cons, word_cons, mul_apply_eq_comp, mul_apply_eq_comp,
      ih (hsub.trans hK), ih hsub, layer_eq_mul hK (hw l List.mem_cons_self),
      mul_apply_eq_comp]
    congr 1
    have h1 : Commute (layer Q (K \ M (l :: w).length) l) (word Q (M w.length) w) := by
      refine Commute.list_prod_right _ _ fun S hS ↦ ?_
      obtain ⟨l', -, rfl⟩ := List.mem_map.mp hS
      refine commute_layer fun f _ hf ↦ (commute_layer fun e _ he ↦ ?_).symm
      exact (hc _ e (Finset.mem_sdiff.mp he).2 f hf).symm
    rw [← mul_apply_eq_comp, h1.eq, mul_apply_eq_comp,
      layer_apply_eq_self fun e _ he ↦ hx e fun h ↦ (Finset.mem_sdiff.mp he).2
        (hM (Nat.zero_le _) h)]

theorem word_append (K : Finset ι) (w w' : List (List ι)) :
    word Q K (w ++ w') = word Q K w * word Q K w' := by simp [word]

theorem word_pow (K : Finset ι) (w : List (List ι)) (n : ℕ) :
    word Q K w ^ n = word Q K (List.replicate n w).flatten := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [pow_succ', ih, List.replicate_succ, List.flatten_cons, word_append]

/-- The adjoint of a word of self-adjoint operators is the reversed word. -/
theorem adjoint_word [CompleteSpace E] (hQ : ∀ e, star (Q e) = Q e) (K : Finset ι)
    (w : List (List ι)) : star (word Q K w) = word Q K (w.map List.reverse).reverse := by
  have hl : ∀ l : List ι, star (layer Q K l) = layer Q K l.reverse := fun l ↦ by
    induction l with
    | nil => simp [layer]
    | cons e l ih =>
      have h1 : layer Q K (l.reverse ++ [e]) = layer Q K l.reverse * layer Q K [e] := by
        simp [layer, List.filter_append]
      rw [layer_cons, star_mul, ih, List.reverse_cons, h1, layer_cons]
      split_ifs <;> simp [layer, hQ]
  induction w with
  | nil => simp [word]
  | cons l w ih =>
    rw [word_cons, star_mul, ih, hl, List.map_cons, List.reverse_cons, word_append]
    simp [word]

/-- **The light cone of a polynomial of a word.** -/
theorem aeval_word_apply_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Q : ι → E →L[ℂ] E} [Fintype ι] {M : ℕ → Finset ι} (hM : Monotone M)
    (hc : ∀ j, ∀ e ∉ M (j + 1), ∀ f ∈ M j, Commute (Q e) (Q f)) {x : E}
    (hx : ∀ e ∉ M 0, Q e x = x) {w : List (List ι)}
    (hw : ∀ l ∈ w, ∀ e ∈ l, ∀ f ∈ l, Commute (Q e) (Q f)) (p : Polynomial ℝ) {K : Finset ι}
    (hK : M (p.natDegree * w.length) ⊆ K) :
    Polynomial.aeval (word Q K w) p x = Polynomial.aeval (word Q Finset.univ w) p x := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, _root_.sum_apply,
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn : n ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hlen : (List.replicate n w).flatten.length = n * w.length := by
    simp [List.length_flatten]
  have hl : ∀ l ∈ (List.replicate n w).flatten, ∀ e ∈ l, ∀ f ∈ l, Commute (Q e) (Q f) :=
    fun l hl ↦ by
      obtain ⟨w', hw', h⟩ := List.mem_flatten.mp hl
      rw [List.eq_of_mem_replicate hw'] at h
      exact hw l h
  have h1 := fun {K' : Finset ι} ↦ word_apply_eq hM hc hx _ hl (K := K')
  rw [hlen] at h1
  rw [_root_.smul_apply, _root_.smul_apply, word_pow, word_pow,
    h1 ((hM (Nat.mul_le_mul_right _ hn)).trans hK), ← h1 (Finset.subset_univ _)]

section Sweep

variable [CompleteSpace E] [Fintype ι]

/-- **Convergence of the sweeps.** Let the projections `h_e` annihilate the unit vector `v`, let
each fail to commute with at most `d` of the others, and let `∑ h_e ≥ γ` on the complement of `v`.
Then `t` sweeps through the layers `w`, which contain every index once, differ from the projection
onto the line of `v` by at most `(1 + γ/(d+1)²)^{-t/2}`. -/
theorem norm_word_sub_le {h : ι → E →L[𝕜] E} (hh : ∀ e, IsStarProjection (h e)) {v : E}
    (hv : ‖v‖ = 1) (hv0 : ∀ e, h e v = 0) {d : ℕ}
    (hd : ∀ e, ∃ s : Finset ι, s.card ≤ d ∧ ∀ f, f ≠ e → ¬ Commute (h e) (h f) → f ∈ s)
    {γ : ℝ} (hγ : 0 ≤ γ) (hgap : ∀ x : E, ⟪v, x⟫_𝕜 = 0 →
      γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (∑ e, h e) x⟫_𝕜)
    {w : List (List ι)} (hw : w.flatten.Nodup) (hw' : ∀ e, e ∈ w.flatten) (t : ℕ) (x : E) :
    ‖word (fun e ↦ 1 - h e) Finset.univ (List.replicate t w).flatten x - ⟪v, x⟫_𝕜 • v‖ ≤
      (√(1 + γ / ((d : ℝ) + 1) ^ 2))⁻¹ ^ t * ‖x‖ := by
  set l := w.flatten.reverse with hl
  have hln : l.Nodup := List.nodup_reverse.mpr hw
  have hlm : ∀ e, e ∈ l := fun e ↦ List.mem_reverse.mpr (hw' e)
  -- the sweep as a product over the natural numbers
  let k : ℕ → E →L[𝕜] E := fun i ↦ if hi : i < l.length then h l[i] else 0
  have hk : ∀ i (hi : i < l.length), k i = h l[i] := fun i hi ↦ by simp [k, hi]
  have key : ∀ n ≤ l.length, ContinuousLinearMap.complementProd k n =
      ((l.take n).reverse.map fun e ↦ 1 - h e).prod := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ContinuousLinearMap.complementProd_succ, ih (Nat.le_of_succ_le hn), hk n hn,
        List.take_succ_eq_append_getElem hn, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, List.prod_cons]
  have hword : ∀ w' : List (List ι), word (fun e ↦ 1 - h e) Finset.univ w' =
      (w'.flatten.map fun e ↦ 1 - h e).prod := by
    intro w'
    induction w' with
    | nil => rfl
    | cons a w' ih => rw [word_cons, ih]; simp [layer]
  have hsweep : word (fun e ↦ 1 - h e) Finset.univ w =
      ContinuousLinearMap.complementProd k l.length := by
    rw [key _ le_rfl, List.take_length, hword, hl, List.reverse_reverse]
  have hpow : word (fun e ↦ 1 - h e) Finset.univ (List.replicate t w).flatten =
      ContinuousLinearMap.complementProd k l.length ^ t := by
    rw [← hsweep]
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ, List.flatten_cons, word, List.map_append, List.prod_append,
        pow_succ']
      exact congrArg₂ _ rfl ih
  have hkp : ∀ i < l.length, IsStarProjection (k i) := fun i hi ↦ by rw [hk i hi]; exact hh _
  have hk0 : ∀ i < l.length, k i v = 0 := fun i hi ↦ by rw [hk i hi]; exact hv0 _
  have hbij : ∀ e, ∃! i : Fin l.length, l[(i : ℕ)] = e := fun e ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hlm e)
    exact ⟨⟨i, hi⟩, rfl, fun j hj ↦ Fin.ext ((List.Nodup.getElem_inj_iff hln).mp hj)⟩
  let σ : Fin l.length ≃ ι := Equiv.ofBijective (fun i ↦ l[(i : ℕ)])
    ((Function.bijective_iff_existsUnique _).mpr hbij)
  have hsum : ∑ i ∈ Finset.range l.length, k i = ∑ e, h e := by
    rw [Finset.sum_range, ← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ ↦ hk i i.isLt
  classical
  have hcard : ∀ i < l.length, ((Finset.range l.length).filter
      (fun j ↦ j ≠ i ∧ ¬Commute (k i) (k j))).card ≤ d := by
    intro i hi
    obtain ⟨s, hs, hs'⟩ := hd l[i]
    refine le_trans ?_ hs
    refine Finset.card_le_card_of_injOn (fun j ↦ if hj : j < l.length then l[j] else l[i]) ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      have hj1 := Finset.mem_range.mp hj1
      rw [hk i hi, hk j hj1] at hj3
      simp only [hj1, dite_true]
      exact hs' _ (fun h ↦ hj2 ((List.Nodup.getElem_inj_iff hln).mp h)) hj3
    · intro j hj j' hj' hjj
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj')).1
      simp only [h1, h2, dite_true] at hjj
      exact (List.Nodup.getElem_inj_iff hln).mp hjj
  have hfix : (ContinuousLinearMap.complementProd k l.length ^ t) v = v := by
    have h1 := ContinuousLinearMap.complementProd_apply_of_forall_apply_eq_zero hk0
    clear hpow
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', mul_apply_eq_comp, ih, h1]
  set y := x - ⟪v, x⟫_𝕜 • v with hy
  have hvv : ⟪v, v⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hvy : ⟪v, y⟫_𝕜 = 0 := by rw [hy, inner_sub_right, inner_smul_right, hvv]; ring
  have hyx : ‖y‖ ≤ ‖x‖ := by
    have h1 : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖⟪v, x⟫_𝕜 • v‖ ^ 2 := by
      have h2 := norm_add_sq (𝕜 := 𝕜) y (⟪v, x⟫_𝕜 • v)
      have h3 : ⟪y, v⟫_𝕜 = 0 := inner_eq_zero_symm.mp hvy
      rw [inner_smul_right, h3, mul_zero, map_zero, mul_zero, add_zero, hy, sub_add_cancel] at h2
      exact h2
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by nlinarith [sq_nonneg ‖⟪v, x⟫_𝕜 • v‖])
  have h1 := ContinuousLinearMap.norm_pow_complementProd_le_of_gap hkp hk0 hcard hγ
    (by rwa [hsum]) t hvy
  rw [hpow]
  have h2 : (ContinuousLinearMap.complementProd k l.length ^ t) x - ⟪v, x⟫_𝕜 • v =
      (ContinuousLinearMap.complementProd k l.length ^ t) y := by
    rw [hy, map_sub, map_smul, hfix]
  rw [h2]
  exact h1.trans (by gcongr)

end Sweep

end LayeredWord
