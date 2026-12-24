/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Projection.LayeredWord
public import QICLean.Analysis.Projection.MatrixStarProjection
public import QICLean.Analysis.Projection.PhaseReflection
public import QICLean.Circuit.Protocol.FlaggedReflection
public import QICLean.Circuit.Protocol.QubitAncillas

/-!
# Local circuits for the phase reflection about a ground state

Let `v` be the common zero vector of local projections `h_e`, with `∑ h_e ≥ γ` on its complement.
Sweeps through the projections `1 - h_e` in layers with disjoint supports converge to `|v⟩⟨v|`, and
performing them coherently gives a circuit for `1 - b |v⟩⟨v|`. On a vector annihilated by all `h_e`
outside a set `K 0` only the projections in the light cone of `K 0` are needed, and leaving out the
others changes nothing.

## Main results

* `QuantumCircuit.exists_groundStateReflection_circuit`.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace QuantumCircuit

section Letters

variable {E : Type*} [DecidableEq E]

/-- The letters of a layered word with the number of their layer, counted from the right. -/
private def letters (K : Finset E) : List (List E) → List (ℕ × E)
  | [] => []
  | l :: w => (l.filter (· ∈ K)).map (fun e ↦ (w.length, e)) ++ letters K w

private theorem mem_letters {K : Finset E} {a : ℕ × E} : {w : List (List E)} → a ∈ letters K w →
    a.1 < w.length ∧ a.2 ∈ K
  | [], h => absurd h List.not_mem_nil
  | l :: w, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact ⟨by simp, by simpa using (List.mem_filter.mp he).2⟩
    · have := mem_letters h
      exact ⟨this.1.trans (by simp), this.2⟩

private theorem length_letters (K : Finset E) : (w : List (List E)) →
    (letters K w).length = (w.flatten.filter (· ∈ K)).length
  | [] => rfl
  | l :: w => by
    rw [letters, List.length_append, List.length_map, length_letters K w, List.flatten_cons,
      List.filter_append, List.length_append]

private theorem pairwise_letters {K : Finset E} {r : E → E → Prop} : {w : List (List E)} →
    (∀ l ∈ w, l.Pairwise r) →
      (letters K w).Pairwise fun a a' ↦ a'.1 ≤ a.1 ∧ (a.1 = a'.1 → r a.2 a'.2)
  | [], _ => List.Pairwise.nil
  | l :: w, h => by
    refine List.pairwise_append.mpr ⟨?_, pairwise_letters fun l hl ↦ h l
      (List.mem_cons_of_mem _ hl), fun a ha a' ha' ↦ ?_⟩
    · refine List.pairwise_map.mpr (((h l List.mem_cons_self).filter _).imp fun h ↦ ?_)
      exact ⟨le_rfl, fun _ ↦ h⟩
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
      have := (mem_letters ha').1
      exact ⟨this.le, fun h ↦ absurd h this.ne'⟩

private theorem prod_letters {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (Q : E → F →L[ℂ] F) (K : Finset E) : (w : List (List E)) →
    ((letters K w).map fun a ↦ Q a.2).prod = LayeredWord.word Q K w
  | [] => rfl
  | l :: w => by
    rw [letters, List.map_append, List.prod_append, prod_letters Q K w, LayeredWord.word_cons,
      LayeredWord.layer, List.map_map]
    rfl

end Letters

variable {V E A : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype A]
  [DecidableEq A] {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

private theorem ctrlProj_addZeros (B : Finset A) (z₀ : Config X) (x : EuclideanSpace ℂ (Config X)) :
    toEuclideanCLM (𝕜 := ℂ) (ctrlProj (X := WithQubits X A) ((∅ : Finset V).disjSum B)
      ((splitConfig X A).symm (z₀, 0))) (addZeros X A x) = addZeros X A x := by
  ext σ
  change (ctrlProj (X := WithQubits X A) _ _ *ᵥ (addZeros X A x).ofLp) σ = _
  rw [ctrlProj, mulVec_diagonal]
  split_ifs with h
  · rw [one_mul]
  · rw [zero_mul, addZeros_apply, ite_eq_right]
    intro h0
    refine h fun s hs ↦ ?_
    rcases s with v | a
    · simp at hs
    · exact congrFun h0 a

omit [DecidableEq E] in
/-- **The local circuit for the phase reflection about a ground state.** Let `h_e` be projections on
at most `σ` sites of dimension at most `d`, coloured with `χ` colours such that equal colours have
disjoint supports, each meeting the support of at most `g` of them. Let the unit vector `v` be
annihilated by all `h_e`, and let `∑ h_e ≥ γ` on the complement of `v`. Let `K 0 ⊆ K 1 ⊆ ⋯` be sets
of indices such that the support of `h_e` with `e ∉ K (j + 1)` is disjoint from those of the
projections in `K j`. For `t` sweeps there is a circuit on the supports of the projections in
`K (t χ)` and `2 M - 1` qubits, where `t |K (t χ)| ≤ M ≤ 2^k`, with depth `O(t χ + k)` and
`O(M)` gates, such that every `x` annihilated by the `h_e` with `e ∉ K 0` is taken to
`(1 - b |v⟩⟨v|) x` up to the error `2 (1 + γ/(g+1)²)^{-t/2} ‖x‖`. -/
theorem exists_groundStateReflection_circuit {σ d χ g M k : ℕ} (hd : 1 ≤ d)
    (hX : ∀ v, Fintype.card (X v) ≤ d) {h : E → Matrix (Config X) (Config X) ℂ}
    (hh : ∀ e, IsIdempotentElem (h e)) (hh' : ∀ e, (h e).IsHermitian) {D : E → Finset V}
    (hD : ∀ e, h e ∈ supportedOperators X (D e)) (hDσ : ∀ e, (D e).card ≤ σ)
    {v : EuclideanSpace ℂ (Config X)} (hv : ‖v‖ = 1)
    (hv0 : ∀ e, toEuclideanCLM (𝕜 := ℂ) (h e) v = 0) (col : E → ℕ) (hcol : ∀ e, col e < χ)
    (hcol' : ∀ e f, e ≠ f → col e = col f → Disjoint (D e) (D f))
    (hg : ∀ e, (Finset.univ.filter fun f ↦ ¬ Disjoint (D e) (D f)).card ≤ g)
    {γ : ℝ} (hγ : 0 ≤ γ) (hgap : ∀ x : EuclideanSpace ℂ (Config X), ⟪v, x⟫_ℂ = 0 →
      γ * ‖x‖ ^ 2 ≤ (⟪x, (∑ e, toEuclideanCLM (𝕜 := ℂ) (h e)) x⟫_ℂ).re)
    (t : ℕ) {K : ℕ → Finset E} (hK : Monotone K)
    (hKc : ∀ j, ∀ e ∉ K (j + 1), ∀ f ∈ K j, Disjoint (D e) (D f)) {b : ℂ} (hb : ‖1 - b‖ = 1)
    {C W : Finset A} (hCW : Disjoint C W) (hM : 1 ≤ M) (hC : C.card = M) (hW : W.card + 1 = M)
    (hk : M ≤ 2 ^ k) (htM : t * (K (t * χ)).card ≤ M) {R : Finset V}
    (hR : ∀ e ∈ K (t * χ), D e ⊆ R) :
    ∃ U, IsUnitaryCircuitWithin (X := WithQubits X A) (Geometry.sitesAndPairs (V ⊕ A) 1 1)
        (R.disjSum (C ∪ W)) ((2 * (t * χ) + 2 * k + 1) * (24576 * (2 * d) ^ (2 * σ)))
        (5 * M * (24576 * (2 * d) ^ (2 * σ))) U ∧
      ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e ∉ K 0, toEuclideanCLM (𝕜 := ℂ) (h e) x = 0) →
        ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X A x) - addZeros X A (phaseReflection b v x)‖ ≤
          2 * ((√(1 + γ / ((g : ℝ) + 1) ^ 2))⁻¹ ^ t * ‖x‖) := by
  classical
  obtain ⟨z₀⟩ : Nonempty (Config X) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [Subsingleton.elim v 0, norm_zero] at hv
    exact zero_ne_one hv
  set T := toEuclideanCLM (𝕜 := ℂ) (n := Config X)
  -- the layers
  let classes : List (List E) := (List.range χ).map fun a ↦ Finset.univ.toList.filter (col · = a)
  let w := (List.replicate t classes).flatten
  let Q : E → EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X) := fun e ↦ 1 - T (h e)
  have hclass : ∀ l ∈ classes, l.Pairwise fun e f ↦ e ≠ f ∧ Disjoint (D e) (D f) := by
    intro l hl
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl
    refine (List.Pairwise.filter _ (Finset.nodup_toList _)).imp_of_mem fun {e f} he hf hef ↦ ?_
    have h1 : col e = a := by simpa using (List.mem_filter.mp he).2
    have h2 : col f = a := by simpa using (List.mem_filter.mp hf).2
    exact ⟨hef, hcol' e f hef (h1.trans h2.symm)⟩
  have hwmem : ∀ l ∈ w, l ∈ classes := fun l hl ↦ by
    obtain ⟨l', hl', h⟩ := List.mem_flatten.mp hl
    rwa [List.eq_of_mem_replicate hl'] at h
  have hwlen : w.length = t * χ := by simp [w, classes, List.length_flatten]
  have hnodup : classes.flatten.Nodup := by
    refine List.nodup_flatten.mpr ⟨fun l hl ↦ (hclass l hl).imp fun h ↦ h.1, ?_⟩
    refine List.pairwise_map.mpr (List.nodup_range.imp fun {a a'} haa ↦ ?_)
    refine List.disjoint_left.mpr fun e he he' ↦ haa ?_
    have h1 : col e = a := by simpa using (List.mem_filter.mp he).2
    have h2 : col e = a' := by simpa using (List.mem_filter.mp he').2
    exact h1.symm.trans h2
  have hmem : ∀ e, e ∈ classes.flatten := fun e ↦ List.mem_flatten.mpr
    ⟨_, List.mem_map.mpr ⟨col e, List.mem_range.mpr (hcol e), rfl⟩, by simp⟩
  have hcomm : ∀ e f, Disjoint (D e) (D f) → Commute (T (h e)) (T (h f)) := fun e f hef ↦
    (commute_of_mem_supportedOperators_of_disjoint (hD e) (hD f) hef).map T
  have hcommQ : ∀ e f, Disjoint (D e) (D f) → Commute (Q e) (Q f) := fun e f hef ↦
    (((Commute.one_left _).sub_left (((Commute.one_right _).sub_right (hcomm e f hef)))))
  have hproj : ∀ e, IsStarProjection (T (h e)) := fun e ↦
    Matrix.isStarProjection_toEuclideanCLM_iff.mpr ⟨hh e, hh' e⟩
  -- the letters
  set K' := K (t * χ) with hK'
  let L := letters K' w
  have hLlen : L.length ≤ M := by
    refine le_trans ?_ htM
    have h1 : ∀ s : ℕ, ((List.replicate s classes).flatten.flatten.filter (· ∈ K')).length =
        s * (classes.flatten.filter (· ∈ K')).length := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [List.replicate_succ, List.flatten_cons, List.flatten_append, List.filter_append,
          List.length_append, ih]; ring
    change (letters K' w).length ≤ _
    rw [length_letters, h1]
    refine Nat.mul_le_mul_left _ ?_
    rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
    exact Finset.card_le_card fun e he ↦ by simpa using (List.mem_filter.mp
      (List.mem_toFinset.mp he)).2
  have hLp := pairwise_letters (K := K') fun l hl ↦ hclass l (hwmem l hl)
  let z : Config (WithQubits X A) := (splitConfig X A).symm (z₀, 0)
  let C' : Finset (V ⊕ A) := (∅ : Finset V).disjSum C
  let W' : Finset (V ⊕ A) := (∅ : Finset V).disjSum W
  have hU' : C' ∪ W' = (∅ : Finset V).disjSum (C ∪ W) := by
    ext s; rcases s with v | a <;> simp [C', W']
  let c : Fin L.length → V ⊕ A := fun j ↦ .inr (C.equivFinOfCardEq hC |>.symm (Fin.castLE hLlen j))
  have hcinj : Function.Injective c := fun i j hij ↦ by
    have := (C.equivFinOfCardEq hC).symm.injective (Subtype.ext (Sum.inr_injective hij))
    exact Fin.castLE_injective hLlen this
  have hdis : ∀ (B : Finset A) (Y : Finset V),
      Disjoint (Y.disjSum (∅ : Finset A)) ((∅ : Finset V).disjSum B) := fun B Y ↦ by
    refine Finset.disjoint_left.mpr fun s h1 h2 ↦ ?_
    rcases s with v | a
    · simp at h2
    · simp at h1
  have hget : ∀ j : Fin L.length, (L.get j).1 < t * χ ∧ (L.get j).2 ∈ K' := fun j ↦ by
    have := mem_letters (List.get_mem L j)
    rwa [hwlen] at this
  obtain ⟨U, hU, hUx⟩ := exists_phaseReflection_circuit (X := WithQubits X A) (J := Fin L.length) z
    (R := R.disjSum (C ∪ W)) (C := C') (W := W') (k := k) (M := M) (L := t * χ) (σ := σ) hd
    (Finset.disjSum_mono (Finset.empty_subset _) Finset.subset_union_left)
    (Finset.disjSum_mono (Finset.empty_subset _) Finset.subset_union_right)
    (by
      refine Finset.disjoint_left.mpr fun s h1 h2 ↦ ?_
      rcases s with v | a
      · simp [C'] at h1
      · exact Finset.disjoint_left.mp hCW (by simpa [C'] using h1) (by simpa [W'] using h2))
    hM (by simp [C', hC]) (by simp [W', hW]) hk
    (fun s hs ↦ by
      rcases s with v | a
      · simp [C', W'] at hs
      · exact Fintype.card_fin 2)
    (D := fun j ↦ (D (L.get j).2).disjSum ∅)
    (p := fun j ↦ withIdentity A (1 - h (L.get j).2)) (c := c) (fun j ↦ (L.get j).1)
    (fun j ↦ by
      rw [IsIdempotentElem, ← withIdentity_mul, (hh _).one_sub.eq])
    (fun j ↦ by
      rw [IsHermitian, conjTranspose_withIdentity, (isHermitian_one.sub (hh' _)).eq])
    (fun j ↦ withIdentity_mem_supportedOperators (sub_mem (one_mem _) (hD _)))
    (fun j ↦ by simpa using hDσ _)
    (fun j s hs ↦ by
      rcases s with v | a
      · exact hX v
      · simp at hs)
    (fun j ↦ Finset.disjSum_mono (hR _ (hget j).2) (Finset.empty_subset _))
    (fun j ↦ hdis _ _) (fun j ↦ hdis _ _)
    (fun j ↦ Finset.inr_mem_disjSum.mpr (Subtype.property _))
    (List.finRange L.length) ((List.nodup_finRange _).map hcinj)
    ((List.pairwise_lt_finRange _).imp fun {i j} hij ↦
      (List.pairwise_iff_get.mp hLp i j hij).1)
    (fun j _ ↦ (hget j).1)
    ((List.pairwise_lt_finRange _).imp fun {i j} hij h ↦ by
      have h1 := ((List.pairwise_iff_get.mp hLp i j hij).2 h).2
      refine Finset.disjoint_left.mpr fun s hs hs' ↦ ?_
      rcases s with v | a
      · exact Finset.disjoint_left.mp h1 (by simpa using hs) (by simpa using hs')
      · simp at hs) hb
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  have hword : ∀ (l : List (ℕ × E)) (y : EuclideanSpace ℂ (Config X)),
      toEuclideanCLM (𝕜 := ℂ) (l.map fun a ↦ withIdentity A (1 - h a.2)).prod (addZeros X A y) =
        addZeros X A ((l.map fun a ↦ Q a.2).prod y) := by
    intro l y
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih, withIdentity_addZeros,
        List.map_cons, List.prod_cons, mul_apply_eq_comp, map_sub, map_one]
  have hlist : (List.finRange L.length).map (fun j ↦ withIdentity A (1 - h (L.get j).2)) =
      L.map fun a ↦ withIdentity A (1 - h a.2) := by
    have h1 : (List.finRange L.length).map L.get = L := by simp
    conv_rhs => rw [← h1]
    rw [List.map_map]; rfl
  have hcone : LayeredWord.word Q K' w x = LayeredWord.word Q Finset.univ w x := by
    have hx' : ∀ e ∉ K 0, Q e x = x := fun e he ↦ by
      change x - T (h e) x = x
      rw [hx e he, sub_zero]
    have h1 := fun {K'' : Finset E} ↦ LayeredWord.word_apply_eq (Q := Q) hK
      (fun j e he f hf ↦ hcommQ e f (hKc j e he f hf)) hx' w (fun l hl e he f hf ↦ by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp (hwmem l hl)
        by_cases hef : e = f
        · subst hef; exact Commute.refl _
        · refine hcommQ e f (hcol' e f hef ?_)
          have h1 : col e = a := by simpa using (List.mem_filter.mp he).2
          have h2 : col f = a := by simpa using (List.mem_filter.mp hf).2
          exact h1.trans h2.symm) (K := K'')
    rw [h1 (by rw [hwlen]), ← h1 (Finset.subset_univ _)]
  have hconv := LayeredWord.norm_word_sub_le hproj hv hv0 (d := g)
    (fun e ↦ ⟨_, hg e, fun f _ hf ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h' ↦ hf (hcomm e f h')⟩⟩) hγ
    (fun x hx ↦ hgap x hx) hnodup hmem t x
  have hη := hUx (addZeros X A x) (addZeros X A v) ⟪v, x⟫_ℂ
    ((√(1 + γ / ((g : ℝ) + 1) ^ 2))⁻¹ ^ t * ‖x‖) (by rw [hU']; exact ctrlProj_addZeros _ _ _)
    (by rw [hU']; exact ctrlProj_addZeros _ _ _)
    (fun j ↦ by
      rw [withIdentity_addZeros, map_sub, map_one]
      change addZeros X A (v - T (h _) v) = _
      rw [hv0, sub_zero])
    (by
      rw [hlist, hword, prod_letters Q K' w, ← map_smul, ← map_sub, LinearIsometry.norm_map, hcone]
      exact hconv)
  rw [phaseReflection, map_sub, map_smul]
  exact hη.trans (mul_le_mul_of_nonneg_right (norm_phaseReflection_coeff_le hb) (by positivity))

end QuantumCircuit
