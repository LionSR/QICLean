/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Analysis.Projection.LayeredWord
public import QICLean.Analysis.Projection.MatrixStarProjection
public import QICLean.Analysis.Projection.PhaseReflection
public import QICLean.Circuit.Protocol.QubitAncillas
public import QICLean.Circuit.Protocol.WalkReflection

/-!
# Local circuits for the phase reflection about a ground state

Let `v` be the common zero vector of local projections `h_e`, with `∑ h_e ≥ γ` on its complement.
Sweeps through the projections `1 - h_e` in layers with disjoint supports converge to `|v⟩⟨v|`. A
quantum walk built from coherent sweeps gives a circuit for `1 - b |v⟩⟨v|`, with `O(1/√γ)` sweeps
instead of `O(1/γ)`. On a vector annihilated by all `h_e`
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

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [DecidableEq E] in
/-- One sweep: the layers of indices of equal colour. -/
private noncomputable def sweep (col : E → ℕ) (χ : ℕ) : List (List E) :=
  (List.range χ).map fun a ↦ Finset.univ.toList.filter (col · = a)

omit [DecidableEq E] in
private theorem col_eq_of_mem_sweep {col : E → ℕ} {χ : ℕ} {l : List E} (hl : l ∈ sweep col χ)
    {e f : E} (he : e ∈ l) (hf : f ∈ l) : col e = col f := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl
  have h1 : col e = a := by simpa using (List.mem_filter.mp he).2
  have h2 : col f = a := by simpa using (List.mem_filter.mp hf).2
  exact h1.trans h2.symm

omit [DecidableEq E] in
private theorem nodup_of_mem_sweep {col : E → ℕ} {χ : ℕ} {l : List E} (hl : l ∈ sweep col χ) :
    l.Nodup := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl
  exact List.Nodup.filter _ (Finset.nodup_toList _)

omit [DecidableEq E] in
private theorem nodup_flatten_sweep (col : E → ℕ) (χ : ℕ) : (sweep col χ).flatten.Nodup := by
  refine List.nodup_flatten.mpr ⟨fun l hl ↦ nodup_of_mem_sweep hl, ?_⟩
  refine List.pairwise_map.mpr (List.nodup_range.imp fun {a a'} haa ↦ ?_)
  refine List.disjoint_left.mpr fun e he he' ↦ haa ?_
  have h1 : col e = a := by simpa using (List.mem_filter.mp he).2
  have h2 : col e = a' := by simpa using (List.mem_filter.mp he').2
  exact h1.symm.trans h2

omit [DecidableEq E] in
private theorem mem_flatten_sweep {col : E → ℕ} {χ : ℕ} (hcol : ∀ e, col e < χ) (e : E) :
    e ∈ (sweep col χ).flatten :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨col e, List.mem_range.mpr (hcol e), rfl⟩, by simp⟩

omit [DecidableEq E] in
private theorem mem_sweep_of_mem_flatten {col : E → ℕ} {χ t : ℕ} {l : List E}
    (hl : l ∈ (List.replicate t (sweep col χ)).flatten) : l ∈ sweep col χ := by
  obtain ⟨l', hl', h⟩ := List.mem_flatten.mp hl
  rwa [List.eq_of_mem_replicate hl'] at h

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [Fintype A]
  [DecidableEq A] in
/-- The letters of `t` sweeps through the indices in `K'`, with one ancilla of `C` for each. -/
private theorem exists_letters {D : E → Finset V} {col : E → ℕ} {χ t M : ℕ}
    (hcol' : ∀ e f, e ≠ f → col e = col f → Disjoint (D e) (D f)) {K' : Finset E}
    {C : Finset A} (hC : C.card = M) (htM : t * K'.card ≤ M) :
    ∃ (m : ℕ) (a : Fin m → ℕ × E) (c : Fin m → V ⊕ A), Function.Injective c ∧
      (∀ j, c j ∈ (∅ : Finset V).disjSum C) ∧ (∀ j, (a j).1 < t * χ) ∧ (∀ j, (a j).2 ∈ K') ∧
      (List.finRange m).Pairwise (fun i j ↦ (a j).1 ≤ (a i).1) ∧
      (List.finRange m).Pairwise (fun i j ↦ (a i).1 = (a j).1 →
        Disjoint ((D (a i).2).disjSum (∅ : Finset A)) ((D (a j).2).disjSum ∅)) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (Q : E → F →L[ℂ] F),
        ((List.finRange m).map fun j ↦ Q (a j).2).prod =
          LayeredWord.word Q K' (List.replicate t (sweep col χ)).flatten := by
  let w := (List.replicate t (sweep col χ)).flatten
  have hwlen : w.length = t * χ := by simp [w, sweep, List.length_flatten]
  let L := letters K' w
  have hLlen : L.length ≤ M := by
    refine le_trans ?_ htM
    have h1 : ∀ s : ℕ, ((List.replicate s (sweep col χ)).flatten.flatten.filter (· ∈ K')).length =
        s * ((sweep col χ).flatten.filter (· ∈ K')).length := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [List.replicate_succ, List.flatten_cons, List.flatten_append, List.filter_append,
          List.length_append, ih]; ring
    change (letters K' w).length ≤ _
    rw [length_letters, h1]
    refine Nat.mul_le_mul_left _ ?_
    rw [← List.toFinset_card_of_nodup ((nodup_flatten_sweep col χ).filter _)]
    exact Finset.card_le_card fun e he ↦ by simpa using (List.mem_filter.mp
      (List.mem_toFinset.mp he)).2
  have hLp := pairwise_letters (K := K') (r := fun e f ↦ Disjoint (D e) (D f)) (w := w)
    fun l hl ↦ by
      have hl := mem_sweep_of_mem_flatten hl
      exact List.Pairwise.imp_of_mem (fun {e f} he hf hef ↦
        hcol' e f hef (col_eq_of_mem_sweep hl he hf)) (nodup_of_mem_sweep hl)
  have hget : ∀ j : Fin L.length, (L.get j).1 < t * χ ∧ (L.get j).2 ∈ K' := fun j ↦ by
    have := mem_letters (List.get_mem L j)
    rwa [hwlen] at this
  refine ⟨L.length, L.get, fun j ↦ .inr (C.equivFinOfCardEq hC |>.symm (Fin.castLE hLlen j)),
    fun i j hij ↦ ?_, fun j ↦ Finset.inr_mem_disjSum.mpr (Subtype.property _), fun j ↦ (hget j).1,
    fun j ↦ (hget j).2, (List.pairwise_lt_finRange _).imp fun {i j} hij ↦
      (List.pairwise_iff_get.mp hLp i j hij).1, (List.pairwise_lt_finRange _).imp
        fun {i j} hij h ↦ ?_, fun Q ↦ ?_⟩
  · have := (C.equivFinOfCardEq hC).symm.injective (Subtype.ext (Sum.inr_injective hij))
    exact Fin.castLE_injective hLlen this
  · have h1 := (List.pairwise_iff_get.mp hLp i j hij).2 h
    refine Finset.disjoint_left.mpr fun s hs hs' ↦ ?_
    rcases s with v | a
    · exact Finset.disjoint_left.mp h1 (by simpa using hs) (by simpa using hs')
    · simp at hs
  · rw [← prod_letters Q K' w]
    have h1 : (List.finRange L.length).map L.get = L := by simp
    conv_rhs => rw [show letters K' w = L from rfl, ← h1]
    rw [List.map_map]; rfl

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
private theorem disjoint_disjSum (B : Finset A) (Y : Finset V) :
    Disjoint (Y.disjSum (∅ : Finset A)) ((∅ : Finset V).disjSum B) := by
  refine Finset.disjoint_left.mpr fun s h1 h2 ↦ ?_
  rcases s with v | a
  · simp at h2
  · simp at h1

omit [Fintype E] [DecidableEq E] in
private theorem prod_withIdentity {m : ℕ} (M : Fin m → Matrix (Config X) (Config X) ℂ) :
    ((List.finRange m).map fun j ↦ withIdentity A (M j)).prod =
      withIdentity A ((List.finRange m).map M).prod := by
  induction List.finRange m with
  | nil =>
    ext σ τ
    simp only [List.map_nil, List.prod_nil, withIdentity_apply, Matrix.one_apply]
    have : σ = τ ↔ ancillaPart σ = ancillaPart τ ∧ systemPart σ = systemPart τ := by
      rw [← (splitConfig X A).apply_eq_iff_eq, Prod.ext_iff, and_comm]; rfl
    by_cases h1 : ancillaPart σ = ancillaPart τ <;> simp [this, h1]
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
      withIdentity_mul]

omit [DecidableEq E] in
/-- **The local circuit for the phase reflection about a ground state.** Let `h_e` be projections on
at most `σ` sites of dimension at most `d`, coloured with `χ` colours such that equal colours have
disjoint supports, each meeting the support of at most `g` of them. Let the unit vector `v` be
annihilated by all `h_e`, and let `∑ h_e ≥ γ` on the complement of `v`. Let `K 0 ⊆ K 1 ⊆ ⋯` be sets
of indices such that the support of `h_e` with `e ∉ K (j + 1)` is disjoint from those of the
projections in `K j`.

Let `w` be the word of `t` sweeps through the projections `1 - h_e`; the spectrum of `wᴴ w` is
contained in `[0, (1 + γ/(g+1)²)⁻ᵗ] ∪ {1}`. Let `l'` be a list of positive numbers with sum at most
`s` such that the polynomial `∑ c_n T_n(2 X - 1)`, with the coefficients `c_n` of
`∏ (1 + X^n)/2`, is at most `η` in absolute value on this interval. Then there is a circuit on the
supports of the projections in `K (2 s t χ)` and `2 (M + |l'|) - 1` qubits, where
`t |K (2 s t χ)| ≤ M` and `M + |l'| ≤ 2^k`, with depth `O(s (t χ + k))` and `O(s M)` gates, such
that every `x` annihilated by the `h_e` with `e ∉ K 0` is taken to `(1 - b |v⟩⟨v|) x` up to the
error `2 η ‖x‖`.

For `l' = [1]` the polynomial is `X`, and `t` is of order `1/γ`. For `t = 1` the choice of
`averageExponents` makes the total number `2 s t` of sweeps of order `1/√γ`. -/
theorem exists_groundStateReflection_circuit {σ d χ g M k : ℕ} (hd : 1 ≤ d)
    (hX : ∀ v, Fintype.card (X v) ≤ d) {h : E → Matrix (Config X) (Config X) ℂ}
    (hh : ∀ e, IsIdempotentElem (h e)) (hh' : ∀ e, (h e).IsHermitian) {D : E → Finset V}
    (hD : ∀ e, h e ∈ supportedOperators X (D e)) (hDσ : ∀ e, (D e).card ≤ σ)
    {v : EuclideanSpace ℂ (Config X)} (hv : ‖v‖ = 1)
    (hv0 : ∀ e, toEuclideanCLM (𝕜 := ℂ) (h e) v = 0) (col : E → ℕ) (hcol : ∀ e, col e < χ)
    (hcol' : ∀ e f, e ≠ f → col e = col f → Disjoint (D e) (D f))
    (hg : ∀ e, (Finset.univ.filter fun f ↦ ¬ Disjoint (D e) (D f)).card ≤ g)
    {γ : ℝ} (hγ : 0 < γ) (hgap : ∀ x : EuclideanSpace ℂ (Config X), ⟪v, x⟫_ℂ = 0 →
      γ * ‖x‖ ^ 2 ≤ (⟪x, (∑ e, toEuclideanCLM (𝕜 := ℂ) (h e)) x⟫_ℂ).re)
    {t : ℕ} (ht : 1 ≤ t) {s : ℕ} {l' : List ℕ} (hl' : ∀ n ∈ l', 1 ≤ n)
    (hs : l'.sum ≤ s) (hs1 : 1 ≤ s) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ u, 0 ≤ u → u ≤ (1 + γ / ((g : ℝ) + 1) ^ 2)⁻¹ ^ t →
      |(walkPoly (averagePoly l')).eval u| ≤ η) {K : ℕ → Finset E} (hK : Monotone K)
    (hKc : ∀ j, ∀ e ∉ K (j + 1), ∀ f ∈ K j, Disjoint (D e) (D f)) {b : ℂ} (hb : ‖1 - b‖ = 1)
    {C B W : Finset A} (hCB : Disjoint C B) (hCW : Disjoint C W) (hBW : Disjoint B W)
    (hM : 1 ≤ M) (hC : C.card = M) (hB : B.card = l'.length)
    (hW : W.card + 1 = M + l'.length) (hk : M + l'.length ≤ 2 ^ k)
    (hKM : t * (K (2 * s * (t * χ))).card ≤ M) {R : Finset V}
    (hR : ∀ e ∈ K (2 * s * (t * χ)), D e ⊆ R) :
    ∃ U, IsUnitaryCircuitWithin (X := WithQubits X A) (Geometry.sitesAndPairs (V ⊕ A) 1 1)
        (R.disjSum (C ∪ B ∪ W)) (10 * s * (t * χ + k + 1) * (24576 * (2 * d) ^ (2 * σ)))
        (30 * s * M * (24576 * (2 * d) ^ (2 * σ))) U ∧
      ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e ∉ K 0, toEuclideanCLM (𝕜 := ℂ) (h e) x = 0) →
        ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X A x) - addZeros X A (phaseReflection b v x)‖ ≤
          2 * (η * ‖x‖) := by
  classical
  obtain ⟨z₀⟩ : Nonempty (Config X) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [Subsingleton.elim v 0, norm_zero] at hv
    exact zero_ne_one hv
  set T := toEuclideanCLM (𝕜 := ℂ) (n := Config X)
  let Q : E → EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X) := fun e ↦ 1 - T (h e)
  have hcomm : ∀ e f, Disjoint (D e) (D f) → Commute (T (h e)) (T (h f)) := fun e f hef ↦
    (commute_of_mem_supportedOperators_of_disjoint (hD e) (hD f) hef).map T
  have hcommQ : ∀ e f, Disjoint (D e) (D f) → Commute (Q e) (Q f) := fun e f hef ↦
    (((Commute.one_left _).sub_left (((Commute.one_right _).sub_right (hcomm e f hef)))))
  have hproj : ∀ e, IsStarProjection (T (h e)) := fun e ↦
    Matrix.isStarProjection_toEuclideanCLM_iff.mpr ⟨hh e, hh' e⟩
  have hlayer : ∀ l ∈ sweep col χ, ∀ e ∈ l, ∀ f ∈ l, Commute (Q e) (Q f) := fun l hl e he f hf ↦ by
    by_cases hef : e = f
    · subst hef; exact Commute.refl _
    · exact hcommQ e f (hcol' e f hef (col_eq_of_mem_sweep hl he hf))
  have hconv := LayeredWord.norm_word_sub_le hproj hv hv0 (d := g)
    (fun e ↦ ⟨_, hg e, fun f _ hf ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h' ↦ hf (hcomm e f h')⟩⟩) hγ.le
    (fun x hx ↦ hgap x hx) (nodup_flatten_sweep col χ) (mem_flatten_sweep hcol)
  set K' := K (2 * s * (t * χ)) with hK'
  obtain ⟨n, a, c, hcinj, hcC, haL, haK, hap, had, hprod⟩ := exists_letters (V := V) (χ := χ)
    (t := t) (K' := K') hcol' hC hKM
  let z : Config (WithQubits X A) := (splitConfig X A).symm (z₀, 0)
  let C' : Finset (V ⊕ A) := (∅ : Finset V).disjSum C
  let W' : Finset (V ⊕ A) := (∅ : Finset V).disjSum W
  let e : Fin l'.length → V ⊕ A := fun i ↦
    .inr (B.equivFinOfCardEq (hB) |>.symm i)
  have heB : ∀ i, ∃ y ∈ B, e i = .inr y := fun i ↦ ⟨_, Subtype.property _, rfl⟩
  have heinj : Function.Injective e := fun i j hij ↦
    (B.equivFinOfCardEq (hB)).symm.injective (Subtype.ext (Sum.inr_injective hij))
  have hU' : C' ∪ Finset.univ.image e ∪ W' ⊆ (∅ : Finset V).disjSum (C ∪ B ∪ W) := by
    refine Finset.union_subset (Finset.union_subset (Finset.disjSum_mono subset_rfl
      (Finset.subset_union_left.trans Finset.subset_union_left)) fun s hs ↦ ?_)
      (Finset.disjSum_mono subset_rfl Finset.subset_union_right)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, h⟩ := heB i
    rw [h]; simp [hy]
  obtain ⟨U, hU, hUx⟩ := exists_walkReflection_circuit (X := WithQubits X A) (J := Fin n) z
    (R := R.disjSum (C ∪ B ∪ W)) (C := C') (W := W') (k := k) (M := M) (L := t * χ) (σ := σ)
    (s := s) l'
    hl' hs hs1 heinj
    (fun i h ↦ by
      obtain ⟨y, hy, h'⟩ := heB i
      rw [h'] at h
      exact Finset.disjoint_left.mp hCB (by simpa [C'] using h) hy)
    (fun i h ↦ by
      obtain ⟨y, hy, h'⟩ := heB i
      rw [h'] at h
      exact Finset.disjoint_left.mp hBW hy (by simpa [W'] using h))
    (fun i ↦ by
      obtain ⟨y, hy, h'⟩ := heB i
      rw [h']; simp [hy]) (fun i ↦ Fintype.card_fin 2) hd
    (Finset.disjSum_mono (Finset.empty_subset _)
      (Finset.subset_union_left.trans Finset.subset_union_left))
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
    (D := fun j ↦ (D (a j).2).disjSum ∅)
    (p := fun j ↦ withIdentity A (1 - h (a j).2)) (c := c) (fun j ↦ (a j).1)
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
    (fun j ↦ Finset.disjSum_mono (hR _ (haK j)) (Finset.empty_subset _))
    (fun j ↦ disjoint_disjSum _ _) (fun j ↦ disjoint_disjSum _ _)
    (fun j i h ↦ by
      obtain ⟨y, hy, h'⟩ := heB i
      rw [h'] at h; simp at h) hcC
    (List.finRange n) ((List.nodup_finRange _).map hcinj) hap (fun j _ ↦ haL j) had hb
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  have hx' : ∀ e ∉ K 0, Q e x = x := fun e he ↦
    (congrArg (x - ·) (hx e he)).trans (sub_zero x)
  set w := (List.replicate t (sweep col χ)).flatten
  have hwlen : w.length = t * χ := by simp [w, sweep, List.length_flatten]
  have hlayer' : ∀ l ∈ w, ∀ e ∈ l, ∀ f ∈ l, Commute (Q e) (Q f) := fun l hl ↦
    hlayer l (mem_sweep_of_mem_flatten hl)
  have hQs : ∀ e, star (Q e) = Q e := fun e ↦ (hproj e).one_sub.isSelfAdjoint.star_eq
  -- the operator of a sweep and the reversed sweep
  let ww := (w.map List.reverse).reverse ++ w
  have hwwlen : ww.length = 2 * (t * χ) := by simp [ww, hwlen]; ring
  let Y : Finset E → EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X) :=
    fun K'' ↦ star (LayeredWord.word Q K'' w) * LayeredWord.word Q K'' w
  have hY : ∀ K'', Y K'' = LayeredWord.word Q K'' ww := fun K'' ↦ by
    rw [LayeredWord.word_append, ← LayeredWord.adjoint_word hQs]
  let P := walkPoly (averagePoly l')
  have hPdeg : P.natDegree ≤ s := (natDegree_walkPoly_le _).trans
    ((natDegree_averagePoly_le _).trans hs)
  have hcone : Polynomial.aeval (Y K') P x = Polynomial.aeval (Y Finset.univ) P x := by
    rw [hY, hY]
    refine LayeredWord.aeval_word_apply_eq hK
      (fun j e he f hf ↦ hcommQ e f (hKc j e he f hf)) hx' (fun l hl ↦ ?_) P (hK ?_)
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
        exact fun e he f hf ↦ hlayer' l₁ hl₁ e (List.mem_reverse.mp he) f (List.mem_reverse.mp hf)
      · exact hlayer' l hl
    · rw [hwwlen]
      calc _ ≤ s * (2 * (t * χ)) := Nat.mul_le_mul_right _ hPdeg
        _ = _ := by ring
  -- the spectrum of the sweeps
  set ρ := 1 + γ / ((g : ℝ) + 1) ^ 2 with hρ
  have hρ1 : 1 < ρ := lt_add_of_pos_right _ (by positivity)
  have hρ0 : 0 < ρ := by linarith
  have hvQ : ∀ e, Q e v = v := fun e ↦ (congrArg (v - ·) (hv0 e)).trans (sub_zero v)
  have hwv : ∀ w' : List (List E), LayeredWord.word Q Finset.univ w' v = v := fun w' ↦ by
    induction w' with
    | nil => rfl
    | cons l w' ih =>
      rw [LayeredWord.word_cons, mul_apply_eq_comp, ih,
        LayeredWord.layer_apply_eq_self fun e _ _ ↦ hvQ e]
  have hconv' : ‖Polynomial.aeval (Y Finset.univ) P x - ⟪v, x⟫_ℂ • v‖ ≤ η * ‖x‖ := by
    have hYi : ∀ y, ⟪y, Y Finset.univ y⟫_ℂ =
        ((‖LayeredWord.word Q Finset.univ w y‖ ^ 2 : ℝ) : ℂ) := fun y ↦ by
      change ⟪y, (star (LayeredWord.word Q Finset.univ w)) (LayeredWord.word Q Finset.univ w y)⟫_ℂ
        = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      norm_cast
    have hρt : ρ⁻¹ ^ t < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hρ1) (by omega)
    refine norm_aeval_apply_sub_le (g := 1 - ρ⁻¹ ^ t)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (IsSelfAdjoint.star_mul_self _)) hv
      (by change Y Finset.univ v = v; rw [hY]; exact hwv _) hη0 (fun y hy ↦ ?_) (by linarith)
      (eval_one_walkPoly_averagePoly _) (fun u hu hu' ↦ hη u hu (by linarith)) x
    rw [hYi, Complex.ofReal_re]
    refine ⟨by positivity, ?_⟩
    have h1 := hconv t y
    rw [hy, zero_smul, sub_zero] at h1
    calc _ ≤ ((√ρ)⁻¹ ^ t * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by
        rw [mul_pow, ← pow_mul, mul_comm t, pow_mul, inv_pow (√ρ), Real.sq_sqrt hρ0.le]; ring
  have hzero : ∀ y : EuclideanSpace ℂ (Config X), toEuclideanCLM (𝕜 := ℂ)
      (ctrlProj (X := WithQubits X A) (C' ∪ Finset.univ.image e ∪ W') z) (addZeros X A y) =
        addZeros X A y := fun y ↦ by
    conv_lhs => rw [← ctrlProj_addZeros (C ∪ B ∪ W) z₀ y]
    rw [← mul_apply_eq_comp, ← map_mul, ctrlProj_mul_of_subset hU', ctrlProj_addZeros]
  have hηx := hUx (addZeros X A x) (addZeros X A v) ⟪v, x⟫_ℂ (η * ‖x‖) (hzero x) (hzero v)
    (fun j ↦ by
      rw [withIdentity_addZeros, map_sub, map_one]
      change addZeros X A (v - T (h _) v) = _
      rw [hv0, sub_zero])
    (by
      rw [aeval_apply_of_intertwines (Y := Y K') (ι := addZeros X A) (fun y ↦ ?_), ← map_smul,
        ← map_sub, LinearIsometry.norm_map, hcone]
      · exact hconv'
      · rw [prod_withIdentity, conjTranspose_withIdentity, ← withIdentity_mul,
          withIdentity_addZeros, map_mul, ← star_eq_conjTranspose, map_star, map_list_prod,
          List.map_map]
        have h1 := hprod Q
        have h2 : (List.finRange n).map (⇑(toEuclideanCLM (𝕜 := ℂ) (n := Config X)) ∘
            fun j ↦ 1 - h (a j).2) = (List.finRange n).map fun j ↦ Q (a j).2 :=
          List.map_congr_left fun j _ ↦ by
            change T (1 - h (a j).2) = 1 - T (h (a j).2)
            rw [map_sub, map_one]
        rw [h2, h1])
  rw [phaseReflection, map_sub, map_smul]
  exact hηx.trans (mul_le_mul_of_nonneg_right (norm_phaseReflection_coeff_le hb) (by positivity))

end QuantumCircuit
