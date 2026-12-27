/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Stabilizer.CubeWeight
import QICLean.Entropy.Stabilizer.CubeCertificate
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Box weights are largest in the computational basis

Let `A 0 ⊆ A 1 ⊆ ⋯` be sets of bit strings, each closed under sums of three elements, and let `k`
assign a member `A (k j)` of this chain to each vertex `j` of the cube. For eight unitary matrices
`U j` we compare the box weight of eight sets of labels with its value for identity matrices, which
is the number of cubes with `c j` in the `j`-th set.

* `StabilizerEntropy.boxWeight_le_one` treats the sets `A (k j)`. Only the marginal at four
  vertices outside a plane is used: four vertices are chosen greedily such that a cube with
  these four points in the respective sets lies in all eight sets.
* `StabilizerEntropy.boxWeight_compl_le_one` treats the complements of the sets `A (k j)`, when
  `A (k j)` contains at most a quarter of all bit strings. The indicator that no label lies in
  `A (k j)` is expanded by inclusion–exclusion. The terms of independent sets of vertices do not
  depend on the matrices; the terms of a plane and a further vertex are multiples of the term of the
  plane; and the terms of six, seven and eight vertices are bounded together by terms of independent
  sets.
-/

@[expose] public section

namespace StabilizerEntropy

open CubeCertificate

variable {n : ℕ}

/-! ### The computational basis -/

/-- The amplitude of the identity matrices vanishes unless the labels form a cube. -/
theorem exists_cube_of_cubeAmplitude_one_ne_zero {l : Fin 8 → Fin n → ZMod 2}
    (h : cubeAmplitude (fun _ ↦ 1) l ≠ 0) :
    ∃ p : Fin 4 → Fin n → ZMod 2, ∀ j, l j = cubePoint p j := by
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨p, fun j ↦ ?_⟩
  have := Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ j)
  by_contra hne
  exact this (Matrix.one_apply_ne fun e ↦ hne e.symm)

/-- For the identity matrices a box may be shrunk to a smaller one that contains the same cubes. -/
private theorem boxWeight_one_le {L L' : Fin 8 → Finset (Fin n → ZMod 2)}
    (h : ∀ p : Fin 4 → Fin n → ZMod 2, (∀ j, cubePoint p j ∈ L' j) → ∀ j, cubePoint p j ∈ L j) :
    boxWeight (fun _ ↦ 1) L' ≤ boxWeight (fun _ ↦ 1) L := by
  unfold boxWeight
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun _ _ _ ↦ Complex.normSq_nonneg _
  obtain ⟨hl, hne⟩ := Finset.mem_filter.mp hl
  obtain ⟨p, hp⟩ := exists_cube_of_cubeAmplitude_one_ne_zero fun h0 ↦ hne (by rw [h0, map_zero])
  rw [Fintype.mem_piFinset] at hl ⊢
  intro j
  rw [hp]
  exact h p (fun j ↦ hp j ▸ hl j) j

private theorem add_self (e : Fin n → ZMod 2) : e + e = 0 :=
  funext fun _ ↦ CharTwo.add_self_eq_zero _

/-- The point of a cube at the fourth vertex of a plane is the sum of the three other points. -/
theorem cubePoint_planeVertex (p : Fin 4 → Fin n → ZMod 2) (a b c : Fin 8) :
    cubePoint p (planeVertex a b c) = cubePoint p a + cubePoint p b + cubePoint p c := by
  have h := cubePoint_frameMap a b c a p 3
  rw [(frameMap_values a b c a).2.2.2.2, cubePoint_three] at h
  rw [h]
  simp only [frameCube, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show cubePoint p a + (cubePoint p a + cubePoint p b) + (cubePoint p a + cubePoint p c) =
    (cubePoint p a + cubePoint p a) + (cubePoint p a + cubePoint p b + cubePoint p c) by abel,
    add_self, zero_add]

/-! ### Greedy frames -/

/-- Every assignment of numbers to the vertices has a frame whose affine map sorts it in the
following sense. -/
theorem exists_sorted_frame (k : Fin 8 → ℕ) : ∃ a b c d, IsFrame a b c d ∧
    k (frameMap a b c d 0) ≤ k (frameMap a b c d 1) ∧
    k (frameMap a b c d 1) ≤ k (frameMap a b c d 2) ∧
    k (frameMap a b c d 2) ≤ k (frameMap a b c d 3) ∧
    k (frameMap a b c d 2) ≤ k (frameMap a b c d 4) ∧
    k (frameMap a b c d 4) ≤ k (frameMap a b c d 5) ∧
    k (frameMap a b c d 4) ≤ k (frameMap a b c d 6) ∧
    k (frameMap a b c d 4) ≤ k (frameMap a b c d 7) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ k Finset.univ_nonempty
  obtain ⟨b, hb, hb'⟩ := Finset.exists_min_image ({a}ᶜ : Finset (Fin 8)) k
    (Finset.card_pos.mp (by rw [Finset.card_compl]; simp))
  obtain ⟨c, hc, hc'⟩ := Finset.exists_min_image ({a, b}ᶜ : Finset (Fin 8)) k
    (Finset.card_pos.mp (by
      rw [Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_two (a := a) (b := b)
      omega))
  obtain ⟨d, hd, hd'⟩ := Finset.exists_min_image ({a, b, c, planeVertex a b c}ᶜ : Finset (Fin 8)) k
    (Finset.card_pos.mp (by
      rw [Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_four (a := a) (b := b) (c := c) (d := planeVertex a b c)
      omega))
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hb hc hd
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hb' hc' hd'
  have hf : IsFrame a b c d :=
    ⟨Ne.symm hb, Ne.symm hc.1, Ne.symm hc.2, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩
  obtain ⟨h0, h1, h2, h4, h3⟩ := frameMap_values a b c d
  have hne (i j : Fin 8) (hij : i ≠ j) : frameMap a b c d i ≠ frameMap a b c d j :=
    fun he ↦ hij (frameMap_injective hf i j he)
  have h3a : planeVertex a b c ≠ a := by have := hne 3 0 (by decide); rwa [h3, h0] at this
  have h3b : planeVertex a b c ≠ b := by have := hne 3 1 (by decide); rwa [h3, h1] at this
  have hout (i : Fin 8) (i0 : i ≠ 0) (i1 : i ≠ 1) (i2 : i ≠ 2) (i3 : i ≠ 3) :
      k d ≤ k (frameMap a b c d i) := by
    refine hd' _ ⟨?_, ?_, ?_, ?_⟩
    · have := hne i 0 i0; rwa [h0] at this
    · have := hne i 1 i1; rwa [h1] at this
    · have := hne i 2 i2; rwa [h2] at this
    · have := hne i 3 i3; rwa [h3] at this
  refine ⟨a, b, c, d, hf, ?_⟩
  rw [h0, h1, h2, h3, h4]
  exact ⟨ha b (Finset.mem_univ b), hb' c hc.1, hc' _ ⟨h3a, h3b⟩, hc' d ⟨hd.1, hd.2.1⟩,
    hout 5 (by decide) (by decide) (by decide) (by decide),
    hout 6 (by decide) (by decide) (by decide) (by decide),
    hout 7 (by decide) (by decide) (by decide) (by decide)⟩

/-! ### Boxes from a chain -/

/-- **Boxes from a chain of sets closed under triple sums.** The box weight of eight members of the
chain is at most its value in the computational basis. -/
theorem boxWeight_le_one {A : ℕ → Finset (Fin n → ZMod 2)} (hmono : Monotone A)
    (hsum : ∀ k, ∀ x ∈ A k, ∀ y ∈ A k, ∀ z ∈ A k, x + y + z ∈ A k)
    {U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) (k : Fin 8 → ℕ) :
    boxWeight U (fun j ↦ A (k j)) ≤ boxWeight (fun _ ↦ 1) fun j ↦ A (k j) := by
  obtain ⟨a, b, c, d, hf, h01, h12, h23, h24, h45, h46, h47⟩ := exists_sorted_frame k
  rw [← boxWeight_comp_frameMap hf U, ← boxWeight_comp_frameMap hf fun _ ↦ 1]
  set g := frameMap a b c d
  let L : Fin 8 → Finset (Fin n → ZMod 2) := fun j ↦ A (k (g j))
  let L' : Fin 8 → Finset (Fin n → ZMod 2) :=
    fun j ↦ if j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 then L j else Finset.univ
  have hL' (V : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
      (hV : ∀ j, V j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : boxWeight V L' =
      (L 0).card * (L 1).card * (L 2).card * (L 4).card := by
    rw [boxWeight_frame hV (show IsFrame 0 1 2 4 by decide)]
    · simp [L']
    · intro j h0 h1 h2 h4
      simp [L', h0, h1, h2, h4]
  have h1 : boxWeight (U ∘ g) L ≤ boxWeight (U ∘ g) L' := by
    refine boxWeight_mono _ fun j ↦ ?_
    by_cases hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4
    · simp only [L', ite_eq_left hj]; exact Finset.Subset.refl _
    · simp only [L', ite_eq_right hj]; exact Finset.subset_univ _
  have h2 : boxWeight (fun _ ↦ 1) L' ≤ boxWeight (fun _ ↦ 1) L := by
    refine boxWeight_one_le fun p hp ↦ ?_
    have p0 : cubePoint p 0 ∈ A (k (g 0)) := by simpa [L', L] using hp 0
    have p1 : cubePoint p 1 ∈ A (k (g 1)) := by simpa [L', L] using hp 1
    have p2 : cubePoint p 2 ∈ A (k (g 2)) := by simpa [L', L] using hp 2
    have p4 : cubePoint p 4 ∈ A (k (g 4)) := by simpa [L', L] using hp 4
    have up {i j : Fin 8} {x : Fin n → ZMod 2} (h : k (g i) ≤ k (g j)) (hx : x ∈ A (k (g i))) :
        x ∈ A (k (g j)) := hmono h hx
    have tri (i₁ i₂ i₃ j : Fin 8) (hj : j = planeVertex i₁ i₂ i₃)
        (m₁ : cubePoint p i₁ ∈ A (k (g j))) (m₂ : cubePoint p i₂ ∈ A (k (g j)))
        (m₃ : cubePoint p i₃ ∈ A (k (g j))) : cubePoint p j ∈ A (k (g j)) := by
      rw [show cubePoint p j = cubePoint p (planeVertex i₁ i₂ i₃) from congrArg _ hj,
        cubePoint_planeVertex]
      exact hsum _ _ m₁ _ m₂ _ m₃
    intro j
    change cubePoint p j ∈ A (k (g j))
    fin_cases j
    · exact p0
    · exact p1
    · exact p2
    · exact tri 0 1 2 3 (by decide) (up (h01.trans (h12.trans h23)) p0) (up (h12.trans h23) p1)
        (up h23 p2)
    · exact p4
    · exact tri 0 1 4 5 (by decide) (up (h01.trans (h12.trans (h24.trans h45))) p0)
        (up (h12.trans (h24.trans h45)) p1) (up h45 p4)
    · exact tri 0 2 4 6 (by decide) (up (h01.trans (h12.trans (h24.trans h46))) p0)
        (up (h24.trans h46) p2) (up h46 p4)
    · exact tri 1 2 4 7 (by decide) (up (h12.trans (h24.trans h47)) p1)
        (up (h24.trans h47) p2) (up h47 p4)
  calc boxWeight (U ∘ g) L ≤ boxWeight (U ∘ g) L' := h1
    _ = boxWeight (fun _ ↦ 1) L' := by
        rw [hL' (U ∘ g) fun j ↦ hU _, hL' (fun _ ↦ 1) fun _ ↦ one_mem _]
    _ ≤ boxWeight (fun _ ↦ 1) L := h2

/-! ### Complements of a chain -/

/-- The set of the vertices `j` with `l j ∈ S j`, encoded by binary digits. -/
private def labelSet (S : Fin 8 → Finset (Fin n → ZMod 2)) (l : Fin 8 → Fin n → ZMod 2) : ℕ :=
  Nat.ofBits fun j : Fin 8 ↦ decide (l j ∈ S j)

private theorem labelSet_lt (S : Fin 8 → Finset (Fin n → ZMod 2)) (l : Fin 8 → Fin n → ZMod 2) :
    labelSet S l < 256 := Nat.ofBits_lt_two_pow _

private theorem testBit_labelSet (S : Fin 8 → Finset (Fin n → ZMod 2))
    (l : Fin 8 → Fin n → ZMod 2) (j : Fin 8) :
    (labelSet S l).testBit j = decide (l j ∈ S j) := by
  rw [labelSet, Nat.testBit_ofBits_lt _ _ j.isLt]

private theorem labelSet_eq_zero {S : Fin 8 → Finset (Fin n → ZMod 2)}
    {l : Fin 8 → Fin n → ZMod 2} : labelSet S l = 0 ↔ ∀ j, l j ∉ S j := by
  constructor
  · intro h j hj
    have := testBit_labelSet S l j
    rw [h, Nat.zero_testBit] at this
    simp [hj] at this
  · intro h
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.zero_testBit]
    rcases lt_or_ge i 8 with hi | hi
    · rw [show i = ((⟨i, hi⟩ : Fin 8) : ℕ) from rfl, testBit_labelSet]
      simp [h]
    · exact Nat.testBit_lt_two_pow ((labelSet_lt S l).trans_le
        (Nat.pow_le_pow_right (by norm_num) hi : 2 ^ 8 ≤ 2 ^ i))

private theorem has_labelSet {S : Fin 8 → Finset (Fin n → ZMod 2)} {l : Fin 8 → Fin n → ZMod 2}
    {K : ℕ} (hK : K < 256) :
    has (labelSet S l) K = true ↔ ∀ j : Fin 8, K.testBit j = true → l j ∈ S j := by
  rw [has_iff]
  constructor
  · intro h j hj
    have := h j hj
    rw [testBit_labelSet] at this
    simpa using this
  · intro h i hi
    have hi8 : i < 8 := by
      by_contra hge
      rw [Nat.testBit_lt_two_pow (hK.trans_le
        (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge) : 2 ^ 8 ≤ 2 ^ i))] at hi
      exact absurd hi (by decide)
    have := testBit_labelSet S l ⟨i, hi8⟩
    rw [this]
    simpa using h ⟨i, hi8⟩ hi

/-- The box weight with the label at `j` restricted to `S j` for the vertices `j` in `K`. -/
private noncomputable def partWeight (U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (S : Fin 8 → Finset (Fin n → ZMod 2)) (K : ℕ) : ℝ :=
  boxWeight U fun j ↦ if K.testBit j = true then S j else Finset.univ

private theorem sum_has (U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (S : Fin 8 → Finset (Fin n → ZMod 2)) {K : ℕ} (hK : K < 256) :
    ∑ l, Complex.normSq (cubeAmplitude U l) * (if has (labelSet S l) K = true then 1 else 0) =
      partWeight U S K := by
  simp only [mul_ite, mul_one, mul_zero, partWeight, boxWeight]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun l ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_filter, has_labelSet hK, Fintype.mem_piFinset]
  simp only [Finset.mem_univ, true_and]
  refine forall_congr' fun j ↦ ?_
  split_ifs with h <;> simp [h]

private theorem sum_count (U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (S : Fin 8 → Finset (Fin n → ZMod 2)) : ∀ {T : List ℕ}, (∀ K ∈ T, K < 256) →
    ∑ l, Complex.normSq (cubeAmplitude U l) * (count (labelSet S l) T : ℝ) =
      (T.map (partWeight U S)).sum
  | [], _ => by simp [count]
  | K :: T, h => by
    rw [List.map_cons, List.sum_cons, ← sum_has U S (h K List.mem_cons_self),
      ← sum_count U S fun K' hK' ↦ h K' (List.mem_cons_of_mem K hK'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [count]
    cases has (labelSet S l) K
    · simp
    · simp only [Bool.cond_true, ite_true, Nat.cast_succ]; ring

private def isFrameList : List (Fin 8) → Bool
  | [a, b, c, d] => decide (IsFrame a b c d)
  | _ => false

private theorem check_frameSets : (frameSets.all fun F ↦
    isFrameList ((List.finRange 8).filter fun j : Fin 8 ↦ F.testBit j.val)) = true := by
  decide +kernel

private theorem exists_frame {F : ℕ} (hF : F ∈ frameSets) : ∃ a b c d, IsFrame a b c d ∧
    ∀ j : Fin 8, F.testBit j = true → j = a ∨ j = b ∨ j = c ∨ j = d := by
  have h := List.all_eq_true.mp check_frameSets F hF
  generalize he : (List.finRange 8).filter (fun j : Fin 8 ↦ F.testBit j.val) = l at h
  match l, h with
  | [a, b, c, d], h =>
    refine ⟨a, b, c, d, of_decide_eq_true h, fun j hj ↦ ?_⟩
    have : j ∈ (List.finRange 8).filter fun j : Fin 8 ↦ F.testBit j.val :=
      List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩
    rw [he] at this
    simpa using this

/-- The weights of independent sets do not depend on the matrices. -/
private theorem partWeight_eq {U V : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)
    (hV : ∀ j, V j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)
    (S : Fin 8 → Finset (Fin n → ZMod 2)) {F K : ℕ} (hF : F ∈ frameSets) (h : has F K = true) :
    partWeight U S K = partWeight V S K := by
  obtain ⟨a, b, c, d, hf, hj⟩ := exists_frame hF
  have huniv (j : Fin 8) (ha : j ≠ a) (hb : j ≠ b) (hc : j ≠ c) (hd : j ≠ d) :
      (if K.testBit j = true then S j else Finset.univ) = Finset.univ := by
    refine ite_eq_right fun hK ↦ ?_
    rcases hj j (has_iff.mp h j hK) with e | e | e | e
    exacts [ha e, hb e, hc e, hd e]
  rw [partWeight, partWeight, boxWeight_frame hU hf huniv, boxWeight_frame hV hf huniv]

private theorem lt_of_has {F K : ℕ} (hF : F ∈ frameSets) (h : has F K = true) : K < 256 := by
  refine lt_of_le_of_lt ?_ (mem_frameSets hF).1
  rw [← Nat.eq_of_beq_eq_true h]
  exact Nat.and_le_left

/-- The finite facts about a plane datum `(a, b, c, e, f, g, h, i)` used below. -/
private def planeCheck :
    Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → Bool
  | (a, b, c, e, f, g, h, i) =>
    let P := 2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ e.val
    decide (IsFrame a b c f ∧ IsFrame a b c g ∧ IsFrame a b c h ∧ IsFrame a b c i ∧
      IsFrame b c e f ∧ IsFrame a c e f ∧ IsFrame a b e f ∧
      e = planeVertex a b c ∧ a = planeVertex b c e ∧ b = planeVertex a c e ∧
      c = planeVertex a b e) &&
    ((List.finRange 8).all fun j ↦
      P.testBit j == decide (j = a ∨ j = b ∨ j = c ∨ j = e)) &&
    ([f, g, h, i].all fun x ↦
      (List.finRange 8).all fun j ↦
        (P + 2 ^ x.val).testBit j == (decide (j = x) || P.testBit j))

private theorem check_planes : planes.all planeCheck = true := by decide

private theorem planeCheck_spec {a b c e f g h i : Fin 8}
    (ht : (a, b, c, e, f, g, h, i) ∈ planes) :
    let P := 2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ e.val
    ((IsFrame a b c f ∧ IsFrame a b c g ∧ IsFrame a b c h ∧ IsFrame a b c i) ∧
      (IsFrame b c e f ∧ IsFrame a c e f ∧ IsFrame a b e f) ∧
      (e = planeVertex a b c ∧ a = planeVertex b c e ∧ b = planeVertex a c e ∧
        c = planeVertex a b e) ∧
      (∀ j : Fin 8, P.testBit j = true ↔ j = a ∨ j = b ∨ j = c ∨ j = e) ∧
      ∀ x : Fin 8, x = f ∨ x = g ∨ x = h ∨ x = i →
        ∀ j : Fin 8, (P + 2 ^ x.val).testBit j = true ↔ j = x ∨ P.testBit j = true) := by
  have hc := List.all_eq_true.mp check_planes _ ht
  simp only [planeCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  obtain ⟨ff, fg, fh, fi, fa, fb, fc, ee, ea, eb, ec⟩ := of_decide_eq_true h1
  refine ⟨⟨ff, fg, fh, fi⟩, ⟨fa, fb, fc⟩, ⟨ee, ea, eb, ec⟩, ?_, ?_⟩
  · intro j
    have hj := beq_iff_eq.mp (List.all_eq_true.mp h2 j (List.mem_finRange j))
    rw [hj, decide_eq_true_iff]
  · intro x hx j
    have hx' : x ∈ [f, g, h, i] := by simpa using hx
    have hj := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h3 x hx') j
      (List.mem_finRange j))
    rw [hj, Bool.or_eq_true, decide_eq_true_iff]

/-- The weight of a plane is largest in the computational basis, since the label at the vertex with
the largest set is determined by the three others. -/
private theorem plane_le_one {S : Fin 8 → Finset (Fin n → ZMod 2)}
    (hS : ∀ x y z w, w = planeVertex x y z → S x ⊆ S w → S y ⊆ S w → S z ⊆ S w →
      ∀ p : Fin 4 → Fin n → ZMod 2, cubePoint p x ∈ S x → cubePoint p y ∈ S y →
        cubePoint p z ∈ S z → cubePoint p w ∈ S w)
    {U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) {P : ℕ} {x y z w d : Fin 8}
    (hf : IsFrame x y z d) (hw : w = planeVertex x y z)
    (hP : ∀ j : Fin 8, P.testBit j = true ↔ j = x ∨ j = y ∨ j = z ∨ j = w)
    (hx : S x ⊆ S w) (hy : S y ⊆ S w) (hz : S z ⊆ S w) :
    partWeight U S P ≤ partWeight (fun _ ↦ 1) S P := by
  let L : Fin 8 → Finset (Fin n → ZMod 2) :=
    fun j ↦ if j = x ∨ j = y ∨ j = z then S j else Finset.univ
  have huniv (j : Fin 8) (h1 : j ≠ x) (h2 : j ≠ y) (h3 : j ≠ z) (_ : j ≠ d) :
      L j = Finset.univ := by simp [L, h1, h2, h3]
  calc partWeight U S P ≤ boxWeight U L := by
        refine boxWeight_mono _ fun j ↦ ?_
        by_cases hj : j = x ∨ j = y ∨ j = z
        · have : P.testBit j = true := (hP j).mpr (by tauto)
          simp only [L, ite_eq_left hj, ite_eq_left this]; exact Finset.Subset.refl _
        · simp only [L, ite_eq_right hj]; exact Finset.subset_univ _
    _ = boxWeight (fun _ ↦ 1) L := by
        rw [boxWeight_frame hU hf huniv, boxWeight_frame (fun _ ↦ one_mem _) hf huniv]
    _ ≤ partWeight (fun _ ↦ 1) S P := by
        refine boxWeight_one_le fun p hp j ↦ ?_
        have px : cubePoint p x ∈ S x := by simpa [L] using hp x
        have py : cubePoint p y ∈ S y := by simpa [L] using hp y
        have pz : cubePoint p z ∈ S z := by simpa [L] using hp z
        split_ifs with hj
        · rcases (hP j).mp hj with rfl | rfl | rfl | rfl
          · exact px
          · exact py
          · exact pz
          · exact hS _ _ _ _ hw hx hy hz p px py pz
        · exact Finset.mem_univ _

private theorem planeTerm_le_one {A : ℕ → Finset (Fin n → ZMod 2)} (hmono : Monotone A)
    (hsum : ∀ k, ∀ x ∈ A k, ∀ y ∈ A k, ∀ z ∈ A k, x + y + z ∈ A k) (k : Fin 8 → ℕ)
    (hcard : ∀ j, 4 * (A (k j)).card ≤ 2 ^ n)
    {U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) {t} (ht : t ∈ planes) :
    partWeight U (fun j ↦ A (k j)) (planeSet t) -
        ((planeAddVertex t).map (partWeight U fun j ↦ A (k j))).sum ≤
      partWeight (fun _ ↦ 1) (fun j ↦ A (k j)) (planeSet t) -
        ((planeAddVertex t).map (partWeight (fun _ ↦ 1) fun j ↦ A (k j))).sum := by
  obtain ⟨a, b, c, e, f, g, h, i⟩ := t
  obtain ⟨⟨ff, fg, fh, fi⟩, ⟨fa, fb, fc⟩, ⟨ee, ea, eb, ec⟩, hP, hx⟩ := planeCheck_spec ht
  set S : Fin 8 → Finset (Fin n → ZMod 2) := fun j ↦ A (k j) with hSdef
  have hS : ∀ x y z w, w = planeVertex x y z → S x ⊆ S w → S y ⊆ S w → S z ⊆ S w →
      ∀ p : Fin 4 → Fin n → ZMod 2, cubePoint p x ∈ S x → cubePoint p y ∈ S y →
        cubePoint p z ∈ S z → cubePoint p w ∈ S w := by
    intro x y z w hw h1 h2 h3 p p1 p2 p3
    rw [show cubePoint p w = cubePoint p (planeVertex x y z) from congrArg _ hw,
      cubePoint_planeVertex]
    exact hsum _ _ (h1 p1) _ (h2 p2) _ (h3 p3)
  have hSmono {x y : Fin 8} (hxy : k x ≤ k y) : S x ⊆ S y := hmono hxy
  change partWeight U S (2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ e.val) - _ ≤
    partWeight (fun _ ↦ 1) S (2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ e.val) - _
  simp only [planeAddVertex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  set P := 2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ e.val with hPdef
  have hplane : partWeight U S P ≤ partWeight (fun _ ↦ 1) S P := by
    have hmax : (k a ≤ k e ∧ k b ≤ k e ∧ k c ≤ k e) ∨ (k b ≤ k a ∧ k c ≤ k a ∧ k e ≤ k a) ∨
        (k a ≤ k b ∧ k c ≤ k b ∧ k e ≤ k b) ∨ (k a ≤ k c ∧ k b ≤ k c ∧ k e ≤ k c) := by omega
    rcases hmax with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact plane_le_one hS hU ff ee hP (hSmono h1) (hSmono h2) (hSmono h3)
    · exact plane_le_one hS hU fa ea (fun j ↦ (hP j).trans (by tauto))
        (hSmono h1) (hSmono h2) (hSmono h3)
    · exact plane_le_one hS hU fb eb (fun j ↦ (hP j).trans (by tauto))
        (hSmono h1) (hSmono h2) (hSmono h3)
    · exact plane_le_one hS hU fc ec (fun j ↦ (hP j).trans (by tauto))
        (hSmono h1) (hSmono h2) (hSmono h3)
  have hadd (V : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
      (hV : ∀ j, V j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) {x : Fin 8}
      (hxf : x = f ∨ x = g ∨ x = h ∨ x = i) (hfr : IsFrame a b c x) :
      partWeight V S (P + 2 ^ x.val) * 2 ^ n = (S x).card * partWeight V S P := by
    have hbit := hx x hxf
    have hxP : ¬ P.testBit x = true := by
      rw [hP x, ee]
      exact fun hc ↦ by
        rcases hc with hc | hc | hc | hc
        exacts [hfr.2.2.2.1 hc, hfr.2.2.2.2.1 hc, hfr.2.2.2.2.2.1 hc, hfr.2.2.2.2.2.2 hc]
    have := boxWeight_plane_add_vertex hV hfr
      (L := fun j ↦ if (P + 2 ^ x.val).testBit j = true then S j else Finset.univ)
      (L' := fun j ↦ if P.testBit j = true then S j else Finset.univ)
      (fun j ha hb hc he hd ↦ ite_eq_right fun hj ↦ by
        rcases (hbit j).mp hj with hj | hj
        · exact hd hj
        · rw [← ee] at he
          rcases (hP j).mp hj with hj | hj | hj | hj
          exacts [ha hj, hb hj, hc hj, he hj])
      (ite_eq_right hxP)
      (fun j hj ↦ by
        by_cases hjP : P.testBit j = true
        · simp only [ite_eq_left hjP, ite_eq_left ((hbit j).mpr (Or.inr hjP))]
        · have : ¬ (P + 2 ^ x.val).testBit j = true := fun hc ↦ by
            rcases (hbit j).mp hc with hc | hc
            exacts [hj hc, hjP hc]
          simp only [ite_eq_right hjP, ite_eq_right this])
    simp only [ite_eq_left ((hbit x).mpr (Or.inl rfl))] at this
    exact this
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hq (x : Fin 8) : 4 * ((S x).card : ℝ) ≤ 2 ^ n := by exact_mod_cast hcard x
  have expand (V : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
      (hV : ∀ j, V j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :
      (partWeight V S P - (partWeight V S (P + 2 ^ f.val) + (partWeight V S (P + 2 ^ g.val) +
        (partWeight V S (P + 2 ^ h.val) + partWeight V S (P + 2 ^ i.val))))) * 2 ^ n =
      partWeight V S P * (2 ^ n - ((S f).card + (S g).card + (S h).card + (S i).card)) := by
    linear_combination -(hadd V hV (Or.inl rfl) ff) - hadd V hV (Or.inr (Or.inl rfl)) fg -
      hadd V hV (Or.inr (Or.inr (Or.inl rfl))) fh - hadd V hV (Or.inr (Or.inr (Or.inr rfl))) fi
  refine le_of_mul_le_mul_right ?_ h2
  rw [expand U hU, expand (fun _ ↦ 1) fun _ ↦ one_mem _]
  refine mul_le_mul_of_nonneg_right hplane ?_
  linarith [hq f, hq g, hq h, hq i]

/-- Every sorted assignment of numbers is sorted along one of the thirty orderings. -/
private theorem exists_order (κ : ℕ → ℕ) (h01 : κ 0 ≤ κ 1) (h12 : κ 1 ≤ κ 2) (h23 : κ 2 ≤ κ 3)
    (h24 : κ 2 ≤ κ 4) (h45 : κ 4 ≤ κ 5) (h46 : κ 4 ≤ κ 6) (h47 : κ 4 ≤ κ 7) :
    ∃ ρ ∈ orders, ρ.Pairwise fun a b ↦ a ≠ b ∧ a < 8 ∧ b < 8 ∧ κ a ≤ κ b := by
  have hp : ∃ x y z,
      [x, y, z] ∈ [[5, 6, 7], [5, 7, 6], [6, 5, 7], [6, 7, 5], [7, 5, 6], [7, 6, 5]] ∧
      κ 4 ≤ κ x ∧ κ x ≤ κ y ∧ κ y ≤ κ z ∧ 5 ≤ x ∧ 5 ≤ y ∧ 5 ≤ z ∧ x < 8 ∧ y < 8 ∧ z < 8 ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    rcases le_total (κ 5) (κ 6) with a | a <;> rcases le_total (κ 5) (κ 7) with b | b <;>
      rcases le_total (κ 6) (κ 7) with c | c
    · exact ⟨5, 6, 7, by simp, by omega⟩
    · exact ⟨5, 7, 6, by simp, by omega⟩
    · exact ⟨5, 6, 7, by simp, by omega⟩
    · exact ⟨7, 5, 6, by simp, by omega⟩
    · exact ⟨6, 5, 7, by simp, by omega⟩
    · exact ⟨5, 7, 6, by simp, by omega⟩
    · exact ⟨6, 7, 5, by simp, by omega⟩
    · exact ⟨7, 6, 5, by simp, by omega⟩
  obtain ⟨x, y, z, hmem, h⟩ := hp
  have key (i : ℕ) (hi : i ∈ [0, 1, 2, 3, 4]) :
      [0, 1, 2] ++ (4 :: [x, y, z]).insertIdx i 3 ∈ orders :=
    List.mem_flatMap.mpr ⟨_, hmem, List.mem_map.mpr ⟨i, hi, rfl⟩⟩
  by_cases h3 : κ 3 ≤ κ 4
  · refine ⟨_, key 0 (by simp), ?_⟩
    simp
    omega
  by_cases h3x : κ 3 ≤ κ x
  · refine ⟨_, key 1 (by simp), ?_⟩
    simp
    omega
  by_cases h3y : κ 3 ≤ κ y
  · refine ⟨_, key 2 (by simp), ?_⟩
    simp
    omega
  by_cases h3z : κ 3 ≤ κ z
  · refine ⟨_, key 3 (by simp), ?_⟩
    simp
    omega
  · refine ⟨_, key 4 (by simp), ?_⟩
    simp
    omega

private theorem testBit_add_pow_of_lt {k i : ℕ} (hk : k < 2 ^ i) (j : ℕ) :
    (k + 2 ^ i).testBit j = (k.testBit j || decide (i = j)) := by
  rw [Nat.add_comm, show 2 ^ i = 2 ^ i * 1 from (Nat.mul_one _).symm,
    Nat.testBit_two_pow_mul_add 1 hk j]
  split_ifs with hji
  · have : i ≠ j := by omega
    simp [this]
  · have hk0 : k.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk
        (Nat.pow_le_pow_right (n := 2) (by decide) (by omega)))
    rw [hk0, Bool.false_or]
    by_cases h : i = j
    · subst h; simp
    · have h1 : (1 : ℕ) < 2 ^ (j - i) := Nat.one_lt_two_pow (by omega)
      simp [h, Nat.testBit_lt_two_pow h1]

private theorem check_three_lt {a b c i : ℕ} (hab : a < b) (hbc : b < c) :
    ((2 ^ a + 2 ^ b + 2 ^ c).testBit i = true ↔ i = a ∨ i = b ∨ i = c) := by
  have h1 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hab
  have h2 : 2 ^ a + 2 ^ b < 2 ^ c := by
    have : 2 ^ b + 2 ^ b ≤ 2 ^ c := by
      rw [← Nat.two_mul, ← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by omega) hbc
    omega
  rw [testBit_add_pow_of_lt h2, testBit_add_pow_of_lt h1, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem check_three : ∀ a b c i : Fin 8, a ≠ b → a ≠ c → b ≠ c →
    ((2 ^ a.val + 2 ^ b.val + 2 ^ c.val).testBit i.val = true ↔ i = a ∨ i = b ∨ i = c) := by
  intro a b c i hab hac hbc
  have hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have hac' : a.val ≠ c.val := Fin.val_ne_of_ne hac
  have hbc' : b.val ≠ c.val := Fin.val_ne_of_ne hbc
  simp only [Fin.ext_iff]
  rcases Nat.lt_or_gt_of_ne hab' with h1 | h1 <;>
    rcases Nat.lt_or_gt_of_ne hbc' with h2 | h2
  · exact check_three_lt h1 h2
  · rcases Nat.lt_or_gt_of_ne hac' with h3 | h3
    · rw [show 2 ^ a.val + 2 ^ b.val + 2 ^ c.val = 2 ^ a.val + 2 ^ c.val + 2 ^ b.val by omega,
        check_three_lt h3 h2]; tauto
    · rw [show 2 ^ a.val + 2 ^ b.val + 2 ^ c.val = 2 ^ c.val + 2 ^ a.val + 2 ^ b.val by omega,
        check_three_lt h3 h1]; tauto
  · rcases Nat.lt_or_gt_of_ne hac' with h3 | h3
    · rw [show 2 ^ a.val + 2 ^ b.val + 2 ^ c.val = 2 ^ b.val + 2 ^ a.val + 2 ^ c.val by omega,
        check_three_lt h1 h3]; tauto
    · rw [show 2 ^ a.val + 2 ^ b.val + 2 ^ c.val = 2 ^ b.val + 2 ^ c.val + 2 ^ a.val by omega,
        check_three_lt h2 h3]; tauto
  · rw [show 2 ^ a.val + 2 ^ b.val + 2 ^ c.val = 2 ^ c.val + 2 ^ b.val + 2 ^ a.val by omega,
      check_three_lt h2 h1]; tauto

private theorem check_one : ∀ a i : Fin 8, ((2 ^ a.val).testBit i.val = true ↔ i = a) := by
  intro a i
  rw [Nat.testBit_two_pow]
  simp [Fin.ext_iff, eq_comm]

private theorem check_lt : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c →
    2 ^ a.val + 2 ^ b.val + 2 ^ c.val < 256 := by
  intro a b c hab hac hbc
  have hlt (x : Fin 8) : 2 ^ x.val ≤ 128 :=
    show 2 ^ x.val ≤ 2 ^ 7 from Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ x.isLt)
  have hlt6 (x : Fin 8) (hx : x.val ≠ 7) : 2 ^ x.val ≤ 64 :=
    show 2 ^ x.val ≤ 2 ^ 6 from Nat.pow_le_pow_right (by decide) (by have := x.isLt; omega)
  have hlt5 (x : Fin 8) (hx7 : x.val ≠ 7) (hx6 : x.val ≠ 6) : 2 ^ x.val ≤ 32 :=
    show 2 ^ x.val ≤ 2 ^ 5 from Nat.pow_le_pow_right (by decide) (by have := x.isLt; omega)
  by_cases ha7 : a.val = 7
  · have hb7 : b.val ≠ 7 := fun h ↦ hab (Fin.ext (ha7.trans h.symm))
    have hc7 : c.val ≠ 7 := fun h ↦ hac (Fin.ext (ha7.trans h.symm))
    by_cases hb6 : b.val = 6
    · have hc6 : c.val ≠ 6 := fun h ↦ hbc (Fin.ext (hb6.trans h.symm))
      have := hlt a; have := hlt6 b hb7; have := hlt5 c hc7 hc6; omega
    · have := hlt a; have := hlt5 b hb7 hb6; have := hlt6 c hc7; omega
  · by_cases hb7 : b.val = 7
    · have hc7 : c.val ≠ 7 := fun h ↦ hbc (Fin.ext (hb7.trans h.symm))
      by_cases ha6 : a.val = 6
      · have hc6 : c.val ≠ 6 := fun h ↦ hac (Fin.ext (ha6.trans h.symm))
        have := hlt6 a ha7; have := hlt b; have := hlt5 c hc7 hc6; omega
      · have := hlt5 a ha7 ha6; have := hlt b; have := hlt6 c hc7; omega
    · by_cases ha6 : a.val = 6
      · have hb6 : b.val ≠ 6 := fun h ↦ hab (Fin.ext (ha6.trans h.symm))
        have := hlt6 a ha7; have := hlt5 b hb7 hb6; have := hlt c; omega
      · have := hlt5 a ha7 ha6; have := hlt6 b hb7; have := hlt c; omega

private theorem check_lt_one : ∀ a : Fin 8, 2 ^ a.val < 256 := fun a ↦
  Nat.pow_lt_pow_right (by norm_num) a.isLt

/-- For a cube the set of the vertices with labels in the sets of the chain is closed. -/
private theorem closed_of_cube {A : ℕ → Finset (Fin n → ZMod 2)} (hmono : Monotone A)
    (hsum : ∀ k, ∀ x ∈ A k, ∀ y ∈ A k, ∀ z ∈ A k, x + y + z ∈ A k) (k : Fin 8 → ℕ)
    {κ : ℕ → ℕ} (hκ : ∀ j : Fin 8, κ j = k j) {ρ : List ℕ}
    (hρ : ρ.Pairwise fun a b ↦ a ≠ b ∧ a < 8 ∧ b < 8 ∧ κ a ≤ κ b)
    {l : Fin 8 → Fin n → ZMod 2} {p : Fin 4 → Fin n → ZMod 2} (hl : ∀ j, l j = cubePoint p j) :
    closed (labelSet (fun j ↦ A (k j)) l) (orderedPlanes ρ) = true := by
  rw [closed_iff]
  intro q hq h
  obtain ⟨a, b, c, e, hs, he, rfl⟩ := mem_orderedPlanes hq
  have hpw := hρ.sublist hs
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hpw
  obtain ⟨⟨⟨hab, ha, hb, -⟩, ⟨hac, -, hc, -⟩, ⟨-, -, he8, hae⟩⟩, ⟨⟨hbc, -, -, -⟩, ⟨-, -, -, hbe⟩⟩,
    ⟨-, -, -, hce⟩⟩ := hpw
  lift a to Fin 8 using ha
  lift b to Fin 8 using hb
  lift c to Fin 8 using hc
  lift e to Fin 8 using he8
  have hab' : a ≠ b := fun h ↦ hab (congrArg _ h)
  have hac' : a ≠ c := fun h ↦ hac (congrArg _ h)
  have hbc' : b ≠ c := fun h ↦ hbc (congrArg _ h)
  rw [hκ, hκ] at hae hbe hce
  have hlt := check_lt a b c hab' hac' hbc'
  have h' := (has_labelSet hlt).mp h
  have hla := h' a ((check_three a b c a hab' hac' hbc').mpr (Or.inl rfl))
  have hlb := h' b ((check_three a b c b hab' hac' hbc').mpr (Or.inr (Or.inl rfl)))
  have hlc := h' c ((check_three a b c c hab' hac' hbc').mpr (Or.inr (Or.inr rfl)))
  have hpv : e = planeVertex a b c := by
    apply Fin.ext
    rw [he, planeVertex, Fin.xor_val, Fin.xor_val]
    have h1 : (a : ℕ) ^^^ (b : ℕ) < 8 := Nat.xor_lt_two_pow (n := 3) a.isLt b.isLt
    have h2 : (a : ℕ) ^^^ (b : ℕ) ^^^ (c : ℕ) < 8 := Nat.xor_lt_two_pow (n := 3) h1 c.isLt
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  refine (has_labelSet (check_lt_one e)).mpr fun j hj ↦ ?_
  rw [(check_one e j).mp hj]
  rw [hl, show cubePoint p e = cubePoint p (planeVertex a b c) from congrArg _ hpv,
    cubePoint_planeVertex, ← hl, ← hl, ← hl]
  exact hsum _ _ (hmono hae hla) _ (hmono hbe hlb) _ (hmono hce hlc)

private theorem sum_planes {E : ℕ → ℝ} : ∀ T : List _,
    ((T.map planeSet).map E).sum - ((T.flatMap planeAddVertex).map E).sum =
      (T.map fun t ↦ E (planeSet t) - ((planeAddVertex t).map E).sum).sum
  | [] => by simp
  | t :: T => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, ← sum_planes T]
    ring

private theorem check_planeVertexSets : ∀ K ∈ planeVertexSets ++ planeSets, K < 256 := by
  decide +kernel

private theorem boxWeight_compl_le_one_of_sorted {A : ℕ → Finset (Fin n → ZMod 2)}
    (hmono : Monotone A) (hsum : ∀ k, ∀ x ∈ A k, ∀ y ∈ A k, ∀ z ∈ A k, x + y + z ∈ A k)
    {U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) (k : Fin 8 → ℕ)
    (hcard : ∀ j, 4 * (A (k j)).card ≤ 2 ^ n)
    (h01 : k 0 ≤ k 1) (h12 : k 1 ≤ k 2) (h23 : k 2 ≤ k 3) (h24 : k 2 ≤ k 4) (h45 : k 4 ≤ k 5)
    (h46 : k 4 ≤ k 6) (h47 : k 4 ≤ k 7) :
    boxWeight U (fun j ↦ (A (k j))ᶜ) ≤ boxWeight (fun _ ↦ 1) fun j ↦ (A (k j))ᶜ := by
  let κ : ℕ → ℕ := fun i ↦ k (Fin.ofNat 8 i)
  have hκ (j : Fin 8) : κ j = k j := congrArg k (Fin.ofNat_val_eq_self j)
  obtain ⟨ρ, hρ, hsorted⟩ := exists_order κ h01 h12 h23 h24 h45 h46 h47
  set S : Fin 8 → Finset (Fin n → ZMod 2) := fun j ↦ A (k j) with hS
  have hempty (V : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
      boxWeight V (fun j ↦ (S j)ᶜ) = ∑ l, Complex.normSq (cubeAmplitude V l) *
        (if labelSet S l = 0 then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero, boxWeight]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun l ↦ ?_) fun _ _ ↦ rfl
    simp [labelSet_eq_zero, Fintype.mem_piFinset]
  let X (V : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) : ℝ :=
    ∑ l, Complex.normSq (cubeAmplitude V l) * (excess (labelSet S l) : ℝ)
  let partSum (V : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (T : List ℕ) : ℝ :=
    (T.map (partWeight V S)).sum
  have heven (K : ℕ) (hK : K ∈ evenSets ∨ K ∈ oddSets) : K < 256 := by
    obtain ⟨F, hF, h⟩ := exists_frameSet hK
    exact lt_of_has hF h
  have hbal (V : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
      boxWeight V (fun j ↦ (S j)ᶜ) + partSum V oddSets + partSum V planeVertexSets =
        partSum V evenSets + partSum V planeSets + X V := by
    simp only [partSum, X, hempty]
    rw [← sum_count V S fun K hK ↦ heven K (Or.inr hK),
      ← sum_count V S fun K hK ↦ heven K (Or.inl hK),
      ← sum_count V S fun K hK ↦ check_planeVertexSets K (List.mem_append_left _ hK),
      ← sum_count V S fun K hK ↦ check_planeVertexSets K (List.mem_append_right _ hK)]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h := balance (labelSet_lt S l)
    have h' : ((if labelSet S l = 0 then 1 else 0 : ℕ) : ℝ) + (count (labelSet S l) oddSets : ℝ) +
        (count (labelSet S l) planeVertexSets : ℝ) = (count (labelSet S l) evenSets : ℝ) +
        (count (labelSet S l) planeSets : ℝ) + (excess (labelSet S l) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linear_combination Complex.normSq (cubeAmplitude V l) * h'
  have hgreedy (K : ℕ) (hK : K ∈ greedyPos ρ ∨ K ∈ greedyNeg ρ) : K < 256 :=
    (mem_frameSets (greedy_mem_frameSets hρ hK)).1
  have hXU : X U + partSum U (greedyNeg ρ) ≤ partSum U (greedyPos ρ) := by
    simp only [partSum, X]
    rw [← sum_count U S fun K hK ↦ hgreedy K (Or.inr hK),
      ← sum_count U S fun K hK ↦ hgreedy K (Or.inl hK), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
    exact_mod_cast (excess_bound hρ (labelSet_lt S l)).1
  have hX1 : X (fun _ ↦ 1) + partSum (fun _ ↦ 1) (greedyNeg ρ) =
      partSum (fun _ ↦ 1) (greedyPos ρ) := by
    simp only [partSum, X]
    rw [← sum_count _ S fun K hK ↦ hgreedy K (Or.inr hK),
      ← sum_count _ S fun K hK ↦ hgreedy K (Or.inl hK), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : cubeAmplitude (fun _ ↦ 1) l = 0
    · simp [hl]
    · obtain ⟨p, hp⟩ := exists_cube_of_cubeAmplitude_one_ne_zero hl
      rw [← mul_add]
      congr 1
      exact_mod_cast (excess_bound hρ (labelSet_lt S l)).2
        (closed_of_cube hmono hsum k hκ hsorted hp)
  have heq (T : List ℕ) (hT : ∀ K ∈ T, ∃ F ∈ frameSets, has F K = true) :
      partSum U T = partSum (fun _ ↦ 1) T := by
    simp only [partSum]
    refine congrArg _ (List.map_congr_left fun K hK ↦ ?_)
    obtain ⟨F, hF, h⟩ := hT K hK
    exact partWeight_eq hU (fun _ ↦ one_mem _) S hF h
  have hself {K : ℕ} (hK : K ∈ greedyPos ρ ∨ K ∈ greedyNeg ρ) :
      ∃ F ∈ frameSets, has F K = true :=
    ⟨K, greedy_mem_frameSets hρ hK, has_iff.mpr fun _ h ↦ h⟩
  have h1 := heq oddSets fun K hK ↦ exists_frameSet (Or.inr hK)
  have h2 := heq evenSets fun K hK ↦ exists_frameSet (Or.inl hK)
  have h3 := heq (greedyPos ρ) fun K hK ↦ hself (Or.inl hK)
  have h4 := heq (greedyNeg ρ) fun K hK ↦ hself (Or.inr hK)
  have hplanes : partSum U planeSets - partSum U planeVertexSets ≤
      partSum (fun _ ↦ 1) planeSets - partSum (fun _ ↦ 1) planeVertexSets := by
    simp only [partSum, planeSets, planeVertexSets]
    rw [sum_planes, sum_planes]
    exact List.sum_le_sum fun t ht ↦ planeTerm_le_one hmono hsum k hcard hU ht
  linarith [hbal U, hbal fun _ ↦ 1]

/-- **Boxes from the complements of a chain.** Let the sets `A 0 ⊆ A 1 ⊆ ⋯` be closed under sums
of three elements. If each of the eight members `A (k j)` contains at most a quarter of all bit
strings, then the box weight of their complements is at most its value in the computational
basis. -/
theorem boxWeight_compl_le_one {A : ℕ → Finset (Fin n → ZMod 2)} (hmono : Monotone A)
    (hsum : ∀ k, ∀ x ∈ A k, ∀ y ∈ A k, ∀ z ∈ A k, x + y + z ∈ A k)
    {U : Fin 8 → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) (k : Fin 8 → ℕ)
    (hcard : ∀ j, 4 * (A (k j)).card ≤ 2 ^ n) :
    boxWeight U (fun j ↦ (A (k j))ᶜ) ≤ boxWeight (fun _ ↦ 1) fun j ↦ (A (k j))ᶜ := by
  obtain ⟨a, b, c, d, hf, h01, h12, h23, h24, h45, h46, h47⟩ := exists_sorted_frame k
  rw [← boxWeight_comp_frameMap hf U, ← boxWeight_comp_frameMap hf fun _ ↦ 1]
  exact boxWeight_compl_le_one_of_sorted hmono hsum (fun j ↦ hU _) (k ∘ frameMap a b c d)
    (fun j ↦ hcard _) h01 h12 h23 h24 h45 h46 h47

end StabilizerEntropy
