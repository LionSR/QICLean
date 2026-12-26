/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.SiteControlled
public import QICLean.Circuit.Protocol.PolylogEvolution

/-!
# Phase reflections from words of local projections

Let `p_1, …, p_m` be projections on few sites and let `W = p_1 ⋯ p_m`. Each letter is performed
coherently: the gate `p ⊗ 1 + (1 - p) ⊗ X` records in a fresh qubit whether the projection has
failed. After the word, the part of the state with all flags `0` is `W x`. A binary tree of
three-qubit gates tests whether all flags are `0`; its last qubit receives a phase, and the
computation is reversed. If `W` is close to the projection `|v⟩⟨v|`, this is a circuit for the phase
reflection `1 - b |v⟩⟨v|`. Its size is proportional to `m` and its depth is proportional to the
number of layers of `W` plus `log m`.

## Main results

* `QuantumCircuit.exists_flagGate` — the coherent measurement of a projection.
* `QuantumCircuit.exists_zeroTest_circuit` — the binary tree.
* `QuantumCircuit.exists_flaggedWord_circuit` — the word as a circuit with flags.
* `QuantumCircuit.exists_phaseReflection_of_flags` — a phase on the part with zero flags.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace QuantumCircuit

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

theorem ctrlProj_union (R R' : Finset S) (c : Config X) :
    ctrlProj (R ∪ R') c = ctrlProj R c * ctrlProj R' c := by
  unfold ctrlProj
  rw [diagonal_mul_diagonal]
  congr 1; funext x
  by_cases h1 : ∀ i ∈ R, x i = c i <;> by_cases h2 : ∀ i ∈ R', x i = c i
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left, mul_one]
    exact fun i hi ↦ (Finset.mem_union.mp hi).elim (h1 i) (h2 i)
  · rw [ite_eq_right h2, mul_zero, ite_eq_right]
    exact fun h ↦ h2 fun i hi ↦ h i (Finset.mem_union_right _ hi)
  · rw [ite_eq_right h1, zero_mul, ite_eq_right]
    exact fun h ↦ h1 fun i hi ↦ h i (Finset.mem_union_left _ hi)
  · rw [ite_eq_right h1, zero_mul, ite_eq_right]
    exact fun h ↦ h1 fun i hi ↦ h i (Finset.mem_union_left _ hi)

/-- On a site with two basis vectors there is a Hermitian unitary without diagonal matrix element
at the basis vector `z c`. -/
theorem exists_flipGate (z : Config X) {c : S} (ho : Fintype.card (X c) = 2) :
    ∃ F : Matrix (Config X) (Config X) ℂ, F ∈ supportedOperators X {c} ∧ F * F = 1 ∧ Fᴴ = F ∧
      ctrlProj {c} z * F * ctrlProj {c} z = 0 := by
  have hN : Nontrivial (X c) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨o, ho⟩ := exists_ne (z c)
  refine ⟨placeAt (X := X) c (Equiv.Perm.permMatrix ℂ (Equiv.swap (z c) o)),
    placeAt_mem_supportedOperators _ _, ?_, ?_, ?_⟩
  · rw [← placeAt_mul, ← Matrix.permMatrix_mul]
    simp
  · rw [← placeAt_conjTranspose, conjTranspose_permMatrix, Equiv.swap_inv]
  · ext x y
    rw [ctrlProj, mul_diagonal, diagonal_mul, placeAt_apply]
    by_cases hx : x c = z c <;> by_cases hy : y c = z c <;>
      simp [hx, hy, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, ho]

/-- **The coherent measurement of a projection.** For a projection `p` on the sites of `D` and a
site `c ∉ D` with a second basis vector there is a unitary `G` on `D ∪ {c}` which fixes the range
of `p` and whose part from and to the basis vector `z c` of the site `c` is `p`. -/
theorem exists_flagGate {D : Finset S} {p : Matrix (Config X) (Config X) ℂ}
    (hp : IsIdempotentElem p) (hp' : p.IsHermitian) (hD : p ∈ supportedOperators X D)
    (z : Config X) {c : S} (hc : c ∉ D) (ho : Fintype.card (X c) = 2) :
    ∃ G ∈ unitaryGroup (Config X) ℂ, G ∈ supportedOperators X (insert c D) ∧ G * p = p ∧
      ctrlProj {c} z * G * ctrlProj {c} z = p * ctrlProj {c} z := by
  obtain ⟨F, hFs, hFF, hFh, hPFP⟩ := exists_flipGate z ho
  set P := ctrlProj (X := X) {c} z
  have hPs : P ∈ supportedOperators X {c} := ctrlProj_mem_supportedOperators _ _
  have hd : Disjoint D {c} := Finset.disjoint_singleton_right.mpr hc
  have hpF : Commute p F := commute_of_mem_supportedOperators_of_disjoint hD hFs hd
  have hpP : Commute p P := commute_of_mem_supportedOperators_of_disjoint hD hPs hd
  have hPP : P * P = P := isIdempotentElem_ctrlProj _ _
  have hq : (1 - p) * (1 - p) = 1 - p := hp.one_sub.eq
  have hqF : Commute (1 - p) F := (Commute.one_left F).sub_left hpF
  have hG : p + (1 - p) * F = p + F * (1 - p) := by rw [hqF.eq]
  have hpq : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp.eq, sub_self]
  have hqp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp.eq, sub_self]
  refine ⟨p + (1 - p) * F, ?_, ?_, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_add, conjTranspose_mul, hFh,
      hp'.eq, conjTranspose_sub, conjTranspose_one, hp'.eq]
    calc (p + (1 - p) * F) * (p + F * (1 - p))
        = p * p + (p * F) * (1 - p) + (1 - p) * F * p + (1 - p) * (F * F) * (1 - p) := by
          noncomm_ring
      _ = 1 := by
          rw [hpF.eq, mul_assoc F, hpq, mul_zero, hqF.eq, mul_assoc F, hqp, mul_zero, hFF, mul_one,
            hq, hp.eq]; abel
  · exact add_mem (supportedOperators_mono (Finset.subset_insert _ _) hD) (mul_mem
      (sub_mem (one_mem _) (supportedOperators_mono (Finset.subset_insert _ _) hD))
      (supportedOperators_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) hFs))
  · rw [add_mul, hp.eq, hqF.eq, mul_assoc, hqp, mul_zero, add_zero]
  · have h1 : Commute (1 - p) P := (Commute.one_left P).sub_left hpP
    rw [mul_add, add_mul, ← hpP.eq, mul_assoc, hPP, ← mul_assoc P, ← h1.eq, mul_assoc (1 - p),
      mul_assoc (1 - p), hPFP, mul_zero, add_zero]

/-- A unitary on at most three qubits has at most this number of two-qubit gates. -/
theorem isUnitaryCircuitWithin_of_qubits {R T : Finset S} (hT : T.Nonempty) (hTR : T ⊆ R)
    (h2 : ∀ s ∈ T, Fintype.card (X s) = 2) (h3 : T.card ≤ 3)
    {Z : Matrix (Config X) (Config X) ℂ} (hZ : Z ∈ unitaryGroup (Config X) ℂ)
    (hZ' : Z ∈ supportedOperators X T) :
    IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R 24576 24576 Z := by
  have h := unitaryGateCount_union_le (X := X) (D := ∅) (T := T) (σ := 0) (d := 1) (n := 3) le_rfl
    (by simp) h3 (by simp) h2
  rw [Finset.empty_union] at h
  exact (IsUnitaryCircuitWithin.sitesAndPairs_of_mem_supportedOperators 1 1 hT hTR hZ hZ'
    (K := 24576) (h.trans (by norm_num))).mono subset_rfl (by simp) (by simp)

omit [Fintype S] in
theorem sitesAndPairs_cell_nonempty (b : (Geometry.sitesAndPairs S 1 1).Cell) :
    ((Geometry.sitesAndPairs S 1 1).cell b).Nonempty := by
  rcases b with a | a
  exacts [Finset.singleton_nonempty _, ⟨a.val.1, by simp⟩]

/-- **The test for zero flags.** Let `F` be a nonempty set of at most `2^k` qubits and `W` a
disjoint set of `|F| - 1` qubits. There is a circuit `O` on `F ∪ W` of depth `O(k)` with `O(|F|)`
gates and a qubit `c` such that, if the qubits of `W` start in the state `z`, the part of the result
with `c` in the state `z` is the part of the initial state with `F` in the state `z`. -/
theorem exists_zeroTest_circuit (z : Config X) : ∀ (k : ℕ) {F W : Finset S}, Disjoint F W →
    F.Nonempty → F.card ≤ 2 ^ k → W.card + 1 = F.card →
    (∀ s ∈ F ∪ W, Fintype.card (X s) = 2) → ∃ c ∈ F ∪ W, ∃ O,
      IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) (F ∪ W) (k * 24576)
        (W.card * 24576) O ∧
      ctrlProj {c} z * O * ctrlProj W z = ctrlProj F z * ctrlProj W z ∧
      O * (ctrlProj F z * ctrlProj W z) = ctrlProj F z * ctrlProj W z := by
  have base : ∀ (k : ℕ) {F W : Finset S}, F.card = 1 → W.card + 1 = F.card → ∃ c ∈ F ∪ W, ∃ O,
      IsUnitaryCircuitWithin (X := X) (Geometry.sitesAndPairs S 1 1) (F ∪ W) (k * 24576)
        (W.card * 24576) O ∧
      ctrlProj {c} z * O * ctrlProj W z = ctrlProj F z * ctrlProj W z ∧
      O * (ctrlProj F z * ctrlProj W z) = ctrlProj F z * ctrlProj W z := by
    intro k F W hF hW
    obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp hF
    exact ⟨f, by simp, 1, .one _ X _ _ _, by rw [mul_one], one_mul _⟩
  intro k
  induction k with
  | zero =>
    intro F W _ hne hF hW _
    exact base 0 (le_antisymm hF hne.card_pos) hW
  | succ k ih =>
    intro F W hd hne hF hW h2
    by_cases hF1 : F.card = 1
    · exact base _ hF1 hW
    have hF2 : 2 ≤ F.card := by have := hne.card_pos; omega
    rw [pow_succ] at hF
    obtain ⟨F₁, hF₁, hcF₁⟩ := Finset.exists_subset_card_eq (Nat.div_le_self F.card 2)
    set F₂ := F \ F₁ with hF₂
    have hcF₂ : F₂.card = F.card - F.card / 2 := by rw [Finset.card_sdiff_of_subset hF₁, hcF₁]
    obtain ⟨c, hc⟩ : W.Nonempty := Finset.card_pos.mp (by omega)
    have hcW : (W.erase c).card = W.card - 1 := Finset.card_erase_of_mem hc
    obtain ⟨W₁, hW₁, hcW₁⟩ := Finset.exists_subset_card_eq (s := W.erase c) (n := F₁.card - 1)
      (by omega)
    set W₂ := W.erase c \ W₁ with hW₂
    have hcW₂ : W₂.card = (W.erase c).card - W₁.card := Finset.card_sdiff_of_subset hW₁
    have hFF : Disjoint F₁ F₂ := Finset.disjoint_sdiff
    have hWW : Disjoint W₁ W₂ := Finset.disjoint_sdiff
    have hFu : F = F₁ ∪ F₂ := (Finset.union_sdiff_of_subset hF₁).symm
    have hWu : W = {c} ∪ (W₁ ∪ W₂) := by
      rw [Finset.union_sdiff_of_subset hW₁, ← Finset.insert_eq, Finset.insert_erase hc]
    have hF₂F : F₂ ⊆ F := Finset.sdiff_subset
    have hW₁W : W₁ ⊆ W := hW₁.trans (Finset.erase_subset _ _)
    have hW₂W : W₂ ⊆ W := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
    have hcW₁' : c ∉ W₁ := fun h ↦ Finset.notMem_erase c W (hW₁ h)
    have hcW₂' : c ∉ W₂ := fun h ↦ Finset.notMem_erase c W (Finset.sdiff_subset h)
    have hcF : c ∉ F := Finset.disjoint_right.mp hd hc
    have hs₁ : F₁ ∪ W₁ ⊆ F ∪ W := Finset.union_subset_union hF₁ hW₁W
    have hs₂ : F₂ ∪ W₂ ⊆ F ∪ W := Finset.union_subset_union hF₂F hW₂W
    have hd12 : Disjoint (F₁ ∪ W₁) (F₂ ∪ W₂) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hFF, hd.mono hF₁ hW₂W⟩, (hd.mono hF₂F hW₁W).symm, hWW⟩
    obtain ⟨c₁, hc₁, O₁, hO₁, hP₁, hQ₁⟩ := ih (F := F₁) (W := W₁) (hd.mono hF₁ hW₁W)
      (Finset.card_pos.mp (by omega)) (by omega) (by omega) fun s hs ↦ h2 s (hs₁ hs)
    obtain ⟨c₂, hc₂, O₂, hO₂, hP₂, hQ₂⟩ := ih (F := F₂) (W := W₂) (hd.mono hF₂F hW₂W)
      (Finset.card_pos.mp (by omega)) (by omega) (by omega) fun s hs ↦ h2 s (hs₂ hs)
    have hc1 : c ∉ F₁ ∪ W₁ := by
      rw [Finset.mem_union]; exact fun h ↦ h.elim (fun h ↦ hcF (hF₁ h)) hcW₁'
    have hc2 : c ∉ F₂ ∪ W₂ := by
      rw [Finset.mem_union]; exact fun h ↦ h.elim (fun h ↦ hcF (hF₂F h)) hcW₂'
    have hcc : c ∉ ({c₁} ∪ {c₂} : Finset S) := by
      simp only [Finset.mem_union, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hc1 (h ▸ hc₁), fun h ↦ hc2 (h ▸ hc₂)⟩
    obtain ⟨G, hGu, hGs, hGp, hGP⟩ := exists_flagGate (X := X) (D := {c₁} ∪ {c₂})
      (isIdempotentElem_ctrlProj _ z) (ctrlProj_conjTranspose _ z)
      (ctrlProj_mem_supportedOperators _ z) z hcc (h2 c (Finset.mem_union_right _ hc))
    have hT : insert c ({c₁} ∪ {c₂}) ⊆ F ∪ W := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      exacts [Finset.mem_union_right _ hc, hs₁ hc₁, hs₂ hc₂]
    have hGc := isUnitaryCircuitWithin_of_qubits (Finset.insert_nonempty _ _) hT
      (fun s hs ↦ h2 s (hT hs))
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le _ _))) hGu hGs
    have hOO := ((hO₁.par sitesAndPairs_cell_nonempty hd12 hO₂).mono (Finset.union_subset hs₁ hs₂)
      (max_self _).le le_rfl)
    refine ⟨c, Finset.mem_union_right _ hc, G * (O₁ * O₂), (hGc.mul hOO).mono subset_rfl
      (by rw [Nat.succ_mul]; omega) ?_, ?_, ?_⟩
    · have : W.card = 1 + (W₁.card + W₂.card) := by omega
      rw [this]; exact (by ring : _ = _).le
    all_goals
      rw [hFu, hWu, ctrlProj_union, ctrlProj_union, ctrlProj_union]
      rw [ctrlProj_union] at hGp hGP
      have s₁ := hO₁.mem_supportedOperators
      have s₂ := hO₂.mem_supportedOperators
      have cs : ∀ A : Finset S, ctrlProj (X := X) A z ∈ supportedOperators X A :=
        fun A ↦ ctrlProj_mem_supportedOperators A z
      have cc : ∀ {A B : Finset S} {M M' : Matrix (Config X) (Config X) ℂ},
          M ∈ supportedOperators X A → M' ∈ supportedOperators X B → Disjoint A B → Commute M M' :=
        fun h h' h'' ↦ commute_of_mem_supportedOperators_of_disjoint h h' h''
      have k1 := cc (cs {c}) s₁ (Finset.disjoint_singleton_left.mpr hc1)
      have k2 := cc (cs {c}) s₂ (Finset.disjoint_singleton_left.mpr hc2)
      have k3 := cc (cs {c₂}) s₁
        (Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hd12 hc₂))
      have k4 := cc (cs W₁) s₂ (hd12.mono_left Finset.subset_union_right)
      have pp := fun A B : Finset S ↦ commute_ctrlProj (X := X) A B z z
      set P := ctrlProj (X := X) {c} z
      set P₁ := ctrlProj (X := X) {c₁} z
      set P₂ := ctrlProj (X := X) {c₂} z
      set A₁ := ctrlProj (X := X) F₁ z
      set A₂ := ctrlProj (X := X) F₂ z
      set B₁ := ctrlProj (X := X) W₁ z
      set B₂ := ctrlProj (X := X) W₂ z
    · calc P * (G * (O₁ * O₂)) * (P * (B₁ * B₂))
          = P * G * (O₁ * O₂ * P) * (B₁ * B₂) := by noncomm_ring
        _ = P * G * P * (O₁ * O₂) * (B₁ * B₂) := by
            rw [← (k1.mul_right k2).eq]; noncomm_ring
        _ = P₁ * (P₂ * P) * (O₁ * O₂) * (B₁ * B₂) := by rw [hGP]; noncomm_ring
        _ = P * (P₁ * (P₂ * O₁) * (O₂ * B₁) * B₂) := by
            have e1 : P₂ * P = P * P₂ := (pp {c₂} {c}).eq
            have e2 : P₁ * P = P * P₁ := (pp {c₁} {c}).eq
            rw [e1, ← mul_assoc P₁, e2]; noncomm_ring
        _ = P * ((P₁ * O₁ * B₁) * (P₂ * O₂ * B₂)) := by
            have e1 : P₂ * B₁ = B₁ * P₂ := (pp {c₂} W₁).eq
            calc _ = P * (P₁ * O₁ * (P₂ * B₁) * O₂ * B₂) := by rw [k3.eq, ← k4.eq]; noncomm_ring
              _ = _ := by rw [e1]; noncomm_ring
        _ = P * ((A₁ * (B₁ * A₂)) * B₂) := by rw [hP₁, hP₂]; noncomm_ring
        _ = (P * A₁) * A₂ * (B₁ * B₂) := by
            have e1 : B₁ * A₂ = A₂ * B₁ := (pp W₁ F₂).eq
            rw [e1]; noncomm_ring
        _ = A₁ * (P * A₂) * (B₁ * B₂) := by
            have e1 : P * A₁ = A₁ * P := (pp {c} F₁).eq
            rw [e1]; noncomm_ring
        _ = _ := by
            have e1 : P * A₂ = A₂ * P := (pp {c} F₂).eq
            rw [e1]; noncomm_ring
    · have hab : ∀ {A : Finset S} {a : S}, a ∈ A →
          ctrlProj (X := X) {a} z * ctrlProj A z = ctrlProj A z := fun {A a} h ↦ by
        rw [← ctrlProj_union, Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr h)]
      have h₁ : P₁ * (A₁ * B₁) = A₁ * B₁ := by
        have := hab hc₁; rwa [ctrlProj_union] at this
      have h₂ : P₂ * (A₂ * B₂) = A₂ * B₂ := by
        have := hab hc₂; rwa [ctrlProj_union] at this
      have k5 : Commute (A₁ * B₁) O₂ := (cc (cs F₁) s₂
        (hd12.mono_left Finset.subset_union_left)).mul_left k4
      have k6 : Commute (A₁ * B₁) P₂ := (pp F₁ {c₂}).mul_left (pp W₁ {c₂})
      have k7 : Commute P ((A₁ * B₁) * (A₂ * B₂)) :=
        ((pp _ _).mul_right (pp _ _)).mul_right ((pp _ _).mul_right (pp _ _))
      have e : A₁ * A₂ * (P * (B₁ * B₂)) = (A₁ * B₁) * (A₂ * B₂) * P := by
        have e1 : A₂ * B₁ = B₁ * A₂ := (pp F₂ W₁).eq
        have e2 : P * (B₁ * B₂) = (B₁ * B₂) * P := ((pp {c} W₁).mul_right (pp {c} W₂)).eq
        calc _ = A₁ * (A₂ * B₁) * B₂ * P := by rw [e2]; noncomm_ring
          _ = _ := by rw [e1]; noncomm_ring
      rw [e]
      have e3 : O₁ * O₂ * ((A₁ * B₁) * (A₂ * B₂)) = (A₁ * B₁) * (A₂ * B₂) := by
        calc _ = O₁ * (O₂ * (A₁ * B₁)) * (A₂ * B₂) := by noncomm_ring
          _ = (O₁ * (A₁ * B₁)) * (O₂ * (A₂ * B₂)) := by rw [← k5.eq]; noncomm_ring
          _ = _ := by rw [hQ₁, hQ₂]
      have e4 : P₁ * P₂ * ((A₁ * B₁) * (A₂ * B₂)) = (A₁ * B₁) * (A₂ * B₂) := by
        calc _ = P₁ * (P₂ * (A₁ * B₁)) * (A₂ * B₂) := by noncomm_ring
          _ = (P₁ * (A₁ * B₁)) * (P₂ * (A₂ * B₂)) := by rw [← k6.eq]; noncomm_ring
          _ = _ := by rw [h₁, h₂]
      calc _ = G * (O₁ * O₂ * ((A₁ * B₁) * (A₂ * B₂))) * P := by noncomm_ring
        _ = G * (P₁ * P₂) * ((A₁ * B₁) * (A₂ * B₂)) * P := by
          rw [e3]; conv_lhs => rw [← e4]
          noncomm_ring
        _ = _ := by rw [hGp, e4]

theorem ctrlProj_mul_of_subset {A B : Finset S} (h : A ⊆ B)
    (z : Config X) : ctrlProj (X := X) A z * ctrlProj B z = ctrlProj B z := by
  rw [← ctrlProj_union, Finset.union_eq_right.mpr h]

/-- The coherent measurements of the letters of a word, one after the other. -/
theorem flaggedWord {J : Type*} (z : Config X) {C : Finset S} {D : J → Finset S}
    {p G : J → Matrix (Config X) (Config X) ℂ} {c : J → S}
    (hp : ∀ j, p j ∈ supportedOperators X (D j)) (hDC : ∀ j, Disjoint (D j) C)
    (hc : ∀ j, c j ∈ C) (hG : ∀ j, G j ∈ supportedOperators X (insert (c j) (D j)))
    (hGP : ∀ j, ctrlProj {c j} z * G j * ctrlProj {c j} z = p j * ctrlProj {c j} z) :
    ∀ l : List J, (l.map c).Nodup →
      ctrlProj C z * (l.map G).prod * ctrlProj C z = (l.map p).prod * ctrlProj C z
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, mul_one, one_mul]
    exact isIdempotentElem_ctrlProj _ _
  | j :: l, hl => by
    rw [List.map_cons, List.nodup_cons] at hl
    have ih := flaggedWord z hp hDC hc hG hGP l hl.2
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    set V := (l.map G).prod
    set W := (l.map p).prod
    set P := ctrlProj (X := X) {c j} z
    set P' := ctrlProj (X := X) (C.erase (c j)) z
    have hcD : ∀ i, c j ∉ D i := fun i h ↦ Finset.disjoint_left.mp (hDC i) h (hc j)
    have hPV : Commute P V := by
      refine Commute.list_prod_right _ _ fun M hM ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hM
      refine commute_of_mem_supportedOperators_of_disjoint (ctrlProj_mem_supportedOperators _ z)
        (hG i) (Finset.disjoint_singleton_left.mpr ?_)
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h ↦ hl.1 (h ▸ List.mem_map_of_mem hi), hcD i⟩
    have hd : Disjoint (C.erase (c j)) (D j) := ((hDC j).symm).mono_left (Finset.erase_subset _ _)
    have hP'G : Commute P' (G j) := commute_of_mem_supportedOperators_of_disjoint
      (ctrlProj_mem_supportedOperators _ z) (hG j) (by
        rw [Finset.disjoint_insert_right]; exact ⟨Finset.notMem_erase _ _, hd⟩)
    have hP'p : Commute P' (p j) := commute_of_mem_supportedOperators_of_disjoint
      (ctrlProj_mem_supportedOperators _ z) (hp j) hd
    have hC : ctrlProj (X := X) C z = P' * P := by
      rw [← ctrlProj_union, Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase (hc j)]
    have hPC : P * ctrlProj (X := X) C z = ctrlProj C z :=
      ctrlProj_mul_of_subset (Finset.singleton_subset_iff.mpr (hc j)) z
    calc ctrlProj C z * (G j * V) * ctrlProj C z
        = P' * P * G j * (V * (P * ctrlProj C z)) := by rw [hPC, hC]; noncomm_ring
      _ = P' * (P * G j * P) * V * ctrlProj C z := by
          rw [← mul_assoc V, ← hPV.eq]; noncomm_ring
      _ = (P' * p j) * (P * V) * ctrlProj C z := by rw [hGP]; noncomm_ring
      _ = p j * (ctrlProj C z * V * ctrlProj C z) := by rw [hP'p.eq, hC]; noncomm_ring
      _ = _ := by rw [ih]; noncomm_ring

/-- **A word of projections as a circuit with flags.** Let `p_j` be projections on at most
`σ` sites of dimension at most `d`, and let the word `p_{j_1} ⋯ p_{j_m}` be ordered in `L` layers
with disjoint supports. Let `C` be a register of `M` qubits, with one qubit for each letter. There
is a circuit `V` of depth `O(L)` with `O(M)` gates whose part with all flags of `C` in the state `z`
before and after is the word. It is supported on the
flags and the supports of the projections, and it fixes every vector fixed by the projections. -/
theorem exists_flaggedWord_circuit {J : Type*} (z : Config X) {R C : Finset S}
    {M L σ d : ℕ} (hd : 1 ≤ d) (hCR : C ⊆ R) (hC : C.card = M)
    (h2 : ∀ s ∈ C, Fintype.card (X s) = 2)
    {D : J → Finset S} {p : J → Matrix (Config X) (Config X) ℂ} {c : J → S} (col : J → ℕ)
    (hp : ∀ j, IsIdempotentElem (p j)) (hp' : ∀ j, (p j).IsHermitian)
    (hpD : ∀ j, p j ∈ supportedOperators X (D j)) (hDσ : ∀ j, (D j).card ≤ σ)
    (hDd : ∀ j, ∀ s ∈ D j, Fintype.card (X s) ≤ d) (hDR : ∀ j, D j ⊆ R)
    (hDC : ∀ j, Disjoint (D j) C) (hc : ∀ j, c j ∈ C)
    (l : List J) (hl : (l.map c).Nodup) (hcol : l.Pairwise fun i j ↦ col j ≤ col i)
    (hcolL : ∀ j ∈ l, col j < L)
    (hdisj : l.Pairwise fun i j ↦ col i = col j → Disjoint (D i) (D j)) :
    ∃ V, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R
        (L * (24576 * (2 * d) ^ (2 * σ))) (M * (24576 * (2 * d) ^ (2 * σ))) V ∧
      ctrlProj C z * V * ctrlProj C z = (l.map p).prod * ctrlProj C z ∧
      (∀ Y : Finset S, C ⊆ Y → (∀ j, D j ⊆ Y) → V ∈ supportedOperators X Y) ∧
      ∀ v : EuclideanSpace ℂ (Config X), (∀ j, toEuclideanCLM (𝕜 := ℂ) (p j) v = v) →
        toEuclideanCLM (𝕜 := ℂ) V v = v := by
  set K₀ := 24576 * (2 * d) ^ (2 * σ) with hK₀
  have hcD : ∀ i j, c i ∉ D j := fun i j h ↦ Finset.disjoint_left.mp (hDC j) h (hc i)
  choose G hGu hGs hGp hGP using fun j ↦ exists_flagGate (hp j) (hp' j) (hpD j) z (hcD j j)
    (h2 _ (hc j))
  have hGc : ∀ j, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) (insert (c j) (D j))
      K₀ K₀ (G j) := fun j ↦ by
    have h := unitaryGateCount_union_le (X := X) (D := D j) (T := {c j}) (n := 1) hd (hDσ j)
      (by simp) (hDd j) fun s hs ↦ by
        rw [Finset.mem_singleton.mp hs]; exact h2 _ (hc j)
    rw [Finset.union_comm, ← Finset.insert_eq] at h
    refine (IsUnitaryCircuitWithin.sitesAndPairs_of_mem_supportedOperators 1 1
      (Finset.insert_nonempty _ _) subset_rfl (hGu j) (hGs j) (K := K₀) (h.trans ?_)).mono
        subset_rfl (by simp) (by simp)
    rw [hK₀, mul_comm 6, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (by norm_num)
  set V := (l.map G).prod
  have hlM : l.length ≤ M := by
    rw [← hC, ← List.length_map (f := c), ← List.toFinset_card_of_nodup hl]
    exact Finset.card_le_card fun s hs ↦ by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
      exact hc j
  have hinj : l.Pairwise fun i j ↦ c i ≠ c j := List.pairwise_map.mp hl
  have hV : IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R (L * K₀) (M * K₀) V :=
    (IsUnitaryCircuitWithin.list_prod_of_coloring sitesAndPairs_cell_nonempty
      (fun j ↦ insert (c j) (D j)) G (fun _ ↦ K₀) col
      (fun j ↦ Finset.insert_subset (hCR (hc j)) (hDR j)) L l hcol hcolL
      (hdisj.imp₂ (fun i j h h' hij ↦ by
        rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.mem_insert, not_or]
        exact ⟨⟨h', hcD i j⟩, hcD j i, h hij⟩) hinj) fun j _ ↦ hGc j).mono subset_rfl le_rfl
        (by
        rw [List.map_const', List.sum_replicate, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hlM)
  refine ⟨V, hV, flaggedWord z hpD hDC hc hGs hGP l hl, fun Y hCY hDY ↦ ?_, fun v hpv ↦ ?_⟩
  · refine list_prod_mem fun M hM ↦ ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hM
    exact supportedOperators_mono (Finset.insert_subset (hCY (hc j)) (hDY j)) (hGs j)
  · have h : ∀ l' : List J, toEuclideanCLM (𝕜 := ℂ) (l'.map G).prod v = v := fun l' ↦ by
      induction l' with
      | nil => simp
      | cons j l' ih =>
        rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih]
        conv_lhs => rw [← hpv j]
        rw [← mul_apply_eq_comp, ← map_mul, hGp, hpv]
    exact h l

/-- The unitary `1 - b P` for a projection `P` and a phase `1 - b`. -/
theorem one_sub_smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hPP : IsIdempotentElem P) (hPh : P.IsHermitian) {b : ℂ} (hb : ‖1 - b‖ = 1) :
    1 - b • P ∈ unitaryGroup n ℂ := by
  have hbb : b + star b = b * star b := by
    have h1 : (1 - b) * star (1 - b) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]; simp
    rw [star_sub, star_one] at h1
    linear_combination -h1
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, hPh.eq, sub_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, hPP.eq,
    ← hbb, add_smul]
  abel

/-- **A phase reflection from a circuit with flags.** Let `V` be a circuit, `F` a register of
`M ≤ 2^k` flags and `W` a register of `M - 1` further qubits. For every phase `1 - b` there is a
circuit, twice as deep as `V` up to `O(k)` layers, such that, if `V` fixes `v`, returns the
register `W` to the state `z`, and the part of `V x` with zero flags is `γ v` up to an error `η`,
then the circuit takes `x` to `x - b γ v` up to `|b| η`. -/
theorem exists_phaseReflection_of_flags (z : Config X) {R F W : Finset S} {k M T₁ K₁ K₀ : ℕ}
    (hFR : F ⊆ R) (hWR : W ⊆ R) (hFW : Disjoint F W) (hM : 1 ≤ M) (hF : F.card = M)
    (hW : W.card + 1 = M) (hk : M ≤ 2 ^ k) (h2 : ∀ s ∈ F ∪ W, Fintype.card (X s) = 2)
    (hK : 24576 ≤ K₀) {V : Matrix (Config X) (Config X) ℂ}
    (hV : IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R T₁ K₁ V)
    {b : ℂ} (hb : ‖1 - b‖ = 1) :
    ∃ U, IsUnitaryCircuitWithin (Geometry.sitesAndPairs S 1 1) R
        (2 * T₁ + (2 * k + 1) * K₀) (2 * K₁ + 3 * M * K₀) U ∧
      ∀ (x v : EuclideanSpace ℂ (Config X)) (γ : ℂ) (η : ℝ),
        toEuclideanCLM (𝕜 := ℂ) (ctrlProj F z) v = v →
        toEuclideanCLM (𝕜 := ℂ) (ctrlProj W z) v = v →
        toEuclideanCLM (𝕜 := ℂ) V v = v →
        toEuclideanCLM (𝕜 := ℂ) (ctrlProj W z * V) x = toEuclideanCLM (𝕜 := ℂ) V x →
        ‖toEuclideanCLM (𝕜 := ℂ) (ctrlProj F z * V) x - γ • v‖ ≤ η →
        ‖toEuclideanCLM (𝕜 := ℂ) U x - (x - (b * γ) • v)‖ ≤ ‖b‖ * η := by
  obtain ⟨a, ha, O, hO, hOP, hOQ⟩ := exists_zeroTest_circuit z k hFW
    (Finset.card_pos.mp (by omega)) (by omega) (by omega) h2
  have hO' := hO.mono (Finset.union_subset hFR hWR) (Nat.mul_le_mul_left k hK)
    (Nat.mul_le_mul (show W.card ≤ M by omega) hK)
  set P := ctrlProj (X := X) {a} z
  have hΦ := isUnitaryCircuitWithin_of_qubits (X := X) (R := R) (T := {a})
    (Finset.singleton_nonempty _)
    (Finset.singleton_subset_iff.mpr ((Finset.union_subset hFR hWR) ha))
    (fun s hs ↦ by rw [Finset.mem_singleton.mp hs]; exact h2 _ ha) (by simp)
    (one_sub_smul_mem_unitaryGroup (isIdempotentElem_ctrlProj {a} z)
      (ctrlProj_conjTranspose {a} z) hb)
    (sub_mem (one_mem _) ((supportedOperators X {a}).toSubmodule.smul_mem b
      (ctrlProj_mem_supportedOperators _ z)))
  have hVu := mem_unitaryGroup_iff'.mp hV.mem_unitaryGroup
  have hOu := mem_unitaryGroup_iff'.mp hO.mem_unitaryGroup
  rw [star_eq_conjTranspose] at hVu hOu
  refine ⟨Vᴴ * (Oᴴ * ((1 - b • P) * (O * V))), ?_, ?_⟩
  · refine (hV.conjTranspose.mul (hO'.conjTranspose.mul (hΦ.mul (hO'.mul hV)))).mono subset_rfl
      ?_ ?_
    · have e : 2 * T₁ + (2 * k + 1) * K₀ = 2 * T₁ + 2 * (k * K₀) + K₀ := by ring
      omega
    · have e : 2 * K₁ + 3 * M * K₀ = 2 * K₁ + 2 * (M * K₀) + M * K₀ := by ring
      have h := hK.trans (Nat.le_mul_of_pos_left _ hM)
      omega
  intro x v γ η hvC hvW hVv hVW hη
  set T := toEuclideanCLM (𝕜 := ℂ) (n := Config X)
  have hT : ∀ (A B : Matrix (Config X) (Config X) ℂ) y, T (A * B) y = T A (T B y) := fun A B y ↦ by
    rw [map_mul, mul_apply_eq_comp]
  set w := T (ctrlProj F z * V) x with hw
  -- the part of the state with zero flags
  have e1 : T (P * (O * V)) x = w := by
    calc T (P * (O * V)) x = T (P * O * ctrlProj W z) (T V x) := by
          rw [hT _ (ctrlProj W z), ← hT (ctrlProj W z), hVW, ← hT, mul_assoc]
      _ = T (ctrlProj F z) (T (ctrlProj W z * V) x) := by rw [hOP, hT, ← hT (ctrlProj W z)]
      _ = w := by rw [hVW, ← hT]
  have hOv : T O v = v := by
    have h : T (ctrlProj F z * ctrlProj W z) v = v := by rw [hT, hvW, hvC]
    conv_lhs => rw [← h]
    rw [← hT, hOQ, h]
  have hback : T (Vᴴ * Oᴴ) v = v := by
    have h1 : T Oᴴ v = v := by conv_lhs => rw [← hOv]
                               rw [← hT, hOu, map_one, one_apply_eq_self]
    have h2 : T Vᴴ v = v := by conv_lhs => rw [← hVv]
                               rw [← hT, hVu, map_one, one_apply_eq_self]
    rw [hT, h1, h2]
  have hid : T (Vᴴ * Oᴴ) (T (O * V) x) = x := by
    rw [← hT, show Vᴴ * Oᴴ * (O * V) = Vᴴ * (Oᴴ * O) * V by noncomm_ring, hOu, mul_one, hVu,
      map_one, one_apply_eq_self]
  have e2 : T (Vᴴ * (Oᴴ * ((1 - b • P) * (O * V)))) x - (x - (b * γ) • v) =
      -(b • T (Vᴴ * Oᴴ) (w - γ • v)) := by
    have h : T ((1 - b • P) * (O * V)) x = T (O * V) x - b • w := by
      rw [sub_mul, one_mul, smul_mul_assoc, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
        e1]
    rw [← mul_assoc, hT, h, map_sub, hid, map_smul, map_sub, map_smul, hback, mul_smul]
    module
  have hn : ‖T (Vᴴ * Oᴴ) (w - γ • v)‖ ≤ ‖w - γ • v‖ := by
    have h := (hV.conjTranspose.mul hO'.conjTranspose).mem_unitaryGroup
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [l2_opNorm_toEuclideanCLM]
    have : Nonempty (Config X) := ⟨z⟩
    exact (CStarRing.norm_of_mem_unitary h).le
  rw [e2, norm_neg, norm_smul]
  exact mul_le_mul_of_nonneg_left (hn.trans hη) (norm_nonneg _)

end QuantumCircuit
