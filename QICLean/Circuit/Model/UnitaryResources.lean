/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Model.UnitaryRegion

/-!
# Unitary circuits with bounds on region, depth and gate count

`IsUnitaryCircuitWithin Γ R T K U` says that `U` is the operator of one unitary circuit inside the
region `R`, of depth at most `T` and gate count at most `K`. In series both bounds add; in parallel
on disjoint regions the gate counts add and the depth is the largest one.

## Main results

* `QuantumCircuit.IsUnitaryCircuitWithin.mul`, `QuantumCircuit.IsUnitaryCircuitWithin.list_prod` —
  circuits in series.
* `QuantumCircuit.IsUnitaryCircuitWithin.list_prod_par` — circuits in parallel.
* `QuantumCircuit.IsUnitaryCircuitWithin.list_prod_of_coloring` — circuits in the order of a
  colouring, equal colours in parallel.
* `QuantumCircuit.IsUnitaryCircuitWithin.of_gateCount` — the gate count bounds the depth.
-/

@[expose] public section

open Matrix ManyBody

namespace QuantumCircuit

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S} {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

variable (Γ) in
/-- `U` is the operator of a unitary circuit inside `R` with depth at most `T` and gate count at
most `K`. -/
def IsUnitaryCircuitWithin (R : Finset S) (T K : ℕ) (U : Matrix (Config X) (Config X) ℂ) : Prop :=
  ∃ c : UnitaryCircuit Γ X, c.IsIn R ∧ c.depth ≤ T ∧ c.gateCount ≤ K ∧ c.op = U

namespace IsUnitaryCircuitWithin

variable {R R' : Finset S} {T T' K K' : ℕ} {U V : Matrix (Config X) (Config X) ℂ}

theorem of_gateCount {c : UnitaryCircuit Γ X} (h : c.IsIn R) (hK : c.gateCount ≤ K)
    (hU : c.op = U) : IsUnitaryCircuitWithin Γ R K K U :=
  ⟨c, h, c.depth_le_gateCount.trans hK, hK, hU⟩

theorem mem_unitaryGroup (h : IsUnitaryCircuitWithin Γ R T K U) :
    U ∈ unitaryGroup (Config X) ℂ := by
  obtain ⟨c, -, -, -, rfl⟩ := h
  exact c.op_mem_unitaryGroup

/-- The operator of a circuit inside `R` is supported on `R`. -/
theorem mem_supportedOperators (h : IsUnitaryCircuitWithin Γ R T K U) :
    U ∈ supportedOperators X R := by
  obtain ⟨c, hc, -, -, rfl⟩ := h
  exact c.op_mem_supportedOperators hc

theorem mono (h : IsUnitaryCircuitWithin Γ R T K U) (hR : R ⊆ R') (hT : T ≤ T') (hK : K ≤ K') :
    IsUnitaryCircuitWithin Γ R' T' K' U :=
  let ⟨c, h1, h2, h3, h4⟩ := h
  ⟨c, h1.mono hR, h2.trans hT, h3.trans hK, h4⟩

variable (Γ) in
/-- A global phase costs nothing. -/
theorem smul_one (R : Finset S) (T K : ℕ) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    IsUnitaryCircuitWithin Γ R T K (μ • (1 : Matrix (Config X) (Config X) ℂ)) := by
  let c : UnitaryCircuit Γ X := ⟨[], by simp, μ, hμ⟩
  exact ⟨c, fun L hL ↦ absurd hL List.not_mem_nil, by simp [UnitaryCircuit.depth_eq_sum, c],
    by simp [UnitaryCircuit.gateCount_eq_sum, c], UnitaryCircuit.op_eq_smul_one rfl⟩

variable (Γ X) in
theorem one (R : Finset S) (T K : ℕ) :
    IsUnitaryCircuitWithin Γ R T K (1 : Matrix (Config X) (Config X) ℂ) := by
  simpa using smul_one Γ (X := X) R T K (μ := 1) (by simp)

/-- Applying `V` and then `U`. -/
theorem mul (hU : IsUnitaryCircuitWithin Γ R T K U) (hV : IsUnitaryCircuitWithin Γ R T' K' V) :
    IsUnitaryCircuitWithin Γ R (T + T') (K + K') (U * V) := by
  obtain ⟨c, h1, h2, h3, rfl⟩ := hU
  obtain ⟨c', h1', h2', h3', rfl⟩ := hV
  exact ⟨c'.comp c, h1'.comp h1, by rw [UnitaryCircuit.depth_comp]; omega,
    by rw [UnitaryCircuit.gateCount_comp]; omega, UnitaryCircuit.op_comp _ _⟩

theorem neg (hU : IsUnitaryCircuitWithin Γ R T K U) : IsUnitaryCircuitWithin Γ R T K (-U) := by
  have h := (smul_one Γ (X := X) R 0 0 (μ := -1) (by simp)).mul hU
  rwa [smul_mul_assoc, Matrix.one_mul, neg_one_smul, zero_add, zero_add] at h

theorem conjTranspose (h : IsUnitaryCircuitWithin Γ R T K U) :
    IsUnitaryCircuitWithin Γ R T K Uᴴ := by
  obtain ⟨c, h1, h2, h3, rfl⟩ := h
  exact ⟨c.adjoint, h1.adjoint, c.depth_adjoint.trans_le h2, c.gateCount_adjoint.trans_le h3,
    c.op_adjoint⟩

/-- Circuits in series. -/
theorem list_prod : (l : List (Matrix (Config X) (Config X) ℂ)) →
    (∀ U ∈ l, IsUnitaryCircuitWithin Γ R T K U) →
      IsUnitaryCircuitWithin Γ R (l.length * T) (l.length * K) l.prod
  | [], _ => one Γ X R _ _
  | U :: l, h => by
    rw [List.prod_cons]
    refine ((h U List.mem_cons_self).mul
      (list_prod l fun V hV ↦ h V (List.mem_cons_of_mem _ hV))).mono subset_rfl ?_ ?_ <;>
    · rw [List.length_cons]; exact (by ring : _ = _).le

/-- Circuits in parallel. -/
theorem par (hne : ∀ b, (Γ.cell b).Nonempty) (hR : Disjoint R R')
    (hU : IsUnitaryCircuitWithin Γ R T K U) (hV : IsUnitaryCircuitWithin Γ R' T' K' V) :
    IsUnitaryCircuitWithin Γ (R ∪ R') (max T T') (K + K') (U * V) := by
  obtain ⟨c, h1, h2, h3, rfl⟩ := hU
  obtain ⟨c', h1', h2', h3', rfl⟩ := hV
  exact ⟨c.par c' h1 h1' hR, UnitaryCircuit.isIn_par hR h1 h1',
    (UnitaryCircuit.depth_par_le hR h1 h1').trans (max_le_max h2 h2'),
    (UnitaryCircuit.gateCount_par hR h1 h1' hne).trans_le (Nat.add_le_add h3 h3'),
    UnitaryCircuit.op_par hR h1 h1' hne⟩

/-- Circuits on pairwise disjoint regions in parallel. -/
theorem list_prod_par (hne : ∀ b, (Γ.cell b).Nonempty) {κ : Type*} [DecidableEq κ]
    (R : κ → Finset S) (U : κ → Matrix (Config X) (Config X) ℂ) (K : κ → ℕ) :
    (l : List κ) → l.Pairwise (Function.onFun Disjoint R) →
      (∀ i ∈ l, IsUnitaryCircuitWithin Γ (R i) T (K i) (U i)) →
        IsUnitaryCircuitWithin Γ (l.toFinset.biUnion R) T (l.map K).sum (l.map U).prod
  | [], _, _ => by simpa using one Γ X (∅ : Finset S) T 0
  | i :: l, hl, h => by
    rw [List.pairwise_cons] at hl
    have h2 := list_prod_par hne R U K l hl.2 fun j hj ↦ h j (List.mem_cons_of_mem _ hj)
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, List.toFinset_cons,
      Finset.biUnion_insert]
    refine ((h i List.mem_cons_self).par hne ?_ h2).mono subset_rfl (max_self T).le le_rfl
    rw [Finset.disjoint_biUnion_right]
    exact fun j hj ↦ hl.1 j (List.mem_toFinset.mp hj)

private theorem eq_filter_append_filter {κ : Type*} (col : κ → ℕ) (χ : ℕ) :
    (l : List κ) → l.Pairwise (fun i j ↦ col j ≤ col i) → (∀ i ∈ l, col i ≤ χ) →
      l = l.filter (fun i ↦ col i = χ) ++ l.filter (fun i ↦ col i ≠ χ)
  | [], _, _ => rfl
  | i :: l, hl, h => by
    rw [List.pairwise_cons] at hl
    by_cases hi : col i = χ
    · have h1 := eq_filter_append_filter col χ l hl.2 fun j hj ↦ h j (List.mem_cons_of_mem _ hj)
      simpa [hi] using h1
    · have h1 : ∀ j ∈ i :: l, col j ≠ χ := by
        intro j hj
        have h2 := h i List.mem_cons_self
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hi
        · have := hl.1 j hj; omega
      rw [List.filter_eq_nil_iff.mpr fun j hj ↦ by simpa using h1 j hj,
        List.filter_eq_self.mpr fun j hj ↦ by simpa using h1 j hj, List.nil_append]

/-- **Colour classes in parallel.** Circuits on regions `R i`, applied in the order of a colouring
with `χ` colours, where circuits of equal colour have disjoint regions, have depth `χ T`,
and their numbers of gates are added. -/
theorem list_prod_of_coloring (hne : ∀ b, (Γ.cell b).Nonempty) {κ : Type*}
    (R : κ → Finset S) (U : κ → Matrix (Config X) (Config X) ℂ) (K col : κ → ℕ) {R' : Finset S}
    (hR : ∀ i, R i ⊆ R') : (χ : ℕ) → (l : List κ) → l.Pairwise (fun i j ↦ col j ≤ col i) →
      (∀ i ∈ l, col i < χ) → l.Pairwise (fun i j ↦ col i = col j → Disjoint (R i) (R j)) →
      (∀ i ∈ l, IsUnitaryCircuitWithin Γ (R i) T (K i) (U i)) →
        IsUnitaryCircuitWithin Γ R' (χ * T) (l.map K).sum (l.map U).prod
  | 0, l, _, h, _, _ => by
    obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi ↦ by simpa using h i hi
    simpa using one Γ X R' 0 0
  | χ + 1, l, hl, h, hd, hU => by
    classical
    have e := eq_filter_append_filter col χ l hl fun i hi ↦ Nat.lt_succ_iff.mp (h i hi)
    set l₁ := l.filter (fun i ↦ col i = χ)
    set l₂ := l.filter (fun i ↦ col i ≠ χ)
    have s₁ : l₁.Sublist l := List.filter_sublist
    have s₂ : l₂.Sublist l := List.filter_sublist
    have h₁ := list_prod_par hne R U K l₁ ((hd.sublist s₁).imp_of_mem fun hi hj hij ↦ hij (by
      rw [show col _ = χ by simpa using (List.mem_filter.mp hi).2,
        show col _ = χ by simpa using (List.mem_filter.mp hj).2])) fun i hi ↦ hU i (s₁.subset hi)
    have h₂ := list_prod_of_coloring hne R U K col hR χ l₂ (hl.sublist s₂) (fun i hi ↦ by
      have h1 := h i (s₂.subset hi)
      have h2 : col i ≠ χ := by simpa using (List.mem_filter.mp hi).2
      omega) (hd.sublist s₂) fun i hi ↦ hU i (s₂.subset hi)
    rw [e, List.map_append, List.map_append, List.prod_append, List.sum_append]
    refine ((h₁.mono (Finset.biUnion_subset.mpr fun i _ ↦ hR i) le_rfl le_rfl).mul h₂).mono
      subset_rfl (le_of_eq (by ring)) le_rfl

end IsUnitaryCircuitWithin

end QuantumCircuit
