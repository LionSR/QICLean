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
    (R : κ → Finset S) (U : κ → Matrix (Config X) (Config X) ℂ) :
    (l : List κ) → l.Pairwise (Function.onFun Disjoint R) →
      (∀ i ∈ l, IsUnitaryCircuitWithin Γ (R i) T K (U i)) →
        IsUnitaryCircuitWithin Γ (l.toFinset.biUnion R) T (l.length * K) (l.map U).prod
  | [], _, _ => by simpa using one Γ X (∅ : Finset S) T 0
  | i :: l, hl, h => by
    rw [List.pairwise_cons] at hl
    have h2 := list_prod_par hne R U l hl.2 fun j hj ↦ h j (List.mem_cons_of_mem _ hj)
    rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.biUnion_insert]
    refine ((h i List.mem_cons_self).par hne ?_ h2).mono subset_rfl (max_self T).le ?_
    · rw [Finset.disjoint_biUnion_right]
      exact fun j hj ↦ hl.1 j (List.mem_toFinset.mp hj)
    · rw [List.length_cons]; exact (by ring : _ = _).le

end IsUnitaryCircuitWithin

end QuantumCircuit
