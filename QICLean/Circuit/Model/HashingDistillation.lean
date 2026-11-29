/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Circuit.Model.BellHashing

/-!
# Positive-rate finite-round LOCC hashing distillation (BDSW 1996)

This module proves that every two-qubit density matrix with Bell overlap at least `99 / 100`
achieves the strictly positive asymptotic distillation rate `1 / 2` under finite-round bipartite
LOCC (`IsBipartiteFiniteRoundLOCC`).

The proof combines:

1. the adaptive one-way Bell hashing circuit `hashingCircuit` and combinatorial collision bound
   `card_hash_collision_le` from `QICLean.Circuit.Model.BellHashing`,
2. an elementary Chebyshev tail bound and `(1 + 3/16)^n` Hamming-ball cardinality bound on
   typical Bell-error strings (requiring no measure-theoretic probability imports),
3. the 12-element finite isotropic twirl `exists_finiteRoundLOCC_isotropicTwirl12` tensored
   across `n` independent pairs via `bipartiteTensorCopies`.

## Main definitions

* `QuantumCircuit.bipartiteTensorCopies` — independent `n`-fold tensor power of a finite-round
  bipartite LOCC circuit on party-major copy registers.

## Main results

* `QuantumCircuit.forall_isTP_bipartiteTensorCopies` and
  `QuantumCircuit.toSeparableOperation_map_bipartiteTensorCopies` — trace preservation and exact
  copy-product map identity for `bipartiteTensorCopies`.
* `QuantumCircuit.isAchievableDistillationRate_half_isotropicState2` — rate `1 / 2` is
  operationally achievable under `IsBipartiteFiniteRoundLOCC` for `isotropicState2 f` whenever
  `99 / 100 ≤ f ≤ 1`.
* `QuantumCircuit.isAchievableDistillationRate_half_of_maxEntangledOverlap_ge` — rate `1 / 2` is
  operationally achievable under `IsBipartiteFiniteRoundLOCC` for every two-qubit density matrix
  with Bell overlap at least `99 / 100`.
-/

open Filter Matrix ManyBody QuantumInfo Topology
open scoped BigOperators ComplexOrder MatrixOrder Kronecker NNReal ENNReal

namespace QuantumCircuit

/-! ## Section 1: Independent `n`-fold tensor powers of bipartite LOCC circuits -/

section TensorCopies

private def splitOneEquiv (n : ℕ) (X : Type) :
    (Fin (n + 1) → X) ≃ X × (Fin n → X) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  right_inv p := by
    rcases p with ⟨x, f⟩
    refine Prod.ext rfl (funext fun i ↦ rfl)

private theorem bipartiteCopies_splitOne {A B : Type} (n : ℕ)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (bipartiteCopies (n + 1) ρ).submatrix
        (Equiv.prodCongr (splitOneEquiv n A).symm (splitOneEquiv n B).symm)
        (Equiv.prodCongr (splitOneEquiv n A).symm (splitOneEquiv n B).symm) =
      bipartiteTensor ρ (bipartiteCopies n ρ) := by
  ext ⟨⟨a, fA⟩, ⟨b, fB⟩⟩ ⟨⟨a', fA'⟩, ⟨b', fB'⟩⟩
  simp [Matrix.submatrix_apply, bipartiteCopies_apply, bipartiteTensor_apply, splitOneEquiv,
    Fin.prod_univ_succ]

private theorem bipartiteTensor_unsplitOne {A B : Type} (n : ℕ)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (bipartiteTensor ρ (bipartiteCopies n ρ)).submatrix
        (Equiv.prodCongr (splitOneEquiv n A) (splitOneEquiv n B))
        (Equiv.prodCongr (splitOneEquiv n A) (splitOneEquiv n B)) =
      bipartiteCopies (n + 1) ρ := by
  ext ⟨fA, fB⟩ ⟨fA', fB'⟩
  simp [Matrix.submatrix_apply, bipartiteCopies_apply, bipartiteTensor_apply, splitOneEquiv,
    Fin.prod_univ_succ]

private def emptyCopiesCircuit (A B Aout Bout : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout] :
    Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin 0 → A) (Fin 0 → B))
      (bipartiteBasis (Fin 0 → Aout) (Fin 0 → Bout)) :=
  let eA : (Fin 0 → A) ≃ (Fin 0 → Aout) :=
    { toFun := fun _ i ↦ Fin.elim0 i
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i }
  let eB : (Fin 0 → B) ≃ (Fin 0 → Bout) :=
    { toFun := fun _ i ↦ Fin.elim0 i
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i }
  bipartiteReindexCircuit eA eB

private theorem toSeparableOperation_map_bipartiteTensorRight {A B Aout Bout C D : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (c : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis A B) (bipartiteBasis Aout Bout))
    (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (C × D) (C × D) ℂ) :
    ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).map
        (bipartiteTensor ρ σ) =
      bipartiteTensor ((c.toSeparableOperation KrausGate.ev).map ρ) σ := by
  rw [SeparableOperation.map_apply]
  have hsum :
      (∑ r : ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).Index,
        (((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).left r ⊗ₖ
          ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).right r) *
          bipartiteTensor ρ σ *
        (((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).left r ⊗ₖ
          ((bipartiteTensorRight c C D).toSeparableOperation KrausGate.ev).right r)ᴴ) =
      ∑ r : (bipartiteTensorRight c C D).Index,
        bipartiteTensor
          ((c.partyKraus KrausGate.ev ((bipartiteTensorRightIndexEquiv c C D) r) false ⊗ₖ
            c.partyKraus KrausGate.ev ((bipartiteTensorRightIndexEquiv c C D) r) true) * ρ *
          (c.partyKraus KrausGate.ev ((bipartiteTensorRightIndexEquiv c C D) r) false ⊗ₖ
            c.partyKraus KrausGate.ev ((bipartiteTensorRightIndexEquiv c C D) r) true)ᴴ) σ :=
    Finset.sum_congr rfl fun r _ ↦ branchMap_bipartiteTensorRight c r ρ σ
  rw [hsum, ← (bipartiteTensorRightIndexEquiv c C D).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  ext ⟨⟨a', c'⟩, ⟨b', d'⟩⟩ ⟨⟨a'', c''⟩, ⟨b'', d''⟩⟩
  simp only [Matrix.sum_apply, bipartiteTensor_apply, SeparableOperation.map_apply,
    Finset.sum_mul]
  rfl

/-- Independent `n`-fold tensor product of a bipartite finite-round LOCC circuit `c`, acting
on party-major `n`-copy input and output registers. -/
noncomputable def bipartiteTensorCopies {A B Aout Bout : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    (c : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis A B) (bipartiteBasis Aout Bout)) :
    (n : ℕ) → Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin n → A) (Fin n → B))
      (bipartiteBasis (Fin n → Aout) (Fin n → Bout))
  | 0 => emptyCopiesCircuit A B Aout Bout
  | n + 1 =>
      let split := bipartiteReindexCircuit (splitOneEquiv n A) (splitOneEquiv n B)
      let head := bipartiteTensorRight c (Fin n → A) (Fin n → B)
      let swap1 := bipartiteReindexCircuit
        (Equiv.prodComm Aout (Fin n → A)) (Equiv.prodComm Bout (Fin n → B))
      let tail := bipartiteTensorRight (bipartiteTensorCopies c n) Aout Bout
      let swap2 := bipartiteReindexCircuit
        (Equiv.prodComm (Fin n → Aout) Aout) (Equiv.prodComm (Fin n → Bout) Bout)
      let unsplit := bipartiteReindexCircuit (splitOneEquiv n Aout).symm (splitOneEquiv n Bout).symm
      ((((split.comp head).comp swap1).comp tail).comp swap2).comp unsplit

theorem forall_isTP_bipartiteTensorCopies {A B Aout Bout : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    {c : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis A B) (bipartiteBasis Aout Bout)}
    (hTP : c.Forall KrausGate.ev KrausFamily.IsTP) (n : ℕ) :
    (bipartiteTensorCopies c n).Forall KrausGate.ev KrausFamily.IsTP := by
  induction n with
  | zero => exact forall_isTP_bipartiteReindexCircuit _ _
  | succ n ih =>
      exact (((((forall_isTP_bipartiteReindexCircuit _ _).comp _
        (forall_isTP_bipartiteTensorRight hTP)).comp _
        (forall_isTP_bipartiteReindexCircuit _ _)).comp _
        (forall_isTP_bipartiteTensorRight ih)).comp _
        (forall_isTP_bipartiteReindexCircuit _ _)).comp _
        (forall_isTP_bipartiteReindexCircuit _ _)

theorem toSeparableOperation_map_bipartiteTensorCopies {A B Aout Bout : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Aout] [DecidableEq Aout] [Fintype Bout] [DecidableEq Bout]
    (c : Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis A B) (bipartiteBasis Aout Bout))
    (n : ℕ) (ρ : Matrix (A × B) (A × B) ℂ) :
    ((bipartiteTensorCopies c n).toSeparableOperation KrausGate.ev).map (bipartiteCopies n ρ) =
      bipartiteCopies n ((c.toSeparableOperation KrausGate.ev).map ρ) := by
  induction n with
  | zero =>
      dsimp only [bipartiteTensorCopies, emptyCopiesCircuit]
      rw [toSeparableOperation_map_bipartiteReindexCircuit]
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp [bipartiteCopies_apply]
  | succ n ih =>
      dsimp only [bipartiteTensorCopies]
      rw [toSeparableOperation_map_comp, toSeparableOperation_map_comp,
        toSeparableOperation_map_comp, toSeparableOperation_map_comp,
        toSeparableOperation_map_comp]
      rw [toSeparableOperation_map_bipartiteReindexCircuit (splitOneEquiv n A) (splitOneEquiv n B),
        bipartiteCopies_splitOne, toSeparableOperation_map_bipartiteTensorRight,
        toSeparableOperation_map_bipartiteReindexCircuit
          (Equiv.prodComm Aout (Fin n → A)) (Equiv.prodComm Bout (Fin n → B))]
      have hswap1 :
          (bipartiteTensor ((c.toSeparableOperation KrausGate.ev).map ρ)
              (bipartiteCopies n ρ)).submatrix
            (Equiv.prodCongr (Equiv.prodComm Aout (Fin n → A)).symm
              (Equiv.prodComm Bout (Fin n → B)).symm)
            (Equiv.prodCongr (Equiv.prodComm Aout (Fin n → A)).symm
              (Equiv.prodComm Bout (Fin n → B)).symm) =
            bipartiteTensor (bipartiteCopies n ρ)
              ((c.toSeparableOperation KrausGate.ev).map ρ) := by
        ext ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ ⟨⟨x1', x2'⟩, ⟨y1', y2'⟩⟩
        simp [bipartiteTensor_apply, mul_comm]
      rw [hswap1, toSeparableOperation_map_bipartiteTensorRight, ih,
        toSeparableOperation_map_bipartiteReindexCircuit
          (Equiv.prodComm (Fin n → Aout) Aout) (Equiv.prodComm (Fin n → Bout) Bout)]
      have hswap2 :
          (bipartiteTensor (bipartiteCopies n ((c.toSeparableOperation KrausGate.ev).map ρ))
              ((c.toSeparableOperation KrausGate.ev).map ρ)).submatrix
            (Equiv.prodCongr (Equiv.prodComm (Fin n → Aout) Aout).symm
              (Equiv.prodComm (Fin n → Bout) Bout).symm)
            (Equiv.prodCongr (Equiv.prodComm (Fin n → Aout) Aout).symm
              (Equiv.prodComm (Fin n → Bout) Bout).symm) =
            bipartiteTensor ((c.toSeparableOperation KrausGate.ev).map ρ)
              (bipartiteCopies n ((c.toSeparableOperation KrausGate.ev).map ρ)) := by
        ext ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ ⟨⟨x1', x2'⟩, ⟨y1', y2'⟩⟩
        simp [bipartiteTensor_apply, mul_comm]
      rw [hswap2, toSeparableOperation_map_bipartiteReindexCircuit]
      simpa using bipartiteTensor_unsplitOne n ((c.toSeparableOperation KrausGate.ev).map ρ)

end TensorCopies

/-! ## Section 2: Averaging existence of a low-collision hashing schedule -/

section ScheduleAveraging

private theorem rectangularTraceNorm_sub_le_two_of_density {α : Type*}
    [Fintype α] [DecidableEq α] {ρ σ : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    Matrix.rectangularTraceNorm (ρ - σ) ≤ 2 := by
  let e := Fintype.equivFin α
  have h1 : Matrix.rectangularTraceNorm (ρ - σ) =
      Matrix.traceNorm (Matrix.reindex e e ρ - Matrix.reindex e e σ) := by
    rw [← Matrix.rectangularTraceNorm_reindex e e (ρ - σ), Matrix.rectangularTraceNorm_square]
    rfl
  have hρ' : (Matrix.reindex e e ρ).PosSemidef := by
    simpa [Matrix.reindex_apply] using hρ.submatrix e.symm
  have hσ' : (Matrix.reindex e e σ).PosSemidef := by
    simpa [Matrix.reindex_apply] using hσ.submatrix e.symm
  have hρtr' : (Matrix.reindex e e ρ).trace = 1 := by
    simpa [Matrix.reindex_apply] using (Matrix.trace_submatrix_equiv e.symm ρ).trans hρtr
  have hσtr' : (Matrix.reindex e e σ).trace = 1 := by
    simpa [Matrix.reindex_apply] using (Matrix.trace_submatrix_equiv e.symm σ).trans hσtr
  have hdist := Matrix.traceDistance_le_one hρ' hσ' hρtr' hσtr'
  rw [Matrix.traceDistance_eq_traceNorm] at hdist
  linarith

private def zeroSchedule (m : ℕ) : (r : ℕ) → HashSchedule m r
  | 0 => .nil
  | r + 1 => .cons (fun _ ↦ (false, false)) (zeroSchedule m r)

private theorem card_hashSchedule_pos (m r : ℕ) :
    0 < Fintype.card (HashSchedule m r) :=
  Fintype.card_pos_iff.mpr ⟨zeroSchedule m r⟩

/-- Classical typical-set decoder: returns the residual state of an element of `T` matching the
observed syndrome `syn` (or `0` if none exists). -/
private noncomputable def typicalDecode {m r : ℕ}
    (T : Finset (Fin (m + r) → BellBit)) (sched : HashSchedule m r)
    (syn : Fin r → Bool) : Fin m → BellBit :=
  if h : ∃ y ∈ T, hashSyndrome sched y = syn then
    hashResidual sched h.choose
  else fun _ ↦ (false, false)

private theorem typicalDecode_ne_imp_exists_collision {m r : ℕ}
    (T : Finset (Fin (m + r) → BellBit)) (sched : HashSchedule m r)
    {x : Fin (m + r) → BellBit} (hx : x ∈ T)
    (hne : typicalDecode T sched (hashSyndrome sched x) ≠ hashResidual sched x) :
    ∃ y ∈ T, hashSyndrome sched x = hashSyndrome sched y ∧
      hashResidual sched x ≠ hashResidual sched y := by
  have hex : ∃ y ∈ T, hashSyndrome sched y = hashSyndrome sched x := ⟨x, hx, rfl⟩
  simp only [typicalDecode, dite_eq_left hex] at hne
  exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.symm, Ne.symm hne⟩

/-- Averaging existence of a schedule whose collision mass inside `T` is at most
`(T.card : ℝ) / 2 ^ r`. -/
private theorem exists_hashSchedule_badMass_le {m r : ℕ}
    (T : Finset (Fin (m + r) → BellBit))
    (w : (Fin (m + r) → BellBit) → ℝ)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x ∈ T, w x ≤ 1) :
    ∃ sched : HashSchedule m r,
      (∑ x ∈ T.filter (fun x ↦
          typicalDecode T sched (hashSyndrome sched x) ≠ hashResidual sched x), w x) ≤
        (T.card : ℝ) / (2 : ℝ) ^ r := by
  classical
  let badMass (sched : HashSchedule m r) : ℝ :=
    ∑ x ∈ T.filter (fun x ↦
      typicalDecode T sched (hashSyndrome sched x) ≠ hashResidual sched x), w x
  have hsum_le :
      (∑ sched : HashSchedule m r, badMass sched) ≤
        (Fintype.card (HashSchedule m r) : ℝ) * ((T.card : ℝ) / (2 : ℝ) ^ r) := by
    have hstep1 : ∀ sched : HashSchedule m r,
        badMass sched ≤ ∑ x ∈ T, w x * ∑ y ∈ T,
          if hashSyndrome sched x = hashSyndrome sched y ∧
              hashResidual sched x ≠ hashResidual sched y then (1 : ℝ) else 0 := by
      intro sched
      dsimp only [badMass]
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      split_ifs with hne
      · obtain ⟨y0, hy0T, hy0syn, hy0res⟩ :=
          typicalDecode_ne_imp_exists_collision T sched hx hne
        have h1le : (1 : ℝ) ≤ ∑ y ∈ T,
            if hashSyndrome sched x = hashSyndrome sched y ∧
                hashResidual sched x ≠ hashResidual sched y then (1 : ℝ) else 0 := by
          have hmem := Finset.single_le_sum
            (f := fun y ↦ if hashSyndrome sched x = hashSyndrome sched y ∧
                hashResidual sched x ≠ hashResidual sched y then (1 : ℝ) else 0)
            (fun y _ ↦ by split_ifs <;> norm_num) hy0T
          simpa [hy0syn, hy0res] using hmem
        calc w x = w x * 1 := (mul_one _).symm
          _ ≤ w x * _ := mul_le_mul_of_nonneg_left h1le (hw_nonneg x)
      · exact mul_nonneg (hw_nonneg x) (Finset.sum_nonneg fun y _ ↦ by split_ifs <;> norm_num)
    have hsum_swap :
        (∑ sched : HashSchedule m r, ∑ x ∈ T, w x * ∑ y ∈ T,
            if hashSyndrome sched x = hashSyndrome sched y ∧
                hashResidual sched x ≠ hashResidual sched y then (1 : ℝ) else 0) =
          ∑ x ∈ T, w x * ∑ y ∈ T,
            ((Finset.univ.filter fun sched : HashSchedule m r ↦
              hashSyndrome sched x = hashSyndrome sched y ∧
                hashResidual sched x ≠ hashResidual sched y).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [Finset.sum_boole]
    have hpair_le : ∀ x y : Fin (m + r) → BellBit,
        ((Finset.univ.filter fun sched : HashSchedule m r ↦
            hashSyndrome sched x = hashSyndrome sched y ∧
              hashResidual sched x ≠ hashResidual sched y).card : ℝ) ≤
          (Fintype.card (HashSchedule m r) : ℝ) / (2 : ℝ) ^ r := by
      intro x y
      rw [le_div_iff₀ (by positivity)]
      have hnat := card_hash_collision_le x y
      have hreal : ((2 ^ r * (Finset.univ.filter fun sched : HashSchedule m r ↦
          hashSyndrome sched x = hashSyndrome sched y ∧
            hashResidual sched x ≠ hashResidual sched y).card : ℕ) : ℝ) ≤
          (Fintype.card (HashSchedule m r) : ℝ) := by exact_mod_cast hnat
      push_cast at hreal
      linarith
    calc (∑ sched : HashSchedule m r, badMass sched)
        ≤ ∑ sched : HashSchedule m r, ∑ x ∈ T, w x * ∑ y ∈ T,
            if hashSyndrome sched x = hashSyndrome sched y ∧
                hashResidual sched x ≠ hashResidual sched y then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun sched _ ↦ hstep1 sched
      _ = ∑ x ∈ T, w x * ∑ y ∈ T,
            ((Finset.univ.filter fun sched : HashSchedule m r ↦
              hashSyndrome sched x = hashSyndrome sched y ∧
                hashResidual sched x ≠ hashResidual sched y).card : ℝ) := hsum_swap
      _ ≤ ∑ x ∈ T, w x * ∑ _y ∈ T, ((Fintype.card (HashSchedule m r) : ℝ) / (2 : ℝ) ^ r) := by
            refine Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hpair_le x y) (hw_nonneg x)
      _ = (∑ x ∈ T, w x) *
            ((T.card : ℝ) * ((Fintype.card (HashSchedule m r) : ℝ) / (2 : ℝ) ^ r)) := by
            rw [← Finset.sum_mul]
            congr 1
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * ((T.card : ℝ) * ((Fintype.card (HashSchedule m r) : ℝ) / (2 : ℝ) ^ r)) := by
            exact mul_le_mul_of_nonneg_right hw_sum (by positivity)
      _ = (Fintype.card (HashSchedule m r) : ℝ) * ((T.card : ℝ) / (2 : ℝ) ^ r) := by ring
  by_contra hno
  push Not at hno
  have hgt :
      (Fintype.card (HashSchedule m r) : ℝ) * ((T.card : ℝ) / (2 : ℝ) ^ r) <
        ∑ sched : HashSchedule m r, badMass sched := by
    have hcard_pos : (Finset.univ : Finset (HashSchedule m r)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨zeroSchedule m r⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hcard_pos fun sched _ ↦ hno sched
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  linarith

/-- Single-blocklength trace-norm error bound for `hashingCircuit` on any Bell-diagonal
distribution `w` using typical set `T`. -/
private theorem exists_hashingCircuit_traceNorm_le {m r : ℕ}
    (T : Finset (Fin (m + r) → BellBit))
    (w : (Fin (m + r) → BellBit) → ℝ)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_tot : ∑ x, w x = 1) :
    ∃ (C : Circuit (Geometry.sites Bool) KrausGate
        (bipartiteBasis (Fin (m + r) → Fin 2) (Fin (m + r) → Fin 2))
        (bipartiteBasis (Fin m → Fin 2) (Fin m → Fin 2))),
      C.Forall KrausGate.ev KrausFamily.IsTP ∧
      Matrix.rectangularTraceNorm
          ((C.toSeparableOperation KrausGate.ev).map
              (∑ x : Fin (m + r) → BellBit, (w x : ℂ) • bellTensorProj x) -
            bellPairTarget m) ≤
        2 * ((∑ x ∈ Finset.univ \ T, w x) + (T.card : ℝ) / (2 : ℝ) ^ r) := by
  classical
  have hwT : ∑ x ∈ T, w x ≤ 1 := by
    rw [← hw_tot]
    exact Finset.sum_le_univ_sum_of_nonneg hw_nonneg
  obtain ⟨sched, hbad⟩ := exists_hashSchedule_badMass_le T w hw_nonneg hwT
  let decode := typicalDecode T sched
  refine ⟨hashingCircuit sched decode, forall_isTP_hashingCircuit sched decode, ?_⟩
  let out (x : Fin (m + r) → BellBit) :=
    bellTensorProj (bellStrAdd (hashResidual sched x) (decode (hashSyndrome sched x)))
  have hmap :
      ((hashingCircuit sched decode).toSeparableOperation KrausGate.ev).map
          (∑ x : Fin (m + r) → BellBit, (w x : ℂ) • bellTensorProj x) -
        bellPairTarget m =
      ∑ x : Fin (m + r) → BellBit, (w x : ℂ) • (out x - bellPairTarget m) := by
    rw [map_sum]
    have hsum_out :
        (∑ x : Fin (m + r) → BellBit,
          ((hashingCircuit sched decode).toSeparableOperation KrausGate.ev).map
            ((w x : ℂ) • bellTensorProj x)) =
        ∑ x : Fin (m + r) → BellBit, (w x : ℂ) • out x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [LinearMap.map_smul, toSeparableOperation_map_hashingCircuit_bellTensorProj]
    rw [hsum_out]
    have htarget : bellPairTarget m =
        ∑ x : Fin (m + r) → BellBit, (w x : ℂ) • bellPairTarget m := by
      rw [← Finset.sum_smul]
      have hsumC : (∑ x : Fin (m + r) → BellBit, (w x : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, hw_tot, Complex.ofReal_one]
      rw [hsumC, one_smul]
    conv_lhs => rhs; rw [htarget]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_sub]
  rw [hmap]
  let badT := T.filter fun x ↦ decode (hashSyndrome sched x) ≠ hashResidual sched x
  have hzero_good : ∀ x : Fin (m + r) → BellBit,
      x ∉ (Finset.univ \ T) ∪ badT → (w x : ℂ) • (out x - bellPairTarget m) = 0 := by
    intro x hnot
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, badT,
      Finset.mem_filter, not_or, not_not, not_and] at hnot
    have hxT : x ∈ T := hnot.1
    have heq : decode (hashSyndrome sched x) = hashResidual sched x := hnot.2 hxT
    have hadd0 : bellStrAdd (hashResidual sched x) (decode (hashSyndrome sched x)) =
        fun _ ↦ (false, false) := by
      rw [heq]
      funext j
      simp only [bellStrAdd, bellBitAdd]
      cases (hashResidual sched x j).1 <;> cases (hashResidual sched x j).2 <;> rfl
    simp [out, hadd0, bellTensorProj_zero]
  have hsum_restrict :
      (∑ x : Fin (m + r) → BellBit, (w x : ℂ) • (out x - bellPairTarget m)) =
        ∑ x ∈ (Finset.univ \ T) ∪ badT, (w x : ℂ) • (out x - bellPairTarget m) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ hzero_good x hx
  rw [hsum_restrict]
  have hnorm_le := Matrix.rectangularTraceNorm_sum_smul_le ((Finset.univ \ T) ∪ badT)
    (fun x ↦ (w x : ℂ)) (fun x ↦ out x - bellPairTarget m)
  have hterm : ∀ x : Fin (m + r) → BellBit,
      ‖(w x : ℂ)‖ * Matrix.rectangularTraceNorm (out x - bellPairTarget m) ≤ 2 * w x := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg x)]
    have h2 : Matrix.rectangularTraceNorm (out x - bellPairTarget m) ≤ 2 := by
      rw [← bellTensorProj_zero m]
      exact rectangularTraceNorm_sub_le_two_of_density
        (bellTensorProj_posSemidef _) (bellTensorProj_posSemidef _)
        (trace_bellTensorProj _) (trace_bellTensorProj _)
    nlinarith [hw_nonneg x]
  have hdisj : Disjoint (Finset.univ \ T) badT := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_filter.mp hx2).1
  calc Matrix.rectangularTraceNorm
        (∑ x ∈ (Finset.univ \ T) ∪ badT, (w x : ℂ) • (out x - bellPairTarget m))
      ≤ ∑ x ∈ (Finset.univ \ T) ∪ badT,
          ‖(w x : ℂ)‖ * Matrix.rectangularTraceNorm (out x - bellPairTarget m) := hnorm_le
    _ ≤ ∑ x ∈ (Finset.univ \ T) ∪ badT, (2 * w x) :=
          Finset.sum_le_sum fun x _ ↦ hterm x
    _ = 2 * ((∑ x ∈ Finset.univ \ T, w x) + ∑ x ∈ badT, w x) := by
          rw [Finset.sum_union hdisj, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    _ ≤ 2 * ((∑ x ∈ Finset.univ \ T, w x) + (T.card : ℝ) / (2 : ℝ) ^ r) := by
          linarith

end ScheduleAveraging

/-! ## Section 3: Chebyshev concentration and Hamming-ball cardinality bound -/

section ConcentrationAndBall

/-- Number of non-`Ω₂` coordinates in an `n`-copy Bell string. -/
private def hammingWeight {n : ℕ} (x : Fin n → BellBit) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ x j ≠ (false, false)).card

/-- Typical Hamming ball of Bell strings with at most `n / 50` errors. -/
private def typicalBall (n : ℕ) : Finset (Fin n → BellBit) :=
  Finset.univ.filter fun x ↦ 50 * hammingWeight x ≤ n

private theorem sum_pow_hammingWeight (n : ℕ) (t : ℝ) :
    (∑ x : Fin n → BellBit, t ^ hammingWeight x) = (1 + 3 * t) ^ n := by
  have hprod : ∀ x : Fin n → BellBit,
      t ^ hammingWeight x = ∏ j : Fin n, if x j = (false, false) then (1 : ℝ) else t := by
    intro x
    rw [hammingWeight, ← Finset.prod_const]
    symm
    calc (∏ j : Fin n, if x j = (false, false) then (1 : ℝ) else t)
        = (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j ≠ (false, false)),
            if x j = (false, false) then (1 : ℝ) else t) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ (x j ≠ (false, false))),
            if x j = (false, false) then (1 : ℝ) else t) :=
            (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
      _ = (∏ _ ∈ Finset.univ.filter (fun j : Fin n ↦ x j ≠ (false, false)), t) * 1 := by
            congr 1
            · refine Finset.prod_congr rfl fun j hj ↦ ?_
              simp [(Finset.mem_filter.mp hj).2]
            · refine Finset.prod_eq_one fun j hj ↦ ?_
              have h0 : x j = (false, false) := by simpa using (Finset.mem_filter.mp hj).2
              simp [h0]
      _ = ∏ _ ∈ Finset.univ.filter (fun j : Fin n ↦ x j ≠ (false, false)), t := mul_one _
  simp_rw [hprod]
  rw [(Fintype.prod_sum fun (_ : Fin n) (b : BellBit) ↦
    if b = (false, false) then (1 : ℝ) else t).symm]
  have hsingle : (∑ b : BellBit, if b = (false, false) then (1 : ℝ) else t) = 1 + 3 * t := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq]
    norm_num
    ring
  simp [hsingle]

/-- Exponential decay `(typicalBall n).card / 2 ^ (n - n / 2) ≤ (9 / 10) ^ n`. -/
private theorem typicalBall_card_div_le (n : ℕ) :
    ((typicalBall n).card : ℝ) / (2 : ℝ) ^ (n - n / 2) ≤ (9 / 10 : ℝ) ^ n := by
  have hsum_ball :
      ((typicalBall n).card : ℝ) * (1 / 16 : ℝ) ^ (n / 50) ≤ (19 / 16 : ℝ) ^ n := by
    have htot := sum_pow_hammingWeight n (1 / 16 : ℝ)
    have hsub :
        (∑ x ∈ typicalBall n, (1 / 16 : ℝ) ^ hammingWeight x) ≤
          ∑ x : Fin n → BellBit, (1 / 16 : ℝ) ^ hammingWeight x :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    have hlow :
        ((typicalBall n).card : ℝ) * (1 / 16 : ℝ) ^ (n / 50) ≤
          ∑ x ∈ typicalBall n, (1 / 16 : ℝ) ^ hammingWeight x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hle : hammingWeight x ≤ n / 50 := by
        have h50 : 50 * hammingWeight x ≤ n := (Finset.mem_filter.mp hx).2
        omega
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hle
    have h19 : (1 + 3 * (1 / 16 : ℝ)) = 19 / 16 := by norm_num
    rw [h19] at htot
    linarith
  have hcard_le :
      ((typicalBall n).card : ℝ) ≤ (19 / 16 : ℝ) ^ n * (16 : ℝ) ^ (n / 50) := by
    have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ (n / 50) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsum_ball
      (show (0 : ℝ) ≤ (16 : ℝ) ^ (n / 50) by positivity)
    have hcancel : (1 / 16 : ℝ) ^ (n / 50) * (16 : ℝ) ^ (n / 50) = 1 := by
      rw [← mul_pow]; norm_num
    rw [mul_assoc, hcancel, mul_one] at hmul
    exact hmul
  have hpow50 :
      (((typicalBall n).card : ℝ) / (2 : ℝ) ^ (n - n / 2)) ^ 50 ≤ ((9 / 10 : ℝ) ^ n) ^ 50 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h1 : (((typicalBall n).card : ℝ)) ^ 50 ≤
        ((19 / 16 : ℝ) ^ n * (16 : ℝ) ^ (n / 50)) ^ 50 :=
      pow_le_pow_left₀ (by positivity) hcard_le 50
    have h16 : ((16 : ℝ) ^ (n / 50)) ^ 50 ≤ (16 : ℝ) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 ^ 25 : ℝ) ^ n ≤ ((2 : ℝ) ^ (n - n / 2)) ^ 50 := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hbase : ((19 / 16 : ℝ) ^ 50 * 16) ≤ (9 / 10 : ℝ) ^ 50 * (2 ^ 25 : ℝ) := by norm_num
    calc (((typicalBall n).card : ℝ)) ^ 50
        ≤ ((19 / 16 : ℝ) ^ n) ^ 50 * ((16 : ℝ) ^ (n / 50)) ^ 50 := by
            simpa [mul_pow] using h1
      _ ≤ ((19 / 16 : ℝ) ^ n) ^ 50 * (16 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left h16 (by positivity)
      _ = ((19 / 16 : ℝ) ^ 50 * 16) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 50]
      _ ≤ ((9 / 10 : ℝ) ^ 50 * (2 ^ 25 : ℝ)) ^ n :=
            pow_le_pow_left₀ (by positivity) hbase n
      _ = ((9 / 10 : ℝ) ^ n) ^ 50 * (2 ^ 25 : ℝ) ^ n := by
            rw [mul_pow, ← pow_mul, mul_comm 50 n, pow_mul]
      _ ≤ ((9 / 10 : ℝ) ^ n) ^ 50 * ((2 : ℝ) ^ (n - n / 2)) ^ 50 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 50 ≠ 0)).mp hpow50

private theorem sum_isoWeight (f : ℝ) : ∑ b : BellBit, isoWeight f b = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, isoWeight, Prod.mk.injEq]
  norm_num
  ring

private theorem isoWeight_nonneg {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (b : BellBit) :
    0 ≤ isoWeight f b := by
  unfold isoWeight
  split_ifs <;> linarith

private theorem sum_prod_isoWeight (n : ℕ) (f : ℝ) :
    (∑ x : Fin n → BellBit, ∏ j : Fin n, isoWeight f (x j)) = 1 := by
  rw [← Fintype.prod_sum]
  simp [sum_isoWeight]

/-- Exact variance of `hammingWeight` under i.i.d. `isoWeight f` equals `n * (1 - f) * f`. -/
private theorem chebyshev_variance_isoWeight (n : ℕ) (f : ℝ) :
    (∑ x : Fin n → BellBit,
      (∏ j : Fin n, isoWeight f (x j)) *
        ((hammingWeight x : ℝ) - (n : ℝ) * (1 - f)) ^ 2) =
      (n : ℝ) * (1 - f) * f := by
  let ind (b : BellBit) : ℝ := if b = (false, false) then 0 else 1
  let d (b : BellBit) : ℝ := ind b - (1 - f)
  have hmean : ∑ b : BellBit, isoWeight f b * d b = 0 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, isoWeight, d, ind, Prod.mk.injEq]
    norm_num
    ring
  have hvar : ∑ b : BellBit, isoWeight f b * (d b * d b) = (1 - f) * f := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, isoWeight, d, ind, Prod.mk.injEq]
    norm_num
    ring
  have hdiff : ∀ x : Fin n → BellBit,
      (hammingWeight x : ℝ) - (n : ℝ) * (1 - f) = ∑ j : Fin n, d (x j) := by
    intro x
    have hwt : (hammingWeight x : ℝ) = ∑ j : Fin n, ind (x j) := by
      simp only [hammingWeight, ind]
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : x j = (false, false) <;> simp [h]
    rw [hwt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have houter : ∀ i : Fin n,
      (∑ x : Fin n → BellBit, ∑ j : Fin n,
        (∏ k : Fin n, isoWeight f (x k)) * (d (x i) * d (x j))) = (1 - f) * f := by
    intro i
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · have hfact : ∀ x : Fin n → BellBit,
          (∏ k : Fin n, isoWeight f (x k)) * (d (x i) * d (x i)) =
            ∏ k : Fin n, if k = i then isoWeight f (x k) * (d (x k) * d (x k))
              else isoWeight f (x k) := by
        intro x
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hrest :
            (∏ k ∈ Finset.univ.erase i,
              if k = i then isoWeight f (x k) * (d (x k) * d (x k)) else isoWeight f (x k)) =
              ∏ k ∈ Finset.univ.erase i, isoWeight f (x k) :=
          Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
        rw [hrest]; ring
      simp_rw [hfact]
      rw [(Fintype.prod_sum fun k b ↦
        if k = i then isoWeight f b * (d b * d b) else isoWeight f b).symm,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, hvar]
      have hrest :
          (∏ k ∈ Finset.univ.erase i,
            ∑ b : BellBit, if k = i then isoWeight f b * (d b * d b) else isoWeight f b) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by simp [Finset.ne_of_mem_erase hk, sum_isoWeight]
      rw [hrest, mul_one]
    · intro j _ hji
      have hfact : ∀ x : Fin n → BellBit,
          (∏ k : Fin n, isoWeight f (x k)) * (d (x i) * d (x j)) =
            ∏ k : Fin n, if k = i ∨ k = j then isoWeight f (x k) * d (x k)
              else isoWeight f (x k) := by
        intro x
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hj_mem, ← Finset.mul_prod_erase _ _ hj_mem]
        simp only [true_or, or_true, ↓reduceIte]
        have hrest :
            (∏ k ∈ (Finset.univ.erase i).erase j,
              if k = i ∨ k = j then isoWeight f (x k) * d (x k) else isoWeight f (x k)) =
              ∏ k ∈ (Finset.univ.erase i).erase j, isoWeight f (x k) := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [hki, hkj]
        rw [hrest]; ring
      simp_rw [hfact]
      rw [(Fintype.prod_sum fun k b ↦
        if k = i ∨ k = j then isoWeight f b * d b else isoWeight f b).symm]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hmean])
    · simp
  have hsum_all :
      (∑ i : Fin n, ∑ x : Fin n → BellBit, ∑ j : Fin n,
        (∏ k : Fin n, isoWeight f (x k)) * (d (x i) * d (x j))) = (n : ℝ) * (1 - f) * f := by
    simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  exact hsum_all

/-- Chebyshev tail bound: for `99 / 100 ≤ f ≤ 1` and `n ≥ 1`, the probability mass outside
`typicalBall n` is at most `100 / n`. -/
private theorem tailMass_typicalBall_le {n : ℕ} (hn : 1 ≤ n) {f : ℝ}
    (hf_ge : 99 / 100 ≤ f) (hf_le : f ≤ 1) :
    (∑ x ∈ Finset.univ \ typicalBall n, ∏ j : Fin n, isoWeight f (x j)) ≤ 100 / (n : ℝ) := by
  have hf0 : 0 ≤ f := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ x ∈ Finset.univ \ typicalBall n,
      ((n : ℝ) / 100) ^ 2 * (∏ j : Fin n, isoWeight f (x j)) ≤
        (∏ j : Fin n, isoWeight f (x j)) *
          ((hammingWeight x : ℝ) - (n : ℝ) * (1 - f)) ^ 2 := by
    intro x hx
    have hnot : ¬ (50 * hammingWeight x ≤ n) := by
      simpa [typicalBall] using (Finset.mem_sdiff.mp hx).2
    have hgt : (n : ℝ) < 50 * (hammingWeight x : ℝ) := by exact_mod_cast (not_le.mp hnot)
    have hdev : (n : ℝ) / 100 ≤ (hammingWeight x : ℝ) - (n : ℝ) * (1 - f) := by nlinarith
    have hsq : ((n : ℝ) / 100) ^ 2 ≤ ((hammingWeight x : ℝ) - (n : ℝ) * (1 - f)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdev 2
    have hw : 0 ≤ ∏ j : Fin n, isoWeight f (x j) :=
      Finset.prod_nonneg fun j _ ↦ isoWeight_nonneg hf0 hf_le (x j)
    nlinarith
  have hsum_le :
      ((n : ℝ) / 100) ^ 2 *
          (∑ x ∈ Finset.univ \ typicalBall n, ∏ j : Fin n, isoWeight f (x j)) ≤
        (n : ℝ) * (1 - f) * f := by
    rw [Finset.mul_sum, ← chebyshev_variance_isoWeight n f]
    calc (∑ x ∈ Finset.univ \ typicalBall n,
            ((n : ℝ) / 100) ^ 2 * ∏ j : Fin n, isoWeight f (x j))
        ≤ ∑ x ∈ Finset.univ \ typicalBall n,
            (∏ j : Fin n, isoWeight f (x j)) *
              ((hammingWeight x : ℝ) - (n : ℝ) * (1 - f)) ^ 2 :=
            Finset.sum_le_sum hterm
      _ ≤ ∑ x : Fin n → BellBit,
            (∏ j : Fin n, isoWeight f (x j)) *
              ((hammingWeight x : ℝ) - (n : ℝ) * (1 - f)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg
              (Finset.prod_nonneg fun j _ ↦ isoWeight_nonneg hf0 hf_le (x j)) (sq_nonneg _)
  have hrhs : (n : ℝ) * (1 - f) * f ≤ (n : ℝ) / 100 := by
    have h1 : 0 ≤ (n : ℝ) * (1 - f) := by nlinarith
    have h2 : (n : ℝ) * (1 - f) * f ≤ (n : ℝ) * (1 - f) * 1 := by nlinarith
    nlinarith
  rw [le_div_iff₀ hn_pos]
  nlinarith

end ConcentrationAndBall

/-! ## Section 4: Achievable rate `1 / 2` for high-fidelity two-qubit states -/

/-- **BDSW 1996 One-Way Hashing (isotropic states):** every two-qubit isotropic state
`isotropicState2 f` with `99 / 100 ≤ f ≤ 1` achieves asymptotic distillation rate `1 / 2` under
finite-round bipartite LOCC (`IsBipartiteFiniteRoundLOCC`). -/
theorem isAchievableDistillationRate_half_isotropicState2 {f : ℝ}
    (hf_ge : 99 / 100 ≤ f) (hf_le : f ≤ 1) :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC (isotropicState2 f) (1 / 2 : ℝ≥0) := by
  have hf0 : 0 ≤ f := by linarith
  rw [isAchievableDistillationRate_iff_tendsto_minDistillationError]
  have hfloor : ∀ n : ℕ, Nat.floor (((1 / 2 : ℝ≥0) : ℝ) * (n : ℝ)) = n / 2 := by
    intro n
    rw [Nat.floor_eq_iff (by positivity)]
    have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
    have hdivR : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
    have hmodR : ((n % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hmod
    have hmod0 : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := by positivity
    push_cast
    constructor <;> linarith
  simp_rw [hfloor]
  have hbound : ∀ n : ℕ, 1 ≤ n →
      minDistillationError IsBipartiteFiniteRoundLOCC (isotropicState2 f) n (n / 2) ≤
        ENNReal.ofReal (2 * (100 / (n : ℝ) + (9 / 10 : ℝ) ^ n)) := by
    intro n hn
    set m := n / 2
    set r := n - n / 2
    have hmr : n = m + r := (Nat.add_sub_of_le (Nat.div_le_self n 2)).symm
    let w : (Fin (m + r) → BellBit) → ℝ := fun x ↦ ∏ j : Fin (m + r), isoWeight f (x j)
    have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦
      Finset.prod_nonneg fun j _ ↦ isoWeight_nonneg hf0 hf_le (x j)
    have hw_tot : ∑ x, w x = 1 := sum_prod_isoWeight (m + r) f
    obtain ⟨C, hCTP, hCerr⟩ :=
      exists_hashingCircuit_traceNorm_le (typicalBall (m + r)) w hw_nonneg hw_tot
    let eCast := castCopiesEquiv hmr (Fin 2)
    let C' := (bipartiteReindexCircuit eCast eCast).comp C
    have hC'TP : C'.Forall KrausGate.ev KrausFamily.IsTP :=
      (forall_isTP_bipartiteReindexCircuit eCast eCast).comp _ hCTP
    have hsub :
        ((bipartiteReindexCircuit eCast eCast).toSeparableOperation KrausGate.ev).map
            (bipartiteCopies n (isotropicState2 f)) =
          bipartiteCopies (m + r) (isotropicState2 f) := by
      rw [toSeparableOperation_map_bipartiteReindexCircuit]
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
        bipartiteCopies_apply, eCast, castCopiesEquiv]
      exact (finCongr hmr).prod_comp fun i : Fin (m + r) ↦
        isotropicState2 f (a i, b i) (a' i, b' i)
    have hC'map :
        (C'.toSeparableOperation KrausGate.ev).map (bipartiteCopies n (isotropicState2 f)) =
          (C.toSeparableOperation KrausGate.ev).map
            (∑ x : Fin (m + r) → BellBit, (w x : ℂ) • bellTensorProj x) := by
      rw [toSeparableOperation_map_comp, hsub,
        bipartiteCopies_isotropicState2_eq_sum_bellTensorProj]
    have hmin := minDistillationError_le_of_mem IsBipartiteFiniteRoundLOCC (isotropicState2 f)
      (n := n) (k := m) (isBipartiteFiniteRoundLOCC_toSeparableOperation C' hC'TP)
    refine hmin.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hC'map]
    have htail := tailMass_typicalBall_le (n := m + r) (by omega) hf_ge hf_le
    have hball := typicalBall_card_div_le (m + r)
    have hr_eq : m + r - (m + r) / 2 = r := by omega
    rw [hr_eq] at hball
    have hnmr : ((m + r : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmr.symm
    have hpow : (9 / 10 : ℝ) ^ (m + r) = (9 / 10 : ℝ) ^ n := by rw [← hmr]
    rw [hnmr] at htail
    rw [hpow] at hball
    dsimp only [w] at hCerr
    linarith
  have htend_rhs :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * (100 / (n : ℝ) + (9 / 10 : ℝ) ^ n)))
        atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ 2 * (100 / (n : ℝ) + (9 / 10 : ℝ) ^ n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (100 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_const_div_atTop_nhds_zero_nat (100 : ℝ)
      have h2 : Tendsto (fun n : ℕ ↦ (9 / 10 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hsum := h1.add h2
      rw [add_zero] at hsum
      simpa using hsum.const_mul (2 : ℝ)
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    rw [ENNReal.ofReal_zero] at hcomp
    exact hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hbound n hn

/-- **BDSW 1996 One-Way Hashing (arbitrary high-fidelity two-qubit states):** every two-qubit
density matrix `τ` with `99 / 100 ≤ Matrix.maxEntangledOverlap 2 τ` achieves asymptotic
distillation rate `1 / 2` under finite-round bipartite LOCC (`IsBipartiteFiniteRoundLOCC`). -/
theorem isAchievableDistillationRate_half_of_maxEntangledOverlap_ge
    {τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hτ : τ.PosSemidef) (hτtr : τ.trace = 1)
    (hov : 99 / 100 ≤ Matrix.maxEntangledOverlap 2 τ) :
    IsAchievableDistillationRate IsBipartiteFiniteRoundLOCC τ (1 / 2 : ℝ≥0) := by
  set f := Matrix.maxEntangledOverlap 2 τ
  have hf_le : f ≤ 1 := by
    have h1 := Matrix.maxEntangledOverlap_le_trace_re_of_posSemidef (d := 2) hτ
    simpa [f, hτtr] using h1
  obtain ⟨twirl, htwirlTP, htwirlMap⟩ := exists_finiteRoundLOCC_isotropicTwirl12
  have htwirl_τ : (twirl.toSeparableOperation KrausGate.ev).map τ = isotropicState2 f := by
    have htr_re : τ.trace.re = 1 := by rw [hτtr]; simp
    have htr_pos : 0 < τ.trace.re := by linarith
    rw [htwirlMap τ, isotropicTwirl12_map_of_posSemidef hτ htr_pos]
    simp [f, htr_re]
  obtain ⟨Λ, hΛP, hΛerr⟩ := isAchievableDistillationRate_half_isotropicState2 hov hf_le
  rw [isAchievableDistillationRate_iff_tendsto_minDistillationError]
  have htend_iso :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Matrix.rectangularTraceNorm
        (Λ n (bipartiteCopies n (isotropicState2 f)) -
          bellPairTarget (Nat.floor (((1 / 2 : ℝ≥0) : ℝ) * (n : ℝ)))))) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hΛerr
    rw [ENNReal.ofReal_zero] at hcomp
    exact hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_iso
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hΛP] with n hPn
  obtain ⟨Ψ, hLOCC, hΨeq⟩ := hPn
  obtain ⟨C, hCTP, rfl⟩ := isFiniteRoundLOCC_iff.mp hLOCC
  have hCmap : (C.toSeparableOperation KrausGate.ev).map = Λ n := by
    apply LinearMap.ext
    intro X
    exact (C.toSeparableOperation_map KrausGate.ev X).trans (hΨeq X).symm
  let D := (bipartiteTensorCopies twirl n).comp C
  have hDTP : D.Forall KrausGate.ev KrausFamily.IsTP :=
    (forall_isTP_bipartiteTensorCopies htwirlTP n).comp _ hCTP
  have hDmap :
      (D.toSeparableOperation KrausGate.ev).map (bipartiteCopies n τ) =
        Λ n (bipartiteCopies n (isotropicState2 f)) := by
    rw [toSeparableOperation_map_comp, toSeparableOperation_map_bipartiteTensorCopies,
      htwirl_τ, hCmap]
  rw [← hDmap]
  exact minDistillationError_le_of_mem IsBipartiteFiniteRoundLOCC τ
    (isBipartiteFiniteRoundLOCC_toSeparableOperation D hDTP)

end QuantumCircuit
