/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
import QICLean.Channel.Entanglement.BellBasis
import QICLean.Circuit.Model.LOCCRecurrence

/-!
# One-way bilateral Bell hashing circuits (BDSW 1996)

This module constructs the one-way bilateral parity-check hashing protocol of
Bennett, DiVincenzo, Smolin, and Wootters (*Mixed-state entanglement and quantum error
correction*, Phys. Rev. A 54, 3824, 1996, Section III.B.2) on QICLean's canonical
finite-round adaptive bipartite LOCC circuit model `Circuit (Geometry.sites Bool) KrausGate`.

Each parity check `s : Fin (m + 1) → BellBit` is realized by a single trace-preserving
onsite bipartite layer combining `cliffordTensor`, `cnotMatrix`, and `measZAt` from
`QICLean.Channel.Entanglement.BellBasis`. Composing `r` checks with classical feed-forward and a
final local Pauli correction yields an adaptive finite-round LOCC circuit that maps every
`m + r`-copy Bell basis projector `bellTensorProj x` deterministically to
`bellTensorProj (bellStrAdd (hashResidual sched x) (decode (hashSyndrome sched x)))`,
together with the exact combinatorial collision bound `≤ 2 ^ (-r)` averaged over all schedules.

## Main definitions

* `QuantumCircuit.stepState`, `QuantumCircuit.HashSchedule`, `QuantumCircuit.hashSyndrome`,
  `QuantumCircuit.hashResidual` — sequences of `r` bilateral parity checks and their
  deterministic syndrome and residual state.
* `QuantumCircuit.hashingCircuit` — adaptive finite-round bipartite LOCC hashing circuit on
  `Circuit (Geometry.sites Bool) KrausGate`.

## Main results

* `QuantumCircuit.forall_isTP_hashingCircuit` — `hashingCircuit` is locally trace-preserving.
* `QuantumCircuit.toSeparableOperation_map_hashingCircuit_bellTensorProj` — exact deterministic
  action of `hashingCircuit` on every Bell tensor projector.
* `QuantumCircuit.card_hash_collision_le` — combinatorial averaging bound showing that at most
  a `2 ^ (-r)` fraction of schedules collide two strings with distinct residual states.
-/

open Matrix ManyBody QuantumInfo
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace QuantumCircuit

/-! ## Section 1: Final local Pauli correction and one-step parity-check layer -/

/-- One-round local unitary circuit applying `pauliTensor c` on Alice and `1` on Bob. -/
private def pauliCorrectionCircuit {m : ℕ} (c : Fin m → BellBit) :
    Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin m → Fin 2) (Fin m → Fin 2))
      (bipartiteBasis (Fin m → Fin 2) (Fin m → Fin 2)) :=
  Circuit.ofLayer (bipartiteOnsiteLayer
    (KrausFamily.single (pauliTensor c))
    (KrausFamily.single (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)))

private theorem forall_isTP_pauliCorrectionCircuit {m : ℕ} (c : Fin m → BellBit) :
    (pauliCorrectionCircuit c).Forall KrausGate.ev KrausFamily.IsTP := by
  refine ⟨forall_isTP_bipartiteOnsiteLayer ?_ ?_, fun _ ↦ trivial⟩
  · rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    exact pauliTensor_conjTranspose_mul_self c
  · exact (KrausFamily.isUnitary_single (one_mem _)).isTP

private theorem toSeparableOperation_map_pauliCorrectionCircuit {m : ℕ}
    (c x : Fin m → BellBit) :
    ((pauliCorrectionCircuit c).toSeparableOperation KrausGate.ev).map (bellTensorProj x) =
      bellTensorProj (bellStrAdd x c) := by
  let L := bipartiteOnsiteLayer
    (KrausFamily.single (pauliTensor c))
    (KrausFamily.single (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ))
  let e : (pauliCorrectionCircuit c).Index ≃ Unit :=
    ((Equiv.sigmaEquivProd L.Index PUnit).trans (Equiv.prodPUnit L.Index)).trans
      ((bipartiteOnsiteIndexEquiv _ _).trans (Equiv.prodPUnit Unit))
  let q0 : (pauliCorrectionCircuit c).Index := e.symm ()
  rw [SeparableOperation.map_apply]
  change ∑ q : (pauliCorrectionCircuit c).Index, _ = _
  rw [Finset.sum_eq_single q0]
  · have hA : ((pauliCorrectionCircuit c).partyKraus KrausGate.ev q0 false :
        Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) = pauliTensor c := by
      change (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) *
        L.siteKraus KrausGate.ev q0.1 false = _
      rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_false]
      rfl
    have hB : ((pauliCorrectionCircuit c).partyKraus KrausGate.ev q0 true :
        Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) = 1 := by
      change (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) *
        L.siteKraus KrausGate.ev q0.1 true = _
      rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_true]
      rfl
    change (((pauliCorrectionCircuit c).partyKraus KrausGate.ev q0 false :
          Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) ⊗ₖ
        ((pauliCorrectionCircuit c).partyKraus KrausGate.ev q0 true :
          Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)) * bellTensorProj x *
        (((pauliCorrectionCircuit c).partyKraus KrausGate.ev q0 false :
          Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) ⊗ₖ
        ((pauliCorrectionCircuit c).partyKraus KrausGate.ev q0 true :
          Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ))ᴴ = _
    rw [hA, hB, bellTensorProj, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.vecMul_conjTranspose, star_star, pauliTensor_mulVec_bellTensorVec]
    ext p q
    simp only [bellTensorProj, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, star_mul', star_prod, star_zSign]
    have hsq : (∏ j : Fin m, zSign ((x j).1 && (c j).2)) *
        (∏ j : Fin m, zSign ((x j).1 && (c j).2)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      simp [zSign_mul_self]
    calc (∏ j, zSign ((x j).1 && (c j).2)) * bellTensorVec (bellStrAdd x c) p *
          ((∏ j, zSign ((x j).1 && (c j).2)) * star (bellTensorVec (bellStrAdd x c) q))
        = ((∏ j, zSign ((x j).1 && (c j).2)) * (∏ j, zSign ((x j).1 && (c j).2))) *
            (bellTensorVec (bellStrAdd x c) p * star (bellTensorVec (bellStrAdd x c) q)) := by
            ring
      _ = bellTensorVec (bellStrAdd x c) p * star (bellTensorVec (bellStrAdd x c) q) := by
            rw [hsq, one_mul]
  · intro q _ hq
    exact absurd (e.injective (Subsingleton.elim (e q) (e q0))) hq
  · simp

/-- Deterministic residual Bell string on `m` pairs after one parity check `s`. -/
def stepState {m : ℕ} (s x : Fin (m + 1) → BellBit) : Fin m → BellBit :=
  fun i ↦ cnotAction s (fun j ↦ cliffordAction (s j) (x j)) ((hashPivot s).succAbove i)

/-- Classical parity bit extracted from measurement outcomes `(a, b)` for check `s`. -/
private def parityBit {m : ℕ} (s : Fin (m + 1) → BellBit) (a b : Fin 2) : Bool :=
  if s = fun _ ↦ (false, false) then false else xor (fin2ToBool a) (fin2ToBool b)

private theorem cnotAction_pivot_snd_eq_bellDot {m : ℕ} {s : Fin (m + 1) → BellBit}
    (hs : s ≠ fun _ ↦ (false, false)) (x : Fin (m + 1) → BellBit) :
    (cnotAction s (fun j ↦ cliffordAction (s j) (x j)) (hashPivot s)).2 = bellDot s x := by
  simp only [cnotAction, ↓reduceIte, bellDot]
  rw [cliffordAction_snd_of_ne_zero (hashPivot_spec_of_ne_zero hs),
    ← bitParity_erase (Finset.mem_univ (hashPivot s))]
  congr 1
  have hact_sub :
      (Finset.univ.filter fun i : Fin (m + 1) ↦ i ≠ hashPivot s ∧ s i ≠ (false, false)) ⊆
        Finset.univ.erase (hashPivot s) := fun i hi ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.1, Finset.mem_univ i⟩
  rw [← bitParity_subset hact_sub]
  · exact bitParity_congr rfl fun i hi ↦
      cliffordAction_snd_of_ne_zero (Finset.mem_filter.mp hi).2.2 (x i)
  · intro i hi hni
    have hs0 : s i = (false, false) := by
      by_contra hne
      exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.ne_of_mem_erase hi, hne⟩)
    simp [hs0]

private noncomputable def parityAliceFamily {m : ℕ} (s : Fin (m + 1) → BellBit) :
    KrausFamily (Fin (m + 1) → Fin 2) (Fin m → Fin 2) where
  Index := Fin 2
  op a := measZAt (hashPivot s) a * cnotMatrix s * cliffordTensor s

private noncomputable def parityBobFamily {m : ℕ} (s : Fin (m + 1) → BellBit) :
    KrausFamily (Fin (m + 1) → Fin 2) (Fin m → Fin 2) where
  Index := Fin 2
  op b := measZAt (hashPivot s) b * cnotMatrix s * (cliffordTensor s).map star

private theorem isTP_parityAliceFamily {m : ℕ} (s : Fin (m + 1) → BellBit) :
    (parityAliceFamily s).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change (∑ a : Fin 2,
    (measZAt (hashPivot s) a * cnotMatrix s * cliffordTensor s)ᴴ *
      (measZAt (hashPivot s) a * cnotMatrix s * cliffordTensor s)) = 1
  have hterm : ∀ a : Fin 2,
      (measZAt (hashPivot s) a * cnotMatrix s * cliffordTensor s)ᴴ *
        (measZAt (hashPivot s) a * cnotMatrix s * cliffordTensor s) =
      (cliffordTensor s)ᴴ * ((cnotMatrix s)ᴴ *
        (((measZAt (hashPivot s) a)ᴴ * measZAt (hashPivot s) a) * cnotMatrix s)) *
        cliffordTensor s := by
    intro a; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.mul_sum, ← Matrix.sum_mul,
    sum_measZAt_conjTranspose_mul_self, Matrix.one_mul,
    cnotMatrix_conjTranspose_mul_self, Matrix.mul_one,
    cliffordTensor_conjTranspose_mul_self]

private theorem isTP_parityBobFamily {m : ℕ} (s : Fin (m + 1) → BellBit) :
    (parityBobFamily s).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change (∑ b : Fin 2,
    (measZAt (hashPivot s) b * cnotMatrix s * (cliffordTensor s).map star)ᴴ *
      (measZAt (hashPivot s) b * cnotMatrix s * (cliffordTensor s).map star)) = 1
  have hterm : ∀ b : Fin 2,
      (measZAt (hashPivot s) b * cnotMatrix s * (cliffordTensor s).map star)ᴴ *
        (measZAt (hashPivot s) b * cnotMatrix s * (cliffordTensor s).map star) =
      ((cliffordTensor s).map star)ᴴ * ((cnotMatrix s)ᴴ *
        (((measZAt (hashPivot s) b)ᴴ * measZAt (hashPivot s) b) * cnotMatrix s)) *
        (cliffordTensor s).map star := by
    intro b; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.mul_sum, ← Matrix.sum_mul,
    sum_measZAt_conjTranspose_mul_self, Matrix.one_mul,
    cnotMatrix_conjTranspose_mul_self, Matrix.mul_one,
    cliffordTensor_map_star_conjTranspose_mul_self]

/-- Single trace-preserving onsite bipartite LOCC layer measuring parity check `s`. -/
private noncomputable def parityLayer {m : ℕ} (s : Fin (m + 1) → BellBit) :
    Layer (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin (m + 1) → Fin 2) (Fin (m + 1) → Fin 2))
      (bipartiteBasis (Fin m → Fin 2) (Fin m → Fin 2)) :=
  bipartiteOnsiteLayer (parityAliceFamily s) (parityBobFamily s)

private theorem parityLayer_branch_bellTensorProj {m : ℕ}
    (s x : Fin (m + 1) → BellBit) (a b : Fin 2) :
    ((parityAliceFamily s).op a ⊗ₖ (parityBobFamily s).op b) * bellTensorProj x *
        ((parityAliceFamily s).op a ⊗ₖ (parityBobFamily s).op b)ᴴ =
      if xor (fin2ToBool a) (fin2ToBool b) =
          (cnotAction s (fun j ↦ cliffordAction (s j) (x j)) (hashPivot s)).2 then
        (2 : ℂ)⁻¹ • bellTensorProj (stepState s x)
      else 0 := by
  have hOp : ((parityAliceFamily s).op a ⊗ₖ (parityBobFamily s).op b) =
      (measZAt (hashPivot s) a ⊗ₖ measZAt (hashPivot s) b) *
        ((cnotMatrix s ⊗ₖ cnotMatrix s) *
          (cliffordTensor s ⊗ₖ (cliffordTensor s).map star)) := by
    simp only [parityAliceFamily, parityBobFamily, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc]
  rw [hOp, bellTensorProj, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose,
    star_star, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cliffordTensor_mulVec_bellTensorVec,
    Matrix.mulVec_smul, cnotMatrix_mulVec_bellTensorVec, Matrix.mulVec_smul,
    measZAt_mulVec_bellTensorVec]
  set z := cnotAction s (fun j ↦ cliffordAction (s j) (x j))
  by_cases h : xor (fin2ToBool a) (fin2ToBool b) = (z (hashPivot s)).2
  · simp only [h, ↓reduceIte, smul_smul]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hph : (∏ j : Fin (m + 1), cliffordPhase (s j) (x j)) *
        star (∏ j : Fin (m + 1), cliffordPhase (s j) (x j)) = 1 := by
      rw [star_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ ↦ cliffordPhase_mul_star (s j) (x j)
    set α : ℂ := (∏ j : Fin (m + 1), cliffordPhase (s j) (x j)) *
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * zSign ((z (hashPivot s)).1 && fin2ToBool a))
    have hα : α * star α = (2 : ℂ)⁻¹ := by
      dsimp only [α]
      have hconj : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [star_mul, star_mul, star_zSign, hconj]
      calc _ = ((∏ j, cliffordPhase (s j) (x j)) * star (∏ j, cliffordPhase (s j) (x j))) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (zSign ((z (hashPivot s)).1 && fin2ToBool a) *
                zSign ((z (hashPivot s)).1 && fin2ToBool a)) := by ring
        _ = (2 : ℂ)⁻¹ := by rw [hph, hsq2, zSign_mul_self, one_mul, mul_one]
    ext p q
    simp only [bellTensorProj, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, star_mul]
    rw [← hα]
    have hst : (fun i : Fin m ↦ z ((hashPivot s).succAbove i)) = stepState s x := rfl
    rw [hst]
    ring
  · simp only [h, ↓reduceIte, smul_zero, star_zero]
    ext p q
    simp [Matrix.vecMulVec_apply]

/-! ## Section 2: Adaptive `hashingCircuit` and deterministic Bell-state action -/

/-- Schedule of `r` bilateral parity checks reducing `m + r` Bell pairs to `m` Bell pairs. -/
inductive HashSchedule (m : ℕ) : ℕ → Type
  | nil : HashSchedule m 0
  | cons {r : ℕ} (s : Fin (m + r + 1) → BellBit) (rest : HashSchedule m r) :
      HashSchedule m (r + 1)

private def hashScheduleSuccEquiv (m r : ℕ) :
    HashSchedule m (r + 1) ≃ (Fin (m + r + 1) → BellBit) × HashSchedule m r where
  toFun
    | .cons s rest => (s, rest)
  invFun p := .cons p.1 p.2
  left_inv
    | .cons _ _ => rfl
  right_inv _ := rfl

private def hashScheduleZeroEquiv (m : ℕ) : HashSchedule m 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .nil
  left_inv
    | .nil => rfl
  right_inv _ := rfl

instance instFintypeHashSchedule (m : ℕ) : ∀ r : ℕ, Fintype (HashSchedule m r)
  | 0 => Fintype.ofEquiv Unit (hashScheduleZeroEquiv m).symm
  | r + 1 =>
      let _ := instFintypeHashSchedule m r
      Fintype.ofEquiv ((Fin (m + r + 1) → BellBit) × HashSchedule m r)
        (hashScheduleSuccEquiv m r).symm

/-- `r`-bit classical parity syndrome produced by schedule `sched` on Bell string `x`. -/
def hashSyndrome {m r : ℕ} :
    HashSchedule m r → (Fin (m + r) → BellBit) → (Fin r → Bool)
  | .nil, _ => Fin.elim0
  | .cons s rest, x => Fin.cons (bellDot s x) (hashSyndrome rest (stepState s x))

/-- Deterministic residual `m`-pair Bell string after running schedule `sched` on `x`. -/
def hashResidual {m r : ℕ} :
    HashSchedule m r → (Fin (m + r) → BellBit) → (Fin m → BellBit)
  | .nil, x => x
  | .cons s rest, x => hashResidual rest (stepState s x)

/-- Adaptive finite-round bipartite LOCC circuit implementing BDSW one-way Bell hashing for
schedule `sched` and classical decoder `decode`. -/
noncomputable def hashingCircuit {m r : ℕ} :
    (sched : HashSchedule m r) →
    ((Fin r → Bool) → (Fin m → BellBit)) →
    Circuit (Geometry.sites Bool) KrausGate
      (bipartiteBasis (Fin (m + r) → Fin 2) (Fin (m + r) → Fin 2))
      (bipartiteBasis (Fin m → Fin 2) (Fin m → Fin 2))
  | .nil, decode => pauliCorrectionCircuit (decode Fin.elim0)
  | .cons s rest, decode =>
      (Circuit.ofLayer (parityLayer s)).append fun q ↦
        let ab := bipartiteOnsiteIndexEquiv (parityAliceFamily s) (parityBobFamily s) q.1
        hashingCircuit rest (fun syn ↦ decode (Fin.cons (parityBit s ab.1 ab.2) syn))

theorem forall_isTP_hashingCircuit {m r : ℕ} (sched : HashSchedule m r)
    (decode : (Fin r → Bool) → (Fin m → BellBit)) :
    (hashingCircuit sched decode).Forall KrausGate.ev KrausFamily.IsTP := by
  induction sched with
  | nil => exact forall_isTP_pauliCorrectionCircuit _
  | cons s rest ih =>
      have hLayer : (Circuit.ofLayer (parityLayer s)).Forall KrausGate.ev KrausFamily.IsTP :=
        ⟨forall_isTP_bipartiteOnsiteLayer (isTP_parityAliceFamily s)
          (isTP_parityBobFamily s), fun _ ↦ trivial⟩
      exact hLayer.append KrausGate.ev fun _ ↦ ih _

/-- **Exact deterministic action of `hashingCircuit` on every Bell tensor projector:**
for every `x : Fin (m + r) → BellBit`, `hashingCircuit sched decode` maps `bellTensorProj x` to
`bellTensorProj (bellStrAdd (hashResidual sched x) (decode (hashSyndrome sched x)))`. -/
theorem toSeparableOperation_map_hashingCircuit_bellTensorProj {m r : ℕ}
    (sched : HashSchedule m r)
    (decode : (Fin r → Bool) → (Fin m → BellBit))
    (x : Fin (m + r) → BellBit) :
    ((hashingCircuit sched decode).toSeparableOperation KrausGate.ev).map (bellTensorProj x) =
      bellTensorProj (bellStrAdd (hashResidual sched x) (decode (hashSyndrome sched x))) := by
  induction sched with
  | nil =>
      exact toSeparableOperation_map_pauliCorrectionCircuit (decode Fin.elim0) x
  | cons s rest ih =>
      dsimp only [hashingCircuit, hashResidual, hashSyndrome, parityLayer]
      rw [toSeparableOperation_map_append]
      let L := bipartiteOnsiteLayer (parityAliceFamily s) (parityBobFamily s)
      let eL := bipartiteOnsiteIndexEquiv (parityAliceFamily s) (parityBobFamily s)
      change (∑ q : Σ _i : L.Index, PUnit, _) = _
      rw [Fintype.sum_sigma]
      simp only [Fintype.sum_unique]
      rw [← eL.symm.sum_comp, Fintype.sum_prod_type]
      set v : Bool := (cnotAction s (fun j ↦ cliffordAction (s j) (x j)) (hashPivot s)).2
      have hbranch : ∀ a b : Fin 2,
          ((hashingCircuit rest fun syn ↦
              decode (Fin.cons (parityBit s (eL (eL.symm (a, b))).1 (eL (eL.symm (a, b))).2)
                syn)).toSeparableOperation KrausGate.ev).map
            ((((Circuit.ofLayer L).partyKraus KrausGate.ev ⟨eL.symm (a, b), ()⟩ false :
                  Matrix (Fin _ → Fin 2) (Fin _ → Fin 2) ℂ) ⊗ₖ
                ((Circuit.ofLayer L).partyKraus KrausGate.ev ⟨eL.symm (a, b), ()⟩ true :
                  Matrix (Fin _ → Fin 2) (Fin _ → Fin 2) ℂ)) *
              bellTensorProj x *
              (((Circuit.ofLayer L).partyKraus KrausGate.ev ⟨eL.symm (a, b), ()⟩ false :
                  Matrix (Fin _ → Fin 2) (Fin _ → Fin 2) ℂ) ⊗ₖ
                ((Circuit.ofLayer L).partyKraus KrausGate.ev ⟨eL.symm (a, b), ()⟩ true :
                  Matrix (Fin _ → Fin 2) (Fin _ → Fin 2) ℂ))ᴴ) =
          if xor (fin2ToBool a) (fin2ToBool b) = v then
            (2 : ℂ)⁻¹ •
              bellTensorProj (bellStrAdd (hashResidual rest (stepState s x))
                (decode (Fin.cons (bellDot s x) (hashSyndrome rest (stepState s x)))))
          else 0 := by
        intro a b
        have hA : ((Circuit.ofLayer L).partyKraus KrausGate.ev ⟨eL.symm (a, b), ()⟩ false :
            Matrix (Fin _ → Fin 2) (Fin _ → Fin 2) ℂ) = (parityAliceFamily s).op a := by
          change (1 : Matrix (Fin _ → Fin 2) (Fin _ → Fin 2) ℂ) *
            L.siteKraus KrausGate.ev (eL.symm (a, b)) false = _
          rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_false]
          simp [eL]
        have hB : ((Circuit.ofLayer L).partyKraus KrausGate.ev ⟨eL.symm (a, b), ()⟩ true :
            Matrix (Fin _ → Fin 2) (Fin _ → Fin 2) ℂ) = (parityBobFamily s).op b := by
          change (1 : Matrix (Fin _ → Fin 2) (Fin _ → Fin 2) ℂ) *
            L.siteKraus KrausGate.ev (eL.symm (a, b)) true = _
          rw [Matrix.one_mul, siteKraus_bipartiteOnsiteLayer_true]
          simp [eL]
        rw [hA, hB, parityLayer_branch_bellTensorProj]
        simp only [Equiv.apply_symm_apply]
        by_cases h : xor (fin2ToBool a) (fin2ToBool b) = v
        · simp only [v] at h ⊢
          simp only [h, ↓reduceIte, LinearMap.map_smul]
          have hbit : parityBit s a b = bellDot s x := by
            by_cases hs : s = fun _ ↦ (false, false)
            · subst hs; simp [parityBit, bellDot, bitParity]
            · simp only [parityBit, hs, ↓reduceIte]
              rw [h, ← cnotAction_pivot_snd_eq_bellDot hs x]
          rw [hbit, ih]
        · simp only [v] at h ⊢
          simp only [h, ↓reduceIte, map_zero]
      refine Eq.trans (Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ hbranch a b) ?_
      change (∑ a : Fin 2, ∑ b : Fin 2, _) = _
      cases v <;>
        simp [Fin.sum_univ_two, ← add_smul] <;> norm_num

/-! ## Section 3: Combinatorial collision bound over all schedules -/

private theorem card_bellDot_eq_false_of_ne_zero {n : ℕ} {d : Fin n → BellBit}
    (hd : d ≠ fun _ ↦ (false, false)) :
    2 * (Finset.univ.filter fun s : Fin n → BellBit ↦ bellDot s d = false).card =
      Fintype.card (Fin n → BellBit) := by
  have hex : ∃ j : Fin n, d j ≠ (false, false) := by
    by_contra hno
    push Not at hno
    exact hd (funext hno)
  obtain ⟨j0, hj0⟩ := hex
  let flipBit : BellBit := if (d j0).1 then (true, false) else (false, true)
  have hflip_dot : xor (flipBit.1 && (d j0).1) (flipBit.2 && (d j0).2) = true := by
    dsimp only [flipBit]
    rcases hdj : d j0 with ⟨u, v⟩
    rw [hdj] at hj0
    cases u <;> cases v <;> simp_all
  let flip : (Fin n → BellBit) → (Fin n → BellBit) :=
    fun s ↦ Function.update s j0 (bellBitAdd (s j0) flipBit)
  have hflip_dot_all : ∀ s, bellDot (flip s) d = !(bellDot s d) := by
    intro s
    simp only [bellDot]
    rw [← bitParity_erase (Finset.mem_univ j0), ← bitParity_erase (Finset.mem_univ j0)]
    have hrest :
        bitParity (Finset.univ.erase j0)
          (fun j ↦ xor ((flip s j).1 && (d j).1) ((flip s j).2 && (d j).2)) =
        bitParity (Finset.univ.erase j0)
          (fun j ↦ xor ((s j).1 && (d j).1) ((s j).2 && (d j).2)) :=
      bitParity_congr rfl fun j hj ↦ by simp [flip, Finset.ne_of_mem_erase hj]
    rw [hrest]
    simp only [flip, Function.update_self, bellBitAdd]
    have hstep :
        xor (xor (s j0).1 flipBit.1 && (d j0).1) (xor (s j0).2 flipBit.2 && (d j0).2) =
        xor (xor ((s j0).1 && (d j0).1) ((s j0).2 && (d j0).2))
          (xor (flipBit.1 && (d j0).1) (flipBit.2 && (d j0).2)) := by
      cases (s j0).1 <;> cases (s j0).2 <;> cases flipBit.1 <;> cases flipBit.2 <;>
        cases (d j0).1 <;> cases (d j0).2 <;> rfl
    rw [hstep, hflip_dot]
    cases xor ((s j0).1 && (d j0).1) ((s j0).2 && (d j0).2) <;>
      cases bitParity (Finset.univ.erase j0)
        (fun j ↦ xor ((s j).1 && (d j).1) ((s j).2 && (d j).2)) <;> rfl
  have hflip_inv : Function.Involutive flip := by
    intro s
    funext j
    by_cases hj : j = j0
    · subst hj
      simp only [flip, Function.update_self, bellBitAdd]
      rcases s j with ⟨a, b⟩
      cases a <;> cases b <;> cases flipBit.1 <;> cases flipBit.2 <;> rfl
    · simp [flip, hj]
  have hcard_eq :
      (Finset.univ.filter fun s : Fin n → BellBit ↦ bellDot s d = false).card =
        (Finset.univ.filter fun s : Fin n → BellBit ↦ bellDot s d ≠ false).card := by
    refine Finset.card_bij (fun s _ ↦ flip s) ?_ ?_ ?_
    · intro s hs
      have h0 : bellDot s d = false := (Finset.mem_filter.mp hs).2
      simp [Finset.mem_filter, hflip_dot_all, h0]
    · intro s1 _ s2 _ h
      have := congrArg flip h
      rwa [hflip_inv s1, hflip_inv s2] at this
    · intro t ht
      refine ⟨flip t, ?_, hflip_inv t⟩
      have hne : bellDot t d ≠ false := (Finset.mem_filter.mp ht).2
      have h1 : bellDot t d = true := by cases h : bellDot t d <;> simp_all
      simp [Finset.mem_filter, hflip_dot_all, h1]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → BellBit))) (p := fun s ↦ bellDot s d = false)
  rw [← hcard_eq, Finset.card_univ] at htot
  omega

/-- **Combinatorial collision bound for BDSW one-way Bell hashing:**
for any two input strings `x, y : Fin (m + r) → BellBit`, the number of `r`-step schedules
producing the same syndrome on `x` and `y` while leaving distinct residual states is at most
`card (HashSchedule m r) / 2 ^ r`. -/
theorem card_hash_collision_le {m r : ℕ} (x y : Fin (m + r) → BellBit) :
    2 ^ r * (Finset.univ.filter fun sched : HashSchedule m r ↦
        hashSyndrome sched x = hashSyndrome sched y ∧
          hashResidual sched x ≠ hashResidual sched y).card ≤
      Fintype.card (HashSchedule m r) := by
  induction r with
  | zero =>
      simp only [pow_zero, one_mul]
      exact Finset.card_le_univ _
  | succ r ih =>
      by_cases hxy : x = y
      · subst hxy
        simp
      · let d : Fin (m + r + 1) → BellBit := bellStrAdd x y
        have hd : d ≠ fun _ ↦ (false, false) := by
          intro h0
          apply hxy
          funext j
          have hj := congrFun h0 j
          rcases hx : x j with ⟨xu, xv⟩
          rcases hy : y j with ⟨yu, yv⟩
          simp only [d, bellStrAdd, bellBitAdd, hx, hy, Prod.mk.injEq] at hj
          cases xu <;> cases xv <;> cases yu <;> cases yv <;> simp_all
        let badS : Finset (Fin (m + r + 1) → BellBit) :=
          Finset.univ.filter fun s ↦ bellDot s d = false
        have hdot_iff : ∀ s : Fin (m + r + 1) → BellBit,
            bellDot s x = bellDot s y ↔ bellDot s d = false := by
          intro s
          have hsub : bellDot s d = xor (bellDot s x) (bellDot s y) := by
            simp only [bellDot, d, bellStrAdd, bellBitAdd]
            rw [← bitParity_xor]
            refine bitParity_congr rfl fun j _ ↦ ?_
            cases (s j).1 <;> cases (s j).2 <;> cases (x j).1 <;> cases (x j).2 <;>
              cases (y j).1 <;> cases (y j).2 <;> rfl
          rw [hsub]
          cases bellDot s x <;> cases bellDot s y <;> decide
        let badTail (s : Fin (m + r + 1) → BellBit) : Finset (HashSchedule m r) :=
          Finset.univ.filter fun rest ↦
            hashSyndrome rest (stepState s x) = hashSyndrome rest (stepState s y) ∧
              hashResidual rest (stepState s x) ≠ hashResidual rest (stepState s y)
        have hcard_le :
            (Finset.univ.filter fun sched : HashSchedule m (r + 1) ↦
                hashSyndrome sched x = hashSyndrome sched y ∧
                  hashResidual sched x ≠ hashResidual sched y).card ≤
              ∑ s ∈ badS, (badTail s).card := by
          rw [← Finset.card_sigma]
          let f : HashSchedule m (r + 1) →
              Σ _ : Fin (m + r + 1) → BellBit, HashSchedule m r := fun sched ↦
            match sched with
            | .cons s rest => ⟨s, rest⟩
          refine Finset.card_le_card_of_injOn f ?_ ?_
          · intro sched hsched
            cases sched with
            | cons s rest =>
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                  hashSyndrome, hashResidual] at hsched
                have hhead : bellDot s x = bellDot s y := by
                  have := congrFun hsched.1 0
                  simpa using this
                have htail : hashSyndrome rest (stepState s x) =
                    hashSyndrome rest (stepState s y) := by
                  funext i
                  have := congrFun hsched.1 i.succ
                  simpa using this
                simp only [f, Finset.mem_coe, Finset.mem_sigma, badS, badTail, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                exact ⟨(hdot_iff s).mp hhead, htail, hsched.2⟩
          · intro a _ b _ hab
            cases a with
            | cons s1 r1 =>
              cases b with
              | cons s2 r2 =>
                simp only [f, Sigma.mk.inj_iff] at hab
                rcases hab with ⟨rfl, hr⟩
                rw [eq_of_heq hr]
        have hsum_bound :
            2 ^ r * (∑ s ∈ badS, (badTail s).card) ≤
              badS.card * Fintype.card (HashSchedule m r) := by
          rw [Finset.mul_sum]
          calc ∑ s ∈ badS, 2 ^ r * (badTail s).card
              ≤ ∑ _s ∈ badS, Fintype.card (HashSchedule m r) :=
                Finset.sum_le_sum fun s _ ↦ ih (stepState s x) (stepState s y)
            _ = badS.card * Fintype.card (HashSchedule m r) := by simp
        have hhalf : 2 * badS.card = Fintype.card (Fin (m + r + 1) → BellBit) :=
          card_bellDot_eq_false_of_ne_zero hd
        have htot :
            Fintype.card (HashSchedule m (r + 1)) =
              Fintype.card (Fin (m + r + 1) → BellBit) * Fintype.card (HashSchedule m r) := by
          rw [Fintype.card_congr (hashScheduleSuccEquiv m r), Fintype.card_prod]
        rw [htot, ← hhalf]
        calc 2 ^ (r + 1) * (Finset.univ.filter fun sched : HashSchedule m (r + 1) ↦
                hashSyndrome sched x = hashSyndrome sched y ∧
                  hashResidual sched x ≠ hashResidual sched y).card
            ≤ 2 ^ (r + 1) * ∑ s ∈ badS, (badTail s).card :=
                Nat.mul_le_mul_left _ hcard_le
          _ = 2 * (2 ^ r * ∑ s ∈ badS, (badTail s).card) := by ring
          _ ≤ 2 * (badS.card * Fintype.card (HashSchedule m r)) :=
                Nat.mul_le_mul_left 2 hsum_bound
          _ = 2 * badS.card * Fintype.card (HashSchedule m r) := by ring

end QuantumCircuit
