/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.QubitRecurrence

/-!
# Two-qubit Bell basis, bilateral Clifford/CNOT operators, and Z-measurement Kraus families

This module provides the party-major multi-pair Bell basis (`bellVec`, `bellProj`,
`bellTensorVec`, `bellTensorProj`) together with the elementary local unitary and measurement
operators used in one-way bilateral Bell hashing (Bennett–DiVincenzo–Smolin–Wootters 1996):

* `QuantumInfo.bellPauli` and `QuantumInfo.pauliTensor` — local Pauli corrections shifting
  `bellTensorProj x` to `bellTensorProj (bellVecAdd x c)`.
* `QuantumInfo.extractClifford` and `QuantumInfo.cliffordTensor` — single-qubit Cliffords
  `{I, H, H S}` extracting any nonzero parity functional `s · b` into the second Bell bit.
* `QuantumInfo.cnotMatrix` — real permutation unitary realizing bilateral CNOT fan-in onto a
  pivot coordinate.
* `QuantumInfo.measZAt` — computational-basis Z-measurement Kraus operators on the pivot qubit.

## Main results

* `QuantumInfo.isotropicState2_eq_sum_bellProj` and
  `QuantumInfo.bipartiteCopies_isotropicState2_eq_sum_bellTensorProj` — Bell-diagonal expansion
  of `n` copies of `isotropicState2 f`.
* `QuantumInfo.pauliTensor_mulVec_bellTensorVec`, `QuantumInfo.cliffordTensor_mulVec_bellTensorVec`,
  `QuantumInfo.cnotMatrix_mulVec_bellTensorVec`, and `QuantumInfo.measZAt_mulVec_bellTensorVec` —
  exact action of the local hashing primitives on every Bell basis ket.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

namespace QuantumInfo

/-! ## Section 1: Boolean parity arithmetic and Bell basis -/

/-- Two-bit label `(u, v) : Bool × Bool` indexing the four Bell states `(Z^u X^v ⊗ I) |Ω₂⟩`. -/
abbrev BellBit := Bool × Bool

/-- Bitwise XOR addition on `BellBit`. -/
def bellBitAdd (a b : BellBit) : BellBit :=
  (xor a.1 b.1, xor a.2 b.2)

/-- Coordinatewise XOR addition on `n`-pair Bell strings. -/
def bellStrAdd {n : ℕ} (x y : Fin n → BellBit) : Fin n → BellBit :=
  fun j ↦ bellBitAdd (x j) (y j)

/-- Conversion `Fin 2 → Bool` sending `0 ↦ false` and `1 ↦ true`. -/
def fin2ToBool (a : Fin 2) : Bool := a == 1

/-- Conversion `Bool → Fin 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

@[simp] theorem fin2ToBool_zero : fin2ToBool 0 = false := rfl
@[simp] theorem fin2ToBool_one : fin2ToBool 1 = true := rfl
@[simp] theorem boolToFin2_false : boolToFin2 false = 0 := rfl
@[simp] theorem boolToFin2_true : boolToFin2 true = 1 := rfl

@[simp] theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

@[simp] theorem boolToFin2_fin2ToBool (a : Fin 2) : boolToFin2 (fin2ToBool a) = a := by
  fin_cases a <;> rfl

/-- Multiplicative sign `(-1)^b` for `b : Bool`. -/
def zSign (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem zSign_false : zSign false = 1 := rfl
@[simp] theorem zSign_true : zSign true = -1 := rfl

theorem zSign_xor (a b : Bool) : zSign (xor a b) = zSign a * zSign b := by
  cases a <;> cases b <;> simp [zSign]

theorem zSign_mul_self (a : Bool) : zSign a * zSign a = 1 := by
  cases a <;> simp [zSign]

@[simp] theorem star_zSign (a : Bool) : star (zSign a) = zSign a := by
  cases a <;> simp [zSign]

/-- XOR parity of a Boolean-valued function over a `Finset`. -/
def bitParity {ι : Type*} (s : Finset ι) (f : ι → Bool) : Bool :=
  decide ((s.filter fun i ↦ f i = true).card % 2 = 1)

@[simp] theorem bitParity_empty {ι : Type*} (f : ι → Bool) :
    bitParity (∅ : Finset ι) f = false := by
  simp [bitParity]

theorem bitParity_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (f : ι → Bool) :
    bitParity (insert a s) f = xor (f a) (bitParity s f) := by
  simp only [bitParity, Finset.filter_insert]
  cases hfa : f a
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
  · simp only [↓reduceIte, Bool.true_xor]
    have ha' : a ∉ s.filter (fun i ↦ f i = true) := fun h ↦ ha (Finset.mem_filter.mp h).1
    rw [Finset.card_insert_of_notMem ha']
    set k := (s.filter fun i ↦ f i = true).card
    by_cases hk : k % 2 = 1
    · have hk' : (k + 1) % 2 ≠ 1 := by omega
      simp [hk, hk']
    · have hk' : (k + 1) % 2 = 1 := by omega
      simp [hk, hk']

theorem bitParity_congr {ι : Type*} {s t : Finset ι} (hst : s = t) {f g : ι → Bool}
    (hfg : ∀ i ∈ t, f i = g i) : bitParity s f = bitParity t g := by
  subst hst
  have hf : (s.filter fun i ↦ f i = true) = (s.filter fun i ↦ g i = true) :=
    Finset.filter_congr fun i hi ↦ by rw [hfg i hi]
  simp only [bitParity, hf]

theorem bitParity_xor {ι : Type*} (s : Finset ι) (f g : ι → Bool) :
    bitParity s (fun i ↦ xor (f i) (g i)) = xor (bitParity s f) (bitParity s g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [bitParity_insert ha, bitParity_insert ha, bitParity_insert ha, ih]
      cases f a <;> cases g a <;> cases bitParity s f <;> cases bitParity s g <;> rfl

theorem bitParity_and_left {ι : Type*} (s : Finset ι) (c : Bool) (f : ι → Bool) :
    bitParity s (fun i ↦ c && f i) = (c && bitParity s f) := by
  cases c
  · simp [bitParity]
  · simp [bitParity]

theorem bitParity_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) {f : ι → Bool}
    (hzero : ∀ i ∈ t, i ∉ s → f i = false) : bitParity s f = bitParity t f := by
  have hf : (s.filter fun i ↦ f i = true) = (t.filter fun i ↦ f i = true) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · exact fun ⟨hi, hf⟩ ↦ ⟨hst hi, hf⟩
    · intro ⟨hit, hf⟩
      by_cases his : i ∈ s
      · exact ⟨his, hf⟩
      · exact absurd hf (by simp [hzero i hit his])
  simp only [bitParity, hf]

theorem bitParity_erase {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∈ s)
    (f : ι → Bool) :
    xor (f a) (bitParity (s.erase a) f) = bitParity s f := by
  rw [← bitParity_insert (Finset.notMem_erase a s), Finset.insert_erase ha]

theorem zSign_bitParity {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    zSign (bitParity s f) = ∏ i ∈ s, zSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [bitParity_insert ha, Finset.prod_insert ha, zSign_xor, ih]

/-- Parity dot product `⊕_j ((s j).1 && (x j).1 ^^ (s j).2 && (x j).2)`. -/
def bellDot {n : ℕ} (s x : Fin n → BellBit) : Bool :=
  bitParity Finset.univ fun j ↦ xor ((s j).1 && (x j).1) ((s j).2 && (x j).2)

/-- Bell basis ket `|Φ_{u,v}⟩ = (Z^u X^v ⊗ I) |Ω₂⟩` on `Fin 2 × Fin 2`. -/
noncomputable def bellVec (b : BellBit) (p : Fin 2 × Fin 2) : ℂ :=
  if fin2ToBool p.1 = xor (fin2ToBool p.2) b.2 then
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * zSign (b.1 && fin2ToBool p.1)
  else 0

/-- Rank-one Bell basis projector `|Φ_{u,v}⟩⟨Φ_{u,v}|` on `Fin 2 × Fin 2`. -/
noncomputable def bellProj (b : BellBit) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec (bellVec b) (star (bellVec b))

/-- Party-major `n`-pair Bell basis ket `⊗_{j < n} |Φ_{x j}⟩`. -/
noncomputable def bellTensorVec {n : ℕ} (x : Fin n → BellBit)
    (p : (Fin n → Fin 2) × (Fin n → Fin 2)) : ℂ :=
  ∏ j : Fin n, bellVec (x j) (p.1 j, p.2 j)

/-- Party-major `n`-pair Bell basis projector `|Φ_x⟩⟨Φ_x|`. -/
noncomputable def bellTensorProj {n : ℕ} (x : Fin n → BellBit) :
    Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  Matrix.vecMulVec (bellTensorVec x) (star (bellTensorVec x))

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem bellProj_zero : bellProj (false, false) = Matrix.omegaProj 2 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bellProj, bellVec, Matrix.vecMulVec_apply, omegaProj_two_apply, inv_sqrt_two_mul_self]

theorem bellTensorProj_apply {n : ℕ} (x : Fin n → BellBit)
    (p q : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    bellTensorProj x p q = ∏ j : Fin n, bellProj (x j) (p.1 j, p.2 j) (q.1 j, q.2 j) := by
  simp only [bellTensorProj, bellProj, bellTensorVec, Matrix.vecMulVec_apply, Pi.star_apply,
    star_prod, Finset.prod_mul_distrib]

theorem bellTensorProj_zero (n : ℕ) :
    bellTensorProj (fun _ : Fin n ↦ (false, false)) = bellPairTarget n := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [bellTensorProj_apply, bellProj_zero, bellPairTarget, bipartiteCopies_apply]

theorem bellTensorProj_posSemidef {n : ℕ} (x : Fin n → BellBit) :
    (bellTensorProj x).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem trace_bellProj (b : BellBit) : (bellProj b).trace = 1 := by
  rcases b with ⟨u, v⟩
  cases u <;> cases v <;>
    simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, bellProj, bellVec,
      Matrix.vecMulVec_apply, inv_sqrt_two_mul_self] <;> norm_num

theorem trace_bellTensorProj {n : ℕ} (x : Fin n → BellBit) :
    (bellTensorProj x).trace = 1 := by
  have htr : (bellTensorProj x).trace =
      ∑ p : (Fin n → Fin 2) × (Fin n → Fin 2),
        ∏ j : Fin n, bellProj (x j) (p.1 j, p.2 j) (p.1 j, p.2 j) := by
    simp only [Matrix.trace, Matrix.diag, bellTensorProj_apply]
  rw [htr]
  let e : ((Fin n → Fin 2) × (Fin n → Fin 2)) ≃ (Fin n → Fin 2 × Fin 2) :=
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)).symm
  rw [← e.symm.sum_comp]
  have hfactor :
      (∑ f : Fin n → Fin 2 × Fin 2, ∏ j : Fin n, bellProj (x j) (f j) (f j)) =
        ∏ j : Fin n, ∑ p : Fin 2 × Fin 2, bellProj (x j) p p :=
    (Fintype.prod_sum fun j p ↦ bellProj (x j) p p).symm
  calc (∑ f : Fin n → Fin 2 × Fin 2,
          ∏ j : Fin n, bellProj (x j) ((e.symm f).1 j, (e.symm f).2 j)
            ((e.symm f).1 j, (e.symm f).2 j))
      = ∑ f : Fin n → Fin 2 × Fin 2, ∏ j : Fin n, bellProj (x j) (f j) (f j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ rfl
    _ = ∏ j : Fin n, ∑ p : Fin 2 × Fin 2, bellProj (x j) p p := hfactor
    _ = ∏ j : Fin n, (bellProj (x j)).trace := rfl
    _ = 1 := by simp [trace_bellProj]

/-- Bell-basis weight of `isotropicState2 f`: `f` on `(false, false)` and `(1 - f) / 3` on the
other three Bell states. -/
noncomputable def isoWeight (f : ℝ) (b : BellBit) : ℝ :=
  if b = (false, false) then f else (1 - f) / 3

theorem isotropicState2_eq_sum_bellProj (f : ℝ) :
    isotropicState2 f = ∑ b : BellBit, (isoWeight f b : ℂ) • bellProj b := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [isotropicState2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, omegaProj_two_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, smul_eq_mul, isoWeight, bellProj, bellVec, Matrix.vecMulVec_apply,
    Pi.star_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [inv_sqrt_two_mul_self] <;> ring

theorem bipartiteCopies_isotropicState2_eq_sum_bellTensorProj (n : ℕ) (f : ℝ) :
    bipartiteCopies n (isotropicState2 f) =
      ∑ x : Fin n → BellBit, ((∏ j : Fin n, isoWeight f (x j) : ℝ) : ℂ) • bellTensorProj x := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [bipartiteCopies_apply, isotropicState2_eq_sum_bellProj]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [bellTensorProj_apply, Complex.ofReal_prod, Finset.prod_mul_distrib]

/-! ## Section 2: Local Pauli correction and single-qubit Cliffords -/

/-- Local Pauli operator `Z^c.1 * X^c.2` on `Fin 2`. -/
def bellPauli (c : BellBit) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if fin2ToBool i = xor (fin2ToBool j) c.2 then zSign (c.1 && fin2ToBool i) else 0

theorem bellPauli_conjTranspose_mul_self (c : BellBit) :
    (bellPauli c)ᴴ * bellPauli c = 1 := by
  rcases c with ⟨u, v⟩
  cases u <;> cases v <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bellPauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- Tensor product of local Paulis on `m` qubits. -/
def pauliTensor {m : ℕ} (c : Fin m → BellBit) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  Matrix.piKronecker fun j ↦ bellPauli (c j)

theorem pauliTensor_conjTranspose_mul_self {m : ℕ} (c : Fin m → BellBit) :
    (pauliTensor c)ᴴ * pauliTensor c = 1 := by
  rw [pauliTensor, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  simp only [bellPauli_conjTranspose_mul_self]
  exact Matrix.piKronecker_one

theorem bellPauli_mulVec_bellVec (c b : BellBit) :
    (bellPauli c ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ bellVec b =
      zSign (b.1 && c.2) • bellVec (bellBitAdd b c) := by
  rcases c with ⟨cu, cv⟩; rcases b with ⟨bu, bv⟩
  ext ⟨i, k⟩
  have hentry : ((bellPauli (cu, cv) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ bellVec (bu, bv)) (i, k)
      = bellPauli (cu, cv) i 0 * bellVec (bu, bv) (0, k) +
        bellPauli (cu, cv) i 1 * bellVec (bu, bv) (1, k) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  have hnot (a : Bool) : zSign (!a) = -zSign a := by cases a <;> simp
  rw [hentry, Pi.smul_apply, smul_eq_mul]
  cases cv <;> cases bv <;> cases bu <;> fin_cases i <;> fin_cases k <;>
    simp [bellPauli, bellVec, bellBitAdd, hnot, mul_comm]

theorem pauliTensor_mulVec_bellTensorVec {m : ℕ} (c x : Fin m → BellBit) :
    (pauliTensor c ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)) *ᵥ bellTensorVec x =
      (∏ j : Fin m, zSign ((x j).1 && (c j).2)) • bellTensorVec (bellStrAdd x c) := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, pauliTensor, Matrix.piKronecker_apply, bellTensorVec, Pi.smul_apply,
    smul_eq_mul, bellStrAdd]
  have hsum :
      (∑ u : Fin m → Fin 2, ∑ v : Fin m → Fin 2,
        (∏ j : Fin m, bellPauli (c j) (a j) (u j)) * (if b = v then 1 else 0) *
          ∏ j : Fin m, bellVec (x j) (u j, v j)) =
        ∑ u : Fin m → Fin 2,
          ∏ j : Fin m, bellPauli (c j) (a j) (u j) * bellVec (x j) (u j, b j) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp [Finset.prod_mul_distrib]
    · intro v _ hv; simp [Ne.symm hv]
    · simp
  rw [hsum,
    (Fintype.prod_sum fun j u ↦ bellPauli (c j) (a j) u * bellVec (x j) (u, b j)).symm,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj := congrFun (bellPauli_mulVec_bellVec (c j) (x j)) (a j, b j)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Pi.smul_apply, smul_eq_mul] at hj
  have hj' : (∑ u : Fin 2, ∑ v : Fin 2,
      bellPauli (c j) (a j) u * (if b j = v then 1 else 0) * bellVec (x j) (u, v)) =
      ∑ u : Fin 2, bellPauli (c j) (a j) u * bellVec (x j) (u, b j) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single (b j)]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · simp
  rwa [hj'] at hj

/-- Single-qubit Clifford unitary mapping the parity functional `b ↦ (s.1 && b.1) ^^ (s.2 && b.2)`
into the second Bell bit (`b'.2`) for every `s ≠ (false, false)`. -/
noncomputable def extractClifford (s : BellBit) : Matrix (Fin 2) (Fin 2) ℂ :=
  match s with
  | (true, false) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![1, 1; 1, -1]
  | (true, true) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![1, Complex.I; 1, -Complex.I]
  | _ => 1

/-- Induced permutation on `BellBit` under bilateral conjugation by `extractClifford s`. -/
def cliffordAction (s b : BellBit) : BellBit :=
  match s with
  | (true, false) => (b.2, b.1)
  | (true, true) => (b.2, xor b.1 b.2)
  | _ => b

/-- Unit-modulus phase on `bellVec b` under `extractClifford s ⊗ conj(extractClifford s)`. -/
def cliffordPhase (s b : BellBit) : ℂ :=
  match s, b with
  | (true, false), (true, true) => -1
  | (true, true), (false, true) => Complex.I
  | (true, true), (true, true) => -Complex.I
  | _, _ => 1

theorem cliffordPhase_mul_star (s b : BellBit) :
    cliffordPhase s b * star (cliffordPhase s b) = 1 := by
  rcases s with ⟨su, sv⟩; rcases b with ⟨u, v⟩
  cases su <;> cases sv <;> cases u <;> cases v <;> simp [cliffordPhase]

theorem cliffordAction_snd_of_ne_zero {s : BellBit} (hs : s ≠ (false, false)) (b : BellBit) :
    (cliffordAction s b).2 = xor (s.1 && b.1) (s.2 && b.2) := by
  rcases s with ⟨su, sv⟩; rcases b with ⟨u, v⟩
  cases su <;> cases sv <;> cases u <;> cases v <;> simp_all [cliffordAction]

theorem extractClifford_conjTranspose_mul_self (s : BellBit) :
    (extractClifford s)ᴴ * extractClifford s = 1 := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rcases s with ⟨su, sv⟩
  cases su <;> cases sv
  · simp [extractClifford]
  · simp [extractClifford]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [extractClifford, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
      ring_nf <;> simp [hsq2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [extractClifford, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
      ring_nf <;> simp [hsq2, Complex.I_sq]

theorem extractClifford_mulVec_bellVec (s b : BellBit) :
    (extractClifford s ⊗ₖ (extractClifford s).map star) *ᵥ bellVec b =
      cliffordPhase s b • bellVec (cliffordAction s b) := by
  rcases s with ⟨su, sv⟩; rcases b with ⟨u, v⟩
  cases su
  · cases sv <;> simp [extractClifford, cliffordPhase, cliffordAction, Matrix.map_one]
  -- The two nontrivial matrices are `√2⁻¹ • M`, and their two normalizations combine to `1/2`.
  have hscale (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
      (((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • M) ⊗ₖ ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • M).map star)) *ᵥ
          bellVec (u, v)) (i, j) =
        (2 : ℂ)⁻¹ * ∑ k, ∑ l, M i k * star (M j l) * bellVec (u, v) (k, l) := by
    rw [← inv_sqrt_two_mul_self]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp
    ring
  cases sv <;> ext ⟨i, j⟩ <;> simp only [extractClifford] <;> rw [hscale] <;>
    simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] <;>
    cases u <;> cases v <;> fin_cases i <;> fin_cases j <;>
    simp [cliffordPhase, cliffordAction, bellVec] <;> ring

/-- Tensor product of `extractClifford (s j)` across `n` qubits. -/
noncomputable def cliffordTensor {n : ℕ} (s : Fin n → BellBit) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.piKronecker fun j ↦ extractClifford (s j)

theorem cliffordTensor_conjTranspose_mul_self {n : ℕ} (s : Fin n → BellBit) :
    (cliffordTensor s)ᴴ * cliffordTensor s = 1 := by
  rw [cliffordTensor, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  simp only [extractClifford_conjTranspose_mul_self]
  exact Matrix.piKronecker_one

theorem cliffordTensor_map_star_conjTranspose_mul_self {n : ℕ} (s : Fin n → BellBit) :
    ((cliffordTensor s).map star)ᴴ * (cliffordTensor s).map star = 1 := by
  ext x y
  have h := congrFun (congrFun (cliffordTensor_conjTranspose_mul_self s) x) y
  have hst := congrArg star h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_sum, star_mul',
    star_star, Matrix.one_apply] at hst ⊢
  rw [hst]
  by_cases hxy : x = y <;> simp [hxy]

theorem cliffordTensor_mulVec_bellTensorVec {n : ℕ} (s x : Fin n → BellBit) :
    (cliffordTensor s ⊗ₖ (cliffordTensor s).map star) *ᵥ bellTensorVec x =
      (∏ j : Fin n, cliffordPhase (s j) (x j)) •
        bellTensorVec (fun j ↦ cliffordAction (s j) (x j)) := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    cliffordTensor, Matrix.piKronecker_apply, Matrix.map_apply, star_prod, bellTensorVec,
    Pi.smul_apply, smul_eq_mul]
  let e : ((Fin n → Fin 2) × (Fin n → Fin 2)) ≃ (Fin n → Fin 2 × Fin 2) :=
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)).symm
  have hsum :
      (∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 2,
        (∏ j : Fin n, extractClifford (s j) (a j) (u j)) *
          (∏ j : Fin n, star (extractClifford (s j) (b j) (v j))) *
          ∏ j : Fin n, bellVec (x j) (u j, v j)) =
        ∑ f : Fin n → Fin 2 × Fin 2,
          ∏ j : Fin n,
            extractClifford (s j) (a j) (f j).1 *
              star (extractClifford (s j) (b j) (f j).2) * bellVec (x j) (f j) := by
    rw [← Fintype.sum_prod_type', ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ rfl
  rw [hsum,
    (Fintype.prod_sum fun j p ↦ extractClifford (s j) (a j) p.1 *
      star (extractClifford (s j) (b j) p.2) * bellVec (x j) p).symm,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj := congrFun (extractClifford_mulVec_bellVec (s j) (x j)) (a j, b j)
  simpa only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Pi.smul_apply, smul_eq_mul] using hj

/-! ## Section 3: Bilateral CNOT fan-in and computational-basis Z-measurement -/

/-- Chosen pivot coordinate of `s : Fin (m + 1) → BellBit`: first nonzero coordinate when
`s ≠ fun _ ↦ (false, false)`, and `Fin.last m` otherwise. -/
def hashPivot {m : ℕ} (s : Fin (m + 1) → BellBit) : Fin (m + 1) :=
  if h : (Finset.univ.filter fun j : Fin (m + 1) ↦ s j ≠ (false, false)).Nonempty then
    (Finset.univ.filter fun j : Fin (m + 1) ↦ s j ≠ (false, false)).min' h
  else
    Fin.last m

theorem hashPivot_spec_of_ne_zero {m : ℕ} {s : Fin (m + 1) → BellBit}
    (hs : s ≠ fun _ ↦ (false, false)) :
    s (hashPivot s) ≠ (false, false) := by
  have hne : (Finset.univ.filter fun j : Fin (m + 1) ↦ s j ≠ (false, false)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hs
    funext j
    have hj : j ∉ Finset.univ.filter (fun j : Fin (m + 1) ↦ s j ≠ (false, false)) := by
      simp [hempty]
    simpa using hj
  simp only [hashPivot, dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- `F₂`-linear fan-in involution adding every active non-pivot bit into `hashPivot s`. -/
def cnotPerm {m : ℕ} (s : Fin (m + 1) → BellBit)
    (a : Fin (m + 1) → Fin 2) : Fin (m + 1) → Fin 2 :=
  Function.update a (hashPivot s) (boolToFin2
    (xor (fin2ToBool (a (hashPivot s)))
      (bitParity (Finset.univ.filter fun j : Fin (m + 1) ↦
        j ≠ hashPivot s ∧ s j ≠ (false, false)) (fun j ↦ fin2ToBool (a j)))))

theorem cnotPerm_apply_ne {m : ℕ} (s : Fin (m + 1) → BellBit)
    (a : Fin (m + 1) → Fin 2) {j : Fin (m + 1)} (hj : j ≠ hashPivot s) :
    cnotPerm s a j = a j :=
  Function.update_of_ne hj _ a

theorem fin2ToBool_cnotPerm_pivot {m : ℕ} (s : Fin (m + 1) → BellBit)
    (a : Fin (m + 1) → Fin 2) :
    fin2ToBool (cnotPerm s a (hashPivot s)) =
      xor (fin2ToBool (a (hashPivot s)))
        (bitParity (Finset.univ.filter fun j : Fin (m + 1) ↦
          j ≠ hashPivot s ∧ s j ≠ (false, false)) (fun j ↦ fin2ToBool (a j))) := by
  simp [cnotPerm]

theorem cnotPerm_involutive {m : ℕ} (s : Fin (m + 1) → BellBit) :
    Function.Involutive (cnotPerm s) := by
  intro a
  funext j
  by_cases hj : j = hashPivot s
  · subst hj
    have hbit : fin2ToBool (cnotPerm s (cnotPerm s a) (hashPivot s)) =
        fin2ToBool (a (hashPivot s)) := by
      rw [fin2ToBool_cnotPerm_pivot, fin2ToBool_cnotPerm_pivot]
      have hpar :
          bitParity (Finset.univ.filter fun i : Fin (m + 1) ↦
              i ≠ hashPivot s ∧ s i ≠ (false, false))
            (fun i ↦ fin2ToBool (cnotPerm s a i)) =
          bitParity (Finset.univ.filter fun i : Fin (m + 1) ↦
              i ≠ hashPivot s ∧ s i ≠ (false, false))
            (fun i ↦ fin2ToBool (a i)) :=
        bitParity_congr rfl fun i hi ↦ by rw [cnotPerm_apply_ne s a (Finset.mem_filter.mp hi).2.1]
      rw [hpar, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    have h := congrArg boolToFin2 hbit
    simpa only [boolToFin2_fin2ToBool] using h
  · rw [cnotPerm_apply_ne s _ hj, cnotPerm_apply_ne s a hj]

/-- Real permutation unitary realizing the bilateral CNOT fan-in `cnotPerm s`. -/
def cnotMatrix {m : ℕ} (s : Fin (m + 1) → BellBit) :
    Matrix (Fin (m + 1) → Fin 2) (Fin (m + 1) → Fin 2) ℂ :=
  Matrix.of fun y x ↦ if x = cnotPerm s y then 1 else 0

theorem cnotMatrix_conjTranspose_mul_self {m : ℕ} (s : Fin (m + 1) → BellBit) :
    (cnotMatrix s)ᴴ * cnotMatrix s = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cnotMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (cnotPerm s x)]
  · by_cases h : x = y
    · subst h; simp [cnotPerm_involutive s x]
    · have hne : y ≠ cnotPerm s (cnotPerm s x) := by
        rw [cnotPerm_involutive s x]; exact Ne.symm h
      simp [h, hne]
  · intro z _ hz
    have hne : x ≠ cnotPerm s z := fun hx ↦ hz (by rw [hx, cnotPerm_involutive s z])
    simp [hne]
  · simp

/-- Action of bilateral CNOT fan-in on Bell labels. -/
def cnotAction {m : ℕ} (s y : Fin (m + 1) → BellBit) (j : Fin (m + 1)) : BellBit :=
  if j = hashPivot s then
    ((y (hashPivot s)).1,
      xor (y (hashPivot s)).2
        (bitParity (Finset.univ.filter fun i : Fin (m + 1) ↦
          i ≠ hashPivot s ∧ s i ≠ (false, false)) (fun i ↦ (y i).2)))
  else
    (xor (y j).1 (if s j ≠ (false, false) then (y (hashPivot s)).1 else false), (y j).2)

theorem cnotMatrix_mulVec_bellTensorVec {m : ℕ} (s y : Fin (m + 1) → BellBit) :
    (cnotMatrix s ⊗ₖ cnotMatrix s) *ᵥ bellTensorVec y =
      bellTensorVec (cnotAction s y) := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    cnotMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (cnotPerm s a)]
  · rw [Finset.sum_eq_single (cnotPerm s b)]
    · simp only [↓reduceIte, mul_one, one_mul, bellTensorVec, bellVec]
      let active := Finset.univ.filter fun i : Fin (m + 1) ↦
        i ≠ hashPivot s ∧ s i ≠ (false, false)
      have hcond_iff :
          (∀ j : Fin (m + 1), fin2ToBool (a j) = xor (fin2ToBool (b j)) (cnotAction s y j).2) ↔
          (∀ j : Fin (m + 1), fin2ToBool (cnotPerm s a j) =
            xor (fin2ToBool (cnotPerm s b j)) (y j).2) := by
        constructor
        · intro hcond j
          by_cases hj : j = hashPivot s
          · subst hj
            rw [fin2ToBool_cnotPerm_pivot, fin2ToBool_cnotPerm_pivot]
            have hp := hcond (hashPivot s)
            simp only [cnotAction, ↓reduceIte] at hp
            have hpar : bitParity active (fun i ↦ fin2ToBool (a i)) =
                xor (bitParity active (fun i ↦ fin2ToBool (b i)))
                  (bitParity active (fun i ↦ (y i).2)) := by
              rw [← bitParity_xor]
              refine bitParity_congr rfl fun i hi ↦ ?_
              have hhi := hcond i
              simpa only [cnotAction, (Finset.mem_filter.mp hi).2.1, ↓reduceIte] using hhi
            change xor (fin2ToBool (a (hashPivot s))) (bitParity active (fun i ↦ fin2ToBool (a i)))
              = xor (xor (fin2ToBool (b (hashPivot s)))
                  (bitParity active (fun i ↦ fin2ToBool (b i)))) (y (hashPivot s)).2
            rw [hp, hpar]
            cases fin2ToBool (b (hashPivot s)) <;> cases (y (hashPivot s)).2 <;>
              cases bitParity active (fun i ↦ fin2ToBool (b i)) <;>
              cases bitParity active (fun i ↦ (y i).2) <;> rfl
          · rw [cnotPerm_apply_ne s a hj, cnotPerm_apply_ne s b hj]
            simpa only [cnotAction, hj, ↓reduceIte] using hcond j
        · intro hcond' j
          by_cases hj : j = hashPivot s
          · subst hj
            have hp := hcond' (hashPivot s)
            rw [fin2ToBool_cnotPerm_pivot, fin2ToBool_cnotPerm_pivot] at hp
            simp only [cnotAction, ↓reduceIte]
            have hpar : bitParity active (fun i ↦ fin2ToBool (a i)) =
                xor (bitParity active (fun i ↦ fin2ToBool (b i)))
                  (bitParity active (fun i ↦ (y i).2)) := by
              rw [← bitParity_xor]
              refine bitParity_congr rfl fun i hi ↦ ?_
              have hhi := hcond' i
              rwa [cnotPerm_apply_ne s a (Finset.mem_filter.mp hi).2.1,
                cnotPerm_apply_ne s b (Finset.mem_filter.mp hi).2.1] at hhi
            change fin2ToBool (a (hashPivot s)) =
              xor (fin2ToBool (b (hashPivot s)))
                (xor (y (hashPivot s)).2 (bitParity active (fun i ↦ (y i).2)))
            change xor (fin2ToBool (a (hashPivot s))) (bitParity active (fun i ↦ fin2ToBool (a i)))
              = xor (xor (fin2ToBool (b (hashPivot s)))
                  (bitParity active (fun i ↦ fin2ToBool (b i)))) (y (hashPivot s)).2 at hp
            rw [hpar] at hp
            cases h1 : fin2ToBool (a (hashPivot s)) <;>
              cases h2 : fin2ToBool (b (hashPivot s)) <;>
              cases h3 : (y (hashPivot s)).2 <;>
              cases h4 : bitParity active (fun i ↦ fin2ToBool (b i)) <;>
              cases h5 : bitParity active (fun i ↦ (y i).2) <;>
              simp_all
          · have hhj := hcond' j
            rw [cnotPerm_apply_ne s a hj, cnotPerm_apply_ne s b hj] at hhj
            simpa only [cnotAction, hj, ↓reduceIte] using hhj
      by_cases hcond : ∀ j : Fin (m + 1),
          fin2ToBool (a j) = xor (fin2ToBool (b j)) (cnotAction s y j).2
      · have hcond' := hcond_iff.mp hcond
        have hlhs :
            (∏ j : Fin (m + 1),
              if fin2ToBool (cnotPerm s a j) = xor (fin2ToBool (cnotPerm s b j)) (y j).2 then
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * zSign ((y j).1 && fin2ToBool (cnotPerm s a j))
              else 0) =
            (∏ _ : Fin (m + 1), ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              zSign (bitParity Finset.univ fun j ↦ (y j).1 && fin2ToBool (cnotPerm s a j)) := by
          rw [zSign_bitParity, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by simp [hcond' j]
        have hrhs :
            (∏ j : Fin (m + 1),
              if fin2ToBool (a j) = xor (fin2ToBool (b j)) (cnotAction s y j).2 then
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * zSign ((cnotAction s y j).1 && fin2ToBool (a j))
              else 0) =
            (∏ _ : Fin (m + 1), ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              zSign (bitParity Finset.univ fun j ↦ (cnotAction s y j).1 && fin2ToBool (a j)) := by
          rw [zSign_bitParity, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by simp [hcond j]
        rw [hlhs, hrhs]
        congr 2
        rw [← bitParity_erase (Finset.mem_univ (hashPivot s)),
          ← bitParity_erase (Finset.mem_univ (hashPivot s))]
        rw [fin2ToBool_cnotPerm_pivot]
        have h1 : (cnotAction s y (hashPivot s)).1 = (y (hashPivot s)).1 := by simp [cnotAction]
        rw [h1, Bool.and_xor_distrib_left, ← bitParity_and_left]
        have her1 :
            bitParity (Finset.univ.erase (hashPivot s))
              (fun j ↦ (y j).1 && fin2ToBool (cnotPerm s a j)) =
            bitParity (Finset.univ.erase (hashPivot s))
              (fun j ↦ (y j).1 && fin2ToBool (a j)) :=
          bitParity_congr rfl fun j hj ↦ by rw [cnotPerm_apply_ne s a (Finset.ne_of_mem_erase hj)]
        have her2 :
            bitParity (Finset.univ.erase (hashPivot s))
              (fun j ↦ (cnotAction s y j).1 && fin2ToBool (a j)) =
            xor (bitParity (Finset.univ.erase (hashPivot s))
                  (fun j ↦ (y j).1 && fin2ToBool (a j)))
              (bitParity active (fun j ↦ (y (hashPivot s)).1 && fin2ToBool (a j))) := by
          have hsub :
              bitParity active (fun j ↦ (y (hashPivot s)).1 && fin2ToBool (a j)) =
              bitParity (Finset.univ.erase (hashPivot s))
                (fun j ↦ (if s j ≠ (false, false) then (y (hashPivot s)).1 else false) &&
                  fin2ToBool (a j)) := by
            have hact_sub : active ⊆ Finset.univ.erase (hashPivot s) := fun j hj ↦
              Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.1, Finset.mem_univ j⟩
            rw [← bitParity_subset hact_sub]
            · refine bitParity_congr rfl fun j hj ↦ ?_
              simp [(Finset.mem_filter.mp hj).2.2]
            · intro j hj hnot
              have hs0 : s j = (false, false) := by
                by_contra hne
                exact hnot (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ j, Finset.ne_of_mem_erase hj, hne⟩)
              simp [hs0]
          rw [hsub, ← bitParity_xor]
          refine bitParity_congr rfl fun j hj ↦ ?_
          simp only [cnotAction, Finset.ne_of_mem_erase hj, ↓reduceIte, Bool.and_xor_distrib_right]
        rw [her1, her2]
        cases (y (hashPivot s)).1 && fin2ToBool (a (hashPivot s)) <;>
          cases bitParity active (fun j ↦ (y (hashPivot s)).1 && fin2ToBool (a j)) <;>
          cases bitParity (Finset.univ.erase (hashPivot s))
            (fun j ↦ (y j).1 && fin2ToBool (a j)) <;> rfl
      · have hnot : ¬ ∀ j : Fin (m + 1),
            fin2ToBool (cnotPerm s a j) = xor (fin2ToBool (cnotPerm s b j)) (y j).2 :=
          fun h' ↦ hcond (hcond_iff.mpr h')
        push Not at hcond hnot
        obtain ⟨j1, hj1⟩ := hnot
        obtain ⟨j2, hj2⟩ := hcond
        rw [Finset.prod_eq_zero (Finset.mem_univ j1) (by simp [hj1]),
          Finset.prod_eq_zero (Finset.mem_univ j2) (by simp [hj2])]
    · intro v _ hv; simp [hv]
    · simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ ↦ by simp [hu]
  · simp

/-- Computational-basis Z-measurement Kraus operator on coordinate `k` (discarding coordinate `k`
via `k.succAbove`). -/
def measZAt {m : ℕ} (k : Fin (m + 1)) (a : Fin 2) :
    Matrix (Fin m → Fin 2) (Fin (m + 1) → Fin 2) ℂ :=
  Matrix.of fun y x ↦ if x = k.insertNth a y then 1 else 0

theorem sum_measZAt_conjTranspose_mul_self {m : ℕ} (k : Fin (m + 1)) :
    ∑ a : Fin 2, (measZAt k a)ᴴ * measZAt k a = 1 := by
  ext x x'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, measZAt,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (x k)]
  · rw [Finset.sum_eq_single (fun i : Fin m ↦ x (k.succAbove i))]
    · have hx : x = k.insertNth (x k) (fun i : Fin m ↦ x (k.succAbove i)) :=
        (Fin.insertNth_self_removeNth k x).symm
      by_cases h : x = x'
      · subst h; simp [← hx]
      · have hne : x' ≠ k.insertNth (x k) (fun i : Fin m ↦ x (k.succAbove i)) := by
          rw [← hx]; exact Ne.symm h
        simp [h, hne]
    · intro y _ hy
      have hne : x ≠ k.insertNth (x k) y := fun hx ↦ hy (by
        funext i; rw [hx, Fin.insertNth_apply_succAbove])
      simp [hne]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : x ≠ k.insertNth a y := fun hx ↦ ha (by
      have := congrFun hx k; simpa using this.symm)
    simp [hne]
  · simp

theorem measZAt_mulVec_bellTensorVec {m : ℕ} (k : Fin (m + 1)) (a b : Fin 2)
    (z : Fin (m + 1) → BellBit) :
    (measZAt k a ⊗ₖ measZAt k b) *ᵥ bellTensorVec z =
      if xor (fin2ToBool a) (fin2ToBool b) = (z k).2 then
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * zSign ((z k).1 && fin2ToBool a)) •
          bellTensorVec (fun i : Fin m ↦ z (k.succAbove i))
      else 0 := by
  ext ⟨yA, yB⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    measZAt, Matrix.of_apply]
  rw [Finset.sum_eq_single (k.insertNth a yA)]
  · rw [Finset.sum_eq_single (k.insertNth b yB)]
    · simp only [↓reduceIte, mul_one, one_mul, bellTensorVec]
      rw [Fin.prod_univ_succAbove _ k]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hiff : (fin2ToBool a = xor (fin2ToBool b) (z k).2) ↔
          (xor (fin2ToBool a) (fin2ToBool b) = (z k).2) := by
        cases fin2ToBool a <;> cases fin2ToBool b <;> cases (z k).2 <;> decide
      by_cases h : xor (fin2ToBool a) (fin2ToBool b) = (z k).2
      · simp only [h, ↓reduceIte, Pi.smul_apply, smul_eq_mul, bellVec, bellTensorVec]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h))]
      · have h' : fin2ToBool a ≠ xor (fin2ToBool b) (z k).2 := fun hh ↦ h (hiff.mp hh)
        simp only [h, ↓reduceIte, Pi.zero_apply, bellVec]
        rw [ite_eq_right_of_eq_false _ _ (eq_false h'), zero_mul]
    · intro xB _ hxB; simp [hxB]
    · simp
  · intro xA _ hxA
    refine Finset.sum_eq_zero fun xB _ ↦ by simp [hxA]
  · simp

end QuantumInfo
