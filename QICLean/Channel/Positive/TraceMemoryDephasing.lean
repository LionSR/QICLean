/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QICLean.Algebra.Hermitian.BinaryProjectionFamily
import QICLean.Algebra.Hermitian.MaximallyMixed
import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Channel.Positive.StateMinorization
import QICLean.Channel.Positive.TraceMemoryRates

/-!
# Exact trace-memory loss from complementary dephasings

Complete qubit dephasing in either the computational or the Hadamard basis
leaves two states fixed, so neither step contracts trace distance strictly.
In either order their composition is exact replacement by the maximally
mixed state. This is the mechanism in Pathirana, *Asymptotic Replacement
for Quantum Channel Products*, Example 1.
-/

open scoped BigOperators Matrix

noncomputable section

namespace Matrix

/-- Pinching by the two projections `D` and `1 - D`. -/
def binaryPinchMap {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  rectangularKrausMap (fun b : Bool => if b then D else 1 - D)

/-- Pinching by a Hermitian projection has the indicated two-term action. -/
theorem binaryPinchMap_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ} (hD : D.IsHermitian) (X : Matrix ι ι ℂ) :
    binaryPinchMap D X = D * X * D + (1 - D) * X * (1 - D) := by
  change (∑ b : Bool, (if b then D else 1 - D) * X * (if b then D else 1 - D)ᴴ) = _
  simp [hD.eq]

/-- An orthogonal binary pinching is a quantum channel. -/
theorem binaryPinchMap_isKrausCPTP {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ} (hD : D.IsHermitian) (hDD : D * D = D) :
    IsKrausCPTP (binaryPinchMap D) := by
  let Q : Bool → Matrix ι ι ℂ := fun b => if b then D else 1 - D
  obtain ⟨hQh, hQQ, hsum⟩ := binaryProjectionFamily_complete D hD hDD
  apply rectangularKrausMap_isKrausCPTP Q
  calc
    (∑ b, (Q b)ᴴ * Q b) = ∑ b, Q b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [(hQh b).1.eq]
      change Q b * Q b = Q b
      simpa [Q] using hQQ b b
    _ = 1 := hsum

/-- Pinching fixes both of its projections. -/
theorem binaryPinchMap_fixes_projections {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ} (hD : D.IsHermitian) (hDD : D * D = D) :
    binaryPinchMap D D = D ∧ binaryPinchMap D (1 - D) = 1 - D := by
  have hc : (1 - D) * (1 - D) = 1 - D := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hDD]
  have hcd : (1 - D) * D = 0 := by simp [Matrix.sub_mul, hDD]
  have hdc : D * (1 - D) = 0 := by simp [Matrix.mul_sub, hDD]
  constructor <;> rw [binaryPinchMap_apply hD] <;> simp [hDD, hc, hcd, hdc]

/-- Fixing two different density matrices forces the trace-memory
coefficient to attain its maximum value. -/
theorem traceMemoryCoefficient_eq_one_of_fixed_pair {d : ℕ}
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hT : Set.MapsTo T (densityMatrices d) (densityMatrices d))
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : P ∈ densityMatrices d)
    (hQ : Q ∈ densityMatrices d) (hne : P ≠ Q) (hTP : T P = P) (hTQ : T Q = Q) :
    traceMemoryCoefficient T = 1 := by
  have hp := traceNorm_map_sub_le_traceMemoryCoefficient T hP hQ
  rw [hTP, hTQ] at hp
  have hpos : 0 < traceNorm (P - Q) := (traceNorm_pos_iff _).2 (sub_ne_zero.mpr hne)
  exact le_antisymm (traceMemoryCoefficient_le_one_of_mapsTo hT)
    ((le_mul_iff_one_le_left hpos).1 hp)

local notation "Qubit" => Matrix (Fin 2) (Fin 2) ℂ
local notation "QubitMap" => Qubit →ₗ[ℂ] Qubit

/-- The computational-basis projector onto the first coordinate. -/
def qubitZDephasingProjection : Qubit := !![1, 0; 0, 0]

/-- The Hadamard-basis projector onto the symmetric unit vector. -/
def qubitXDephasingProjection : Qubit := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

/-- Complete dephasing in the computational basis. -/
def qubitZDephasing : QubitMap := binaryPinchMap qubitZDephasingProjection

/-- Complete dephasing in the Hadamard basis. -/
def qubitXDephasing : QubitMap := binaryPinchMap qubitXDephasingProjection

private theorem qubitZDephasingProjection_hermitian :
    qubitZDephasingProjection.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [qubitZDephasingProjection, conjTranspose_apply]

private theorem qubitXDephasingProjection_hermitian :
    qubitXDephasingProjection.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [qubitXDephasingProjection, conjTranspose_apply]

private theorem qubitZDephasingProjection_mul_self :
    qubitZDephasingProjection * qubitZDephasingProjection = qubitZDephasingProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitZDephasingProjection, Matrix.mul_apply, Fin.sum_univ_two]

private theorem qubitXDephasingProjection_mul_self :
    qubitXDephasingProjection * qubitXDephasingProjection = qubitXDephasingProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitXDephasingProjection, Matrix.mul_apply, Fin.sum_univ_two]

/-- Computational-basis dephasing is completely positive and trace preserving. -/
theorem qubitZDephasing_isKrausCPTP : IsKrausCPTP qubitZDephasing :=
  binaryPinchMap_isKrausCPTP qubitZDephasingProjection_hermitian qubitZDephasingProjection_mul_self

/-- Hadamard-basis dephasing is completely positive and trace preserving. -/
theorem qubitXDephasing_isKrausCPTP : IsKrausCPTP qubitXDephasing :=
  binaryPinchMap_isKrausCPTP qubitXDephasingProjection_hermitian qubitXDephasingProjection_mul_self

/-- A trace-one qubit projection and its orthogonal complement are states. -/
private theorem qubitProjection_mem_density {D : Qubit} (hD : D.IsHermitian)
    (hDD : D * D = D) (htrace : D.trace = 1) :
    D ∈ densityMatrices 2 ∧ 1 - D ∈ densityMatrices 2 := by
  obtain ⟨hQ, _, _⟩ := binaryProjectionFamily_complete D hD hDD
  refine ⟨⟨(hQ true).2, htrace⟩, ⟨(hQ false).2, ?_⟩⟩
  rw [trace_sub, htrace, trace_one]
  norm_num

private theorem traceMemoryCoefficient_binaryPinch_eq_one {D : Qubit} (hD : D.IsHermitian)
    (hDD : D * D = D) (htrace : D.trace = 1) (hne : D ≠ 1 - D) :
    traceMemoryCoefficient (binaryPinchMap D) = 1 := by
  obtain ⟨hP, hQ⟩ := qubitProjection_mem_density hD hDD htrace
  obtain ⟨hFP, hFQ⟩ := binaryPinchMap_fixes_projections hD hDD
  have hK := binaryPinchMap_isKrausCPTP hD hDD
  exact traceMemoryCoefficient_eq_one_of_fixed_pair
    (fun X hX => ⟨hK.map_posSemidef hX.1, (hK.trace_map X).trans hX.2⟩)
    hP hQ hne hFP hFQ

private theorem qubitZDephasingProjection_trace_ne :
    qubitZDephasingProjection.trace = 1 ∧
      qubitZDephasingProjection ≠ 1 - qubitZDephasingProjection := by
  constructor
  · norm_num [Matrix.trace, qubitZDephasingProjection, Fin.sum_univ_two]
  · intro h
    have h00 := congrArg (fun A : Qubit => A 0 0) h
    norm_num [qubitZDephasingProjection, Matrix.sub_apply] at h00

private theorem qubitXDephasingProjection_trace_ne :
    qubitXDephasingProjection.trace = 1 ∧
      qubitXDephasingProjection ≠ 1 - qubitXDephasingProjection := by
  constructor
  · norm_num [Matrix.trace, qubitXDephasingProjection, Fin.sum_univ_two]
  · intro h
    have h01 := congrArg (fun A : Qubit => A 0 1) h
    norm_num [qubitXDephasingProjection, Matrix.sub_apply, Matrix.one_apply] at h01

/-- Each computational-basis outcome state is unchanged, so the coefficient is one. -/
theorem traceMemoryCoefficient_qubitZDephasing : traceMemoryCoefficient qubitZDephasing = 1 :=
  traceMemoryCoefficient_binaryPinch_eq_one qubitZDephasingProjection_hermitian
    qubitZDephasingProjection_mul_self qubitZDephasingProjection_trace_ne.1
    qubitZDephasingProjection_trace_ne.2

/-- Each Hadamard-basis outcome state is unchanged, so the coefficient is one. -/
theorem traceMemoryCoefficient_qubitXDephasing : traceMemoryCoefficient qubitXDephasing = 1 :=
  traceMemoryCoefficient_binaryPinch_eq_one qubitXDephasingProjection_hermitian
    qubitXDephasingProjection_mul_self qubitXDephasingProjection_trace_ne.1
    qubitXDephasingProjection_trace_ne.2

/-- Computational-basis dephasing deletes the off-diagonal entries. -/
theorem qubitZDephasing_apply (A : Qubit) :
    qubitZDephasing A = !![A 0 0, 0; 0, A 1 1] := by
  rw [qubitZDephasing, binaryPinchMap_apply qubitZDephasingProjection_hermitian]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitZDephasingProjection, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Fin.sum_univ_two]

/-- Hadamard-basis dephasing averages the two diagonal entries and averages
the two off-diagonal entries, on arbitrary complex matrices. -/
theorem qubitXDephasing_apply (A : Qubit) :
    qubitXDephasing A =
      !![(A 0 0 + A 1 1) / 2, (A 0 1 + A 1 0) / 2;
         (A 0 1 + A 1 0) / 2, (A 0 0 + A 1 1) / 2] := by
  rw [qubitXDephasing, binaryPinchMap_apply qubitXDephasingProjection_hermitian]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitXDephasingProjection, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Fin.sum_univ_two] <;> ring

/-- The maximally mixed qubit is a valid reference state. -/
private theorem qubitMaximallyMixed_mem_density :
    (maximallyMixedOn : Qubit) ∈ densityMatrices 2 :=
  ⟨maximallyMixedOn_posSemidef, maximallyMixedOn_trace⟩

/-- Dephasing first in the computational basis and then in the Hadamard
basis exactly replaces every input by its trace times the maximally mixed state. -/
theorem qubitXDephasing_comp_qubitZDephasing :
    qubitXDephasing.comp qubitZDephasing = tracePrepareMap (α := Fin 2) maximallyMixedOn := by
  apply LinearMap.ext
  intro A
  rw [LinearMap.comp_apply, qubitXDephasing_apply, qubitZDephasing_apply, tracePrepareMap_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [maximallyMixedOn, Matrix.trace, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.one_apply] <;> ring

/-- Reversing the order also gives exact replacement by the maximally mixed state. -/
theorem qubitZDephasing_comp_qubitXDephasing :
    qubitZDephasing.comp qubitXDephasing = tracePrepareMap (α := Fin 2) maximallyMixedOn := by
  apply LinearMap.ext
  intro A
  rw [LinearMap.comp_apply, qubitZDephasing_apply, qubitXDephasing_apply, tracePrepareMap_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [maximallyMixedOn, Matrix.trace, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.one_apply] <;> ring

/-- Either order of the complementary dephasings has zero trace memory. -/
theorem traceMemoryCoefficient_qubitDephasing_compositions :
    traceMemoryCoefficient (qubitXDephasing.comp qubitZDephasing) = 0 ∧
      traceMemoryCoefficient (qubitZDephasing.comp qubitXDephasing) = 0 := by
  rw [qubitXDephasing_comp_qubitZDephasing, qubitZDephasing_comp_qubitXDephasing]
  have h := (traceMemoryCoefficient_eq_zero_iff_eq_tracePrepare
    (tracePrepareMap (α := Fin 2) (maximallyMixedOn : Qubit)) qubitMaximallyMixed_mem_density).2
    (by rw [tracePrepareMap_apply, maximallyMixedOn_trace, one_smul])
  exact ⟨h, h⟩

private theorem stateMinorizationMass_eq_zero_of_krausCPTP_of_coefficient_one
    {T : QubitMap} (hT : IsKrausCPTP T) (hk : traceMemoryCoefficient T = 1) :
    stateMinorizationMass T = 0 := by
  have hpos := hT.isKrausCP.isPositiveMap
  have hlo := (stateMinorizationMass_mem_Icc hpos hT.trace_map qubitMaximallyMixed_mem_density).1
  have hup := traceMemoryCoefficient_le_one_sub_stateMinorizationMass hpos hT.trace_map
    qubitMaximallyMixed_mem_density
  rw [hk] at hup
  linarith

/-- No positive common minorant with positive trace exists for either step
alone, even though their composition erases the entire input dependence. -/
theorem stateMinorizationMass_qubitDephasing :
    stateMinorizationMass qubitZDephasing = 0 ∧ stateMinorizationMass qubitXDephasing = 0 :=
  ⟨stateMinorizationMass_eq_zero_of_krausCPTP_of_coefficient_one qubitZDephasing_isKrausCPTP
      traceMemoryCoefficient_qubitZDephasing,
    stateMinorizationMass_eq_zero_of_krausCPTP_of_coefficient_one qubitXDephasing_isKrausCPTP
      traceMemoryCoefficient_qubitXDephasing⟩

/-- Select computational dephasing at `false` and Hadamard dephasing at `true`. -/
def qubitBasisDephasing (b : Bool) : QubitMap :=
  if b then qubitXDephasing else qubitZDephasing

/-- Either selected basis realizes a physical dephasing and has maximal
one-step memory. -/
theorem qubitBasisDephasing_properties (b : Bool) :
    IsKrausCPTP (qubitBasisDephasing b) ∧
      traceMemoryCoefficient (qubitBasisDephasing b) = 1 := by
  cases b
  · exact ⟨qubitZDephasing_isKrausCPTP, traceMemoryCoefficient_qubitZDephasing⟩
  · exact ⟨qubitXDephasing_isKrausCPTP, traceMemoryCoefficient_qubitXDephasing⟩

private theorem qubitBasisDephasing_mapsTo (b : Bool) :
    Set.MapsTo (qubitBasisDephasing b) (densityMatrices 2) (densityMatrices 2) := by
  intro X hX
  have hC := (qubitBasisDephasing_properties b).1
  exact ⟨hC.map_posSemidef hX.1, (hC.trace_map X).trans hX.2⟩

/-- A switch of basis in a length-two window erases trace memory exactly. -/
theorem traceMemoryCoefficient_qubitBasisDephasing_two_of_ne
    (b : ℤ → Bool) (s : ℤ) (hs : b s ≠ b (s + 1)) :
    traceMemoryCoefficient (channelTimeWindow (qubitBasisDephasing ∘ b) s 2) = 0 := by
  have hwin :
      channelTimeWindow (qubitBasisDephasing ∘ b) s 2 =
        (qubitBasisDephasing (b (s + 1))).comp (qubitBasisDephasing (b s)) := by
    simp [channelTimeWindow, Module.End.mul_eq_comp]
  rw [hwin]
  cases h₀ : b s <;> cases h₁ : b (s + 1)
  · exact (hs (h₀.trans h₁.symm)).elim
  · exact traceMemoryCoefficient_qubitDephasing_compositions.1
  · exact traceMemoryCoefficient_qubitDephasing_compositions.2
  · exact (hs (h₀.trans h₁.symm)).elim

/-- A change of basis inside any window forces its whole coefficient to vanish,
independently of every earlier and later basis choice. -/
theorem traceMemoryCoefficient_qubitBasisDephasing_of_switch
    (b : ℤ → Bool) (s : ℤ) {n j : ℕ} (hj : j + 2 ≤ n)
    (hs : b (s + (j : ℤ)) ≠ b (s + (j : ℤ) + 1)) :
    traceMemoryCoefficient (channelTimeWindow (qubitBasisDephasing ∘ b) s n) = 0 := by
  exact le_antisymm
    ((traceMemoryCoefficient_channelTimeWindow_le_subwindow _
      (fun t => qubitBasisDephasing_mapsTo (b t)) s hj).trans_eq
      (traceMemoryCoefficient_qubitBasisDephasing_two_of_ne b _ hs))
    (traceMemoryCoefficient_nonneg _)

/-- Basis switches occurring with gaps bounded by `M` give zero-coefficient
good blocks. No condition is imposed on the steps between the switches. -/
theorem qubitBasisDephasing_hasUniformTraceMemoryBlocks_of_switches
    (b : ℤ → Bool) (M : ℕ)
    (h : ∀ s : ℤ, ∃ j : ℕ, j + 2 ≤ M ∧ b (s + (j : ℤ)) ≠ b (s + (j : ℤ) + 1)) :
    HasUniformTraceMemoryBlocks (qubitBasisDephasing ∘ b) 2 M 0 := by
  intro s
  obtain ⟨j, hj, hne⟩ := h s
  exact ⟨j, hj, (traceMemoryCoefficient_qubitBasisDephasing_two_of_ne b _ hne).le⟩

/-- A binary pinching preserves the identity. -/
theorem binaryPinchMap_apply_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ} (hD : D.IsHermitian) (hDD : D * D = D) :
    binaryPinchMap D 1 = 1 := by
  obtain ⟨h₁, h₂⟩ := binaryPinchMap_fixes_projections hD hDD
  have heq : D + (1 - D) = (1 : Matrix ι ι ℂ) := by abel
  rw [← heq, map_add, h₁, h₂]

private theorem qubitBasisDephasing_preserves_mixed (b : Bool) :
    qubitBasisDephasing b maximallyMixedOn = maximallyMixedOn := by
  have h (D : Qubit) (hD : D.IsHermitian) (hDD : D * D = D) :
      binaryPinchMap D maximallyMixedOn = maximallyMixedOn := by
    rw [maximallyMixedOn, map_smul, binaryPinchMap_apply_one hD hDD]
  cases b
  · exact h _ qubitZDephasingProjection_hermitian qubitZDephasingProjection_mul_self
  · exact h _ qubitXDephasingProjection_hermitian qubitXDephasingProjection_mul_self

/-- After an internal basis switch, the full chronological product is
replacement by the maximally mixed matrix, as an identity on all inputs. -/
theorem qubitBasisDephasing_window_eq_replacement_of_switch
    (b : ℤ → Bool) (s : ℤ) {n j : ℕ} (hj : j + 2 ≤ n)
    (hs : b (s + (j : ℤ)) ≠ b (s + (j : ℤ) + 1)) :
    channelTimeWindow (qubitBasisDephasing ∘ b) s n =
      tracePrepareMap (α := Fin 2) maximallyMixedOn := by
  have hfix : ∀ k, channelTimeWindow (qubitBasisDephasing ∘ b) s k maximallyMixedOn =
      maximallyMixedOn := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [channelTimeWindow, Module.End.mul_apply, ih]
      exact qubitBasisDephasing_preserves_mixed _
  rw [← hfix n]
  exact (traceMemoryCoefficient_eq_zero_iff_eq_tracePrepare _ qubitMaximallyMixed_mem_density).1
    (traceMemoryCoefficient_qubitBasisDephasing_of_switch b s hj hs)

/-- If all steps in a window use the same basis, the two distinct
outcome states of that basis remain fixed throughout. -/
theorem traceMemoryCoefficient_qubitBasisDephasing_of_constant
    (b : ℤ → Bool) (s : ℤ) (n : ℕ)
    (h : ∀ j < n, b (s + (j : ℤ)) = b s) :
    traceMemoryCoefficient (channelTimeWindow (qubitBasisDephasing ∘ b) s n) = 1 := by
  let D : Qubit := if b s then qubitXDephasingProjection else qubitZDephasingProjection
  have hDh : D.IsHermitian := by
    dsimp only [D]
    split
    · exact qubitXDephasingProjection_hermitian
    · exact qubitZDephasingProjection_hermitian
  have hDD : D * D = D := by
    dsimp only [D]
    split
    · exact qubitXDephasingProjection_mul_self
    · exact qubitZDephasingProjection_mul_self
  have heq : qubitBasisDephasing (b s) = binaryPinchMap D := by
    simp only [qubitBasisDephasing, D]
    split <;> rfl
  have hmap (P : Qubit) (hP : binaryPinchMap D P = P) :
      channelTimeWindow (qubitBasisDephasing ∘ b) s n P = P := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [channelTimeWindow, Module.End.mul_apply, ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
      simpa only [Function.comp_apply, h n (Nat.lt_succ_self n), heq] using hP
  have hDtrace : D.trace = 1 ∧ D ≠ 1 - D := by
    dsimp only [D]
    split
    · exact qubitXDephasingProjection_trace_ne
    · exact qubitZDephasingProjection_trace_ne
  obtain ⟨hP, hQ⟩ := qubitProjection_mem_density hDh hDD hDtrace.1
  obtain ⟨hFP, hFQ⟩ := binaryPinchMap_fixes_projections hDh hDD
  exact traceMemoryCoefficient_eq_one_of_fixed_pair
    (channelTimeWindow_mapsTo _ (fun t => qubitBasisDephasing_mapsTo (b t)) s n)
    hP hQ hDtrace.2 (hmap _ hFP) (hmap _ hFQ)

/-- A finite window has coefficient zero exactly when it contains an
adjacent basis switch, and otherwise has coefficient one. -/
theorem traceMemoryCoefficient_qubitBasisDephasing_exact (b : ℤ → Bool) (s : ℤ) (n : ℕ) :
    traceMemoryCoefficient (channelTimeWindow (qubitBasisDephasing ∘ b) s n) =
      if ∃ j : Fin (n - 1), b (s + (j.val : ℤ)) ≠ b (s + (j.val : ℤ) + 1)
      then 0 else 1 := by
  split
  · rename_i h
    obtain ⟨j, hne⟩ := h
    exact traceMemoryCoefficient_qubitBasisDephasing_of_switch b s (by have := j.isLt; omega) hne
  · rename_i h
    apply traceMemoryCoefficient_qubitBasisDephasing_of_constant
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have he : b (s + (j : ℤ)) = b (s + (j : ℤ) + 1) :=
        not_ne_iff.mp (fun hne => h ⟨⟨j, by omega⟩, hne⟩)
      simpa only [Nat.cast_succ, ← add_assoc] using he.symm.trans (ih (Nat.lt_of_succ_lt hj))

end Matrix
