/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Positive.TraceMemoryDephasing
import QICLean.Channel.KrausMap.SupportCompletion
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Periodic qubit reset and flip

A basis swap after computational dephasing gives the qubit channel in
Example 3 of Pathirana, *Asymptotic Replacement for Quantum Channel Products*.
Alternating this channel with a reset gives exact two-step forgetting but the
mean of the moving density states is not fixed by the mean channel.
-/

@[expose] public section

open scoped ComplexOrder

noncomputable section

namespace Matrix

local notation "Qubit" => Matrix (Fin 2) (Fin 2) ℂ
local notation "QubitMap" => Module.End ℂ Qubit
local notation "P " i:max => (Matrix.single (i : Fin 2) i (1 : ℂ) : Qubit)

/-- The exchange of the two basis states of a qubit. -/
def qubitSwapBasis : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

/-- Dephase a qubit in the coordinate basis and interchange the populations. -/
def qubitDephasedFlip : QubitMap :=
  (equivReindexMap qubitSwapBasis).comp qubitZDephasing

/-- Dephasing followed by a basis swap is completely positive and trace preserving. -/
theorem qubitDephasedFlip_isChannel : IsChannel qubitDephasedFlip :=
  isChannel_comp qubitZDephasing_isChannel
    (equivReindexMap_isChannel qubitSwapBasis)

/-- The dephased flip exchanges the diagonal entries and removes the off-diagonal entries. -/
theorem qubitDephasedFlip_apply (X : Qubit) :
    qubitDephasedFlip X = !![X 1 1, 0; 0, X 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitDephasedFlip, qubitZDephasing_apply, equivReindexMap, reindex_apply,
      qubitSwapBasis]

private theorem qubitDephasedFlip_single (i : Fin 2) :
    qubitDephasedFlip (P i) = P (qubitSwapBasis i) := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [qubitDephasedFlip_apply, qubitSwapBasis, Equiv.swap_apply_def, single]

/-- The dephased flip alone has one trace-one fixed point, despite its
period-two action on the coordinate states. -/
theorem qubitDephasedFlip_fixed_iff (X : Qubit) (hX : X.trace = 1) :
    qubitDephasedFlip X = X ↔ X = (2⁻¹ : ℂ) • (1 : Qubit) := by
  constructor
  · intro h
    rw [qubitDephasedFlip_apply] at h
    have entry (i j : Fin 2) := congrArg (fun Y : Qubit => Y i j) h
    have heq : X 1 1 = X 0 0 := entry 0 0
    have htr : X 0 0 + X 1 1 = 1 := by
      simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] using hX
    have ha : X 0 0 = 2⁻¹ := by linear_combination (htr - heq) / 2
    have hb : X 1 1 = 2⁻¹ := heq.trans ha
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [one_apply, smul_apply, smul_eq_mul] using ha
    · simpa [one_apply, smul_apply, smul_eq_mul] using (entry 0 1).symm
    · simpa [one_apply, smul_apply, smul_eq_mul] using (entry 1 0).symm
    · simpa [one_apply, smul_apply, smul_eq_mul] using hb
  · intro h
    rw [h, qubitDephasedFlip_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]

/-- Every power preserves the trace distance between the two coordinate
states, so no length of the constant dephased-flip process forgets. -/
theorem traceMemoryCoefficient_qubitDephasedFlip_pow (n : ℕ) :
    traceMemoryCoefficient (qubitDephasedFlip ^ n) = 1 := by
  have hC : Set.MapsTo qubitDephasedFlip (densityMatrices 2) (densityMatrices 2) :=
    fun X hX => ⟨qubitDephasedFlip_isChannel.map_posSemidef hX.1,
      (qubitDephasedFlip_isChannel.tp X).trans hX.2⟩
  have hpow (k : ℕ) : Set.MapsTo (qubitDephasedFlip ^ k)
      (densityMatrices 2) (densityMatrices 2) := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact fun _ hX => hX
    | succ k ih =>
      rw [pow_succ']
      exact fun _ hX => hC (ih hX)
  have hp := single_mem_densityMatrices (0 : Fin 2)
  have hq := single_mem_densityMatrices (1 : Fin 2)
  have hne : (P 0) ≠ P 1 := single_diag_ne_of_ne (by decide)
  have himages (k : ℕ) :
      ((qubitDephasedFlip ^ k) (P 0) = P 0 ∧ (qubitDephasedFlip ^ k) (P 1) = P 1) ∨
      ((qubitDephasedFlip ^ k) (P 0) = P 1 ∧ (qubitDephasedFlip ^ k) (P 1) = P 0) := by
    induction k with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · right
        simp [pow_succ', h0, h1, qubitDephasedFlip_single, qubitSwapBasis]
      · left
        simp [pow_succ', h0, h1, qubitDephasedFlip_single, qubitSwapBasis]
  rcases himages n with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact traceMemoryCoefficient_eq_one_of_fixed_pair (hpow n) hp hq hne h0 h1
  · have hb := traceNorm_map_sub_le_traceMemoryCoefficient (qubitDephasedFlip ^ n) hp hq
    rw [h0, h1, show (P 1) - P 0 = (-1 : ℂ) • ((P 0) - P 1) by simp,
      traceNorm_smul, norm_neg, norm_one, one_mul] at hb
    exact le_antisymm (traceMemoryCoefficient_le_one_of_mapsTo (hpow n))
      ((le_mul_iff_one_le_left ((traceNorm_pos_iff _).2 (sub_ne_zero.mpr hne))).1 hb)

/-- At the false phase, reset to the first coordinate; at the true phase,
dephase and flip. The phase changes after each step. -/
def qubitResetFlip (phase : Bool) : QubitMap :=
  if phase then qubitDephasedFlip else tracePrepareMap (P 0)

/-- Both steps of the alternating process are completely positive and trace preserving. -/
theorem qubitResetFlip_isChannel (phase : Bool) : IsChannel (qubitResetFlip phase) := by
  cases phase
  · have h := single_mem_densityMatrices (0 : Fin 2)
    exact tracePrepareMap_isChannel _ h.1 h.2
  · exact qubitDephasedFlip_isChannel

/-- The state before a reset is the second coordinate state, and before
a flip it is the first coordinate state. -/
def qubitResetFlipState (phase : Bool) : Qubit :=
  if phase then P 0 else P 1

/-- Both phase states are coordinate density matrices. -/
theorem qubitResetFlipState_mem_densityMatrices (phase : Bool) :
    qubitResetFlipState phase ∈ densityMatrices 2 := by
  cases phase
  · exact single_mem_densityMatrices 1
  · exact single_mem_densityMatrices 0

/-- The two coordinate states form a stationary section for the phase flip. -/
theorem qubitResetFlipState_stationary (phase : Bool) :
    qubitResetFlip phase (qubitResetFlipState phase) = qubitResetFlipState (!phase) := by
  cases phase
  · change tracePrepareMap (P 0) (P 1) = P 0
    rw [tracePrepareMap_apply, (single_mem_densityMatrices (1 : Fin 2)).2, one_smul]
  · change qubitDephasedFlip (P 0) = P 1
    rw [qubitDephasedFlip_single]
    simp [qubitSwapBasis]

/-- Two consecutive steps exactly replace any matrix by its trace times
the state at the terminal phase. -/
theorem qubitResetFlip_two (phase : Bool) :
    qubitResetFlip (!phase) * qubitResetFlip phase =
      tracePrepareMap (qubitResetFlipState phase) := by
  apply LinearMap.ext
  intro X
  rw [mul_apply_eq_comp, tracePrepareMap_apply]
  cases phase
  · change qubitDephasedFlip (tracePrepareMap (P 0) X) = X.trace • P 1
    rw [tracePrepareMap_apply, map_smul, qubitDephasedFlip_single]
    simp [qubitSwapBasis]
  · change tracePrepareMap (P 0) (qubitDephasedFlip X) = X.trace • P 0
    rw [tracePrepareMap_apply, qubitDephasedFlip_isChannel.tp]

/-- Every length at least two exactly replaces, for any alternating phase
function on the integer timeline. -/
theorem channelTimeWindow_qubitResetFlip_eq_tracePrepare
    (phase : ℤ → Bool) (hs : ∀ s, phase (s + 1) = !(phase s))
    (s : ℤ) (n : ℕ) :
    channelTimeWindow (qubitResetFlip ∘ phase) s (n + 2) =
      tracePrepareMap (qubitResetFlipState (phase (s + ((n + 2 : ℕ) : ℤ)))) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, channelTimeWindow, Nat.cast_one, Nat.cast_zero, add_zero,
      Function.comp_apply, mul_one]
    rw [hs, qubitResetFlip_two]
    have he : s + (2 : ℤ) = s + 1 + 1 := by omega
    rw [show ((2 : ℕ) : ℤ) = 2 by norm_num, he, hs, hs, Bool.not_not]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, channelTimeWindow, ih]
    apply LinearMap.ext
    intro X
    simp only [mul_apply_eq_comp, Function.comp_apply, tracePrepareMap_apply, map_smul,
      Nat.cast_add, Nat.cast_one, ← add_assoc, hs, qubitResetFlipState_stationary]

/-- The alternating phase process can be realized on the integer timeline,
with either initial phase. -/
theorem exists_qubitResetFlip_phase (b : Bool) :
    ∃ phase : ℤ → Bool, phase 0 = b ∧ ∀ s, phase (s + 1) = !(phase s) := by
  refine ⟨fun s => if s % 2 = 0 then b else !b, by simp, ?_⟩
  intro s
  have hp : (s + 1) % 2 = 0 ↔ s % 2 ≠ 0 := by omega
  by_cases h : s % 2 = 0 <;> simp [h, hp]

/-- Every length at least two in the pullback sequence has already reached its
terminal replacement, rather than only approaching it. -/
theorem channelPullbackWindow_qubitResetFlip_eq_tracePrepare
    (phase : ℤ → Bool) (hs : ∀ s, phase (s + 1) = !(phase s))
    (t : ℤ) (n : ℕ) :
    channelPullbackWindow (qubitResetFlip ∘ phase) t (n + 2) =
      tracePrepareMap (qubitResetFlipState (phase t)) := by
  rw [channelPullbackWindow, channelTimeWindow_qubitResetFlip_eq_tracePrepare phase hs,
    sub_add_cancel]

/-- A stationary section for the two phases has no freedom, since its values
are images of two-step replacement maps. -/
theorem qubitResetFlipState_unique (ρ : Bool → Qubit)
    (hρ : ∀ b, ρ b ∈ densityMatrices 2)
    (hstat : ∀ b, qubitResetFlip b (ρ b) = ρ (!b)) :
    ρ = qubitResetFlipState := by
  funext b
  have hw := LinearMap.congr_fun (qubitResetFlip_two b) (ρ b)
  rw [mul_apply_eq_comp, hstat, hstat, Bool.not_not, tracePrepareMap_apply,
    (hρ b).2, one_smul] at hw
  exact hw

/-- Average of the two one-step channels with equal phase weights. -/
def qubitResetFlipMean : QubitMap :=
  (2⁻¹ : ℂ) • (qubitResetFlip false + qubitResetFlip true)

private theorem qubitResetFlipMean_apply (X : Qubit) :
    qubitResetFlipMean X = !![(X.trace + X 1 1) / 2, 0; 0, X 0 0 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitResetFlipMean, qubitResetFlip, qubitDephasedFlip_apply, single, div_eq_mul_inv,
      smul_apply, smul_eq_mul, mul_add, add_mul, mul_comm]

/-- The equal-weight mean of the stationary section is maximally mixed. -/
theorem qubitResetFlipState_mean :
    (2⁻¹ : ℂ) • (qubitResetFlipState false + qubitResetFlipState true) =
      (2⁻¹ : ℂ) • (1 : Qubit) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitResetFlipState, single, one_apply, smul_apply, smul_eq_mul]

/-- The equal-weight average of the moving states is not fixed by the
equal-weight average of the one-step maps. -/
theorem qubitResetFlipMean_not_fixed :
    qubitResetFlipMean ((2⁻¹ : ℂ) • (1 : Qubit)) ≠ (2⁻¹ : ℂ) • (1 : Qubit) := by
  intro h
  have hv := congrArg (fun X : Qubit => X 0 0) h
  rw [qubitResetFlipMean_apply] at hv
  norm_num [Matrix.trace, Fin.sum_univ_two, one_apply, smul_apply, smul_eq_mul] at hv

private theorem qubitResetFlipMean_fixed_populations (a b : ℂ)
    (ha : (1 + b) / 2 = a) (hb : a / 2 = b) :
    a = 2 / 3 ∧ b = 1 / 3 := by
  have h : a = 2 / 3 := by linear_combination -(4 / 3 : ℂ) * ha - (2 / 3 : ℂ) * hb
  exact ⟨h, by linear_combination (1 / 2 : ℂ) * h - hb⟩

private theorem qubit_eq_of_entries {X Y : Qubit}
    (e00 : X 0 0 = Y 0 0) (e01 : X 0 1 = Y 0 1)
    (e10 : X 1 0 = Y 1 0) (e11 : X 1 1 = Y 1 1) : X = Y := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact e00
  · exact e01
  · exact e10
  · exact e11

private theorem eq_qubitResetFlipMean_fixed_of_entries (X : Qubit)
    (h : !![(1 + X 1 1) / 2, 0; 0, X 0 0 / 2] = X) :
    X = !![2 / 3, 0; 0, 1 / 3] := by
  have h00 : (1 + X 1 1) / 2 = X 0 0 := congrArg (fun Y : Qubit ↦ Y 0 0) h
  have h11 : X 0 0 / 2 = X 1 1 := congrArg (fun Y : Qubit ↦ Y 1 1) h
  have h01 : X 0 1 = 0 := congrArg (fun Y : Qubit ↦ Y 0 1) h.symm
  have h10 : X 1 0 = 0 := congrArg (fun Y : Qubit ↦ Y 1 0) h.symm
  obtain ⟨ha, hb⟩ := qubitResetFlipMean_fixed_populations (X 0 0) (X 1 1) h00 h11
  exact qubit_eq_of_entries ha h01 h10 hb

/-- The mean channel has a different unique trace-one fixed point, with
populations two thirds and one third. -/
theorem qubitResetFlipMean_fixed_iff (X : Qubit) (hX : X.trace = 1) :
    qubitResetFlipMean X = X ↔ X = !![2 / 3, 0; 0, 1 / 3] := by
  constructor
  · intro h
    rw [qubitResetFlipMean_apply, hX] at h
    exact eq_qubitResetFlipMean_fixed_of_entries X h
  · intro h
    rw [qubitResetFlipMean_apply, hX, h]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num

/-- The diagonal fixed point of the mean channel is a density matrix. -/
theorem qubitResetFlipMean_fixed_mem_densityMatrices :
    (!![2 / 3, 0; 0, 1 / 3] : Qubit) ∈ densityMatrices 2 := by
  let d : Fin 2 → ℂ := ![2 / 3, 1 / 3]
  have hd : diagonal d = (!![2 / 3, 0; 0, 1 / 3] : Qubit) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d]
  rw [← hd]
  refine ⟨PosSemidef.diagonal ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [d] <;> positivity
  · norm_num [trace_diagonal, Fin.sum_univ_two, d]

end Matrix
