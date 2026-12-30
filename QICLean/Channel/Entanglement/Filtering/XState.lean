/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module


public import QICLean.Channel.Entanglement.QubitRecurrence
public import QICLean.Channel.Entanglement.SeparableOperationPreservation

/-!
# A probability and fidelity test for two-qubit filtering

We use the trace of a successful output and the excess of twice
its unnormalized Bell overlap over this trace. The latter quantity
is nonpositive on PPT inputs to PPT-preserving operations. The
converse needs only positivity and preservation of PPT on states.

An X-state is written as two Hermitian blocks on the even and odd
computational basis vectors. The larger coherence is taken real.
-/

@[expose] public section

noncomputable section

namespace QuantumInfo.XState

open Matrix Finset
open scoped Matrix Kronecker
open scoped ComplexOrder

/-- The two-qubit density operator space, also used before normalization. -/
abbrev Pair := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Trace, the probability of the event for a normalized input. -/
def mass : Pair →ₗ[ℝ] ℝ where
  toFun A := A.trace.re
  map_add' A B := by rw [trace_add, Complex.add_re]
  map_smul' c A := by simp [trace_smul, Complex.real_smul]

/-- Twice the Bell overlap in excess of the success probability.
For a nonzero positive output this is success times `2F−1`. -/
def excess : Pair →ₗ[ℝ] ℝ where
  toFun A := 2 * maxEntangledOverlap 2 A - mass A
  map_add' A B := by rw [maxEntangledOverlap_add, map_add]; ring
  map_smul' c A := by rw [maxEntangledOverlap_smul_real, map_smul]; simp; ring

/-- Allowed success events for the upper bound. In particular
every trace-nonincreasing separable operation is allowed. -/
structure Allowed (Φ : Pair →ₗ[ℂ] Pair) : Prop where
  positive : IsPositiveMap Φ
  trace : IsTraceNonincreasingMap Φ
  ppt : ∀ A, A.PosSemidef → A.IsPPT → (Φ A).IsPPT

variable {A : Pair} {Φ : Pair →ₗ[ℂ] Pair}

theorem Allowed.separable (S : SeparableOperation (Fin 2) (Fin 2) (Fin 2) (Fin 2))
    (ht : IsTraceNonincreasingMap S.map) : Allowed S.map :=
  ⟨S.isCPMap_map.isPositiveMap, ht, fun _ _ h ↦ S.map_isPPT h⟩

theorem Allowed.le (h : Allowed Φ) (ha : A.PosSemidef) : mass (Φ A) ≤ mass A :=
  (Complex.le_def.mp (h.trace A ha)).1

theorem Allowed.ppt_le (h : Allowed Φ) (ha : A.PosSemidef) (ht : A.IsPPT) :
    excess (Φ A) ≤ 0 := by
  have hh := maxEntangledOverlap_le_trace_re_div_of_isPPT (by decide : 0 < 2) (h.ppt A ha ht)
  change 2 * maxEntangledOverlap 2 (Φ A) - (Φ A).trace.re ≤ 0
  push_cast at hh
  linarith

theorem Allowed.bounds (h : Allowed Φ) (ha : A.PosSemidef) :
    -mass (Φ A) ≤ excess (Φ A) ∧ excess (Φ A) ≤ mass (Φ A) := by
  have hh := h.positive _ ha
  change -(Φ A).trace.re ≤ 2 * maxEntangledOverlap 2 (Φ A) - (Φ A).trace.re ∧
    2 * maxEntangledOverlap 2 (Φ A) - (Φ A).trace.re ≤ (Φ A).trace.re
  constructor
  · linarith [maxEntangledOverlap_nonneg_of_posSemidef hh]
  linarith [maxEntangledOverlap_le_trace_re_of_posSemidef hh]

/-- A two-level Hermitian operator on the specified basis vectors. -/
def tile (p q : Fin 2 × Fin 2) (a b : ℝ) (z : ℂ) : Pair :=
  (a : ℂ) • single p p 1 + (b : ℂ) • single q q 1 +
    z • single p q 1 + star z • single q p 1

/-- The even block, with real coherence. -/
def even (a b k : ℝ) := tile (0, 0) (1, 1) a b k

/-- The odd block, allowing an arbitrary secondary coherence. -/
def odd (c d : ℝ) (e : ℂ) := tile (0, 1) (1, 0) c d e

variable {a b c d k : ℝ} {z : ℂ}

theorem point_psd (p : Fin 2 × Fin 2) : (single p p (1 : ℂ)).PosSemidef := by
  simpa using posSemidef_conjTranspose_mul_self (single p p (1 : ℂ))

theorem tile_psd (p q : Fin 2 × Fin 2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : Complex.normSq z ≤ a * b) : (tile p q a b z).PosSemidef := by
  rcases ha.eq_or_lt with h | h
  · subst a
    rw [zero_mul] at hz
    have h0 := Complex.normSq_eq_zero.mp (hz.antisymm (Complex.normSq_nonneg z))
    rw [h0]
    simpa [tile] using (point_psd q).smul hb
  let e (i : Fin 2 × Fin 2) : Fin 2 × Fin 2 → ℂ := Pi.single i (1 : ℂ)
  let u := (a : ℂ) • e p + star z • e q
  have he (i j : Fin 2 × Fin 2) : vecMulVec (e i) (star (e j)) = single i j 1 := by
    simp only [e, Pi.star_single, star_one, ← Matrix.single_eq_single_vecMulVec_single]
  have hh : (a : ℂ) • tile p q a b z =
      vecMulVec u (star u) + ((a * b - Complex.normSq z : ℝ) : ℂ) • single q q 1 := by
    simp only [tile, u, star_add, star_smul, starRingEnd_self_apply, add_vecMulVec, vecMulVec_add,
      smul_vecMulVec, vecMulVec_smul, he, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sub, Complex.ofReal_mul, ← Complex.mul_conj]
    module
  have hh' := ((posSemidef_vecMulVec_self_star u).add
    ((point_psd q).smul (show (0 : ℂ) ≤ (a * b - Complex.normSq z : ℝ) by
      exact_mod_cast sub_nonneg.mpr hz))).smul (inv_pos.mpr h).le
  rw [← hh, Complex.coe_smul, inv_smul_smul₀ h.ne'] at hh'
  exact hh'

theorem even_psd (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : k ^ 2 ≤ a * b) :
    (even a b k).PosSemidef :=
  tile_psd _ _ ha hb (by simpa [Complex.normSq_ofReal, sq] using hk)

theorem even_trace (a b k : ℝ) : (even a b k).trace = ((a + b : ℝ) : ℂ) := by
  simp [even, tile, trace_add, trace_single_eq_of_ne, -Complex.coe_smul]

theorem odd_trace (c d : ℝ) (e : ℂ) : (odd c d e).trace = ((c + d : ℝ) : ℂ) := by
  simp [odd, tile, trace_add, trace_single_eq_of_ne, -Complex.coe_smul]

theorem mass_blocks (a b c d k : ℝ) (e : ℂ) :
    mass (even a b k + odd c d e) = a + b + (c + d) := by
  change (even a b k + odd c d e).trace.re = _
  rw [trace_add, even_trace, odd_trace, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]

theorem excess_blocks (a b c d k : ℝ) (e : ℂ) :
    excess (even a b k + odd c d e) = 2 * k - (c + d) := by
  change 2 * maxEntangledOverlap 2 _ - mass _ = _
  rw [mass_blocks, maxEntangledOverlap_def]
  simp [even, odd, tile, mul_add, trace_add, trace_mul_single,
    omegaProj_two_apply, -Complex.coe_smul]
  ring

private theorem pt_single (p q : Fin 2 × Fin 2) :
    partialTransposeLeft (single p q (1 : ℂ)) = single (q.1, p.2) (p.1, q.2) 1 := by
  rcases p with ⟨p,r⟩
  rcases q with ⟨q,s⟩
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [partialTransposeLeft_apply]
  simp only [Matrix.single_apply, Prod.mk.injEq]
  congr 1
  apply propext
  tauto

theorem blocks_ppt (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hk : k ^ 2 ≤ c * d) (hz : Complex.normSq z ≤ a * b) :
    (even a b k + odd c d z).IsPPT := by
  have he : partialTransposeLeft (even a b k + odd c d z) =
      tile (0, 0) (1, 1) a b (star z) + odd c d k := by
    simp only [even, odd, tile, partialTransposeLeft_add, partialTransposeLeft_smul,
      pt_single, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
    abel
  rw [IsPPT, he]
  exact (tile_psd _ _ ha hb (by simpa using hz)).add
    (tile_psd _ _ hc hd (by simpa [Complex.normSq_ofReal, sq] using hk))

/-- Canonically oriented entangled X-state. Local basis phases permit
real positive even coherence. Order the larger population first in
each block. The odd coherence may have arbitrary complex phase. -/
structure Data where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  k : ℝ
  z : ℂ
  hb : 0 ≤ b
  hba : b ≤ a
  hd : 0 ≤ d
  hdc : d ≤ c
  norm : a + b + (c + d) = 1
  hk : 0 < k
  evenPSD : k ^ 2 ≤ a * b
  oddPSD : Complex.normSq z ≤ c * d
  entangled : c * d < k ^ 2

namespace Data

variable (X : Data)

def state : Pair := even X.a X.b X.k + odd X.c X.d X.z

theorem ha : 0 ≤ X.a := X.hb.trans X.hba
theorem hc : 0 ≤ X.c := X.hd.trans X.hdc

theorem a_pos : 0 < X.a := by
  by_contra! h
  exact (mul_nonpos_of_nonpos_of_nonneg h X.hb).not_gt
    ((pow_pos X.hk 2).trans_le X.evenPSD)

theorem b_pos : 0 < X.b := by
  by_contra! h
  exact (mul_nonpos_of_nonneg_of_nonpos X.ha h).not_gt
    ((pow_pos X.hk 2).trans_le X.evenPSD)

theorem state_psd : X.state.PosSemidef :=
  (even_psd X.ha X.hb X.evenPSD).add (tile_psd _ _ X.hc X.hd X.oddPSD)

theorem state_trace : X.state.trace = 1 := by
  rw [state, trace_add, even_trace, odd_trace, ← Complex.ofReal_add, X.norm, Complex.ofReal_one]

end Data

end QuantumInfo.XState
