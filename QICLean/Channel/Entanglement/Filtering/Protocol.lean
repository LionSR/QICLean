/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Channel.Entanglement.Filtering.OptimalFilter

/-!
# Local attenuation and randomized replacement

An instrument on each qubit accepts a basis label with the given
probability. Both passes are kept coherently. If at least one test
fails the parties may instead return the product state |00⟩.
We give the subchannel on arbitrary inputs, then choose its parameters
to meet the probability and overlap bounds simultaneously.
-/

@[expose] public section

noncomputable section

namespace QuantumInfo.XState

open Matrix Finset
open scoped Matrix Kronecker ComplexOrder

/-- Independent local acceptance probabilities and the probability
of accepting a replacement on the complementary outcome. -/
structure Protocol where
  left : Fin 2 → ℝ
  right : Fin 2 → ℝ
  coin : ℝ
  hl : ∀ i, left i ∈ Set.Icc (0 : ℝ) 1
  hr : ∀ i, right i ∈ Set.Icc (0 : ℝ) 1
  hc : coin ∈ Set.Icc (0 : ℝ) 1

namespace Protocol

variable (P : Protocol)

def prob (i : Fin 2 × Fin 2) := P.left i.1 * P.right i.2

theorem prob_mem (i : Fin 2 × Fin 2) : P.prob i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (P.hl i.1).1 (P.hr i.2).1, (mul_le_of_le_one_right (P.hl i.1).1
    (P.hr i.2).2).trans (P.hl i.1).2⟩

/-- The coherent pass branch. -/
def op : Pair := diagonal fun i ↦ (Real.sqrt (P.prob i) : ℂ)

theorem op_eq : P.op =
    (diagonal fun i ↦ (Real.sqrt (P.left i) : ℂ)) ⊗ₖ
      (diagonal fun i ↦ (Real.sqrt (P.right i) : ℂ)) := by
  rw [op, diagonal_kronecker_diagonal]
  congr 1
  funext i
  rw [prob, Real.sqrt_mul (P.hl i.1).1, Complex.ofReal_mul]

/-- A separable realization. The extra records read out the
computational basis on failure and return the same product state. -/
def operation : SeparableOperation (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  Index := Option (Fin 2 × Fin 2)
  left
    | none => diagonal fun i ↦ (Real.sqrt (P.left i) : ℂ)
    | some i => single 0 i.1 (Real.sqrt (P.coin * (1 - P.prob i)) : ℂ)
  right
    | none => diagonal fun i ↦ (Real.sqrt (P.right i) : ℂ)
    | some i => single 0 i.2 1

theorem diag (A : Pair) (i : Fin 2 × Fin 2) :
    (P.op * A * P.opᴴ) i i = (P.prob i : ℂ) * A i i := by
  rw [op, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, mul_right_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (P.prob_mem i).1]

private theorem reset (A : Pair) (i : Fin 2 × Fin 2) :
    let M := (single (0 : Fin 2) i.1 (Real.sqrt (P.coin * (1 - P.prob i)) : ℂ)) ⊗ₖ
      (single (0 : Fin 2) i.2 1)
    M * A * Mᴴ = (P.coin * (A i i - (P.op * A * P.opᴴ) i i)) •
      single (0, 0) (0, 0) (1 : ℂ) := by
  have hh := mul_nonneg P.hc.1 (sub_nonneg.mpr (P.prob_mem i).2)
  dsimp only
  rw [single_kronecker_single, mul_one, conjTranspose_single, single_mul_mul_single,
    Complex.star_def, Complex.conj_ofReal, smul_single, smul_eq_mul, mul_one, P.diag,
    mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hh]
  push_cast
  congr 1
  ring

/-- Total successful output. The same coin is used on every failure. -/
theorem map_eq (A : Pair) : P.operation.map A = P.op * A * P.opᴴ +
    ((P.coin : ℂ) * (A.trace - (P.op * A * P.opᴴ).trace)) • single (0, 0) (0, 0) 1 := by
  rw [SeparableOperation.map_apply]
  unfold operation
  dsimp only
  rw [Fintype.sum_option]
  simp only [P.reset A, ← Finset.sum_smul, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← P.op_eq]
  rfl

theorem trace_le (A : Pair) (hA : A.PosSemidef) :
    (P.op * A * P.opᴴ).trace ≤ A.trace := by
  apply Finset.sum_le_sum
  intro i _
  rw [diag_apply, diag_apply, P.diag]
  exact mul_le_of_le_one_left hA.diag_nonneg (by exact_mod_cast (P.prob_mem i).2)

theorem allowed : Allowed P.operation.map := by
  apply Allowed.separable
  intro A hA
  rw [P.map_eq, trace_add, trace_smul, trace_single_eq_same, smul_eq_mul, mul_one]
  exact add_le_of_le_sub_left (mul_le_of_le_one_left (sub_nonneg.mpr (P.trace_le A hA))
    (by exact_mod_cast P.hc.2))

theorem mass_map (A : Pair) : mass (P.operation.map A) =
    mass (P.op * A * P.opᴴ) + P.coin * (mass A - mass (P.op * A * P.opᴴ)) := by
  change (P.operation.map A).trace.re = _ + _
  rw [P.map_eq, trace_add, trace_smul, trace_single_eq_same, smul_eq_mul, mul_one,
    Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]
  rfl

theorem excess_map (A : Pair) : excess (P.operation.map A) = excess (P.op * A * P.opᴴ) := by
  rw [P.map_eq, map_add]
  suffices hh : ∀ c : ℂ, excess (c • single (0, 0) (0, 0) 1) = 0 by rw [hh, add_zero]
  intro c
  change 2 * maxEntangledOverlap 2 _ -
    Complex.re (trace (c • single (0, 0) (0, 0) (1 : ℂ) : Pair)) = _
  rw [maxEntangledOverlap_def]
  simp [trace_mul_single, omegaProj_two_apply]

private theorem restrict_point (i j : Fin 2 × Fin 2) :
    P.op * single i j 1 * P.opᴴ =
      (↑(Real.sqrt (P.prob i) * Real.sqrt (P.prob j)) : ℂ) • single i j 1 := by
  ext p q
  rw [op, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply, single_apply, Complex.ofReal_mul]
  split
  next h => rw [h.1, h.2]; simp
  simp

theorem restrict_tile (i j : Fin 2 × Fin 2) (a b : ℝ) (z : ℂ) :
    P.op * tile i j a b z * P.opᴴ = tile i j (a * P.prob i) (b * P.prob j)
      ((↑(Real.sqrt (P.prob i) * Real.sqrt (P.prob j)) : ℂ) * z) := by
  simp only [tile, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    P.restrict_point, Real.mul_self_sqrt (P.prob_mem i).1, Real.mul_self_sqrt (P.prob_mem j).1,
    Complex.ofReal_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
  module

end Protocol

namespace Data

variable (X : Data) {y w : ℝ}

/-- Local filters for the designated point. The squared entries are
`(ru, 1)` and `(y/u, y/r)`, where `r,u` are the two amplitude ratios. -/
def filter (hy : 0 < y) (hy' : y ≤ 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) : Protocol where
  left := ![ratio X.a X.b y * ratio X.c X.d y, 1]
  right := ![y / ratio X.c X.d y, y / ratio X.a X.b y]
  coin := w
  hl := by
    have hr : 0 < ratio X.a X.b y := hy.trans_le (le_max_left _ _)
    have hu : 0 < ratio X.c X.d y := hy.trans_le (le_max_left _ _)
    intro i
    fin_cases i
    · exact ⟨(mul_pos hr hu).le, (mul_le_of_le_one_right hr.le
        (ratio_le_one X.hd X.hdc hy')).trans (ratio_le_one X.hb X.hba hy')⟩
    exact ⟨zero_le_one, le_rfl⟩
  hr := by
    have hh (a b : ℝ) : y / ratio a b y ∈ Set.Icc (0 : ℝ) 1 := by
      have hr : y ≤ ratio a b y := le_max_left _ _
      exact ⟨div_nonneg hy.le (hy.le.trans hr), (div_le_one (hy.trans_le hr)).mpr hr⟩
    intro i
    fin_cases i
    · exact hh X.c X.d
    exact hh X.a X.b
  hc := hw

private theorem amp (hy : 0 < y) {r : ℝ} (hr : 0 < r) :
    Real.sqrt (y * r) * Real.sqrt (y / r) = y := by
  rw [← Real.sqrt_mul (mul_pos hy hr).le, show y * r * (y / r) = y ^ 2 by field_simp,
    Real.sqrt_sq hy.le]

theorem pass_state (hy : 0 < y) (hy' : y ≤ 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    let P := X.filter hy hy' hw
    let r := ratio X.a X.b y
    let u := ratio X.c X.d y
    P.op * X.state * P.opᴴ = even (X.a * (y * r)) (X.b * (y / r)) (y * X.k) +
      odd (X.c * (y * u)) (X.d * (y / u)) (y * X.z) := by
  intro P r u
  have hr : 0 < r := hy.trans_le (le_max_left _ _)
  have hu : 0 < u := hy.trans_le (le_max_left _ _)
  have hp : P.prob (0, 0) = y * r := by
    change r * u * (y / u) = y * r
    field_simp
  have hq : P.prob (0, 1) = y * u := by
    change r * u * (y / r) = y * u
    field_simp
  have hs : P.prob (1, 0) = y / u := one_mul _
  have ht : P.prob (1, 1) = y / r := one_mul _
  rw [state, Matrix.mul_add, Matrix.add_mul, even, odd, P.restrict_tile, P.restrict_tile,
    hp, hq, hs, ht, amp hy hr, amp hy hu, even, odd, Complex.ofReal_mul]

/-- The coin changes the probability by a fraction of the remaining mass
and leaves the excess unchanged. -/
theorem filter_performance (hy : 0 < y) (hy' : y ≤ 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    let B := (X.filter hy hy' hw).operation.map X.state
    mass B = X.prob y + w * (1 - X.prob y) ∧ excess B = X.gain y := by
  have hm : mass X.state = 1 := by
    change X.state.trace.re = 1
    rw [X.state_trace, Complex.one_re]
  dsimp only
  rw [Protocol.excess_map, Protocol.mass_map, hm, X.pass_state hy hy' hw,
    mass_blocks, excess_blocks, prob, gain, weight_eq X.hb X.hba hy, weight_eq X.hd X.hdc hy]
  exact ⟨rfl, by ring⟩

/-- Diagonal filtering alone meets both bounds. -/
theorem attain (hy : 0 < y) (hy' : y ≤ 1) :
    ∃ P : Protocol, P.coin = 0 ∧ mass (P.operation.map X.state) = X.prob y ∧
      excess (P.operation.map X.state) = X.gain y := by
  have h : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨X.filter hy hy' h, rfl, ?_⟩
  simpa only [zero_mul, add_zero] using X.filter_performance hy hy' h

/-- All probabilities from the last efficient filter through certainty. -/
theorem attain_global {q : ℝ} (hq : X.prob X.cap ≤ q) (hq' : q ≤ 1) :
    ∃ P : Protocol, mass (P.operation.map X.state) = q ∧
      excess (P.operation.map X.state) = X.gain X.cap := by
  by_cases he : X.prob X.cap = 1
  · obtain ⟨P, -, hp, hg⟩ := X.attain X.cap_pos X.cap_le_one
    exact ⟨P, hp.trans (hq.antisymm (hq'.trans he.ge)), hg⟩
  have hr := sub_pos.mpr ((hq.trans hq').lt_of_ne he)
  have hw : (q - X.prob X.cap) / (1 - X.prob X.cap) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hq) hr.le,
      (div_le_one hr).mpr (sub_le_sub_right hq' _)⟩
  refine ⟨X.filter X.cap_pos X.cap_le_one hw, ?_⟩
  simpa only [div_mul_cancel₀ _ hr.ne', add_sub_cancel] using
    X.filter_performance X.cap_pos X.cap_le_one hw

/-- Exact operational tradeoff. A single pair of local filters with
randomized replacement attains every prescribed probability and
maximizes the conditional Bell fraction even against allowed events
which succeed more often. -/
theorem optimal {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) :
    ∃ P : Protocol, mass (P.operation.map X.state) = q ∧
      ∀ Φ : Pair →ₗ[ℂ] Pair, Allowed Φ → q ≤ mass (Φ X.state) →
      maxEntangledOverlap 2 (Φ X.state) / mass (Φ X.state) ≤
        maxEntangledOverlap 2 (P.operation.map X.state) / q := by
  suffices hex : ∃ P : Protocol, mass (P.operation.map X.state) = q ∧
      ∀ Φ : Pair →ₗ[ℂ] Pair, Allowed Φ → q ≤ mass (Φ X.state) →
        excess (Φ X.state) * q ≤ excess (P.operation.map X.state) * mass (Φ X.state) by
    obtain ⟨P, hp, hh⟩ := hex
    refine ⟨P, hp, fun Φ h ht ↦ (div_le_div_iff₀ (hq.trans_le ht) hq).mpr ?_⟩
    have hb := hh Φ h ht
    change (2 * maxEntangledOverlap 2 _ - _) * _ ≤ (2 * maxEntangledOverlap 2 _ - _) * _ at hb
    rw [hp] at hb
    linarith only [hb]
  rcases le_total q (X.prob X.cap) with h | h
  · obtain ⟨y, ⟨hy, hy', rfl⟩, -⟩ := X.prob_range hq h
    obtain ⟨P, -, hp, hg⟩ := X.attain hy (hy'.trans X.cap_le_one)
    refine ⟨P, hp, fun Φ hf ht ↦ ?_⟩
    rw [hg]
    exact X.fidelity_bound hf hy hy' ht
  obtain ⟨P, hp, hg⟩ := X.attain_global h hq'
  refine ⟨P, hp, fun Φ hf ht ↦ ?_⟩
  rw [hg]
  have hg' : 0 ≤ X.gain X.cap := by
    obtain ⟨_, hn, he, -⟩ := X.supporting_line hf X.cap_pos le_rfl
    exact (mul_nonneg hn (X.prob_pos X.cap_pos).le).trans he
  exact (mul_le_mul_of_nonneg_right (X.global_bound hf) hq.le).trans
    (mul_le_mul_of_nonneg_left ht hg')

end Data

end QuantumInfo.XState
