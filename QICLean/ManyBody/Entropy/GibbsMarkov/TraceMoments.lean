/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Sites.JointFluctuation
import QICLean.Algebra.Matrix.TraceMoments

/-!
# Centered moments of a split interaction

For a decomposition into two supported summands subtract the
conditional means of the outer terms. In traces of degree at most
four all words with a single centered occurrence vanish. Only two
cyclic words survive in degree four.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace ManyBody.GlobalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {D E S : Finset V} {H K : Matrix (Config X) (Config X) ℂ}
local notation "Op" => Matrix (Config X) (Config X) ℂ

/-- Alternating sum of four real trace moments. -/
noncomputable def jointMoment (D E : Finset V) (M : Op) (k : ℕ) : ℝ :=
  (M ^ k).trace.re - (regionExpectation D M ^ k).trace.re -
    (regionExpectation E M ^ k).trace.re + (regionExpectation (D ∩ E) M ^ k).trace.re

/-- The quadratic moment is exactly the square of the projected part. -/
theorem jointMoment_two (D E : Finset V) (M : Op) :
    jointMoment D E M 2 = ((jointFluctuation D E M) ^ 2).trace.re := by
  simp only [jointMoment, trace_jointFluctuation_sq, Complex.add_re, Complex.sub_re]

/-- Continuity of each trace moment. -/
theorem continuous_jointMoment (D E : Finset V) (k : ℕ) :
    Continuous (fun M : Op ↦ jointMoment D E M k) := by
  have h (S : Finset V) : Continuous (fun M : Op ↦ regionExpectation S M) :=
    (regionExpectationCLM S).continuous
  have hr (f : Op → Op) (hf : Continuous f) : Continuous (fun M ↦ (f M ^ k).trace.re) :=
    Complex.continuous_re.comp (Continuous.matrix_trace (hf.pow k))
  exact (((hr _ continuous_id).sub (hr _ (h D))).sub (hr _ (h E))).add (hr _ (h _))

private theorem tr_zero {L N : Matrix (Config X) (Config X) ℂ}
    (h : regionExpectation D L = 0) (hn : N ∈ supportedOperators X D) :
    (L * N).trace = 0 := by
  rw [← trace_regionExpectation_mul L hn, h, zero_mul, trace_zero]

private theorem tr_zero' {L N : Matrix (Config X) (Config X) ℂ}
    (h : regionExpectation D L = 0) (hn : N ∈ supportedOperators X D) :
    (N * L).trace = 0 := by
  rw [trace_mul_comm, tr_zero h hn]

private theorem centered_data (h : jointFluctuation D E H = 0) :
    let P := regionExpectation D H
    let Q := regionExpectation E H
    let M := regionExpectation (D ∩ E) H
    let L := H - Q
    let R := H - P
    H = P + R ∧ P = L + M ∧ Q = M + R ∧ L ∈ supportedOperators X D ∧
    R ∈ supportedOperators X E ∧ regionExpectation E L = 0 ∧ regionExpectation D R = 0 := by
  dsimp only
  unfold jointFluctuation at h
  have hl : H - regionExpectation E H =
      regionExpectation D H - regionExpectation (D ∩ E) H := by
    rw [← sub_eq_zero]
    convert h using 1
    abel
  have hr : H - regionExpectation D H =
      regionExpectation E H - regionExpectation (D ∩ E) H := by
    rw [← sub_eq_zero]
    convert h using 1
    abel
  refine ⟨(add_sub_cancel _ _).symm, by rw [hl, sub_add_cancel], by rw [hr, add_sub_cancel],
    ?_, ?_, ?_, ?_⟩
  · rw [hl]
    exact sub_mem (regionExpectation_mem_supportedOperators _ _)
      (supportedOperators_mono Finset.inter_subset_left
        (regionExpectation_mem_supportedOperators _ _))
  · rw [hr]
    exact sub_mem (regionExpectation_mem_supportedOperators _ _)
      (supportedOperators_mono Finset.inter_subset_right
        (regionExpectation_mem_supportedOperators _ _))
  all_goals rw [regionExpectation_sub, regionExpectation_regionExpectation, sub_self]

/-- The alternating square of the four matrices for a split Hamiltonian
is the anticommutator of the two conditionally centered terms. -/
theorem alternating_sq_of_split (h : jointFluctuation D E H = 0) :
    let L := H - regionExpectation E H
    let R := H - regionExpectation D H
    H ^ 2 - regionExpectation D H ^ 2 - regionExpectation E H ^ 2 +
      regionExpectation (D ∩ E) H ^ 2 = L * R + R * L := by
  dsimp only
  have hm : regionExpectation (D ∩ E) H =
      -(H - regionExpectation D H - regionExpectation E H) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h
  rw [hm]
  noncomm_ring

private theorem centered_products {L R : Matrix (Config X) (Config X) ℂ}
    (hl : L ∈ supportedOperators X D) (hr : R ∈ supportedOperators X E)
    (h₁ : regionExpectation E L = 0) (h₂ : regionExpectation D R = 0) :
    jointFluctuation D E (L * R + R * L) = L * R + R * L := by
  have hzero {A B : Matrix (Config X) (Config X) ℂ} {T : Finset V}
      (ha : A ∈ supportedOperators X T) (hb : regionExpectation T B = 0) :
      regionExpectation T (A * B + B * A) = 0 := by
    have hu := regionExpectation_mul_mul (A := B) ha (one_mem _)
    have hv := regionExpectation_mul_mul (A := B) (one_mem _) ha
    simp only [hb, one_mul, mul_one, mul_zero, zero_mul] at hu hv
    rw [regionExpectation_add, hu, hv, zero_add]
  rw [jointFluctuation_eq_sub, add_comm, hzero hr h₁, sub_zero,
    add_comm (R * L), hzero hl h₂, sub_zero]

/-- The joint fluctuation of the square has no contribution from the
central term, even if the central term does not commute with either side. -/
theorem jointFluctuation_sq_of_split (h : jointFluctuation D E H = 0) :
    let L := H - regionExpectation E H
    let R := H - regionExpectation D H
    jointFluctuation D E (H ^ 2) = L * R + R * L := by
  obtain ⟨_, _, _, hl, hr, h₁, h₂⟩ := centered_data h
  have hp : regionExpectation D H ^ 2 ∈ supportedOperators X D :=
    pow_mem (regionExpectation_mem_supportedOperators _ _) _
  have hq : regionExpectation E H ^ 2 - regionExpectation (D ∩ E) H ^ 2 ∈
      supportedOperators X E := sub_mem (pow_mem (regionExpectation_mem_supportedOperators _ _) _)
    (pow_mem (supportedOperators_mono Finset.inter_subset_right
      (regionExpectation_mem_supportedOperators _ _)) _)
  have hu := alternating_sq_of_split h
  dsimp only at hu ⊢
  have he : jointFluctuation D E (H ^ 2 -
      ((H - regionExpectation E H) * (H - regionExpectation D H) +
      (H - regionExpectation D H) * (H - regionExpectation E H))) = 0 := by
    refine jointFluctuation_eq_zero_iff.mpr ⟨_, hp, _, hq, ?_⟩
    rw [← hu]
    abel
  have hsub (A B : Op) : jointFluctuation D E (A - B) =
      jointFluctuation D E A - jointFluctuation D E B := by
    simp only [jointFluctuation, regionExpectation_sub]
    abel
  rw [hsub, centered_products hl hr h₁ h₂] at he
  exact sub_eq_zero.mp he

/-- Vanishing of the alternating cubic moment for any split. -/
theorem jointMoment_three_of_split (h : jointFluctuation D E H = 0) :
    jointMoment D E H 3 = 0 := by
  obtain ⟨hH, _, hq, _, hr, h₁, h₂⟩ := centered_data h
  have hp := regionExpectation_mem_supportedOperators D H
  have hm := supportedOperators_mono Finset.inter_subset_left
    (regionExpectation_mem_supportedOperators (D ∩ E) H)
  have he := tr_zero h₁ (pow_mem hr 2)
  have hl : H - regionExpectation E H =
      regionExpectation D H - regionExpectation (D ∩ E) H := by
    rw [hq, ← sub_sub, sub_right_comm, sub_sub_cancel]
  rw [hl, sub_mul, trace_sub] at he
  unfold jointMoment
  conv_lhs =>
    lhs
    lhs
    lhs
    rw [hH, trace_add_cube]
  rw [hq, trace_add_cube, tr_zero' h₂ (pow_mem hp 2), tr_zero' h₂ (pow_mem hm 2),
    sub_eq_zero.mp he]
  simp only [Complex.add_re]
  ring

private theorem fourth_mixed {L M R : Matrix (Config X) (Config X) ℂ}
    (hl : L ∈ supportedOperators X D) (hr : R ∈ supportedOperators X E)
    (hm : M ∈ supportedOperators X D) (hn : M ∈ supportedOperators X E)
    (h₁ : regionExpectation E L = 0) (h₂ : regionExpectation D R = 0) :
    ((L + M + R) ^ 4).trace - ((L + M) ^ 4).trace - ((M + R) ^ 4).trace +
      (M ^ 4).trace = 4 * (L ^ 2 * R ^ 2).trace + 2 * (L * R * L * R).trace := by
  have ha : ((L + M) * R ^ 3).trace = (M * R ^ 3).trace := by
    rw [add_mul, trace_add, tr_zero h₁ (pow_mem hr 3), zero_add]
  have hb : ((L + M) ^ 2 * R ^ 2).trace = (L ^ 2 * R ^ 2).trace + (M ^ 2 * R ^ 2).trace := by
    rw [sq (L + M), add_mul, mul_add, mul_add, add_mul, add_mul, add_mul, trace_add,
      trace_add, trace_add, mul_assoc L M, mul_assoc M L, trace_mul_comm M (L * R ^ 2),
      mul_assoc L (R ^ 2), tr_zero h₁ (mul_mem hn (pow_mem hr 2)),
      tr_zero h₁ (mul_mem (pow_mem hr 2) hn), add_zero, zero_add, sq L, sq M]
  have hc : ((L + M) * R * (L + M) * R).trace =
      (L * R * L * R).trace + (M * R * M * R).trace := by
    simp only [add_mul, mul_add, trace_add, mul_assoc]
    rw [trace_mul_comm M (R * (L * R)), mul_assoc R (L * R), mul_assoc L R,
      trace_mul_comm R, mul_assoc L, mul_assoc R,
      tr_zero h₁ (mul_mem hr (mul_mem hn hr))]
    ring
  rw [trace_add_fourth (L + M), trace_add_fourth M, tr_zero' h₂ (pow_mem (add_mem hl hm) 3),
    tr_zero' h₂ (pow_mem hm 3), ha, hb, hc]
  ring

/-- Only the two cyclic words with two occurrences of each centered
term remain at fourth order. -/
theorem jointMoment_four_of_split (h : jointFluctuation D E H = 0) :
    let L := H - regionExpectation E H
    let R := H - regionExpectation D H
    jointMoment D E H 4 = 4 * (L ^ 2 * R ^ 2).trace.re + 2 * (L * R * L * R).trace.re := by
  obtain ⟨hH, hp, hq, hl, hr, h₁, h₂⟩ := centered_data h
  have hm := regionExpectation_mem_supportedOperators (D ∩ E) H
  have h4 := fourth_mixed hl hr (supportedOperators_mono Finset.inter_subset_left hm)
    (supportedOperators_mono Finset.inter_subset_right hm) h₁ h₂
  rw [← hp, ← hH, ← hq] at h4
  simpa [jointMoment, Complex.mul_re] using congrArg Complex.re h4

/-- Commutator between the two centered outer terms. It is invariant
under moving any middle-region term across the split. -/
noncomputable def centeredCommutator (D E : Finset V) (M : Op) : Op :=
  (M - regionExpectation E M) * (M - regionExpectation D M) -
  (M - regionExpectation D M) * (M - regionExpectation E M)

/-- Middle-region perturbations leave the centered commutator unchanged. -/
theorem centeredCommutator_add (H : Op) (hK : K ∈ supportedOperators X (D ∩ E)) :
    centeredCommutator D E (H + K) = centeredCommutator D E H := by
  simp only [centeredCommutator, regionExpectation_add,
    regionExpectation_of_mem_supportedOperators
      (supportedOperators_mono Finset.inter_subset_left hK),
    regionExpectation_of_mem_supportedOperators
      (supportedOperators_mono Finset.inter_subset_right hK), add_sub_add_right_eq_sub]

/-- The fourth-order coefficient after combining the second, third
and fourth moments is a single positive trace. -/
theorem jointMoment_four_sub_of_split (hH : H.IsHermitian) (h : jointFluctuation D E H = 0) :
    jointMoment D E H 4 / 12 - ((jointFluctuation D E (H ^ 2)) ^ 2).trace.re / 8 =
      ((centeredCommutator D E H)ᴴ * centeredCommutator D E H).trace.re / 24 := by
  let L := H - regionExpectation E H
  let R := H - regionExpectation D H
  have hl : L.IsHermitian := hH.sub (isHermitian_regionExpectation hH)
  have hr : R.IsHermitian := hH.sub (isHermitian_regionExpectation hH)
  have he : (L * R - R * L)ᴴ * (L * R - R * L) = -((L * R - R * L) ^ 2) := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hl.eq, hr.eq,
      ← neg_sub, neg_mul, sq]
  rw [jointMoment_four_of_split h, jointFluctuation_sq_of_split h,
    trace_anticommutator_sq, centeredCommutator]
  change _ = ((L * R - R * L)ᴴ * (L * R - R * L)).trace.re / 24
  rw [he, trace_neg, neg_trace_commutator_sq]
  simp [L, R, Complex.mul_re]
  ring

end ManyBody.GlobalMarkov
