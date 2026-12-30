/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.PhaseOracle
public import QICLean.Circuit.Core.Walsh
import QICLean.Analysis.Isometry.FramePerturbation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Query circuits from a short Walsh expansion

Select all parities in superposition. The positive weights in the two
encoding maps are determined by the coefficient norms. If the total norm
is at most two, one step of robust oblivious amplitude amplification
turns the half-sized block into an approximation to the target unitary.
Interference then reads its Hermitian part in the ordinary XOR model.

The cubic transformation is that of Berry, Childs, Cleve, Kothari and
Somma, arXiv:1412.4687, equations (13) and (14).
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace QuantumCircuit.Oracle

variable {ι α β P : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype P] [DecidableEq P] {n k : ℕ} {δ : ℝ}

local notation "Op" => Matrix α α ℂ
local notation "Str" => (ι → Bool)

variable {J K : Matrix P α ℂ} {U V : Matrix P P ℂ}
    {a : P → Option ι} {W Y : (ι → Bool) → Matrix P P ℂ}

omit [Fintype ι] [DecidableEq ι] in
private theorem reverse_after (h : PhaseWord a n W) (g : PhaseWord a k Y) (hk : 0 < k) :
    PhaseWord a (k + n) (fun b ↦ (W b)ᴴ * Y b) := by
  induction h generalizing k Y with
  | nil => simpa
  | @step n W h S hs ih =>
    have hu : Sᴴ ∈ unitary _ := Unitary.star_mem hs
    have hq := (g.post hk hu).step (one_mem _)
    simpa only [Matrix.one_mul, conjTranspose_mul, phase_hermitian, Matrix.mul_assoc,
      show k + 1 + n = k + (n + 1) by omega] using ih hq (by omega)

/-- Reflection across the image of a rectangular isometry. -/
noncomputable def mirror (J : Matrix P α ℂ) : Matrix P P ℂ :=
  J * Jᴴ + J * Jᴴ - 1

theorem mirror_unitary (h : J.IsIsometry) : mirror J ∈ unitary _ := by
  have he : (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, show Jᴴ * J = 1 from h, Matrix.one_mul]
  have hh : (mirror J)ᴴ = mirror J := by
    simp only [mirror, conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
      conjTranspose_one, conjTranspose_conjTranspose]
  have hs : mirror J * mirror J = 1 := by
    simp only [mirror, add_mul, sub_mul, mul_add, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, he]
    abel
  exact ⟨by rw [star_eq_conjTranspose, hh, hs], by rw [star_eq_conjTranspose, hh, hs]⟩

/-- One step of oblivious amplification across unequal input and output
subspaces. No oracle is used for either reflection. -/
noncomputable def amplify (V : Matrix P P ℂ) (J K : Matrix P α ℂ) : Matrix P P ℂ :=
  V * (mirror J * (Vᴴ * (-mirror K * V)))

omit [Fintype ι] [DecidableEq ι] in
theorem PhaseWord.amplify (h : PhaseWord a n W) (hn : 0 < n)
    (hj : J.IsIsometry) (hk : K.IsIsometry) :
    PhaseWord a (3 * n) (fun b ↦ Oracle.amplify (W b) J K) := by
  have hK : -mirror K ∈ _root_.unitary _ :=
    (-(⟨mirror K, mirror_unitary hk⟩ : _root_.unitary _)).property
  have ha := reverse_after h (h.post hn hK) hn
  rw [show 3 * n = n + n + n by omega]
  exact (ha.post (by omega) (mirror_unitary hj)).then_word h

omit [Fintype α] [DecidableEq α] in
private theorem cancel {γ : Type} [Fintype γ] {M : Matrix P γ ℂ} {N : Matrix γ P ℂ}
    (h : M * N = 1) (B : Matrix P α ℂ) : M * (N * B) = B := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

/-- Exact error identity for the amplified block. Both coefficients
of the linear and antilinear error terms are contractions. -/
theorem amplify_defect (hv : V ∈ unitary _) (hj : J.IsIsometry) (hk : K.IsIsometry)
    {T : Op} (ht : T ∈ unitary _) :
    let X := Kᴴ * V * J
    let E := X + X - T
    Kᴴ * amplify V J K * J - T =
      -(Kᴴ * (V * mirror J * Vᴴ) * K) * E - X * Eᴴ * T := by
  have hl := cancel (show Vᴴ * V = 1 from hv.1) (α := α)
  have hr := cancel (show V * Vᴴ = 1 from hv.2) (α := α)
  have hK := cancel (show Kᴴ * K = 1 from hk) (α := α)
  have hJ : Jᴴ * J = 1 := hj
  have hT : Tᴴ * T = 1 := ht.1
  dsimp only
  simp only [amplify, mirror, conjTranspose_add, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
    hr, hl, hK, hJ, hT]
  abel

/-- The error of a single amplification step is at most twice the
error of the rescaled input block. This bound holds globally. -/
theorem amplify_error (hv : V ∈ unitary _) (hj : J.IsIsometry) (hk : K.IsIsometry)
    {T : Op} (ht : T ∈ unitary _) :
    ‖Kᴴ * amplify V J K * J - T‖ ≤ 2 * ‖Kᴴ * V * J + Kᴴ * V * J - T‖ := by
  have hU : V * mirror J * Vᴴ ∈ unitary _ :=
    mul_mem (mul_mem hv (mirror_unitary hj)) (Unitary.star_mem hv)
  rw [amplify_defect hv hj hk ht, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [neg_mul, norm_neg]
    exact (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (block_norm hU hk hk))
  rw [CStarRing.norm_mul_mem_unitary _ ht]
  refine (norm_mul_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_left (norm_nonneg _) (block_norm hv hj hk)

/-- The factor two is attained when the selected block and target
are both the identity. -/
theorem amplify_error_identity [Nonempty α] :
    ‖amplify (1 : Op) (1 : Op) 1 - 1‖ = 2 ∧ ‖(1 : Op) + 1 - 1‖ = 1 := by
  have hm : mirror (1 : Op) = 1 := by simp [mirror]
  rw [add_sub_cancel_right (1 : Op) 1, amplify, hm, conjTranspose_one,
    one_mul, one_mul, one_mul, mul_one, neg_sub_left, norm_neg,
    ← two_smul ℝ, norm_smul, norm_one, Real.norm_ofNat]
  simp

omit [DecidableEq P] in
/-- Complete a contraction to an isometry in a fresh summand. -/
theorem defect_sqrt {L : Matrix P α ℂ} (h : ‖Lᴴ * L‖ ≤ 1) :
    ∃ F : Op, Lᴴ * L + Fᴴ * F = 1 := by
  have hp := (posSemidef_conjTranspose_mul_self L).nonneg
  have hd : 0 ≤ 1 - Lᴴ * L := sub_nonneg.mpr
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mp h)
  have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Lᴴ * L))).isHermitian
  exact ⟨_,by rw [hh.eq, CFC.sqrt_mul_sqrt_self _ hd, add_sub_cancel]⟩

private theorem normalized (M : Op) : ∃ D : Op, ‖D‖ ≤ 1 ∧ ‖M‖ • D = M := by
  by_cases h : M = 0
  · exact ⟨0,by simp,by simp [h]⟩
  have hn := norm_pos_iff.mpr h
  refine ⟨‖M‖⁻¹ • M,?_,smul_inv_smul₀ hn.ne' M⟩
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn, inv_mul_cancel₀ hn.ne']

private theorem factor (M : Op) :
    ∃ A B : Op, ‖A‖ * ‖A‖ ≤ ‖M‖ / 2 ∧ ‖B‖ * ‖B‖ ≤ ‖M‖ / 2 ∧
      Bᴴ * A + Bᴴ * A = M := by
  obtain ⟨D,hD,hM⟩ := normalized M
  let r := Real.sqrt (‖M‖/2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r * r = ‖M‖ / 2 := Real.mul_self_sqrt (by positivity)
  have hn (A : Op) (hA : ‖A‖ ≤ 1) : ‖r • A‖ * ‖r • A‖ ≤ ‖M‖ / 2 := by
    have hrA : ‖r • A‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      exact mul_le_of_le_one_right hr hA
    exact (mul_self_le_mul_self (norm_nonneg _) hrA).trans_eq hr'
  have h₁ : ‖(1 : Op)‖ ≤ 1 :=
    l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (by simp)
  refine ⟨r • 1,r • Dᴴ,hn _ h₁,hn _ (by rwa [l2_opNorm_conjTranspose]),?_⟩
  rw [conjTranspose_smul, star_trivial, conjTranspose_conjTranspose, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, ← add_smul, hr', add_halves, hM]

private def stack (A : β → Op) : Matrix (β × α) α ℂ := fun i j ↦ A i.1 i.2 j

omit [DecidableEq α] [DecidableEq β] in
private theorem stack_mul (A B : β → Op) :
    (stack A)ᴴ * stack B = ∑ i, (A i)ᴴ * B i := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, stack,
    conjTranspose_apply]

omit [DecidableEq β] in
private theorem stack_norm (A : β → Op) (h : ∑ i, ‖A i‖ * ‖A i‖ ≤ 1) :
    ‖(stack A)ᴴ * stack A‖ ≤ 1 := by
  rw [stack_mul]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (norm_mul_le _ _).trans (by rw [l2_opNorm_conjTranspose])).trans h)

local notation "Full" => ((β × α) ⊕ α ⊕ α)
local notation "Iso" => Matrix Full α ℂ

private def labels (α : Type) (I : β → Finset ι) :
    ((β × α) ⊕ α ⊕ α) → Finset ι := Sum.elim (fun p ↦ I p.1) (fun _ ↦ ∅)

omit [Fintype ι] [DecidableEq ι] in
private theorem stack_gate (A : β → Op) (F : Matrix (α ⊕ α) α ℂ)
    (I : β → Finset ι) (b : Str) :
    parityGate (labels α I) b * fromRows (stack A) F =
      fromRows (stack (fun i ↦ parityOn (I i) b • A i)) F := by
  ext i j
  rw [parityGate, diagonal_mul]
  cases i with
  | inl p => rfl
  | inr p =>
    change parityOn ∅ b * F p j = F p j
    simp [parityOn]

omit [Fintype ι] [DecidableEq ι] in
/-- A linear combination of parity characters with coefficient norm sum
at most two has a half-sized block under coherent parity selection. -/
private theorem parity_block (A : β → Op) (I : β → Finset ι) (h : ∑ i, ‖A i‖ ≤ 2) :
    ∃ J K : Iso, J.IsIsometry ∧ K.IsIsometry ∧
      ∀ b, let X := Kᴴ * parityGate (labels α I) b * J
           X + X = ∑ i, parityOn (I i) b • A i := by
  choose L R hl hr he using fun i ↦ factor (A i)
  have hn : ∑ i, ‖A i‖ / 2 ≤ 1 := by
    rw [← Finset.sum_div]
    linarith
  obtain ⟨M,hM⟩ := defect_sqrt (stack_norm L
    ((Finset.sum_le_sum fun i _ ↦ hl i).trans hn))
  obtain ⟨N,hN⟩ := defect_sqrt (stack_norm R
    ((Finset.sum_le_sum fun i _ ↦ hr i).trans hn))
  refine ⟨fromRows (stack L) (fromRows M 0), fromRows (stack R) (fromRows 0 N),?_,?_,fun b ↦ ?_⟩
  · simpa [IsIsometry, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows] using hM
  · simpa [IsIsometry, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows] using hN
  dsimp only
  rw [Matrix.mul_assoc, stack_gate]
  simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, stack_mul,
    Matrix.mul_smul, ← Finset.sum_add_distrib, ← smul_add, he]

variable {T : (ι → Bool) → Matrix α α ℂ}

/-- A simultaneous approximation by a block of a word of n calls.
Both encoding maps are independent of the string. -/
def BlockQuery (T : Str → Op) (n : ℕ) (δ : ℝ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (a : P → Option ι)
    (W : Str → Matrix P P ℂ) (J K : Matrix P α ℂ),
    J.IsIsometry ∧ K.IsIsometry ∧ PhaseWord a n W ∧ ∀ b, ‖Kᴴ * W b * J - T b‖ ≤ δ

omit [Fintype ι] [DecidableEq ι] [DecidableEq β] in
/-- A bounded-norm combination of degree n sign characters approximating
a unitary family gives a block with three passes over the selected bits. -/
theorem parity_amplify [Finite ι] (A : β → Op) (I : β → Finset ι) (h : ∑ i, ‖A i‖ ≤ 2)
    (hn : 0 < n) (hi : ∀ i, (I i).card ≤ n) (ht : ∀ b, T b ∈ unitary _)
    (he : ∀ b, ‖(∑ i, parityOn (I i) b • A i) - T b‖ ≤ δ) :
    BlockQuery T (3 * n) (2 * δ) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨L,R,hl,hr,he'⟩ := parity_block A I h
  have hm : ∀ p, (labels α I p).card ≤ n := by
    rintro (p | p)
    · exact hi p.1
    simp [labels]
  obtain ⟨B,W,hb,hw,hB⟩ := parity_select _ hm
  have hj := IsIsometry.mul B L hb hl
  have hk := IsIsometry.mul B R hb hr
  refine ⟨_,_,_,_,_,_,_,hj,hk,hw.amplify hn hj hk,fun b ↦ ?_⟩
  refine (amplify_error (hw.unitary b) hj hk (ht b)).trans ?_
  rw [intertwine_block hb (hB b), he' b]
  exact mul_le_mul_of_nonneg_left (he b) (by norm_num)

private theorem hermitian_error (A B : Op) :
    ‖(2 : ℂ)⁻¹ • (A + Aᴴ) - (2 : ℂ)⁻¹ • (B + Bᴴ)‖ ≤ ‖A - B‖ := by
  rw [← smul_sub, add_sub_add_comm, ← conjTranspose_sub, norm_smul, norm_inv,
    Complex.norm_ofNat, inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2), two_mul]
  simpa only [l2_opNorm_conjTranspose] using norm_add_le (A - B) (A - B)ᴴ

/-- Read the Hermitian part against a known density matrix. The same
precision holds for the ordinary bit circuit, without postselection. -/
theorem BlockQuery.read [Nonempty ι] (h : BlockQuery T n δ)
    {ρ : Op} (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) :
    QueryUpperBound (fun b ↦ (ρ * ((2 : ℂ)⁻¹ • (T b + (T b)ᴴ))).trace) n δ := by
  obtain ⟨P,_,_,a,W,J,K,hj,hk,hw,he⟩ := h
  refine (hw.interference hj hk hρ h₁).approx le_rfl fun b ↦ ?_
  rw [zero_add, ← trace_sub, ← Matrix.mul_sub]
  refine (hρ.norm_trace_mul_le _).trans ?_
  rw [h₁, Complex.one_re, one_mul]
  exact (hermitian_error _ _).trans (he b)

/-- A weighted Walsh bound gives an actual query construction. At
bounded mass, accuracy improves geometrically with the number of calls. -/
theorem walsh_query {z : ℝ} (hz : 1 ≤ z) (ht : ∀ b, T b ∈ unitary _)
    (h : mass z T ≤ z) (hn : 0 < n) :
    BlockQuery T (3 * n) (2 * (mass z T / z ^ (n + 1))) := by
  let D := Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ n)
  refine parity_amplify (fun i : ↥D ↦ walsh T i.val) Subtype.val ?_ hn
    (fun i ↦ (Finset.mem_filter.mp i.property).2) ht ?_
  · rw [Finset.sum_coe_sort D (fun i ↦ ‖walsh T i‖)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun _ _ _ ↦ norm_nonneg _)).trans (walsh_cost hz h fun b ↦
        l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one (ht b).1)
  intro b
  rw [Finset.sum_coe_sort D (fun i ↦ parityOn i b • walsh T i)]
  exact walsh_tail hz T n b

end QuantumCircuit.Oracle
