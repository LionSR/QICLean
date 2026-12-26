/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Entropy.Classical.CappedBinaryEntropy
public import QICLean.Entropy.Conditional.ConditionalEntropy
public import QICLean.Entropy.VonNeumann.EntropySubadditivity
import QICLean.Entropy.StrongSubadditivity.UnnormalizedStrongSubadditivity

/-!
# Entropy of coupled binary ensembles

To bound the information carried by a binary label, first reveal a shared
random index. Conditional entropy is concave, so this only increases the
information bound. For two pure states an alternative two-vector decomposition
gives the estimate directly in terms of their overlap.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Real Finset

noncomputable section

namespace Entropy

variable {β : Type*}

/-- The outer product of a real vector in the complex computational basis. -/
def realOuter (u : β → ℝ) : Matrix β β ℂ :=
  vecMulVec (fun i ↦ (u i : ℂ)) (star fun i ↦ (u i : ℂ))

@[simp] theorem realOuter_apply (u : β → ℝ) (i j : β) :
    realOuter u i j = (u i : ℂ) * u j := by
  simp [realOuter, vecMulVec_apply]

theorem realOuter_posSemidef (u : β → ℝ) : (realOuter u).PosSemidef :=
  posSemidef_vecMulVec_self_star _

variable [Fintype β]

theorem trace_realOuter (u : β → ℝ) :
    (realOuter u).trace = ((∑ i, u i ^ 2 : ℝ) : ℂ) := by
  simp [trace, pow_two]

variable [DecidableEq β]

/-- A rank-one matrix has only its trace as a possible nonzero eigenvalue. -/
theorem vonNeumannEntropy_realOuter (u : β → ℝ) :
    vonNeumannEntropy (realOuter u) (realOuter_posSemidef u).isHermitian =
      negMulLog (realOuter u).trace.re := by
  let A := replicateCol Unit (fun i ↦ (u i : ℂ))
  have he : realOuter u = A * Aᴴ := by rw [realOuter, vecMulVec_eq Unit]; simp [A]
  rw [vonNeumannEntropy_congr he _ (posSemidef_self_mul_conjTranspose A).isHermitian,
    vonNeumannEntropy_mul_comm _ _ _ (posSemidef_conjTranspose_mul_self A).isHermitian,
    vonNeumannEntropy_of_unique, trace_mul_comm, ← he]

omit [Fintype β] [DecidableEq β] in
private theorem pair_decomposition (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u v : β → ℝ) :
    a • realOuter u + b • realOuter v =
      realOuter (a • u + b • v) + realOuter (√(a*b) • (u - v)) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, realOuter_apply, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, ← Complex.coe_smul, smul_eq_mul]
  norm_cast
  linear_combination -(u i - v i) * (u j - v j) * Real.sq_sqrt (mul_nonneg ha hb)
    - (a * u i * u j + b * v i * v j) * hab

omit [DecidableEq β] in
/-- The probability of the difference vector in the two-vector decomposition. -/
theorem pair_error_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u v : β → ℝ} (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    (realOuter (√(a*b) • (u - v))).trace.re =
      2 * a * b * (1 - ∑ i, u i * v i) := by
  rw [trace_realOuter, Complex.ofReal_re]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_pow, sq_sqrt (mul_nonneg ha hb),
    sub_sq, ← Finset.mul_sum, sum_add_distrib, sum_sub_distrib, hu, hv, mul_assoc]
  ring

/-- Binary pure-state entropy from an overlap, with no division by a mixing mass. -/
theorem vonNeumannEntropy_pair_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {u v : β → ℝ} (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    vonNeumannEntropy (a • realOuter u + b • realOuter v)
        (((realOuter_posSemidef u).smul ha).add ((realOuter_posSemidef v).smul hb)).isHermitian ≤
      cappedBinaryEntropy (2 * a * b * (1 - ∑ i, u i * v i)) := by
  have H := pair_decomposition a b ha hb hab u v
  have ht := congrArg Matrix.trace H
  rw [trace_add, trace_smul, trace_smul, trace_realOuter, trace_realOuter, hu, hv,
    trace_add] at ht
  have he := congrArg Complex.re ht
  have he' : 1 = (realOuter (a • u + b • v)).trace.re +
      (realOuter (√(a*b) • (u - v))).trace.re := by simpa [hab] using he
  rw [vonNeumannEntropy_congr H _
    ((realOuter_posSemidef _).add (realOuter_posSemidef _)).isHermitian]
  refine (vonNeumannEntropy_add_le (realOuter_posSemidef _) (realOuter_posSemidef _)).trans ?_
  rw [vonNeumannEntropy_realOuter, vonNeumannEntropy_realOuter, ← pair_error_eq ha hb hu hv,
    show (realOuter (a • u + b • v)).trace.re =
      1 - (realOuter (√(a*b) • (u - v))).trace.re by linarith only [he'],
    add_comm, ← binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact binEntropy_le_cappedBinaryEntropy (by
    rw [trace_realOuter, Complex.ofReal_re]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _) le_rfl


private def pairBlocks (A B : Matrix β β ℂ) : Matrix (Bool × β) (Bool × β) ℂ :=
  let e := Equiv.prodComm Bool β
  (blockDiagonal fun i : Bool ↦ if i then B else A).submatrix e e

omit [DecidableEq β] [Fintype β] in
private theorem pairBlocks_psd [Finite β] {A B : Matrix β β ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : (pairBlocks A B).PosSemidef :=
  (PosSemidef.blockDiagonal (M := fun i : Bool ↦ if i then B else A)
    (by rintro (_ | _) <;> assumption)).submatrix _

private theorem conditionalEntropy_pairBlocks {A B : Matrix β β ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    conditionalEntropy (pairBlocks A B) (pairBlocks_psd hA hB).isHermitian =
      vonNeumannEntropy A hA.isHermitian + vonNeumannEntropy B hB.isHermitian -
        vonNeumannEntropy (A + B) (hA.add hB).isHermitian := by
  let M (i : Bool) := if i then B else A
  have hm : ∀ i, (M i).PosSemidef := by rintro (_ | _) <;> assumption
  have ht : partialTraceLeft (pairBlocks A B) = A + B := by
    apply Matrix.ext
    intro x y
    simp [pairBlocks, partialTraceLeft_apply, blockDiagonal_apply, add_comm]
  rw [conditionalEntropy, vonNeumannEntropy_congr ht _ (hA.add hB).isHermitian]
  unfold pairBlocks
  rw [vonNeumannEntropy_submatrix_equiv (Equiv.prodComm Bool β) (blockDiagonal M)
    (PosSemidef.blockDiagonal hm).isHermitian,
    vonNeumannEntropy_blockDiagonal M (fun i ↦ (hm i).isHermitian), Fintype.sum_bool]
  rw [add_comm]
  rfl

variable {ι : Type*} [Fintype ι]

/-- Joint convexity of the binary entropy gain, in homogeneous form. The
classical register is the binary outcome, and the shared index may have zero weights. -/
theorem binary_entropy_gain_le_sum (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A B : ι → Matrix β β ℂ) (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef) :
    let U := ∑ i, w i • A i
    let V := ∑ i, w i • B i
    let hU : U.PosSemidef := posSemidef_sum _ fun i _ ↦ (hA i).smul (hw i)
    let hV : V.PosSemidef := posSemidef_sum _ fun i _ ↦ (hB i).smul (hw i)
    vonNeumannEntropy (U + V) (hU.add hV).isHermitian -
        (vonNeumannEntropy U hU.isHermitian + vonNeumannEntropy V hV.isHermitian) ≤
      ∑ i, w i * (vonNeumannEntropy (A i + B i) ((hA i).add (hB i)).isHermitian -
        (vonNeumannEntropy (A i) (hA i).isHermitian +
          vonNeumannEntropy (B i) (hB i).isHermitian)) := by
  intro U V hU hV
  have he : ∑ i, w i • pairBlocks (A i) (B i) = pairBlocks U V := by
    apply Matrix.ext
    rintro ⟨i, x⟩ ⟨j, y⟩
    cases i <;> cases j <;> simp [U, V, pairBlocks, blockDiagonal_apply, Matrix.sum_apply]
  have H := sum_conditionalEntropy_le (fun i ↦ w i • pairBlocks (A i) (B i))
    (fun i ↦ (pairBlocks_psd (hA i) (hB i)).smul (hw i))
  rw [conditionalEntropy_congr he _ (pairBlocks_psd hU hV).isHermitian,
    conditionalEntropy_pairBlocks hU hV] at H
  have hterm (i : ι) := conditionalEntropy_real_smul (w i)
    (pairBlocks_psd (hA i) (hB i)).isHermitian
    ((pairBlocks_psd (hA i) (hB i)).smul (hw i)).isHermitian
  simp only [hterm, conditionalEntropy_pairBlocks (hA _) (hB _),
    mul_sub, sum_sub_distrib] at H
  simp only [mul_sub, sum_sub_distrib]
  linarith


/-- A common decomposition of two states bounds their binary Holevo quantity.
Only the mean overlap deficit of the paired vectors enters the bound. -/
theorem binary_holevo_le_of_coupling {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {U V : Matrix β β ℂ} (hU : U.PosSemidef) (hV : V.PosSemidef)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (u v : ι → β → ℝ) (hu : ∀ i, ∑ j, u i j ^ 2 = 1) (hv : ∀ i, ∑ j, v i j ^ 2 = 1)
    (huw : ∑ i, w i • realOuter (u i) = U) (hvw : ∑ i, w i • realOuter (v i) = V)
    {t : ℝ} (ht : ∑ i, w i * (1 - ∑ j, u i j * v i j) ≤ t) :
    vonNeumannEntropy (a • U + b • V) ((hU.smul ha).add (hV.smul hb)).isHermitian ≤
      a * vonNeumannEntropy U hU.isHermitian + b * vonNeumannEntropy V hV.isHermitian +
        cappedBinaryEntropy (2 * a * b * t) := by
  have H := binary_entropy_gain_le_sum w hw (fun i ↦ a • realOuter (u i))
    (fun i ↦ b • realOuter (v i)) (fun i ↦ (realOuter_posSemidef _).smul ha)
    (fun i ↦ (realOuter_posSemidef _).smul hb)
  have he {c : ℝ} {M : Matrix β β ℂ} (z : ι → β → ℝ)
      (hz : ∑ i, w i • realOuter (z i) = M) :
      ∑ i, w i • c • realOuter (z i) = c • M := by
    rw [← hz, Finset.smul_sum]
    exact sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  have htr (z : ι → β → ℝ) (hz : ∀ i, ∑ j, z i j ^ 2 = 1) :
      (∑ i, w i • realOuter (z i)).trace.re = 1 := by
    simp [trace_sum, Complex.re_sum, trace_smul, trace_realOuter, hz, hw₁]
  have htrU := htr u hu
  have htrV := htr v hv
  rw [huw] at htrU
  rw [hvw] at htrV
  let d (i : ι) := 2 * a * b * (1 - ∑ j, u i j * v i j)
  have hd (i : ι) : 0 ≤ d i := by
    unfold d
    rw [← pair_error_eq ha hb (hu i) (hv i), trace_realOuter, Complex.ofReal_re]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd' : ∑ i, w i * d i ≤ 2 * a * b * t := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * a * b))
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  have H' := sum_cappedBinaryEntropy_le w d hw hw₁ hd hd'
  have bound : ∑ i, w i * vonNeumannEntropy (a • realOuter (u i) + b • realOuter (v i))
      (((realOuter_posSemidef _).smul ha).add ((realOuter_posSemidef _).smul hb)).isHermitian ≤
      cappedBinaryEntropy (2 * a * b * t) :=
    (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (vonNeumannEntropy_pair_le ha hb hab (hu i) (hv i)) (hw i)).trans H'
  dsimp only at H
  simp only [vonNeumannEntropy_eq_re_trace_cfc, he u huw, he v hvw] at H
  have hs {M : Matrix β β ℂ} (hm : M.PosSemidef) (c : ℝ) (hc : 0 ≤ c) :=
    vonNeumannEntropy_real_smul c hm.isHermitian (hm.smul hc).isHermitian
  have hu' := hs hU a ha
  have hv' := hs hV b hb
  have hp (c : ℝ) (hc : 0 ≤ c) (z : β → ℝ) (hz : ∑ i, z i ^ 2 = 1) :
      (cfc negMulLog (c • realOuter z)).trace.re = negMulLog c := by
    rw [← vonNeumannEntropy_eq_re_trace_cfc _ ((realOuter_posSemidef z).smul hc).isHermitian,
      hs (realOuter_posSemidef z) c hc, vonNeumannEntropy_realOuter, trace_realOuter, hz]
    simp
  simp only [hp a ha _ (hu _), hp b hb _ (hv _), mul_sub, sum_sub_distrib,
    ← Finset.sum_mul, hw₁, one_mul] at H
  simp only [vonNeumannEntropy_eq_re_trace_cfc, htrU, htrV, mul_one] at hu' hv' bound ⊢
  linarith

end Entropy
