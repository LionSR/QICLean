/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.Circuit.Core.BitQueries
public import QICLean.Algebra.Unitary.MatrixGramUnitary
public import QICLean.Analysis.Exponential.HermitianUnitaryPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Positive witnesses for query algorithms

This is the unidirectional adversary construction of Belovs and Yolcu specialized to
phase queries and isometries on the entire input space. Each witness consists of
positive Gram matrices indexed by pairs (input coordinate, bit string).

For Hamiltonians with terms depending on at most two input bits, an endpoint
difference identity gives an explicit witness with cost at most the time integral
of the sum of the worst-case single-bit half-differences. Known terms disappear
from the cost, even when they do not commute with the unknown terms.

* `ChordRule.of_two` and `ChordRule.sum` give the endpoint identity.
* `ChordRule.witness` charges a bit using two Gram matrices.
* `Witness.exponentiate` integrates along the exact trajectories.
* `Witness.transducer` realizes the Gram identity with one phase query
  given a catalyst, which can be input dependent.

## References

* A. Belovs and D. Yolcu, One-Way Ticket to Las Vegas and the Quantum Adversary,
  arXiv:2301.02003, §6 and §8.2.
* B. Chen et al., Time-Dependent Hamiltonian Simulation with Optimal Query Complexity,
  arXiv:2608.06094, for transducers in the time-indexed block-encoding model.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QuantumCircuit.Oracle

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

local notation "Str" => (ι → Bool)
local notation "Op" => Matrix α α ℂ

/-- Matrix on output coordinates paired with input strings. -/
abbrev Kernel (ι α : Type) := Matrix (α × (ι → Bool)) (α × (ι → Bool)) ℂ

local notation "Kern" => Kernel ι α

/-- A block of an operator-valued Gram matrix. -/
noncomputable def block (b c : Str) : Kern →L[ℝ] Op :=
  LinearMap.toContinuousLinearMap {
    toFun := fun K : Kern ↦ K.submatrix (fun x ↦ (x,b)) (fun y ↦ (y,c))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

/-- The block discrepancy charged to labels on which b and c differ. -/
noncomputable def difference (K : ι → Kern) (b c : Str) : Op :=
  ∑ i, if b i = c i then 0 else (2 : ℝ) • block b c (K i)

/-- A positive witness of cost at most C. The diagonal condition is
uniform in the public input vector as well as in the bit string. -/
def Witness (D : Str → Str → Op) (C : ℝ) : Prop :=
  ∃ K : ι → Kern, (∀ i, (K i).PosSemidef) ∧ difference K = D ∧
    ∀ b, ‖∑ i, block b b (K i)‖ ≤ C

/-- The Gram discrepancy for synthesizing a family U. -/
def changeOf (U : Str → Op) (b c : Str) : Op := 1 - (U b)ᴴ * U c

variable {K : ι → Kernel ι α} {D D' : (ι → Bool) → (ι → Bool) → Matrix α α ℂ}
    {C C' T : ℝ} {U W : (ι → Bool) → Matrix α α ℂ}

section Pull

omit [DecidableEq α]

private theorem block_left (U : Str → Op) (K : Kern) (b c : Str) :
    block b c (blockDiagonal U * K) = U b * block b c K := by
  ext x y
  change (blockDiagonal U * K) (x,b) (y,c) = _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul,
    zero_mul, Fintype.sum_ite_eq]
  rfl

private theorem block_right (U : Str → Op) (K : Kern) (b c : Str) :
    block b c (K * blockDiagonal U) = block b c K * U c := by
  ext x y
  change (K * blockDiagonal U) (x,b) (y,c) = _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, mul_ite,
    mul_zero, Fintype.sum_ite_eq']
  rfl

/-- Pull the private Gram matrices back along the current propagator. -/
def pull (U : Str → Op) (K : ι → Kern) (i : ι) : Kern :=
  (blockDiagonal U)ᴴ * K i * blockDiagonal U

theorem block_pull (U : Str → Op) (K : ι → Kern) (i : ι) (b c : Str) :
    block b c (pull U K i) = (U b)ᴴ * block b c (K i) * U c := by
  rw [pull, block_right, blockDiagonal_conjTranspose, block_left]

theorem difference_pull (U : Str → Op) (K : ι → Kern) (b c : Str) :
    difference (pull U K) b c = (U b)ᴴ * difference K b c * U c := by
  rw [difference, difference, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [block_pull]
  split <;> simp

end Pull

private theorem cost_pull (hu : ∀ b, U b ∈ unitary Op)
    (hk : ∀ b, ‖∑ i, block b b (K i)‖ ≤ C) (b : Str) :
    ‖∑ i, block b b (pull U K i)‖ ≤ C := by
  simp only [block_pull, ← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [CStarRing.norm_mul_mem_unitary _ (hu b), ← Matrix.star_eq_conjTranspose,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu b))]
  exact hk b

namespace Witness

section Algebra

omit [DecidableEq ι]

/-- The zero discrepancy is free. -/
theorem zero : Witness (ι := ι) (α := α) 0 0 := by
  refine ⟨fun _ ↦ 0,fun _ ↦ .zero,?_, fun b ↦ ?_⟩
  · ext b c
    simp [difference]
  simp

/-- Any upper bound on the cost can be used. -/
theorem mono (h : Witness D C) (hc : C ≤ C') : Witness D C' := by
  obtain ⟨K,hk,he,hn⟩ := h
  exact ⟨K,hk,he,fun b ↦ (hn b).trans hc⟩

/-- Add the witnesses for independent contributions. -/
theorem add (h : Witness D C) (h' : Witness D' C') :
    Witness (fun b c ↦ D b c + D' b c) (C + C') := by
  obtain ⟨K,hk,rfl,hn⟩ := h
  obtain ⟨L,hl,rfl,hm⟩ := h'
  refine ⟨fun i ↦ K i + L i,fun i ↦ (hk i).add (hl i),?_, fun b ↦ ?_⟩
  · funext b c
    rw [difference, difference, difference, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split <;> simp
  simp only [map_add, Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans (add_le_add (hn b) (hm b))

/-- Conjugation by an evolving unitary family has no cost. -/
theorem conjugate (h : Witness D C) (hu : ∀ b, U b ∈ unitary Op) :
    Witness (fun b c ↦ (U b)ᴴ * D b c * U c) C := by
  classical
  obtain ⟨K,hk,rfl,hn⟩ := h
  exact ⟨pull U K, fun i ↦ (hk i).conjTranspose_mul_mul_same _,
    funext fun b ↦ funext fun c ↦ difference_pull _ _ b c, cost_pull hu hn⟩

/-- Composition of target families adds the witness costs. -/
theorem comp (h : Witness (changeOf U) C) (h' : Witness (changeOf W) C')
    (hu : ∀ b, U b ∈ unitary Op) :
    Witness (changeOf fun b ↦ W b * U b) (C + C') := by
  convert h.add (h'.conjugate hu) using 1
  funext b c
  simp only [changeOf, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul,
    mul_one, Matrix.mul_assoc]
  abel

/-- Witnesses for any finite sum of discrepancies. -/
theorem sum {β : Type*} (S : Finset β) {F : β → Str → Str → Op} {w : β → ℝ}
    (hf : ∀ j ∈ S, Witness (F j) (w j)) :
    Witness (fun b c ↦ ∑ j ∈ S, F j b c) (∑ j ∈ S, w j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf _ (Finset.mem_insert_of_mem hj))

end Algebra

/-- Integration on a forward interval preserves positive kernels. -/
theorem integral_psd {K : ℝ → Kern} (h : ∀ t, (K t).PosSemidef) (ht : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, K t).PosSemidef := by
  classical
  rw [intervalIntegral.integral_of_le ht, ← Matrix.nonneg_iff_posSemidef]
  exact MeasureTheory.integral_nonneg fun t ↦ Matrix.nonneg_iff_posSemidef.mpr (h t)

/-- Extracting a block commutes with integration. -/
theorem block_integral {K : ℝ → Kern} (h : Continuous K) (b c : Str) :
    block b c (∫ t in (0 : ℝ)..T, K t) = ∫ t in (0 : ℝ)..T, block b c (K t) :=
  ((block b c).intervalIntegral_comp_comm (h.intervalIntegrable _ _)).symm

private theorem difference_integral {K : ℝ → ι → Kern} (h : ∀ i, Continuous fun t ↦ K t i)
    (b c : Str) :
    difference (fun i ↦ ∫ t in (0 : ℝ)..T, K t i) b c =
      ∫ t in (0 : ℝ)..T, difference (K t) b c := by
  simp only [difference]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : b i = c i
    · simp [hi]
    simp only [ite_eq_right hi, block_integral (h i), intervalIntegral.integral_smul]
  intro i _
  by_cases hi : b i = c i
  · simp [hi, intervalIntegrable_const]
  simp only [ite_eq_right hi]
  exact (((block b c).continuous.comp (h i)).const_smul (2 : ℝ)).intervalIntegrable _ _

private theorem cost_integral {K : ℝ → ι → Kern} (ht : 0 ≤ T)
    (h : ∀ i, Continuous fun t ↦ K t i)
    (hn : ∀ t b, ‖∑ i, block b b (K t i)‖ ≤ C) (b : Str) :
    ‖∑ i, block b b (∫ t in (0 : ℝ)..T, K t i)‖ ≤ C * T := by
  have he (i : ι) := block_integral (T := T) (h i) b b
  simp_rw [he]
  rw [← intervalIntegral.integral_finsetSum (f := fun i t ↦ block b b (K t i)) fun i _ ↦
    ((block b b).continuous.comp (h i)).intervalIntegrable _ _]
  simpa only [sub_zero, abs_of_nonneg ht] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ ∑ i, block b b (K t i)) (a := 0) (b := T) (fun t _ ↦ hn t b)

omit [DecidableEq ι] in
/-- An integrated discrepancy in the interaction picture. This bound
has no dependence on the length of a time discretization. -/
theorem integrate (h : Witness D C) {V : ℝ → Str → Op} (hc : Continuous V)
    (hu : ∀ t b, V t b ∈ unitary Op) (ht : 0 ≤ T) :
    Witness (fun b c ↦ ∫ t in (0 : ℝ)..T, (V t b)ᴴ * D b c * V t c) (C * T) := by
  classical
  obtain ⟨K,hk,rfl,hn⟩ := h
  let L (t : ℝ) := pull (V t) K
  have hL (i : ι) : Continuous fun t ↦ L t i :=
    (hc.matrix_blockDiagonal.matrix_conjTranspose.mul continuous_const).mul hc.matrix_blockDiagonal
  refine ⟨fun i ↦ ∫ t in (0 : ℝ)..T, L t i, ?_, ?_, ?_⟩
  · exact fun i ↦ integral_psd (fun t ↦ (hk i).conjTranspose_mul_mul_same _) ht
  · funext b c
    rw [difference_integral hL]
    simp only [L,difference_pull]
  exact cost_integral ht hL fun t ↦ cost_pull (hu t) hn

omit [DecidableEq ι] in
/-- Scale the positive witness. -/
theorem scale (h : Witness D C) {x : ℝ} (hx : 0 ≤ x) :
    Witness (fun b c ↦ x • D b c) (x * C) := by
  obtain ⟨K,hk,rfl,hn⟩ := h
  refine ⟨fun i ↦ x • K i,fun i ↦ (hk i).smul hx,?_,fun b ↦ ?_⟩
  · funext b c
    rw [difference, difference, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    split
    · rw [smul_zero]
    exact smul_comm _ _ _
  simp only [map_smul, ← Finset.smul_sum, norm_smul, Real.norm_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left (hn b) hx

omit [DecidableEq ι] in
/-- A block Gram matrix charged to a single query label. -/
theorem gram (i : ι) (A : Str → Op) (h : ∀ b, ‖A b‖ ≤ C) :
    Witness (fun b c ↦ if b i = c i then 0 else (2 : ℝ) • ((A b)ᴴ * A c)) (C * C) := by
  classical
  let M : Matrix α (α × Str) ℂ := fun x y ↦ A y.2 x y.1
  let K (j : ι) : Kern := if i = j then Mᴴ * M else 0
  have he (b c : Str) : block b c (Mᴴ * M) = (A b)ᴴ * A c := by
    ext x y
    rfl
  refine ⟨K,fun j ↦ ?_,?_,fun b ↦ ?_⟩
  · unfold K
    split
    · exact posSemidef_conjTranspose_mul_self _
    exact .zero
  · funext b c
    rw [difference, Finset.sum_eq_single i]
    · simp only [K, ite_true, he]
    · intro j _ hj
      simp [K, Ne.symm hj]
    simp
  simp only [K, ← map_sum, Fintype.sum_ite_eq, he, l2_opNorm_conjTranspose_mul_self]
  exact mul_self_le_mul_self (norm_nonneg _) (h b)

omit [Fintype ι] [DecidableEq ι] in
private theorem eq_switch {A : Str → Op} (h : ∀ b, (A b).IsHermitian) (i : ι) (C : ℝ)
    (b c : Str) (hbc : b i ≠ c i) :
    let R (s : Bool) (x : Str) := if x i = s then C • (1 : Op) else (-Complex.I) • A x
    (R false b)ᴴ * R false c + (R true b)ᴴ * R true c =
      C • (Complex.I • (A b - A c)) := by
  intro R
  have e : (C • (1 : Op))ᴴ * ((-Complex.I) • A c) +
      ((-Complex.I) • A b)ᴴ * (C • (1 : Op)) = C • (Complex.I • (A b - A c)) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_trivial, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg, (h b).eq, conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul _ C, one_mul, mul_one, neg_smul, smul_sub, smul_sub, smul_neg]
    abel
  cases hb : b i <;> cases hc : c i <;> simp_all only [R, Bool.false_eq_true,
    Bool.true_eq_false, ite_true, ite_false, ne_eq, not_true_eq_false]
  rwa [add_comm]

omit [DecidableEq ι] in
/-- An operator-valued difference across a single bit. The operator A
may depend on all the other bits as well. -/
theorem switch (i : ι) {A : Str → Op} (ha : ∀ b, (A b).IsHermitian) (h : ∀ b, ‖A b‖ ≤ C) :
    Witness (fun b c ↦ if b i = c i then 0 else Complex.I • (A b - A c)) C := by
  have hc := (norm_nonneg _).trans (h (fun _ ↦ false))
  rcases hc.eq_or_lt with hc|hc
  · subst C
    have h₀ (b : Str) : A b = 0 := norm_le_zero_iff.mp (h b)
    simp only [h₀, sub_self, smul_zero, ite_self]
    exact zero
  let R (s : Bool) (x : Str) := if x i = s then C • (1 : Op) else (-Complex.I) • A x
  have hR (s : Bool) (x : Str) : ‖R s x‖ ≤ C := by
    unfold R
    split
    · rcases isEmpty_or_nonempty α with he|he
      · rw [Subsingleton.elim (1 : Op) 0, smul_zero, norm_zero]
        exact hc.le
      rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg hc.le]
    simpa only [norm_smul, norm_neg, Complex.norm_I, one_mul] using h x
  have he := ((gram i _ (hR false)).add (gram i _ (hR true))).scale
    (inv_nonneg.mpr (show 0 ≤ 2 * C by positivity))
  rw [show (2 * C)⁻¹ * (C * C + C * C) = C by field_simp; ring] at he
  convert he using 1
  funext b c
  by_cases hbc : b i = c i
  · simp [hbc]
  simp only [ite_eq_right hbc, ← smul_add]
  rw [show (R false b)ᴴ * R false c + (R true b)ᴴ * R true c = _ from eq_switch ha i C b c hbc,
    smul_smul (2 : ℝ) C, inv_smul_smul₀ (by positivity : 2 * C ≠ 0)]

end Witness

/-- Flip the bit at i. -/
def flipBit (i : ι) (b : Str) := Function.update b i (!b i)

/-- The signed half-difference in one coordinate. -/
noncomputable def gradient (H : Str → Op) (i : ι) (b : Str) : Op :=
  (1/2 : ℝ) • (H b - H (flipBit i b))

/-- The sum of worst-case half-differences. This charges unknown
couplings, even when arbitrarily large known terms are present. -/
noncomputable def variation (H : Str → Op) : ℝ :=
  ∑ i, Finset.univ.sup' Finset.univ_nonempty fun b ↦ ‖gradient H i b‖

/-- For degree at most two, the two endpoint gradients integrate
exactly along every chord of the Boolean cube. -/
def ChordRule (H : Str → Op) : Prop :=
  ∀ b c, (∑ i, if b i = c i then 0 else gradient H i b - gradient H i c) = H b - H c

variable {H : (ι → Bool) → Matrix α α ℂ}

omit [Fintype ι] [Fintype α] [DecidableEq α] in
private theorem flip_mem {b c : Str} {i : ι} (h : b i ≠ c i) : flipBit i b i = c i := by
  rw [flipBit, Function.update_self, Bool.not_eq_eq_eq_not, Bool.eq_not_iff]
  exact h

omit [Fintype ι] [Fintype α] [DecidableEq α] in
private theorem flip_other (b : Str) {i j : ι} (h : j ≠ i) : flipBit i b j = b j :=
  Function.update_of_ne h _ _

omit [Fintype α] [DecidableEq α] in
/-- Every operator-valued function of at most two bits satisfies the
chord rule, without an assumption of pairwise commutativity. -/
theorem ChordRule.of_two (S : Finset ι) (hs : S.card ≤ 2)
    (he : ∀ b c, (∀ i ∈ S, b i = c i) → H b = H c) : ChordRule H := by
  intro b c
  let L := S.filter fun i ↦ b i ≠ c i
  have hL : L.card ≤ 2 := (Finset.card_filter_le _ _).trans hs
  have he' (i : ι) (hi : i ∈ S) (h : i ∉ L) : b i = c i := by
    by_contra hn
    exact h (Finset.mem_filter.mpr ⟨hi,hn⟩)
  have hout (i : ι) (hi : i ∉ S) (a : Str) : gradient H i a = 0 := by
    have hf : H (flipBit i a) = H a :=
      he _ _ fun j hj ↦ flip_other _ (by rintro rfl; contradiction)
    simp [gradient,hf]
  have hsum : (∑ i, if b i = c i then 0 else gradient H i b - gradient H i c) =
      ∑ i ∈ L, (gradient H i b - gradient H i c) := by
    rw [← Finset.sum_subset (Finset.subset_univ L)]
    · exact Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2
    intro i _ hi
    by_cases h : i ∈ S
    · simp [he' _ h hi]
    simp [hout _ h]
  rw [hsum]
  interval_cases hk : L.card
  · have h := Finset.card_eq_zero.mp hk
    rw [h, Finset.sum_empty, he b c (fun i hi ↦ he' i hi (by simp [h])), sub_self]
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hk
    have hn := (Finset.mem_filter.mp (show i ∈ L by simp [hi])).2
    have hbc : H (flipBit i b) = H c := by
      refine he _ _ fun j hj ↦ ?_
      by_cases h : j = i
      · subst j; exact flip_mem hn
      exact (flip_other _ h).trans (he' j hj (by simpa [hi]))
    have hcb : H (flipBit i c) = H b := by
      refine he _ _ fun j hj ↦ ?_
      by_cases h : j = i
      · subst j; exact flip_mem hn.symm
      exact (flip_other _ h).trans (he' j hj (by simpa [hi])).symm
    rw [hi, Finset.sum_singleton, gradient, gradient, hbc, hcb]
    module
  obtain ⟨i,j,hij,hL'⟩ := Finset.card_eq_two.mp hk
  have hi := (Finset.mem_filter.mp (show i ∈ L by simp [hL'])).2
  have hj := (Finset.mem_filter.mp (show j ∈ L by simp [hL'])).2
  have cross (i j : ι) (hij : i ≠ j) (hi : b i ≠ c i) (hj : b j ≠ c j)
      (hL' : L = {i,j}) : H (flipBit i b) = H (flipBit j c) := by
    refine he _ _ fun z hz ↦ ?_
    by_cases hzi : z = i
    · subst z
      exact (flip_mem hi).trans (flip_other _ hij).symm
    by_cases hzj : z = j
    · subst z
      exact (flip_other _ hij.symm).trans (flip_mem hj.symm).symm
    rw [flip_other _ hzi, flip_other _ hzj]
    exact he' _ hz (by simp [hL',hzi,hzj])
  rw [hL', Finset.sum_pair hij]
  simp only [gradient, cross i j hij hi hj hL',
    cross j i hij.symm hj hi (by rw [hL', Finset.pair_comm])]
  module

omit [Fintype ι] [Fintype α] [DecidableEq α] in
private theorem gradient_sum {β : Type*} (S : Finset β) (A : β → Str → Op) (i : ι) (b : Str) :
    gradient (fun x ↦ ∑ j ∈ S, A j x) i b = ∑ j ∈ S, gradient (A j) i b := by
  simp only [gradient, ← Finset.sum_sub_distrib, ← Finset.smul_sum]

omit [Fintype α] [DecidableEq α] in
/-- The chord rule adds over summands with different input dependencies. -/
theorem ChordRule.sum {β : Type*} (S : Finset β) (A : β → Str → Op)
    (h : ∀ j ∈ S, ChordRule (A j)) : ChordRule (fun b ↦ ∑ j ∈ S, A j b) := by
  intro b c
  rw [← Finset.sum_sub_distrib]
  suffices (∑ i, if b i = c i then (0 : Op) else
        gradient (fun x ↦ ∑ j ∈ S, A j x) i b - gradient (fun x ↦ ∑ j ∈ S, A j x) i c) =
      ∑ j ∈ S, ∑ i, if b i = c i then (0 : Op) else gradient (A j) i b - gradient (A j) i c by
    exact this.trans (Finset.sum_congr rfl fun j hj ↦ h j hj b c)
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : b i = c i
  · simp [hi]
  simp only [ite_eq_right hi, gradient_sum, Finset.sum_sub_distrib]

/-- Variation is subadditive. -/
theorem variation_sum_le {β : Type*} (S : Finset β) (A : β → Str → Op) :
    variation (fun b ↦ ∑ j ∈ S, A j b) ≤ ∑ j ∈ S, variation (A j) := by
  unfold variation
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sup'_le _ _ fun b _ ↦ ?_
  rw [gradient_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
    Finset.le_sup' (fun c ↦ ‖gradient (A j) i c‖) (Finset.mem_univ b))

/-- A term depending on S pays at most its norm budget per record. -/
theorem variation_le (S : Finset ι) (he : ∀ b c, (∀ i ∈ S, b i = c i) → H b = H c)
    (hn : ∀ b, ‖H b‖ ≤ C) : variation H ≤ S.card * C := by
  unfold variation
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sup'_le _ _ fun b _ ↦ ?_
    rw [gradient, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [norm_sub_le (H b) (H (flipBit i b)), hn b, hn (flipBit i b)]
  intro i _ hi
  have hf (b : Str) : H (flipBit i b) = H b :=
    he _ _ fun j hj ↦ flip_other _ (by rintro rfl; contradiction)
  simp [gradient,hf]

/-- The infinitesimal Gram discrepancy of a quadratic Hermitian
Hamiltonian has a positive witness costing at most its variation. -/
theorem ChordRule.witness (h : ChordRule H) (ha : ∀ b, (H b).IsHermitian) :
    Witness (fun b c ↦ Complex.I • (H b - H c)) (variation H) := by
  let D (i : ι) (b c : Str) :=
    if b i = c i then 0 else Complex.I • (gradient H i b - gradient H i c)
  let w (i : ι) := Finset.univ.sup' Finset.univ_nonempty fun b ↦ ‖gradient H i b‖
  have he (i : ι) : Witness (D i) (w i) := by
    refine Witness.switch i (A := gradient H i) (fun b ↦ ?_) (fun b ↦ ?_)
    · exact ((ha b).sub (ha _)).smul (by simp)
    exact Finset.le_sup' (fun c ↦ ‖gradient H i c‖) (Finset.mem_univ b)
  convert Witness.sum Finset.univ (F := D) (w := w) (fun i _ ↦ he i) using 1
  · funext b c
    rw [← h b c, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by unfold D; split <;> simp
  rfl

omit [DecidableEq ι] [Fintype ι] in
private theorem changeOf_deriv (ha : ∀ b, (H b).IsHermitian) (b c : Str) (t : ℝ) :
    HasDerivAt (fun s ↦ changeOf (fun d ↦ (H d).hermitianUnitaryPath s) b c)
      (((H b).hermitianUnitaryPath t)ᴴ * (Complex.I • (H b - H c)) *
        (H c).hermitianUnitaryPath t) t := by
  have hd (d : Str) : HasDerivAt (H d).hermitianUnitaryPath
      ((Complex.I • H d) * (H d).hermitianUnitaryPath t) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H d) t
  refine (((hd b).star.mul (hd c)).const_sub (1 : Op)).congr_deriv ?_
  simp only [star_mul, star_smul, Matrix.star_eq_conjTranspose, Complex.star_def, Complex.conj_I,
    (ha b).eq, neg_smul, mul_neg, neg_mul, smul_sub, Matrix.mul_sub, Matrix.sub_mul, mul_assoc]
  abel

omit [DecidableEq ι] in
/-- Integration along the actual unitary trajectories. The estimate
uses the input-dependent part of the generator only. -/
theorem Witness.exponentiate
    (h : Witness (fun b c ↦ Complex.I • (H b - H c)) C)
    (ha : ∀ b, (H b).IsHermitian) (ht : 0 ≤ T) :
    Witness (changeOf fun b ↦ (H b).hermitianUnitaryPath T) (C * T) := by
  let V (t : ℝ) (b : Str) := (H b).hermitianUnitaryPath t
  have hc (b : Str) : Continuous fun t ↦ V t b := continuous_hermitianUnitaryPath _
  have hu (t : ℝ) (b : Str) : V t b ∈ unitary Op :=
    Matrix.mem_unitaryGroup_iff.mpr (hermitianUnitaryPath_mul_conjTranspose _ (ha b) t)
  convert h.integrate (continuous_pi hc) hu ht using 1
  funext b c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ changeOf_deriv ha b c t)]
  · simp [changeOf]
  exact (((hc b).matrix_conjTranspose.mul continuous_const).mul (hc c)).intervalIntegrable _ _

section Factor

variable {κ : Type} [Fintype κ]

private def columns {β : Type} (V : β → Matrix κ α ℂ) : Matrix κ (α × β) ℂ :=
  fun x y ↦ V y.2 x y.1

omit [Fintype α] [DecidableEq α] in
/-- Equality of all pairwise cross products gives a single unitary
sending each member of the second family to the first. -/
theorem common_unitary {β : Type} [Finite β] [Finite α] [DecidableEq κ]
    {A B : β → Matrix κ α ℂ}
    (h : ∀ b c, (A b)ᴴ * A c = (B b)ᴴ * B c) :
    ∃ S ∈ unitary (Matrix κ κ ℂ), ∀ b, S * B b = A b := by
  have he : (columns A)ᴴ * columns A = (columns B)ᴴ * columns B := by
    ext ⟨x,b⟩ ⟨y,c⟩
    exact congrArg (fun M ↦ M x y) (h b c)
  obtain ⟨S,hs⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq
    (columns A) (columns B) he
  refine ⟨S.val,S.property,fun b ↦ ?_⟩
  ext x y
  exact congrArg (fun M ↦ M x (y,b)) hs.symm

/-- Phase queries apply a minus sign to rows labelled by a set bit. -/
def signed (b : Str) (A : Matrix (ι × κ) α ℂ) : Matrix (ι × κ) α ℂ :=
  fun r x ↦ if b r.1 then -A r x else A r x

/-- A fixed unitary, applied after the phase query, implements U
when given a private catalyst of squared norm at most C. -/
def Transduces [DecidableEq κ] (S : Matrix (α ⊕ ι × κ) (α ⊕ ι × κ) ℂ)
    (U : Str → Op) (C : ℝ) : Prop :=
  S ∈ unitary _ ∧ ∃ R : Str → Matrix (ι × κ) α ℂ, ∀ b,
    ‖R b‖ * ‖R b‖ ≤ C ∧
    S * fromRows 1 (signed b (R b)) = fromRows (U b) (R b)

omit [DecidableEq α] in
/-- Simultaneous factors of every block of a positive kernel. -/
theorem factor_psd {K : Kern} (h : K.PosSemidef) :
    ∃ A : Str → Matrix (α × Str) α ℂ, ∀ b c, (A b)ᴴ * A c = block b c K := by
  classical
  have hK := Matrix.nonneg_iff_posSemidef.mpr h
  let L := CFC.sqrt K
  have hg : Lᴴ * L = K := by
    have hL := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
    exact (congrArg (· * L) hL.eq).trans (CFC.sqrt_mul_sqrt_self K hK)
  refine ⟨fun b ↦ L.submatrix id (fun x ↦ (x,b)), fun b c ↦ ?_⟩
  rw [← hg]
  rfl

private def pack (A : ι → Str → Matrix κ α ℂ) (b : Str) : Matrix (ι × κ) α ℂ :=
  fun y x ↦ A y.1 b y.2 x

omit [DecidableEq ι] [Fintype α] [DecidableEq α] in
private theorem pack_gram (A : ι → Str → Matrix κ α ℂ) (b c : Str) :
    (pack A b)ᴴ * pack A c = ∑ i, (A i b)ᴴ * A i c := by
  ext x y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl

omit [DecidableEq ι] [Fintype α] [DecidableEq α] in
private theorem pack_signed (A : ι → Str → Matrix κ α ℂ) (b c : Str) :
    (pack A b)ᴴ * pack A c - (signed b (pack A b))ᴴ * signed c (pack A c) =
      ∑ i, if b i = c i then 0 else (2 : ℝ) • ((A i b)ᴴ * A i c) := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hb : b i <;> cases hc : c i <;>
    simp [signed, pack, hb, hc, Matrix.mul_apply, Matrix.smul_apply, sub_eq_add_neg, two_smul,
      Finset.sum_add_distrib]

/-- **Factorization of a positive witness.** A finite private space and
one input-independent unitary suffice. The labels of the Gram matrices
bound the dimension of the private space. -/
theorem Witness.transducer (h : Witness (changeOf U) C) :
    ∃ S : Matrix (α ⊕ ι × (α × Str)) (α ⊕ ι × (α × Str)) ℂ, Transduces S U C := by
  obtain ⟨K,hk,he,hn⟩ := h
  choose A ha using fun i ↦ factor_psd (hk i)
  let R := pack A
  have hd (b c : Str) :
      (fromRows (U b) (R b))ᴴ * fromRows (U c) (R c) =
        (fromRows (1 : Op) (signed b (R b)))ᴴ * fromRows (1 : Op) (signed c (R c)) := by
    have hbc := pack_signed A b c
    simp_rw [ha] at hbc
    change (R b)ᴴ * R c - (signed b (R b))ᴴ * signed c (R c) = difference K b c at hbc
    rw [he, changeOf, sub_eq_sub_iff_add_eq_add] at hbc
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      fromCols_mul_fromRows, conjTranspose_one, one_mul, add_comm]
    exact hbc
  obtain ⟨S,hS,hS'⟩ := common_unitary hd
  refine ⟨S,hS,R,fun b ↦ ⟨?_,hS' b⟩⟩
  rw [← l2_opNorm_conjTranspose_mul_self, pack_gram]
  simpa only [ha] using hn b

end Factor

end QuantumCircuit.Oracle
