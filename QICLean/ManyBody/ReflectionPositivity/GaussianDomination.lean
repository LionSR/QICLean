/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.ReflectionPositivity.SpinHamiltonian
public import QICLean.ManyBody.ReflectionPositivity.Torus
public import Mathlib.Analysis.Complex.Order
import QICLean.Analysis.Exponential.TraceExponentialPerturbation
import QICLean.Entropy.Relative.LiebTraceExponential
import QICLean.ManyBody.ReflectionPositivity.ReflectionMaximum

/-!
# Gaussian domination for quantum spin systems

Let `Z(v) = Tr e^{-β H(v)}` be the partition function of a quantum spin system in the magnetic
field `h = Δv`, where `Δ` is the discrete Laplacian of the couplings in the third spin direction.
If the couplings `J¹, -J², J³` are reflection positive, then `Z̃(v) = e^{β(v,Δv)/4} Z(v)`
satisfies `Z̃(v)² ≤ Z̃(vₗ) Z̃(vᵣ)` for the two reflections of `v`, and on the torus of even side
length it is largest at `v = 0`.

## Main definitions

* `ManyBody.discreteLaplacian`, `ManyBody.partitionFunction`, `ManyBody.dominatedPartition`.
* `ManyBody.IsReflectionPositiveCoupling`: a translation invariant coupling on the torus that is
  reflection positive for all the planes that cut through the edges.

## Main results

* `ManyBody.dominatedPartition_sq_le`: the reflection inequality for `Z̃`.
* `ManyBody.dominatedPartition_le`: Gaussian domination, `Z̃(v) ≤ Z̃(0)`.

## References

* J. E. Björnberg and D. Ueltschi, *Reflection positivity and infrared bounds for quantum spin
  systems*, arXiv:2204.12896, Lemma `lem RP fpart` and Corollary `cor GD`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace ManyBody

section General

variable {V : Type*} [Fintype V]

/-- The discrete Laplacian `(Δv)ₓ = ∑ᵧ K(x,y) (vᵧ - vₓ)` of the coupling `K`. -/
def discreteLaplacian (K : V → V → ℝ) (v : V → ℝ) (x : V) : ℝ :=
  ∑ y, K x y * (v y - v x)

theorem discreteLaplacian_const (K : V → V → ℝ) (c : ℝ) :
    discreteLaplacian K (fun _ ↦ c) = 0 := by
  funext x; simp [discreteLaplacian]

variable [DecidableEq V]

/-- The partition function `Tr e^{-βH}` of the spin Hamiltonian with couplings `J` and field `h`
(arXiv:2204.12896, equation `def partf qu`). -/
noncomputable def partitionFunction (n : ℕ) (β : ℝ) (J : Fin 3 → V → V → ℝ) (h : V → ℝ) : ℝ :=
  (NormedSpace.exp (-β • spinHamiltonian n J h)).trace.re

private theorem posDef_exp_spinHamiltonian (n : ℕ) (β : ℝ) {J : Fin 3 → V → V → ℝ}
    (hJ : ∀ i x y, J i x y = J i y x) (h : V → ℝ) :
    (NormedSpace.exp (-β • spinHamiltonian n J h)).PosDef :=
  IsHermitian.posDef_exp ((isHermitian_spinHamiltonian n hJ h).smul (IsSelfAdjoint.all (-β)))

theorem partitionFunction_pos (n : ℕ) (β : ℝ) {J : Fin 3 → V → V → ℝ}
    (hJ : ∀ i x y, J i x y = J i y x) (h : V → ℝ) : 0 < partitionFunction n β J h :=
  (Complex.pos_iff.mp (posDef_exp_spinHamiltonian n β hJ h).trace_pos).1

/-- The partition function `Z̃(v) = e^{β(v,Δv)/4} Tr e^{-βH(v)}` in the field `h = Δv`
(arXiv:2204.12896, equation `def Z'`). -/
noncomputable def dominatedPartition (n : ℕ) (β : ℝ) (J : Fin 3 → V → V → ℝ) (v : V → ℝ) : ℝ :=
  Real.exp (β / 4 * ∑ x, v x * discreteLaplacian (J 2) v x) *
    partitionFunction n β J (discreteLaplacian (J 2) v)

theorem dominatedPartition_pos (n : ℕ) (β : ℝ) {J : Fin 3 → V → V → ℝ}
    (hJ : ∀ i x y, J i x y = J i y x) (v : V → ℝ) : 0 < dominatedPartition n β J v :=
  mul_pos (Real.exp_pos _) (partitionFunction_pos n β hJ _)

theorem dominatedPartition_const (n : ℕ) (β : ℝ) (J : Fin 3 → V → V → ℝ) (c : ℝ) :
    dominatedPartition n β J (fun _ ↦ c) = partitionFunction n β J 0 := by
  simp [dominatedPartition, discreteLaplacian_const]

/-- The matrices with real entries on the sites: `S¹`, `iS²` and `S³ + v/2`. -/
private noncomputable def realSpin (n : ℕ) (k : Fin 3) (v : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ![spinMatrix n 0, Complex.I • spinMatrix n 1, spinMatrix n 2 + ((v / 2 : ℝ) : ℂ) • 1] k

/-- The couplings `βJ¹, -βJ², βJ³`. -/
private def realCoupling (β : ℝ) (J : Fin 3 → V → V → ℝ) (k : Fin 3) (x y : V) : ℝ :=
  ![β * J 0 x y, β * -J 1 x y, β * J 2 x y] k

private noncomputable def realField (n : ℕ) (c v : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ((-c * v : ℝ) : ℂ) • spinMatrix n 2 + ((-c * (v ^ 2 / 4) : ℝ) : ℂ) • 1

private theorem realSpin_map_star (n : ℕ) (k : Fin 3) (v : ℝ) :
    (realSpin n k v).map star = realSpin n k v := by
  ext a b
  fin_cases k
  · simp [realSpin, spinMatrix_zero_apply, map_ofNat (starRingEnd ℂ)]
  · simp only [realSpin, Fin.mk_one, cons_val_one, cons_val_zero, map_apply, Matrix.smul_apply,
      spinMatrix_one_apply, smul_eq_mul, Complex.star_def, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  · by_cases hab : a = b <;>  simp [realSpin, spinMatrix_two, hab, map_ofNat (starRingEnd ℂ)]

private theorem realField_map_star (n : ℕ) (c v : ℝ) :
    (realField n c v).map star = realField n c v := by
  ext a b
  by_cases hab : a = b <;>  simp [realField, spinMatrix_two, hab, map_ofNat (starRingEnd ℂ)]

/-- The exponent `-βH(v) + β(v,Δv)/4` in terms of matrices with real entries
(arXiv:2204.12896, equation `eq:Z'-split`). -/
private theorem pairOperator_eq (n : ℕ) (β : ℝ) {J : Fin 3 → V → V → ℝ} {c : ℝ}
    (hsymm : ∀ x y, J 2 x y = J 2 y x) (hc : ∀ x, ∑ y, J 2 x y = c) (v : V → ℝ) :
    pairOperator (realCoupling β J) (fun k ↦ realSpin n k ∘ v) (realField n (β * c) ∘ v) =
      -β • spinHamiltonian n J (discreteLaplacian (J 2) v) +
        ((β / 4 * ∑ x, v x * discreteLaplacian (J 2) v x : ℝ) : ℂ) • 1 := by
  have h2 : ∑ x, ∑ y, ((β * J 2 x y : ℝ) : ℂ) • ((spinOp n 2 x + ((v x / 2 : ℝ) : ℂ) • 1) *
      (spinOp n 2 y + ((v y / 2 : ℝ) : ℂ) • 1)) =
      ∑ x, ∑ y, ((β * J 2 x y : ℝ) : ℂ) • (spinOp n 2 x * spinOp n 2 y) +
      ∑ x, ((∑ y, β * J 2 x y * v y : ℝ) : ℂ) • spinOp n 2 x +
      ((∑ x, ∑ y, β / 4 * (v x * (J 2 x y * v y)) : ℝ) : ℂ) • 1 := by
    have hswap : ∑ x, ∑ y, ((β * J 2 x y * v x / 2 : ℝ) : ℂ) • spinOp n 2 y =
        ∑ x, ∑ y, ((β * J 2 x y * v y / 2 : ℝ) : ℂ) • spinOp n 2 x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hsymm]
    have hhalf : ∑ x, ∑ y, ((β * J 2 x y * v y / 2 : ℝ) : ℂ) • spinOp n 2 x +
        ∑ x, ∑ y, ((β * J 2 x y * v y / 2 : ℝ) : ℂ) • spinOp n 2 x =
        ∑ x, ∑ y, ((β * J 2 x y * v y : ℝ) : ℂ) • spinOp n 2 x := by
      simp only [← Finset.sum_add_distrib, ← add_smul, ← Complex.ofReal_add, add_halves]
    calc _ = ∑ x, ∑ y, (((β * J 2 x y : ℝ) : ℂ) • (spinOp n 2 x * spinOp n 2 y) +
          ((β * J 2 x y * v y / 2 : ℝ) : ℂ) • spinOp n 2 x +
          ((β * J 2 x y * v x / 2 : ℝ) : ℂ) • spinOp n 2 y +
          ((β / 4 * (v x * (J 2 x y * v y)) : ℝ) : ℂ) • 1) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
          push_cast
          module
      _ = _ := by
          simp only [Finset.sum_add_distrib, hswap, Complex.ofReal_sum, Finset.sum_smul, ← hhalf]
          abel
  have hU : ∑ x, onSite (X := fun _ : V ↦ Fin (n + 1)) x (realField n (β * c) (v x)) =
      ∑ x, ((-(∑ y, β * J 2 x y * v x) : ℝ) : ℂ) • spinOp n 2 x +
        ((-∑ x, ∑ y, β / 4 * (v x * (J 2 x y * v x)) : ℝ) : ℂ) • 1 := by
    rw [← Finset.sum_neg_distrib, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have e1 : ∑ y, β * J 2 x y * v x = β * c * v x := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hc]
    have e2 : ∑ y, β / 4 * (v x * (J 2 x y * v x)) = β * c * (v x ^ 2 / 4) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hc]; ring
    rw [e1, e2, realField, map_add, map_smul, map_smul, map_one, neg_mul, neg_mul]
    rfl
  have hl : ∀ x, ((-β * discreteLaplacian (J 2) v x : ℝ) : ℂ) • spinOp n 2 x =
      -(((∑ y, β * J 2 x y * v y : ℝ) : ℂ) • spinOp n 2 x +
        ((-(∑ y, β * J 2 x y * v x) : ℝ) : ℂ) • spinOp n 2 x) := fun x ↦ by
    rw [← add_smul, ← neg_smul, ← Complex.ofReal_add, ← Complex.ofReal_neg, discreteLaplacian,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 2
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hq : β / 4 * ∑ x, v x * discreteLaplacian (J 2) v x =
      ∑ x, ∑ y, β / 4 * (v x * (J 2 x y * v y)) +
        -∑ x, ∑ y, β / 4 * (v x * (J 2 x y * v x)) := by
    simp only [discreteLaplacian, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hs : ∀ (i : Fin 3), -β • -∑ x, ∑ y, (J i x y : ℂ) • (spinOp n i x * spinOp n i y) =
      ∑ x, ∑ y, ((β * J i x y : ℝ) : ℂ) • (spinOp n i x * spinOp n i y) := fun i ↦ by
    rw [neg_smul, smul_neg, neg_neg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Complex.ofReal_mul, mul_smul, Complex.coe_smul β]
  have hh : -β • ∑ x, (discreteLaplacian (J 2) v x : ℂ) • spinOp n 2 x =
      ∑ x, ((-β * discreteLaplacian (J 2) v x : ℝ) : ℂ) • spinOp n 2 x := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Complex.ofReal_mul, mul_smul, Complex.coe_smul (-β)]
  have hr : -β • spinHamiltonian n J (discreteLaplacian (J 2) v) =
      ∑ x, ∑ y, ((β * J 0 x y : ℝ) : ℂ) • (spinOp n 0 x * spinOp n 0 y) +
      ∑ x, ∑ y, ((β * J 1 x y : ℝ) : ℂ) • (spinOp n 1 x * spinOp n 1 y) +
      ∑ x, ∑ y, ((β * J 2 x y : ℝ) : ℂ) • (spinOp n 2 x * spinOp n 2 y) +
      (∑ x, ((∑ y, β * J 2 x y * v y : ℝ) : ℂ) • spinOp n 2 x +
        ∑ x, ((-(∑ y, β * J 2 x y * v x) : ℝ) : ℂ) • spinOp n 2 x) := by
    rw [spinHamiltonian_eq, smul_sub, hh, Finset.sum_congr rfl fun x _ ↦ hl x,
      Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_add_distrib, Fin.sum_univ_three,
      neg_add, neg_add, smul_add, smul_add, hs, hs, hs]
  have h0 : ∀ x y, ((β * -J 1 x y : ℝ) : ℂ) • ((Complex.I • spinOp n 1 x) *
      (Complex.I • spinOp n 1 y)) =
      ((β * J 1 x y : ℝ) : ℂ) • (spinOp n 1 x * spinOp n 1 y) := fun x y ↦ by
    rw [smul_mul_smul_comm, Complex.I_mul_I, smul_smul]
    congr 1
    push_cast; ring
  have hL : pairOperator (realCoupling β J) (fun k ↦ realSpin n k ∘ v)
      (realField n (β * c) ∘ v) =
      ∑ x, ∑ y, ((β * J 0 x y : ℝ) : ℂ) • (spinOp n 0 x * spinOp n 0 y) +
      ∑ x, ∑ y, ((β * -J 1 x y : ℝ) : ℂ) • ((Complex.I • spinOp n 1 x) *
        (Complex.I • spinOp n 1 y)) +
      ∑ x, ∑ y, ((β * J 2 x y : ℝ) : ℂ) • ((spinOp n 2 x + ((v x / 2 : ℝ) : ℂ) • 1) *
        (spinOp n 2 y + ((v y / 2 : ℝ) : ℂ) • 1)) +
      ∑ x, onSite (X := fun _ : V ↦ Fin (n + 1)) x (realField n (β * c) (v x)) := by
    rw [pairOperator, Fin.sum_univ_three]
    simp only [realCoupling, realSpin, Function.comp_apply, cons_val_zero, cons_val_one,
      cons_val_two, head_cons, tail_cons, map_add, map_smul, map_one, spinOp]
  rw [hL, h2, hU, hr, hq, Complex.ofReal_add, add_smul]
  simp only [h0]
  abel

private theorem ofReal_dominatedPartition (n : ℕ) (β : ℝ) {J : Fin 3 → V → V → ℝ} {c : ℝ}
    (hsymm : ∀ i x y, J i x y = J i y x) (hc : ∀ x, ∑ y, J 2 x y = c) (v : V → ℝ) :
    (dominatedPartition n β J v : ℂ) = (NormedSpace.exp (pairOperator (realCoupling β J)
      (fun k ↦ realSpin n k ∘ v) (realField n (β * c) ∘ v))).trace := by
  rw [pairOperator_eq n β (hsymm 2) hc, Complex.coe_smul, exp_add_smul_one, trace_smul,
    dominatedPartition, partitionFunction, Complex.ofReal_mul]
  have h := (Complex.pos_iff.mp
    (posDef_exp_spinHamiltonian n β hsymm (discreteLaplacian (J 2) v)).trace_pos).2
  rw [Complex.real_smul]
  congr 1
  exact Complex.ext rfl (by simpa using h)

/-- **The reflection inequality for the partition function** (arXiv:2204.12896, Lemma
`lem RP fpart`). Let the couplings `J¹, -J², J³` be reflection positive for the reflection `e`,
and let `∑ᵧ J³(x,y)` not depend on `x`. Then `Z̃(v)² ≤ Z̃(vₗ) Z̃(vᵣ)` for `β ≥ 0`, where `vₗ` and
`vᵣ` are the two reflections of the field `v`.

**Corrected (false-source, long-range couplings):** the source's positive definite couplings are
replaced by reflection positive ones; see `docs/paper-gaps/bu22_long_range_couplings.tex`. -/
theorem dominatedPartition_sq_le {W : Type*} [Finite W] (n : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {e : W ⊕ W ≃ V} {J : Fin 3 → V → V → ℝ} (h0 : IsReflectionPositive e (J 0))
    (h1 : IsReflectionPositive e fun x y ↦ -J 1 x y) (h2 : IsReflectionPositive e (J 2))
    {c : ℝ} (hc : ∀ x, ∑ y, J 2 x y = c) (v : V → ℝ) :
    dominatedPartition n β J v ^ 2 ≤
      dominatedPartition n β J (reflectLeft e v) *
        dominatedPartition n β J (reflectRight e v) := by
  have hsymm : ∀ i x y, J i x y = J i y x := fun i x y ↦ by
    fin_cases i
    · exact h0.symm x y
    · exact neg_injective (h1.symm x y)
    · exact h2.symm x y
  have hK : ∀ k, IsReflectionPositive e (realCoupling β J k) := fun k ↦ by
    fin_cases k
    · exact h0.const_mul hβ
    · exact h1.const_mul hβ
    · exact h2.const_mul hβ
  have h := norm_trace_exp_pairOperator_sq_le hK (T := fun k ↦ realSpin n k ∘ v)
    (U := realField n (β * c) ∘ v) (fun k x ↦ realSpin_map_star n k (v x))
    fun x ↦ realField_map_star n _ (v x)
  simp only [reflectLeft_comp, reflectRight_comp] at h
  rwa [← ofReal_dominatedPartition n β hsymm hc, ← ofReal_dominatedPartition n β hsymm hc,
    ← ofReal_dominatedPartition n β hsymm hc, Complex.ofReal_re, Complex.ofReal_re,
    Complex.norm_real, Real.norm_of_nonneg (dominatedPartition_pos n β hsymm v).le] at h

end General

section TorusModel

variable {d m : ℕ}

/-- A translation invariant coupling `J` on the torus of side length `2m` is reflection positive
if `(x, y) ↦ J (x - y)` is reflection positive for every plane that cuts through edges.

**Corrected (false-source, long-range couplings):** arXiv:2204.12896, Section `sec LRO`, asserts
that every coupling `Jₓ = ∫ e^{ikx} dν(k)` with a positive finite measure `ν` satisfies Lemma
`lem RP fpart`. This fails for `Jₓ = e^{-x²}`; the results of this directory assume reflection
positivity instead, which holds for nearest neighbours. See
`docs/paper-gaps/bu22_long_range_couplings.tex`. -/
def IsReflectionPositiveCoupling [NeZero m] (J : Torus d (2 * m) → ℝ) : Prop :=
  ∀ i a, IsReflectionPositive (torusReflection m i a) fun x y ↦ J (x - y)

/-- Nonnegative multiples of the nearest-neighbour coupling are reflection positive. -/
theorem isReflectionPositiveCoupling_nearestNeighbour [NeZero m] {c : ℝ} (hc : 0 ≤ c) :
    IsReflectionPositiveCoupling fun z : Torus d (2 * m) ↦ c * nearestNeighbour z :=
  fun i a ↦ isReflectionPositive_nearestNeighbour hc i a

/-- The sum of a translation invariant coupling over the second site. -/
theorem sum_sub_left_eq {ℓ : ℕ} [NeZero ℓ] (J : Torus d ℓ → ℝ) (x : Torus d ℓ) :
    ∑ y, J (x - y) = ∑ z, J z :=
  (Equiv.subLeft x).sum_comp J

/-- **Gaussian domination** (arXiv:2204.12896, Corollary `cor GD`). Let the couplings
`J¹, -J², J³` on the torus of even side length be reflection positive. Then for `β ≥ 0` the
function `Z̃(v) = e^{β(v,Δv)/4} Tr e^{-βH(v)}`, where `H(v)` has the magnetic field `Δv`, is
bounded by its value at `v = 0`, the partition function without field.

**Corrected (false-source, long-range couplings):** the source's positive definite couplings are
replaced by reflection positive ones; see `docs/paper-gaps/bu22_long_range_couplings.tex`. -/
theorem dominatedPartition_le [NeZero m] (n : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {J : Fin 3 → Torus d (2 * m) → ℝ} (h0 : IsReflectionPositiveCoupling (J 0))
    (h1 : IsReflectionPositiveCoupling fun z ↦ -J 1 z) (h2 : IsReflectionPositiveCoupling (J 2))
    (hsymm : ∀ i z, J i (-z) = J i z) (v : Torus d (2 * m) → ℝ) :
    dominatedPartition n β (fun i x y ↦ J i (x - y)) v ≤
      partitionFunction n β (fun i x y ↦ J i (x - y)) 0 := by
  have hs : ∀ i x y, J i (x - y) = J i (y - x) := fun i x y ↦ by rw [← hsymm, neg_sub]
  obtain ⟨c, hc⟩ := exists_le_const_of_reflections
    (F := dominatedPartition n β fun i x y ↦ J i (x - y))
    (dominatedPartition_pos n β hs) (A := fun x y ↦ nearestNeighbour (x - y) ≠ 0)
    (fun p : Fin d × ZMod (2 * m) ↦ torusReflection m p.1 p.2)
    (fun p w w' ↦ by simp only [torusReflection_inl, torusReflection_inr,
      nearestNeighbour_torusReflect])
    (fun p w w' h ↦ by
      obtain ⟨j, hj⟩ := nearestNeighbour_ne_zero_iff.mp h
      exact halfTorus_eq_of_adjacent hj)
    (fun p w w' h ↦ by
      rw [← nearestNeighbour_neg, neg_sub] at h
      obtain ⟨j, hj⟩ := nearestNeighbour_ne_zero_iff.mp h
      exact (halfTorus_eq_of_adjacent hj).symm)
    (fun x y h ↦ by
      obtain ⟨i, a, w, hw⟩ := exists_torusReflection_of_adjacent h
      exact ⟨(i, a), w, hw⟩)
    (fun f hf ↦ eq_of_eq_nearestNeighbour hf)
    (fun p f ↦ dominatedPartition_sq_le n hβ (h0 p.1 p.2) (h1 p.1 p.2) (h2 p.1 p.2)
      (sum_sub_left_eq (J 2)) f) v
  rwa [dominatedPartition_const] at hc

end TorusModel

end ManyBody
