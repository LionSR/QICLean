/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import QICLean.ManyBody.Dynamics.Interaction
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QICLean.ManyBody.Dynamics.CommutatorRecursion
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Algebra.Order.Star.Real
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import QICLean.Analysis.Calculus.VolterraComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Propagation bounds for time-dependent interactions with decaying tails

Let `Φ t`, `t ∈ [0, 1]`, be a continuous family of Hermitian interactions on a finite graph, with
norms of the terms at most `β k`, and suppose that the weights `β k` of the supports containing
two sites `x` and `y` sum to at most `b F(d(x, y))` for a decay function `F`. The propagator `U`
solves `U' = i H(t) U`, `U(0) = 1`. For operators `A` and `B` on disjoint regions `Y` and `Z`,

`‖[U(t)ᴴ A U(t), B]‖ ≤ 2 ‖A‖ ‖B‖ C⁻¹ (e^{2bCt} - 1) ∑_{x ∈ Y} ∑_{y ∈ Z} F(d(x, y))`.

The terms and `A` belong to an observable net and `B` to the operators of its regions, which for
spin systems are the same algebras; for lattice fermions the terms and `A` are even, and `B` may be
odd. The proof bounds, for every support `T k`, the largest commutator of `B` with an evolved
operator of norm one on `T k`. These numbers satisfy a linear system of Volterra inequalities, and
the right side above, with the number of common sites of `T k` and `Z` added, is a supersolution of
it. The derivative of the evolved operator involves the same propagator only, so no propagator
between two intermediate times is needed.

## Main results

* `ManyBody.norm_commutator_propagator_le_of_supersolution`: the bound from any supersolution.
* `ManyBody.norm_commutator_propagator_le`: the propagation bound.
* `ManyBody.norm_commutator_heisenbergEvolution_le`: its time-independent form, at all times.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Theorem `thm:lrbtdints`;
  Nachtergaele, Sims and Young, arXiv:1810.02428, Section 3.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Sums of weights -/

section Weights

variable {κ : Type*} [Fintype κ] {T : κ → Finset V} {G : SimpleGraph V} {β : κ → ℝ}
  {F : ℕ∞ → ℝ} {b : ℝ}

/-- The terms that meet a region `Y`, weighted by the sum of a nonnegative function `s` over their
supports, contribute at most `b ∑_{x ∈ Y} ∑_y F(d(x, y)) s(y)`. -/
theorem HasDecayBound.sum_mul_sum_le (hb : HasDecayBound G T β F b) (hβ : ∀ k, 0 ≤ β k)
    {s : V → ℝ} (hs : ∀ y, 0 ≤ s y) (Y : Finset V) :
    ∑ k, (if Disjoint Y (T k) then 0 else β k * ∑ y ∈ T k, s y) ≤
      b * ∑ x ∈ Y, ∑ y, F (G.edist x y) * s y := by
  have hq (k : κ) : 0 ≤ β k * ∑ y ∈ T k, s y :=
    mul_nonneg (hβ k) (Finset.sum_nonneg fun y _ ↦ hs y)
  calc _ ≤ ∑ k, ∑ x ∈ Y, if x ∈ T k then β k * ∑ y ∈ T k, s y else 0 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hnn : ∀ x ∈ Y, 0 ≤ if x ∈ T k then β k * ∑ y ∈ T k, s y else 0 := fun x _ ↦ by
          split_ifs
          exacts [hq k, le_rfl]
        split_ifs with h
        · exact Finset.sum_nonneg hnn
        · obtain ⟨x, hxY, hxT⟩ := Finset.not_disjoint_iff.mp h
          simpa [hxT] using Finset.single_le_sum hnn hxY
    _ = ∑ x ∈ Y, ∑ y, (∑ k with x ∈ T k ∧ y ∈ T k, β k) * s y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Finset.sum_filter, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hx : x ∈ T k
        · simp [hx, Finset.mul_sum, ite_mul]
        · simp [hx]
    _ ≤ ∑ x ∈ Y, ∑ y, b * F (G.edist x y) * s y := by
        gcongr with x _ y _
        · exact hs y
        · exact hb x y
    _ = _ := by simp only [Finset.mul_sum, mul_assoc]

end Weights

/-! ### The commutator with an evolved operator -/

section Commutator

omit [Fintype V] [DecidableEq V]

variable {n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)}

/-- The map `A ↦ [Wᴴ A W, B]` on the operators supported on `S`. -/
private noncomputable def conjCommutatorMap (B : Matrix n n ℂ) (S : Finset V)
    (W : Matrix n n ℂ) :
    (𝓡 S).toSubalgebra.toSubmodule →L[ℂ] Matrix n n ℂ :=
  (((ContinuousLinearMap.mul ℂ _).flip B - ContinuousLinearMap.mul ℂ _ B).comp
    (ContinuousLinearMap.mulLeftRight ℂ _ (star W) W)).comp (Submodule.subtypeL _)

private theorem continuous_conjCommutatorMap (B : Matrix n n ℂ)
    (S : Finset V) : Continuous (conjCommutatorMap (𝓡 := 𝓡) B S) := by
  unfold conjCommutatorMap
  fun_prop

private theorem norm_commutator_le_norm_conjCommutatorMap
    (B W : Matrix n n ℂ) {S : Finset V} {A : Matrix n n ℂ}
    (hA : A ∈ 𝓡 S) :
    ‖Wᴴ * A * W * B - B * (Wᴴ * A * W)‖ ≤ ‖conjCommutatorMap (𝓡 := 𝓡) B S W‖ * ‖A‖ :=
  (conjCommutatorMap (𝓡 := 𝓡) B S W).le_opNorm ⟨A, hA⟩

private theorem norm_conjCommutatorMap_le {B W : Matrix n n ℂ} {S : Finset V}
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ A ∈ 𝓡 S,
      ‖Wᴴ * A * W * B - B * (Wᴴ * A * W)‖ ≤ M * ‖A‖) : ‖conjCommutatorMap (𝓡 := 𝓡) B S W‖ ≤ M :=
  (conjCommutatorMap (𝓡 := 𝓡) B S W).opNorm_le_bound hM fun A ↦ h A.val A.property

end Commutator

section Propagation

variable {n : Type*} [Fintype n] [DecidableEq n]
  {𝓡 𝓕 : Finset V → StarSubalgebra ℂ (Matrix n n ℂ)} [IsObservableNet 𝓡 𝓕] {κ : Type*} [Fintype κ]
  {T : κ → Finset V} {Φ : ℝ → LocalInteraction 𝓡 T} {β : κ → ℝ}
  {U : ℝ → Matrix n n ℂ}

omit [Fintype V] [DecidableEq V] in
/-- The Hamiltonian of a continuous family of interactions is continuous. -/
theorem LocalInteraction.continuousOn_hamiltonian {I : Set ℝ}
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) I) :
    ContinuousOn (fun t ↦ (Φ t).hamiltonian) I :=
  continuousOn_finsetSum _ fun k _ ↦ hcont k

omit [Fintype V] in
include 𝓕 in
/-- **The commutator recursion for a propagator.** The norm of `[U(t)ᴴ A U(t), B]` grows at most
by the integral of `2 ‖A‖ ∑ β_k g_k` over the terms meeting the support of `A`, where `g_k(s)`
bounds the commutators of `B` with the evolved operators of norm one on `T k`. -/
private theorem norm_commutator_propagator_le_add_integral
    (hHerm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Icc 0 1))
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Icc 0 1) t)
    {Y : Finset V} {A : Matrix n n ℂ} (B : Matrix n n ℂ)
    (hA : A ∈ 𝓡 Y) {g : κ → ℝ → ℝ} (hg : ∀ k, Continuous (g k))
    (hgB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, ‖conjCommutatorMap (𝓡 := 𝓡) B (T k) (U s)‖ ≤ g k s) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t * B - B * ((U t)ᴴ * A * U t)‖ ≤ ‖A * B - B * A‖ +
      2 * ‖A‖ * ∑ k, if Disjoint Y (T k) then 0 else β k * ∫ s in (0 : ℝ)..t, g k s := by
  classical
  set HY : ℝ → Matrix n n ℂ :=
    fun s ↦ ∑ k, if Disjoint Y (T k) then 0 else (Φ s).term k with hHY
  have hHherm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ((Φ s).hamiltonian).IsHermitian :=
    LocalInteraction.isHermitian_hamiltonian (hHerm s hs)
  have hHYherm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (HY s).IsHermitian := by
    refine (isSelfAdjoint_sum _ fun k _ ↦ ?_).isHermitian
    split_ifs
    exacts [.zero _, (hHerm s hs k).isSelfAdjoint]
  have hHYc : ContinuousOn HY (Icc 0 1) := continuousOn_finsetSum _ fun k _ ↦ by
    split_ifs
    exacts [continuousOn_const, hcont k]
  -- only the terms meeting `Y` contribute to the commutator with `A`
  have hcomm (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) :
      A * (Φ s).hamiltonian - (Φ s).hamiltonian * A = A * HY s - HY s * A := by
    simp only [hHY, LocalInteraction.hamiltonian, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · rw [((IsObservableNet.toIsLocalNet (region := 𝓡) (field := 𝓕)).commute_of_disjoint h hA
        ((Φ s).mem k)).eq, sub_self, mul_zero, zero_mul, sub_zero]
    · rfl
  refine (MatrixEvolution.norm_commutator_le_add_integral hHherm hHYc hHYherm hU0 hU hcomm
    (φ := fun s ↦ ∑ k, if Disjoint Y (T k) then 0 else β k * g k s) ?_ (fun s hs ↦ ?_)
    ht).trans (add_le_add le_rfl (le_of_eq ?_))
  · refine continuous_finsetSum _ fun k _ ↦ ?_
    split_ifs
    exacts [continuous_const, (hg k).const_mul _]
  · have hterm : (U s)ᴴ * HY s * U s * B - B * ((U s)ᴴ * HY s * U s) =
        ∑ k, if Disjoint Y (T k) then 0 else
          (U s)ᴴ * (Φ s).term k * U s * B - B * ((U s)ᴴ * (Φ s).term k * U s) := by
      simp only [hHY, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hterm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    split_ifs
    · simp
    · refine (norm_commutator_le_norm_conjCommutatorMap (𝓡 := 𝓡) B (U s) ((Φ s).mem k)).trans ?_
      rw [mul_comm]
      exact mul_le_mul (hβ s hs k) (hgB s hs k) (norm_nonneg _)
        ((norm_nonneg _).trans (hβ s hs k))
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · simp
      · rw [intervalIntegral.integral_const_mul]
    · intro k _
      split_ifs
      · exact intervalIntegrable_const
      · exact ((hg k).const_mul _).intervalIntegrable _ _

/-- The bounding function of the recursion: for a region `Y`, the number of common sites with `Z`
plus `C⁻¹ (e^{2bCt} - 1) ∑_{x ∈ Y} ∑_{y ∈ Z} F(d(x, y))`. -/
private noncomputable def propagationMajorant (G : SimpleGraph V) (F : ℕ∞ → ℝ) (b C : ℝ)
    (Z Y : Finset V) (t : ℝ) : ℝ :=
  ∑ x ∈ Y, (if x ∈ Z then (1 : ℝ) else 0) +
    (Real.exp (2 * b * C * t) - 1) / C * ∑ x ∈ Y, ∑ y ∈ Z, F (G.edist x y)

omit [Fintype V] in
private theorem continuous_propagationMajorant (G : SimpleGraph V) (F : ℕ∞ → ℝ) (b C : ℝ)
    (Z Y : Finset V) : Continuous (propagationMajorant G F b C Z Y) := by
  unfold propagationMajorant
  fun_prop

/-- The bounding function is a supersolution of the recursion. -/
private theorem sum_integral_propagationMajorant_le {G : SimpleGraph V} {F : ℕ∞ → ℝ}
    {N C b : ℝ} (hF : IsDecayFunction G F N C) (hC : 0 < C) (hb0 : 0 ≤ b)
    (hb : HasDecayBound G T β F b) (hβ : ∀ k, 0 ≤ β k) (Y Z : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    2 * ∑ k, (if Disjoint Y (T k) then 0 else
        β k * ∫ s in (0 : ℝ)..t, propagationMajorant G F b C Z (T k) s) ≤
      (Real.exp (2 * b * C * t) - 1) / C * ∑ x ∈ Y, ∑ y ∈ Z, F (G.edist x y) := by
  set S : ℝ := ∑ x ∈ Y, ∑ y ∈ Z, F (G.edist x y) with hS
  have hpt (s : ℝ) (hs : 0 ≤ s) : ∑ k, (if Disjoint Y (T k) then 0 else
      β k * propagationMajorant G F b C Z (T k) s) ≤ b * Real.exp (2 * b * C * s) * S := by
    have hE : 0 ≤ (Real.exp (2 * b * C * s) - 1) / C :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hC.le
    have h1 := hb.sum_mul_sum_le hβ (s := fun y ↦ if y ∈ Z then (1 : ℝ) else 0)
      (fun y ↦ by split_ifs <;> norm_num) Y
    have h2 := hb.sum_mul_sum_le hβ (s := fun y ↦ ∑ z ∈ Z, F (G.edist y z))
      (fun y ↦ Finset.sum_nonneg fun z _ ↦ hF.nonneg _) Y
    have h1' : ∑ x ∈ Y, ∑ y, F (G.edist x y) * (if y ∈ Z then (1 : ℝ) else 0) = S := by
      simp [hS]
    have h2' : ∑ x ∈ Y, ∑ y, F (G.edist x y) * ∑ z ∈ Z, F (G.edist y z) ≤ C * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun z _ ↦ hF.sum_mul_le x z
    calc _ = ∑ k, (if Disjoint Y (T k) then 0 else
            β k * ∑ x ∈ T k, if x ∈ Z then (1 : ℝ) else 0) +
          (Real.exp (2 * b * C * s) - 1) / C * ∑ k, (if Disjoint Y (T k) then 0 else
            β k * ∑ x ∈ T k, ∑ z ∈ Z, F (G.edist x z)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs
          · simp
          · rw [propagationMajorant]
            ring
      _ ≤ b * S + (Real.exp (2 * b * C * s) - 1) / C * (b * (C * S)) := by
          rw [h1'] at h1
          exact add_le_add h1 (mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_left h2' hb0)) hE)
      _ = _ := by field_simp; ring
  have hexp : ∫ s in (0 : ℝ)..t, 2 * (b * Real.exp (2 * b * C * s) * S) =
      (Real.exp (2 * b * C * t) - 1) / C * S := by
    have hd (s : ℝ) : HasDerivAt (fun s ↦ (Real.exp (2 * b * C * s) - 1) / C * S)
        (2 * (b * Real.exp (2 * b * C * s) * S)) s := by
      have h := ((((hasDerivAt_id s).const_mul (2 * b * C)).exp.sub_const 1).div_const C).mul_const
        S
      refine h.congr_deriv ?_
      simp only [id_eq, mul_one]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have hci (k : κ) := continuous_propagationMajorant G F b C Z (T k)
  have hck (k : κ) : Continuous fun s ↦ if Disjoint Y (T k) then 0 else
      β k * propagationMajorant G F b C Z (T k) s := by
    split_ifs
    exacts [continuous_const, (hci k).const_mul _]
  rw [← hexp, intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  calc _ = ∫ s in (0 : ℝ)..t, ∑ k, (if Disjoint Y (T k) then 0 else
        β k * propagationMajorant G F b C Z (T k) s) := by
        rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hck k).intervalIntegrable _ _]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs
        · simp
        · rw [intervalIntegral.integral_const_mul]
    _ ≤ _ := intervalIntegral.integral_mono_on ht
        ((continuous_finsetSum _ fun k _ ↦ hck k).intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ hpt s hs.1

omit [Fintype V] in
/-- A decay bound with a negative constant holds with the constant zero, and `F` vanishes at all
distances of the graph. -/
private theorem HasDecayBound.eq_zero_of_neg {G : SimpleGraph V} {F : ℕ∞ → ℝ} {b : ℝ}
    (hF : ∀ d, 0 ≤ F d) (hb : HasDecayBound G T β F b) (hβ : ∀ k, 0 ≤ β k) (hb0 : b < 0)
    (x y : V) : F (G.edist x y) = 0 := by
  have h := (Finset.sum_nonneg fun k _ ↦ hβ k).trans (hb x y)
  nlinarith [hF (G.edist x y)]

omit [Fintype V] in
/-- **Propagation bound from a supersolution of the recursion.** Let `B` act on `Z` and let the
continuous functions `ψ k` satisfy
`1_{T k ∩ Z ≠ ∅} + 2 ∑_j β_j ∫₀ˢ ψ j ≤ ψ k s`, where the sum is over the terms that meet `T k`.
For an operator `A` on a region `Y` disjoint from `Z`, the commutator of `U(t)ᴴ A U(t)` with `B` is
at most `2 ‖A‖ ‖B‖ · 2 ∑_j β_j ∫₀ᵗ ψ j`, with the sum over the terms that meet `Y`. -/
theorem norm_commutator_propagator_le_of_supersolution
    (hHerm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1))
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t)
    {Y Z : Finset V} (hYZ : Disjoint Y Z) {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 Y) (hB : B ∈ 𝓕 Z) {ψ : κ → ℝ → ℝ}
    (hψ : ∀ k, Continuous (ψ k))
    (hψs : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k, (if Disjoint (T k) Z then (0 : ℝ) else 1) +
      2 * ∑ j, (if Disjoint (T k) (T j) then 0 else β j * ∫ u in (0 : ℝ)..s, ψ j u) ≤ ψ k s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t * B - B * ((U t)ᴴ * A * U t)‖ ≤ 2 * ‖A‖ * ‖B‖ *
      (2 * ∑ j, if Disjoint Y (T j) then 0 else β j * ∫ u in (0 : ℝ)..t, ψ j u) := by
  have hβ0 (k : κ) : 0 ≤ β k := (norm_nonneg _).trans (hβ 0 ⟨le_rfl, zero_le_one⟩ k)
  -- the propagator, extended continuously to all times
  set P : ℝ → Matrix n n ℂ := IccExtend zero_le_one fun s ↦ U s.val with hP
  have hPU (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : P s = U s := IccExtend_of_mem zero_le_one _ hs
  have hPc : Continuous P := Continuous.Icc_extend'
    (continuousOn_iff_continuous_domRestrict.mp fun s hs ↦ (hU s hs).continuousWithinAt)
  set g : κ → ℝ → ℝ := fun k s ↦ ‖conjCommutatorMap (𝓡 := 𝓡) B (T k) (P s)‖ with hg
  have hgc (k : κ) : Continuous (g k) :=
    ((continuous_conjCommutatorMap (𝓡 := 𝓡) B (T k)).comp hPc).norm
  have hgB (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (k : κ) :
      ‖conjCommutatorMap (𝓡 := 𝓡) B (T k) (U s)‖ ≤ g k s := by rw [hg, ← hPU s hs]
  -- the recursion for the supports of the terms
  have hrec : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, g k s ≤
      2 * ‖B‖ * (if Disjoint (T k) Z then (0 : ℝ) else 1) +
        ∑ j, (if Disjoint (T k) (T j) then 0 else 2 * β j) * ∫ u in (0 : ℝ)..s, g j u := by
    intro s hs k
    have hint (j : κ) : 0 ≤ ∫ u in (0 : ℝ)..s, g j u :=
      intervalIntegral.integral_nonneg hs.1 fun u _ ↦ norm_nonneg _
    have hnn : 0 ≤ ∑ j, (if Disjoint (T k) (T j) then 0 else 2 * β j) *
        ∫ u in (0 : ℝ)..s, g j u := Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · simp
      · exact mul_nonneg (mul_nonneg zero_le_two (hβ0 j)) (hint j)
    simp only [hg]
    rw [hPU s hs]
    refine norm_conjCommutatorMap_le
      (add_nonneg (by split_ifs <;> positivity) hnn) fun A hA ↦ ?_
    refine (norm_commutator_propagator_le_add_integral (𝓕 := 𝓕) hHerm hcont hβ hU0 hU B hA hgc hgB
      hs).trans ?_
    rw [add_mul]
    refine add_le_add ?_ (le_of_eq ?_)
    · split_ifs with hd
      · simp [(IsObservableNet.commute_field hd hA hB).eq]
      · simpa only [mul_one] using norm_commutator_le A B
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · simp
      · ring
  -- comparison with the bounding function
  have hcomp := finite_volterra_le_of_supersolution (f := fun s k ↦ g k s)
    (φ := fun s k ↦ 2 * ‖B‖ * ψ k s) (T := 1) (continuous_pi hgc)
    (continuous_pi fun k ↦ (hψ k).const_mul _)
    (a := fun k j ↦ if Disjoint (T k) (T j) then 0 else 2 * β j)
    (fun k j ↦ by split_ifs; exacts [le_rfl, mul_nonneg zero_le_two (hβ0 j)])
    (b := fun k ↦ 2 * ‖B‖ * (if Disjoint (T k) Z then (0 : ℝ) else 1)) hrec
    (fun s hs k ↦ by
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hψs s hs k)
        (by positivity : (0 : ℝ) ≤ 2 * ‖B‖))
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      split_ifs
      · simp
      · rw [intervalIntegral.integral_const_mul]
        ring)
  refine (norm_commutator_propagator_le_add_integral (𝓕 := 𝓕) hHerm hcont hβ hU0 hU B hA
    (g := fun k s ↦ 2 * ‖B‖ * ψ k s) (fun k ↦ (hψ k).const_mul _)
    (fun s hs k ↦ (hgB s hs k).trans (hcomp s hs k)) ht).trans_eq ?_
  rw [(IsObservableNet.commute_field hYZ hA hB).eq, sub_self, norm_zero, zero_add,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · simp
  · rw [intervalIntegral.integral_const_mul]
    ring

/-- **Propagation bound for a time-dependent interaction.** For a Hermitian interaction with an
`F`-decay bound `b`, uniform in `t ∈ [0, 1]`, and operators `A`, `B` on disjoint regions `Y`, `Z`,
the propagator `U` satisfies
`‖[U(t)ᴴ A U(t), B]‖ ≤ 2 ‖A‖ ‖B‖ C⁻¹ (e^{2bCt} - 1) ∑_{x ∈ Y} ∑_{y ∈ Z} F(d(x, y))`. Bachmann,
Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Theorem `thm:lrbtdints`. -/
theorem norm_commutator_propagator_le (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ : ℝ → LocalInteraction 𝓡 T) (β : κ → ℝ) {b : ℝ}
    (hHerm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ((Φ t).term k).IsHermitian)
    (hcont : ∀ k, ContinuousOn (fun t ↦ (Φ t).term k) (Set.Icc 0 1))
    (hβ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ‖(Φ t).term k‖ ≤ β k) (hb : HasDecayBound G T β F b)
    (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (Complex.I • ((Φ t).hamiltonian * U t)) (Set.Icc 0 1) t)
    {Y Z : Finset V} (hYZ : Disjoint Y Z) {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 Y) (hB : B ∈ 𝓕 Z) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(U t)ᴴ * A * U t * B - B * ((U t)ᴴ * A * U t)‖ ≤
      2 * ‖A‖ * ‖B‖ * ((Real.exp (2 * b * C * t) - 1) / C) *
        ∑ x ∈ Y, ∑ y ∈ Z, F (G.edist x y) := by
  have hβ0 (k : κ) : 0 ≤ β k := (norm_nonneg _).trans (hβ 0 ⟨le_rfl, zero_le_one⟩ k)
  wlog hb0 : 0 ≤ b generalizing b with hwlog
  · have hz := HasDecayBound.eq_zero_of_neg hF.nonneg hb hβ0 (not_le.mp hb0)
    have hb' : HasDecayBound G T β F 0 := fun x y ↦ by simpa [hz] using hb x y
    simpa [hz] using hwlog hb' le_rfl
  refine (norm_commutator_propagator_le_of_supersolution hHerm hcont hβ hU0 hU hYZ hA hB
    (fun k ↦ continuous_propagationMajorant G F b C Z (T k)) (fun s hs k ↦ ?_) ht).trans ?_
  · refine add_le_add ?_ (sum_integral_propagationMajorant_le hF hC hb0 hb hβ0 (T k) Z hs.1)
    have h0 (x : V) : (0 : ℝ) ≤ if x ∈ Z then 1 else 0 := by split_ifs <;> norm_num
    split_ifs with hd
    · exact Finset.sum_nonneg fun x _ ↦ h0 x
    · obtain ⟨x, hx, hxZ⟩ := Finset.not_disjoint_iff.mp hd
      simpa [hxZ] using Finset.single_le_sum (fun x _ ↦ h0 x) hx
  · exact (mul_le_mul_of_nonneg_left
      (sum_integral_propagationMajorant_le hF hC hb0 hb hβ0 Y Z ht.1) (by positivity)).trans_eq
        (by ring)

/-- **Propagation bound for a time-independent interaction**, at all positive and negative times:
the evolution at the time `t` is the propagator at the time `1` of the interaction `-t Φ`.
Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Theorem `thm:lrbtdints`. -/
theorem norm_commutator_heisenbergEvolution_le (G : SimpleGraph V) {F : ℕ∞ → ℝ} {N C : ℝ}
    (hF : IsDecayFunction G F N C) (hC : 0 < C) (Φ : LocalInteraction 𝓡 T) {b : ℝ}
    (hHerm : ∀ k, (Φ.term k).IsHermitian) (hb : HasDecayBound G T (fun k ↦ ‖Φ.term k‖) F b)
    {Y Z : Finset V} (hYZ : Disjoint Y Z) {A B : Matrix n n ℂ}
    (hA : A ∈ 𝓡 Y) (hB : B ∈ 𝓕 Z) (t : ℝ) :
    ‖heisenbergEvolution Φ.hamiltonian t A * B - B * heisenbergEvolution Φ.hamiltonian t A‖ ≤
      2 * ‖A‖ * ‖B‖ * ((Real.exp (2 * b * C * |t|) - 1) / C) *
        ∑ x ∈ Y, ∑ y ∈ Z, F (G.edist x y) := by
  let Ψ : LocalInteraction 𝓡 T :=
    ⟨fun k ↦ ((-t : ℝ) : ℂ) • Φ.term k, fun k ↦ Subalgebra.smul_mem _ (Φ.mem k) _⟩
  have hΨH : Ψ.hamiltonian = ((-t : ℝ) : ℂ) • Φ.hamiltonian :=
    (Finset.smul_sum (r := ((-t : ℝ) : ℂ))).symm
  have hd (s : ℝ) : HasDerivAt (hermitianUnitaryPath Ψ.hamiltonian)
      (Complex.I • (Ψ.hamiltonian * hermitianUnitaryPath Ψ.hamiltonian s)) s := by
    rw [← smul_mul_assoc]
    exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • Ψ.hamiltonian) s
  have hpath (s : ℝ) :
      hermitianUnitaryPath Ψ.hamiltonian s = hermitianUnitaryPath Φ.hamiltonian (-t * s) := by
    rw [hΨH, hermitianUnitaryPath, hermitianUnitaryPath, smul_comm Complex.I, Complex.coe_smul,
      smul_smul, mul_comm s]
  have hH : Φ.hamiltonian.IsHermitian := LocalInteraction.isHermitian_hamiltonian hHerm
  have hadj : (hermitianUnitaryPath Φ.hamiltonian (-t))ᴴ =
      hermitianUnitaryPath Φ.hamiltonian t := by
    rw [hermitianUnitaryPath, hermitianUnitaryPath, ← Matrix.exp_conjTranspose]
    simp [Matrix.conjTranspose_smul, hH.eq]
  have h := norm_commutator_propagator_le G hF hC (fun _ ↦ Ψ) (fun k ↦ |t| * ‖Φ.term k‖)
    (b := |t| * b) (fun _ _ k ↦ by
      change (((-t : ℝ) : ℂ) • Φ.term k).IsHermitian
      rw [IsHermitian, Matrix.conjTranspose_smul, (hHerm k).eq]
      simp)
    (fun _ ↦ continuousOn_const) (fun _ _ k ↦ by simp [Ψ, norm_smul])
    (fun x y ↦ by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb x y) (abs_nonneg t))
    (hermitianUnitaryPath Ψ.hamiltonian) (by simp) (fun s _ ↦ (hd s).hasDerivWithinAt) hYZ hA hB
    ⟨zero_le_one, le_rfl⟩
  rw [hpath, mul_one, hadj, show 2 * (|t| * b) * C * 1 = 2 * b * C * |t| by ring] at h
  exact h

end Propagation

end ManyBody
