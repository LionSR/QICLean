/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QICLean.Analysis.Exponential.UnitaryEvolutionInterval
import QICLean.Analysis.Exponential.MatrixFilter

/-!
# The local commutator recursion

Let `Φ` be an interaction on a system of sites `X`, with terms `hⱼ` supported on the regions
`Tⱼ`, and let `H = ∑ⱼ hⱼ` be its Hamiltonian. For a fixed operator `B`, the norm of the
commutator map `A ↦ [τ_t(A), B]`, restricted to operators `A` supported on a region `S`,
obeys a Volterra inequality whose coefficients are the norms of the terms meeting `S`. No
positivity, spectral-gap or ground-energy hypothesis is used, the terms are indexed by an
arbitrary finite type, and no constant depends on the Hilbert-space dimension.

Source context: Hastings–Koma, arXiv:math-ph/0507008, Appendix A, (A.12)–(A.14);
Nachtergaele–Ogata–Sims, arXiv:math-ph/0603064, Section 2. The recursion is the case of a constant
Hamiltonian of the commutator estimate for a general unitary evolution,
`MatrixEvolution.norm_commutator_le_add_integral`.

Moved from TNLean, `TNLean/Circuit/LiebRobinson/CommutatorRecursion.lean` at commit
`71c1185e9352a3b5237b37a6840640751da6ca2d`. Changes: the recursion
is deduced from the estimate for a general unitary evolution; the statements about sites take an
interaction `Φ : Interaction X T` with supports `T : κ → Finset V` on an arbitrary system of sites, in place of a family
`h : κ → Matrix (ι → Fin q) (ι → Fin q) ℂ` with supports `T : κ → Set ι`, and use
`ManyBody.supportedOperators` and `ManyBody.heisenbergEvolution`.

## Main definitions

* `ManyBody.heisenbergCommutatorNorm`: the restricted commutator norm
  `sup {‖[τ_t(A), B]‖ : A supported on S, ‖A‖ ≤ 1}`.

## Main results

* `norm_commutator_le`, `norm_exp_commutator_eq`: commutator estimates in a normed ring.
* `ManyBody.heisenbergCommutatorNorm_le_integral`: the local commutator recursion.
* `ManyBody.commute_heisenbergEvolution_of_closed`: exact locality of the dynamics on
  interaction-closed regions.
-/

@[expose] public section

open NormedSpace

section CommutatorRecursion

/-- Differentiating conjugation of a variable observable by an exponential. -/
theorem hasDerivAt_exp_conjugation_variable
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (K : R) {f : ℝ → R} {f' : R} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => exp (s • K) * f s * exp ((-s) • K))
      (exp (t • K) * (K * f t + f' - f t * K) * exp ((-t) • K)) t := by
  have hLeft := (hasDerivAt_exp_smul_const (𝕂 := ℝ) K t).mul hf
  have hRight : HasDerivAt (fun s : ℝ => exp ((-s) • K))
      (-(K * exp ((-t) • K))) t := by
    simpa only [Function.comp_def, neg_one_smul] using
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) K (-t)).scomp t (hasDerivAt_id t).neg
  have hProduct := hLeft.mul hRight
  dsimp only [Pi.mul_apply] at hProduct
  convert hProduct using 1
  noncomm_ring

/-- The norm of a commutator is bounded by twice the product of the norms.
This elementary inequality is used in the localization estimate of OpenAI,
*Polynomial PEPS approximation of gapped square-grid ground states*,
`02-information.tex`, `eq:info-operator-localization`. -/
theorem norm_commutator_le
    {R : Type*} [NormedRing R] (X A : R) :
    ‖X * A - A * X‖ ≤ 2 * ‖A‖ * ‖X‖ := by
  calc
    ‖X * A - A * X‖ ≤ ‖X * A‖ + ‖A * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖A‖ + ‖A‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖X‖ := by ring

/-- Unitary conjugation transfers the evolution of one commutator factor to
the other factor at the opposite time. This norm identity is used in OpenAI,
*Polynomial PEPS approximation of gapped square-grid ground states*,
`02-information.tex`, `eq:info-operator-localization`. -/
theorem norm_exp_commutator_eq
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [CStarRing R] [StarModule ℝ R]
    (K : R) (hK : K ∈ skewAdjoint R) (A B : R) (t : ℝ) :
    ‖(exp (t • K) * A * exp ((-t) • K)) * B -
      B * (exp (t • K) * A * exp ((-t) • K))‖ =
    ‖A * (exp ((-t) • K) * B * exp (t • K)) -
      (exp ((-t) • K) * B * exp (t • K)) * A‖ := by
  let : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ R
  let u : unitary R := ⟨exp (t • K),
    exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t hK)⟩
  let φ := Unitary.conjStarAlgAut ℝ R u
  have hStar : star (exp (t • K)) = exp ((-t) • K) := by
    rw [star_exp, star_smul, star_trivial, skewAdjoint.mem_iff.mp hK,
      smul_neg, neg_smul]
  have hMap : φ (A * φ.symm B - φ.symm B * A) = φ A * B - B * φ A := by simp
  have hNorm (X : R) : ‖φ X‖ = ‖X‖ := by
    change ‖(u : R) * X * (star u : R)‖ = ‖X‖
    rw [← Unitary.coe_star, CStarRing.norm_mul_mem_unitary _ (star u).prop,
      CStarRing.norm_mem_unitary_mul _ u.prop]
  have h := (hNorm (A * φ.symm B - φ.symm B * A)).symm
  rw [hMap] at h
  simpa only [φ, Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_symm_apply,
    u, Unitary.coe_star, hStar] using h.symm

/-- The map `A ↦ [e^{tK} A e^{-tK}, B]` on the subspace `S`. -/
noncomputable def supportedCommutatorMap
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (K B : R) (S : Submodule ℂ R) (t : ℝ) : S →L[ℂ] R :=
  (((ContinuousLinearMap.mul ℂ R).flip B - ContinuousLinearMap.mul ℂ R B).comp
    (ContinuousLinearMap.mulLeftRight ℂ R (exp (t • K)) (exp ((-t) • K)))).comp S.subtypeL

private theorem supportedCommutatorMap_apply
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (K B : R) (S : Submodule ℂ R) (t : ℝ) (A : S) :
    supportedCommutatorMap K B S t A =
      (exp (t • K) * (A : R) * exp ((-t) • K)) * B -
        B * (exp (t • K) * (A : R) * exp ((-t) • K)) := rfl

private theorem continuous_supportedCommutatorMap
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (K B : R) (S : Submodule ℂ R) :
    Continuous (supportedCommutatorMap K B S) := by
  let : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ R
  unfold supportedCommutatorMap
  fun_prop

/-- The norm of the map `A ↦ [e^{tK} A e^{-tK}, B]` on the subspace `S`. -/
noncomputable def supportedCommutatorNorm
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (K B : R) (S : Submodule ℂ R) (t : ℝ) : ℝ :=
  ‖supportedCommutatorMap K B S t‖

private theorem norm_commutator_le_supportedCommutatorNorm
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (K B : R) (S : Submodule ℂ R) (t : ℝ) {A : R} (hA : A ∈ S) :
    ‖(exp (t • K) * A * exp ((-t) • K)) * B -
      B * (exp (t • K) * A * exp ((-t) • K))‖ ≤
    supportedCommutatorNorm K B S t * ‖A‖ :=
  (supportedCommutatorMap K B S t).le_opNorm ⟨A, hA⟩

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The norm of the Heisenberg commutator map `A ↦ [τ_t(A), B]`, with
`τ_t(A) = e^{itH} A e^{-itH}`, restricted to operators supported on the region `S`. This is
the finite-volume quantity of Hastings–Koma, arXiv:math-ph/0507008, Appendix A, (A.13), and
the function `F(X, t)` in the proof of OpenAI, *A two-dimensional area law from a global
spectral gap*, Lemma 4.1 (`03-quasilocal.tex`, lines 70–74). -/
noncomputable def heisenbergCommutatorNorm (H B : Matrix (Config X) (Config X) ℂ)
    (S : Finset V) (t : ℝ) : ℝ :=
  supportedCommutatorNorm (Complex.I • H) B (supportedOperators X S).toSubalgebra.toSubmodule t

/-- Reversing time is the same as negating the Hamiltonian in the restricted commutator
norm. -/
theorem heisenbergCommutatorNorm_neg_time (H B : Matrix (Config X) (Config X) ℂ)
    (S : Finset V) (t : ℝ) :
    heisenbergCommutatorNorm H B S (-t) = heisenbergCommutatorNorm (-H) B S t := by
  simp only [heisenbergCommutatorNorm, supportedCommutatorNorm, supportedCommutatorMap,
    smul_neg, neg_smul, neg_neg]

/-- The restricted commutator norm bounds each supported observable, with its operator norm
as a factor. This is the operator-norm characterization of Hastings–Koma, Appendix A,
(A.13). -/
theorem norm_heisenberg_commutator_le_heisenbergCommutatorNorm
    (H B : Matrix (Config X) (Config X) ℂ) (S : Finset V) (t : ℝ)
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X S) :
    ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤
      heisenbergCommutatorNorm H B S t * ‖A‖ :=
  norm_commutator_le_supportedCommutatorNorm (Complex.I • H) B
    (supportedOperators X S).toSubalgebra.toSubmodule t hA

/-- A bound on the commutators of the supported observables bounds the restricted commutator
norm. -/
theorem heisenbergCommutatorNorm_le_of_forall (H B : Matrix (Config X) (Config X) ℂ)
    (S : Finset V) (t : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ A ∈ supportedOperators X S,
      ‖heisenbergEvolution H t A * B - B * heisenbergEvolution H t A‖ ≤ M * ‖A‖) :
    heisenbergCommutatorNorm H B S t ≤ M :=
  (supportedCommutatorMap (Complex.I • H) B
    (supportedOperators X S).toSubalgebra.toSubmodule t).opNorm_le_bound hM fun A ↦
      h A A.property

/-- For a Hermitian generator the restricted commutator norm is at most `2 ‖B‖` at every
time. -/
theorem heisenbergCommutatorNorm_le_two_mul {H : Matrix (Config X) (Config X) ℂ}
    (hH : H.IsHermitian) (B : Matrix (Config X) (Config X) ℂ) (S : Finset V) (t : ℝ) :
    heisenbergCommutatorNorm H B S t ≤ 2 * ‖B‖ :=
  heisenbergCommutatorNorm_le_of_forall H B S t (by positivity) fun A _ ↦ by
    simpa only [norm_heisenbergEvolution hH] using
      norm_commutator_le (heisenbergEvolution H t A) B

/-- The restricted commutator norm is nonnegative. -/
theorem heisenbergCommutatorNorm_nonneg (H B : Matrix (Config X) (Config X) ℂ)
    (S : Finset V) (t : ℝ) : 0 ≤ heisenbergCommutatorNorm H B S t :=
  norm_nonneg _

/-- The restricted commutator norm depends continuously on time. -/
theorem continuous_heisenbergCommutatorNorm (H B : Matrix (Config X) (Config X) ℂ)
    (S : Finset V) : Continuous (heisenbergCommutatorNorm H B S) :=
  (continuous_supportedCommutatorMap (Complex.I • H) B
    (supportedOperators X S).toSubalgebra.toSubmodule).norm

/-- The dimension-free local commutator recursion. The terms of `Φ` are Hermitian and may
have either sign; the index type is arbitrary, so several terms may share a support. No
spectral-gap assumption is used. Source context: Hastings–Koma, arXiv:math-ph/0507008,
Appendix A, (A.12)–(A.14); OpenAI area law, Lemma 4.1, `eq:quasilocal-lr-recursion`
(`03-quasilocal.tex`, lines 75–91). -/
theorem heisenbergCommutatorNorm_le_integral {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (Φ : Interaction X T) (hHerm : ∀ j, (Φ.term j).IsHermitian)
    (B : Matrix (Config X) (Config X) ℂ) (S : Finset V) (t : ℝ) (ht : 0 ≤ t) :
    heisenbergCommutatorNorm Φ.hamiltonian B S t ≤
      heisenbergCommutatorNorm Φ.hamiltonian B S 0 +
      2 * ∑ j, if Disjoint S (T j) then 0 else
        ‖Φ.term j‖ * ∫ s in (0 : ℝ)..t,
          heisenbergCommutatorNorm Φ.hamiltonian B (T j) s := by
  set H := Φ.hamiltonian
  set U : ℝ → Matrix (Config X) (Config X) ℂ := hermitianUnitaryPath (-H)
  have hH : H.IsHermitian := Interaction.isHermitian_hamiltonian hHerm
  have hτ (s : ℝ) (A : Matrix (Config X) (Config X) ℂ) :
      (U s)ᴴ * A * U s = heisenbergEvolution H s A := by
    rw [SpectralFilter.hermitianUnitaryPath_conjTranspose hH.neg, heisenbergEvolution_def]
    simp [U, hermitianUnitaryPath]
  set g : κ → ℝ → ℝ := fun j ↦ heisenbergCommutatorNorm H B (T j)
  have hg (j : κ) : Continuous (g j) := continuous_heisenbergCommutatorNorm H B (T j)
  have hint (j : κ) : 0 ≤ ∫ s in (0 : ℝ)..t, g j s :=
    intervalIntegral.integral_nonneg_of_forall ht fun s ↦ heisenbergCommutatorNorm_nonneg _ _ _ _
  refine heisenbergCommutatorNorm_le_of_forall H B S t (add_nonneg
    (heisenbergCommutatorNorm_nonneg _ _ _ _) (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦
      by split_ifs; exacts [le_rfl, mul_nonneg (norm_nonneg _) (hint j)]))) fun A hA ↦ ?_
  -- only the terms meeting `S` contribute to the commutator of the generator with `A`
  have h := MatrixEvolution.norm_commutator_le_add_integral (B := B) (U := U) (T := t)
    (G := fun _ ↦ -H) (K := fun _ ↦ ∑ j, if Disjoint S (T j) then 0 else -Φ.term j)
    (A := A) (φ := fun s ↦ ∑ j, if Disjoint S (T j) then 0 else ‖Φ.term j‖ * g j s)
    (fun _ _ ↦ hH.neg) continuousOn_const (fun _ _ ↦ (isSelfAdjoint_sum _ fun j _ ↦ by
      split_ifs; exacts [.zero _, (hHerm j).neg.isSelfAdjoint]).isHermitian)
    (hermitianUnitaryPath_zero _) (fun s _ ↦ by
      rw [← smul_mul_assoc]
      exact (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • -H) s).hasDerivWithinAt)
    (fun _ _ ↦ by
      simp only [H, LocalInteraction.hamiltonian, ← Finset.sum_neg_distrib, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [((commute_of_mem_supportedOperators_of_disjoint hA (Φ.mem j) hj).neg_right).eq,
          sub_self, mul_zero, zero_mul, sub_zero]
      · rfl)
    (continuous_finsetSum _ fun j _ ↦ by
      split_ifs; exacts [continuous_const, (hg j).const_mul _])
    (fun s _ ↦ by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine norm_sum_le_of_le _ fun j _ ↦ ?_
      split_ifs
      · simp
      · rw [hτ, mul_comm, ← norm_neg (Φ.term j)]
        exact norm_heisenberg_commutator_le_heisenbergCommutatorNorm H B (T j) s
          (neg_mem (Φ.mem j)))
    ⟨ht, le_rfl⟩
  have h0 := norm_heisenberg_commutator_le_heisenbergCommutatorNorm H B S 0 hA
  rw [show heisenbergEvolution H 0 A = A by simp [heisenbergEvolution]] at h0
  rw [hτ, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun j _ ↦ by
    split_ifs; exacts [intervalIntegrable_const, ((hg j).const_mul _).intervalIntegrable _ _]] at h
  refine h.trans ((add_le_add h0 le_rfl).trans_eq ?_)
  rw [add_mul, Finset.sum_congr rfl fun j _ ↦ show (∫ s in (0 : ℝ)..t, if Disjoint S (T j) then 0
      else ‖Φ.term j‖ * g j s) = if Disjoint S (T j) then 0 else
        ‖Φ.term j‖ * ∫ s in (0 : ℝ)..t, g j s by split_ifs <;> simp]
  ring

/-- The initial commutator norm is bounded independently of the support size and the
Hilbert-space dimension. -/
theorem heisenbergCommutatorNorm_zero_le (H B : Matrix (Config X) (Config X) ℂ)
    (S : Finset V) : heisenbergCommutatorNorm H B S 0 ≤ 2 * ‖B‖ := by
  apply (supportedCommutatorMap (Complex.I • H) B
    (supportedOperators X S).toSubalgebra.toSubmodule 0).opNorm_le_bound
  · exact mul_nonneg (by norm_num) (norm_nonneg B)
  · intro A
    rw [supportedCommutatorMap_apply]
    change _ ≤ 2 * ‖B‖ * ‖(A : Matrix (Config X) (Config X) ℂ)‖
    simpa only [zero_smul, neg_zero, exp_zero, one_mul, mul_one] using
      norm_commutator_le (A : Matrix (Config X) (Config X) ℂ) B

/-- Disjoint supports make the initial commutator norm vanish. -/
theorem heisenbergCommutatorNorm_zero_of_disjoint (H B : Matrix (Config X) (Config X) ℂ)
    (S Y : Finset V) (hB : B ∈ supportedOperators X Y) (hSY : Disjoint S Y) :
    heisenbergCommutatorNorm H B S 0 = 0 := by
  have hMap : supportedCommutatorMap (Complex.I • H) B
      (supportedOperators X S).toSubalgebra.toSubmodule 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro A
    rw [supportedCommutatorMap_apply]
    simp only [zero_smul, neg_zero, exp_zero, one_mul, mul_one, zero_apply]
    exact sub_eq_zero.mpr (commute_of_mem_supportedOperators_of_disjoint A.property hB hSY).eq
  change ‖supportedCommutatorMap (Complex.I • H) B
    (supportedOperators X S).toSubalgebra.toSubmodule 0‖ = 0
  rw [hMap, norm_zero]

end ManyBody

end CommutatorRecursion

section ComponentLocality

/-!
## Exact locality of the dynamics on interaction-closed regions

Let `Φ` be an interaction with terms supported on the regions `Tⱼ`. A region `C` is closed
under the interaction when every support `Tⱼ` lies inside `C` or is disjoint from it; for a
finite-range interaction on a graph, every union of connected components has this property.
The Heisenberg evolution of an operator supported on `C` then stays supported on `C` for all
times, so it commutes exactly with every operator supported on a region disjoint from `C`. No
estimate or limit is involved.

This is the exact vanishing statement in OpenAI, *A two-dimensional area law from a global
spectral gap*, Lemma 4.1 (`03-quasilocal.tex`, lines 63 and 113–114): the commutator is zero
when the induced-graph distance is infinite. The proof is algebraic: the Hamiltonian splits
into two commuting parts.

Moved from TNLean, `TNLean/Circuit/LiebRobinson/ComponentLocality.lean` at commit
`71c1185e9352a3b5237b37a6840640751da6ca2d`. Changes: an interaction on an arbitrary system of
sites, with regions `Finset V`, in place of a family of terms on `ι → Fin q` with supports
`Set ι`.

### Main results

* `ManyBody.commute_heisenbergEvolution_of_closed`: exact commutation across an
  interaction-closed region.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- If every interaction support lies inside `C` or is disjoint from `C`, the
Heisenberg evolution of an operator supported on `C` commutes with every operator
acting on a set disjoint from `C`, at every time. Source: OpenAI area law,
Lemma 4.1, the exact vanishing at infinite induced-graph distance
(`03-quasilocal.tex`, lines 63 and 113–114). -/
theorem commute_heisenbergEvolution_of_closed {κ : Type*} [Fintype κ] {T : κ → Finset V}
    (Φ : Interaction X T) (C D : Finset V) (hClosed : ∀ j, T j ⊆ C ∨ Disjoint (T j) C)
    (hCD : Disjoint C D) {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X C) (hB : B ∈ supportedOperators X D) (t : ℝ) :
    Commute (heisenbergEvolution Φ.hamiltonian t A) B := by
  let : NormedAlgebra ℚ (Matrix (Config X) (Config X) ℂ) :=
    .restrictScalars ℚ ℝ (Matrix (Config X) (Config X) ℂ)
  let HC := ∑ j, if T j ⊆ C then Φ.term j else 0
  let HO := ∑ j, if T j ⊆ C then 0 else Φ.term j
  have hHC : HC ∈ supportedOperators X C := by
    refine sum_mem fun j _ => ?_
    split_ifs with hj
    · exact supportedOperators_mono hj (Φ.mem j)
    · exact zero_mem _
  have hHOcomm : ∀ M ∈ supportedOperators X C, Commute HO M := by
    intro M hM
    refine Commute.sum_left _ _ _ fun j _ => ?_
    split_ifs with hj
    · exact Commute.zero_left _
    · exact commute_of_mem_supportedOperators_of_disjoint (Φ.mem j) hM
        ((hClosed j).resolve_left hj)
  have hSplit : Φ.hamiltonian = HC + HO := by
    rw [LocalInteraction.hamiltonian, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hCO : Commute HC HO := (hHOcomm HC hHC).symm
  have hexp (s : ℝ) : exp (s • (Complex.I • Φ.hamiltonian)) =
      exp (s • (Complex.I • HC)) * exp (s • (Complex.I • HO)) := by
    rw [hSplit, smul_add, smul_add]
    exact exp_add_of_commute ((hCO.smul_left _).smul_right _ |>.smul_left _ |>.smul_right _)
  have hOA (s : ℝ) : Commute (exp (s • (Complex.I • HO))) A :=
    (((hHOcomm A hA).smul_left Complex.I).smul_left s).exp_left
  have hCB : Commute HC B := commute_of_mem_supportedOperators_of_disjoint hHC hB hCD
  have hCB' (s : ℝ) : Commute (exp (s • (Complex.I • HC))) B :=
    ((hCB.smul_left Complex.I).smul_left s).exp_left
  have hAB : Commute A B := commute_of_mem_supportedOperators_of_disjoint hA hB hCD
  have hEq : heisenbergEvolution Φ.hamiltonian t A =
      exp (t • (Complex.I • HC)) * A * exp ((-t) • (Complex.I • HC)) := by
    rw [heisenbergEvolution_def, hexp, hexp]
    have hcancel : exp (t • (Complex.I • HO)) * exp ((-t) • (Complex.I • HO)) = 1 := by
      rw [← exp_add_of_commute (((Commute.refl HO).smul_left Complex.I).smul_right
        Complex.I |>.smul_left t |>.smul_right (-t))]
      simp
    calc
      exp (t • (Complex.I • HC)) * exp (t • (Complex.I • HO)) * A *
          (exp ((-t) • (Complex.I • HC)) * exp ((-t) • (Complex.I • HO))) =
          exp (t • (Complex.I • HC)) * A *
            (exp (t • (Complex.I • HO)) * exp ((-t) • (Complex.I • HO))) *
              exp ((-t) • (Complex.I • HC)) := by
        rw [mul_assoc (exp (t • (Complex.I • HC))), (hOA t).eq]
        have hc : Commute (exp ((-t) • (Complex.I • HC)))
            (exp ((-t) • (Complex.I • HO))) :=
          ((((hCO.smul_left Complex.I).smul_right Complex.I).smul_left (-t)).smul_right
            (-t)).exp
        rw [hc.eq]
        noncomm_ring
      _ = _ := by rw [hcancel, mul_one]
  rw [hEq]
  exact ((hCB' t).mul_left hAB).mul_left (hCB' (-t))

end ManyBody

end ComponentLocality
